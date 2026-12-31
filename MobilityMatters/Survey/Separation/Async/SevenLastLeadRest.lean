module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadBad
public import MobilityMatters.Survey.Separation.Async.SevenLastReachStep

@[expose] public section

/-!
# Even teams, `n ≥ 8`, two colours: a last step of a leader that takes the wrong colour for its own

Hub task 7842, after 7836 (`SevenLastLeadBad.lean`) and 7837 (`SevenLastReachStep.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory
in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: `LeadRest` becomes smaller, it is not closed, and `WithinBad`
is not treated.**

`SevenLastLeadBad.LeadRest` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, nobody is called, a leader `p` makes the last step from a final view of the level `X`, and a
target of a follower is forbidden.  It has four cases (`LeadRest.cases`): (1) leaders of different colours; (2) leaders of one colour `a`, `p` takes the other colour for its own, and a follower of the other colour, off its row, calls it;
(3) leaders of one colour, and the followers outside `offRows` have the other colour; (4) leaders of one colour of rank `1`, kind (2) of `LeadBad`, and a follower of the other colour outside `offRows` with an old target.  These are (a) to
(d) of the task.

## Results

1. **The run of `SevenLastReachStep.step_reached` is in case (2), and in no other** (`reached_case`, `reached_rest`).  Eight robots; both leaders have colour `1`, of rank `2`.  Every final view of a leader reads the height `0`.  The left
   leader reads it when it takes the colour `0` for its own; follower `1`, of colour `0`, is `1/4` below its row and calls it.
2. **The part of case (2) that this run is in ends the start in time** (`over_of_calling`), two colours, every even `n ≥ 8`, every scheduler after `t`.  Its state is `CallWait`: a follower of the other colour is off its row; none of these
   followers is above its row; all have old targets; and if `a` has rank `2`, none of these targets is under the lowest row and each half has a follower of the colour `a`.  If `a` has rank `1`, no run that is still open has this state.
3. **Every run that comes to the last step of 7837 is over in time** (`reached_over`, `reached_ends`), not only the one continuation given there.
4. **The smaller residual** `LeadLess`, and the reductions with it: `over_or_leadLess`, `over_or_bareLess`, `start_or_bareLess`.  What is left of case (2) is listed by `left_of_call`.

## Why

* **One colour is off its rows** (`call_foll`).  In a final view all followers off their rows have one colour.  In case (2) this is the colour that `p` takes for its own.  So all followers of the colour `a` are exactly on their rows, and only
  the closest follower of the other colour to the base of `p` is off its row.  If it is below the row, it is in the half of `p`.  The other leader is on the row of `a` or at `X` (`call_far`).
* **Who may have a low target** (`CallMarks.la_low`), rank `2`.  A follower of the colour `a` with an old target was called under the level `X`.  If it is not the nearest one of its half, then the nearest one is below its row, so this is the
  caller; the target is at most `1/4` under the lowest row, and the leader of this half is on the upper row or higher.  If it is the nearest one, its leader would be under the lowest row (`lead_high`), and the final view excludes this.
* **`lead_high`** is `SevenLastCrossLow.lead_not_flat` with a height bound in the place of a view of a follower: in case (2) no follower has such a view.
* **The end.**  The invariants of `SevenLastTrueLeft` (7802) and `SevenLastManyPlaces` (7779) allow followers of the other colour anywhere between the two rows, and such a low target.  So they hold at `t`, and both end the start.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Two* is
`card : (palette w.1.col).card = 2`.  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`,
`κ` the number of colours.  *Stop* is `S : Stop` (`t` is the first last step after a rest at `s₀`).  *Home* is `home`: both leaders are on their base columns with their targets at `t`.  *Read* is `hp`, `hI`: the leader `p` has a final view
of the level `X`, in which it sees itself in some colour.  *One* is `hld`: both leaders have the colour `a`.  *Off* is `hi`, `hia`, `h0`: a follower `i` whose colour is not `a` is off its row.  *Present* is `pres` (the colours of both leaders
occur among the followers).  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `lead_high` | *Open*, `s₀ < t ≤ T`, from `s₀` to `t`: `J` (`Indoors`), `hS` (`AllSink`), `K` (`HalfKept`); `nl` (no last step at `s₀`), `hl`, `quiet` (`f` looks at `s₀` and not again before `t`), `reach₀` (the height bound), `hf`, `pend` (`f` waits), `hk`, `kf`, `k0` (`k` is at `R`) | PROVED, over time |
| `stop_apart` | *Open*, `t ≤ T`, *Stop*, `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`), `reach`, `hp`, and the data of `f` and `k` as above | PROVED, over time |
| `lt_of_rank` | two colours of the palette, one of rank `1` | PROVED |
| `call_foll` | one configuration: `Team`, *Read*, *One*, *Off*, `hj`, `hj0` (a follower `j` off its row) | PROVED |
| `call_far` | the same without `j`, `hg`, `hga` (a follower of the colour `a`), `hq`, `hqp`, `home` (the other leader, on its base column) | PROVED |
| `call_near` | one configuration: `Team`, *Read*, `hi`, `hid` (a follower has the colour that `p` takes), `home` | PROVED |
| `CallMarks.other`, `.sent`, `.under` | `CallMarks` (numbers at one time); `under`: `hK`, `hj`, `hY` (called under `X`, not the nearest one) | PROVED |
| `CallMarks.rank_two` | `CallMarks` with `a = 3/2` (rank `1`) | PROVED: impossible |
| `CallMarks.la_low` | `CallMarks` with `a = 5/2` (rank `2`), a follower of the colour `a` with an old target | PROVED |
| **`pose_of_call`** | *Open*, `8 ≤ n`, *Two*, `t ≤ T`, `s₀ ≤ t`, `S`, `S' : Side` (both halves), `JK` (`Indoors` from `s₀` to `t`), `still` (all rest at `s₀`), *Home*, `sink` (no target of a follower above its place), *Read*, `ap` (`stop_apart`), *One*, `hg`, `hga`, `W : CallWait` | PROVED, over time |
| `CallPose.team` | `CallPose`, *Duo*, *Two*, `home` (the leaders are on their base columns) | PROVED |
| `CallPose.crew` | `CallPose`, *Open*, `8 ≤ n`, *Two*, *Home*, *One*, `mid` (some follower of the colour `a` is not the nearest one of its colour in its half) | PROVED |
| `CallPose.cast` | `CallPose`, *Open*, `8 ≤ n`, *Two*, *Home*, *One*, `one` (each half has at most one follower of the colour `a`) | PROVED |
| `CallPose.ends` | `CallPose`, *Open*, `8 ≤ n`, *Two*, `hH`, `hN`, `hJ`, *Home*, *One*, Epochs: `afterEpochs` | PROVED: the run cannot stay open |
| **`over_of_calling`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*, *Stop*, *Home*, *Read*, *Present*, *One*, `W : CallWait`, Epochs: `leadEpochs` | PROVED, over time |
| **`over_or_leadLess`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*, *Stop*, *Home*, `L : LeadRest`, *Present*, Epochs: `leadEpochs` | PROVED, over time; `LeadLess` is OPEN |
| `left_of_call` | `h` (not `CallShut`), `hc` (the leaders have one colour), `off` (a follower of another colour is off its row) | PROVED |
| **`over_or_bareLess`**, **`start_or_bareLess`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); Epochs: `lessEpochs` | PROVED, over time; `BareLess` is OPEN |
| `LeadLess.rest`, `BareLess.rest` | the smaller residual | PROVED: it is part of the old one |
| `sunk_reads` | `hp` (a leader), `hI` (it has a final view of the level `X`), at the places `sunk` | PROVED, one state |
| `sunk_one` | none | PROVED, one state |
| **`reached_case`**, `reached_rest`, `reached_shut` | `h : Reached` (a run of 7837 at its first last step) | PROVED, one state |
| **`reached_over`** | `h : Reached`, `hN`, `hJ` (*Bounds* with `H = 1`, `κ = 2`), Epochs: `restEpochs` | PROVED, over time |
| `reached_ends` | `0 < δ`, `h : Reached` | PROVED, over time |
| **`case_reached`** | `0 < δ ≤ 1/50` | PROVED: a run is given (that of 7837), and every such run is over at some time |
| `CallMarks`, `CallPose`, `CallWait`, `CallShut`, `LeadLess`, `BareLess`, `lessEpochs` | | DEFINED |

All of this is proof.

**A computation, not a proof.**  Before the proof, z3 looked at linear facts of one time that a run has at `t` (those of `CallMarks` and a few more), for 3, 4 and 5 followers in each half; some seconds of CPU time in all.  In case (2) it
found no numbers with leaders of rank `1`.  For rank `2` it found numbers with the caller above its row, and numbers with a target of the other colour under the lowest row; with a follower of the other colour at rest only for 3 followers in
a half (`n = 8`); and none with a half that has no follower of the colour `a`.  It also found numbers for the cases (1) and (3), and for case (4) with 3 and 4 followers in a half, but not with 5.  These numbers are not runs, and nothing is
claimed from them.

**Not covered here.**

* **`LeadLess`**, two colours, that is the open rest of `LeadRest`: case (1), leaders of different colours; the rest of case (2); case (3), leaders of one colour and the followers outside `offRows` have the other colour; case (4), leaders of
  one colour of rank `1`, kind (2), and a follower of the other colour outside `offRows` with an old target.
* **The rest of case (2)** (`left_of_call`): a follower of the other colour is above its row; or one is at rest; or `a` has rank `2` and one has a target under the lowest row; or `a` has rank `2` and a half has no follower of the colour `a`.
  No run that reaches one of these is given, and none is excluded.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* Whether the cases (1), (3), (4) occur at a first last step after a rest.  That the new residual is smaller for a state of a run is shown only by the run of 7837 (it is `LeadRest` and `CallShut`), for eight robots, one colouring and one start.
* `OutFar` and `InLess` (in `HomeSmall`, part of `BareLess`), as `SevenLastBareJoin.lean` leaves them.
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

namespace SevenLastLeadRest

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink HalfKept)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of)
open SevenLastManyLeader (Sent Twin levels closest_one)
open SevenLastTrueLeft (keep_half endEpochs_le)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastStepLeft (Mono stepEpochs)
open SevenLastCross (tgt_quiet sinks)
open SevenLastCrossLow (mix_gt mix_under)
open SevenLastLeadBad (Shut Wait LeadRest BareRest leadEpochs restEpochs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u T N J : ℕ} {H R X : ℝ} {a a' : Fin w.1.m}

/-! ## 1. A leader is not next to the row of a waiting follower, from a height bound -/

/-- **The leader of the half of `f` is not at `R` if `f` looked after `LooseOrder`**: `SevenLastCrossLow.lead_not_flat` with a height bound (`reach`) in the place of a view of a follower.  `f` looks at `s₀`, no last step, and not
again before `t`; at `t` the follower `k` of this half is at `R`, and every follower `ν` of it is at `R + 5/4 - below ν` or higher.  Then the leader is under `R` or more than `3/4` above it. -/
theorem lead_high (O : Opn r α c e b b' l l' T) (st : s₀ < t) (tT : t ≤ T) (J : ∀ u, s₀ ≤ u → u ≤ t → Indoors r α c b b' l l' u)
    (hS : ∀ u, s₀ ≤ u → u ≤ t → AllSink r α c u) (K : ∀ u, s₀ ≤ u → u ≤ t → HalfKept r α c b' l' u) (nl : ¬ LastStep r α c s₀) (hl : r.Looks s₀ f)
    (quiet : ∀ u, s₀ < u → u < t → ¬ r.Looks u f) (reach₀ : ∀ ν ∈ halfOf (plc r α c t) b', R + 5 / 4 ≤ (plc r α c t ν).2 + below w.1.col ν) (hf : f ∈ halfOf (plc r α c t) b')
    (pend : (tgt r α c t f).2 < (plc r α c t f).2) (hk : k ∈ halfOf (plc r α c t) b') (kf : k ≠ f) (k0 : (plc r α c t k).2 = R) :
    (plc r α c t l').2 < R ∨ R + 3 / 4 < (plc r α c t l').2 := by
  have D := O.duo
  have tm : ∀ u, s₀ ≤ u → u ≤ t → Team (plc r α c u) w.1.col e := fun u h1 h2 => team_le D ((J u h1 h2).all D)
  have tmt := tm t st.le le_rfl
  have half : ∀ u, s₀ ≤ u → u ≤ t → ∀ i, i ∈ halfOf (plc r α c u) b' ↔ i ∈ halfOf (plc r α c t) b' := fun u h1 h2 i => by
    rw [mem_half, mem_half]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 := inner_of (tm u h1 h2) h3
      exact ⟨(D.inner t h5).foll, by rw [D.column t h5]; exact h4⟩
    · rintro ⟨h3, h4⟩
      have h5 := inner_of tmt h3
      exact ⟨(D.inner u h5).foll, by rw [D.column u h5]; exact h4⟩
  have inn : ∀ {i}, i ∈ halfOf (plc r α c t) b' → Inner w.1.n (plc r α c t i).1 := fun hi => inner_of tmt (mem_half.1 hi).1
  have hfi := inn hf
  have dn : ∀ u, s₀ ≤ u → u ≤ t → ∀ {i}, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 ≤ (plc r α c u i).2 := fun u h1 h2 _ hi =>
    sinks D h2 (fun v h3 h4 => hS v (by omega) h4) hi
  have hT : ∀ u, s₀ < u → u ≤ t → tgt r α c u f = tgt r α c t f := fun u h1 h2 => (tgt_quiet D h2 fun v h3 h4 => quiet v (by omega) h4).symm
  have wait : ∀ u, s₀ < u → u ≤ t → (tgt r α c u f).2 < (plc r α c u f).2 := fun u h1 h2 => by rw [hT u h1 h2]; exact pend.trans_le (dn u h1.le h2 hfi)
  have reach : ∀ u, s₀ < u → u ≤ t → ∀ ν, ν ∈ halfOf (plc r α c u) b' → R + 5 / 4 ≤ (plc r α c u ν).2 + below w.1.col ν := fun u h1 h2 ν hν => by
    have h3 := (half u h1.le h2 ν).1 hν
    have h4 := reach₀ ν h3
    have h5 := dn u h1.le h2 (inn h3)
    linarith
  suffices key : ∀ u, s₀ < u → u ≤ t → (plc r α c u k).2 = R → (plc r α c u l').2 < R ∨ R + 3 / 4 < (plc r α c u l').2 from key t st le_rfl k0
  intro u h1
  induction u, h1 using Nat.le_induction with
  | base =>
    intro h2 hk0
    rw [(D.look hl).2.1] at hk0 ⊢
    have in₀ := (J s₀ le_rfl st.le).all D
    have hw := wait (s₀ + 1) (by omega) h2
    have hne : tgt r α c (s₀ + 1) f ≠ plc r α c s₀ f := fun h => by
      rw [h, (D.look hl).2.1] at hw; exact lt_irrefl _ hw
    rcases SevenSeenService.foll_look (tm s₀ le_rfl st.le) (O.no_wait (by omega)) (SevenLooseOver.no_home in₀ D.even D.n5) (D.inner s₀ hfi).foll (D.look hl).2.2 with
      h | h | ⟨β, p, hp, hown, X₀, j, k1, k2, hs, hr, -⟩
    · exact absurd h hne
    · exact absurd (.inl ⟨f, ⟨D.inner s₀ hfi, hl, hne⟩, h⟩) nl
    have hf₀ := mem_half.1 ((half s₀ le_rfl st.le f).2 hf)
    obtain rfl : β = b' := own_unique hp.1 (D.lead' s₀).1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.2
    obtain rfl := SevenSpan.lead_one D.n5 (D.cells s₀) hp (D.lead' s₀)
    obtain ⟨-, p1, p2, -⟩ := SevenRowGroups.sig_point (Ξ := X₀) D.n5 D.even hp.1 ((tm s₀ le_rfl st.le).onCol hf₀.1) hown hf₀.1 k1 k2
    rw [← hs] at p1 p2
    obtain ⟨h3, h4⟩ := mem_half.1 ((half s₀ le_rfl st.le k).2 hk)
    have rk1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col k) := by exact_mod_cast rk_pos (mem_palette w.1.col k)
    rcases hr k h3 h4 kf with h5 | h5
    · left; linarith
    · right
      unfold rowOf row at h5; linarith
  | succ u h1 ih =>
    intro h2 hk0
    have h1 : s₀ < u := h1
    have move : ∀ {y : ℝ}, (y < (plc r α c u l').2 → y < (tgt r α c u l').2 → y < (plc r α c (u + 1) l').2) ∧
        ((plc r α c u l').2 < y → (tgt r α c u l').2 < y → (plc r α c (u + 1) l').2 < y) := fun {y} => by
      rcases D.one u l' with ⟨β, b0, b1, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1]; exact ⟨fun h3 h4 => mix_gt h3 h4 b0 b1, fun h3 h4 => mix_under h3 h4 b0 b1⟩
      · rw [e2]; exact ⟨fun h _ => h, fun h _ => h⟩
    obtain ⟨ν, d, hN, h3⟩ := K u h1.le (by omega)
    have r1 := reach u h1 (by omega) ν hN.mem
    rcases h3 with ⟨F, rest⟩ | ⟨h3, h4, -⟩
    swap
    · exact .inr (move.1 (by linarith) (by linarith))
    obtain rfl : f = ν := by_contra fun h => by
      have h4 := wait u h1 (by omega)
      rw [rest f ((half u h1.le (by omega) f).2 hf) h] at h4; exact lt_irrefl _ h4
    have hku := (half u h1.le (by omega) k).2 hk
    have k1 : (plc r α c u k).2 = R := by
      rw [← hk0]
      rcases D.one u k with ⟨β, -, -, e1, -⟩ | ⟨-, -, e2, -⟩
      · rw [e1, rest k hku kf]; show _ = _ + β * (_ - _); ring
      · rw [e2]
    rcases ih (by omega) k1 with h4 | h4
    · rcases F.leg with ⟨h5, -⟩ | ⟨h5, -⟩
      · linarith
      · exact .inl (move.2 h4 (h5.trans_lt h4))
    · have h5 := F.others k hku kf (by show (plc r α c u k).2 + 3 / 4 < _; rw [k1]; exact h4)
      have h5 : (plc r α c u k).2 + 3 / 4 < (tgt r α c u l').2 := h5
      rw [k1] at h5
      exact .inr (move.1 h4 h5)

/-! ## 2. What the final view says -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β γ X : ℝ} {p q g i j : Fin n} {a d : Fin m}

/-- Of two colours the one of rank `1` is the smaller one. -/
theorem lt_of_rank (ha : a ∈ palette col) (hd : d ∈ palette col) (h : rk (palette col) a = 1) (hne : d ≠ a) : a < d := by
  by_contra h1
  have h2 : rk (palette col) d ≤ rk (palette col) a := Finset.card_le_card fun c hc => by
    rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.trans (not_lt.1 h1)⟩
  have h3 := rk_pos hd
  exact hne (rk_eq_of_mem hd ha (by omega))

/-- **The followers in a final view of a leader `p` that takes the colour `d` of a follower `i` off its row for its own**, if the leaders have another colour: every follower off its row has the colour `d`, calls `p`, and is the
closest one of this colour to the base of `p`. -/
theorem call_foll (tm : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p d) X) (ld : ∀ β q, Leads x β q → col q = a) (hi : Foll n (x i).1) (hia : col i ≠ a) (h0 : gap col x X i ≠ 0)
    (hj : Foll n (x j).1) (hj0 : gap col x X j ≠ 0) : col j ≠ a ∧ Towards x β j (gap col x X j) ∧ ∀ k, Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β| := by
  have ip := ne_of tm hi hp
  have jp := ne_of tm hj hp
  have e0 : ∀ j, off (palette col) X (x j, col j) = gap col x X j := fun j => by unfold off gap rowOf row; ring
  have hue : col j = col i := ((hI.1 _ (SevenSeenInside.mem_seenBy ip) hi).2 (by rw [e0]; exact h0)).1 _ (SevenSeenInside.mem_seenBy jp) hj (by rw [e0]; exact hj0)
  have hja : col j ≠ a := by rw [hue]; exact hia
  obtain ⟨β', q, hq, hc, h1, h2⟩ := final_off hI (inner_of tm hj) jp (SevenHaltSix.lev_ne hj0)
  by_cases hqp : q = p
  · subst hqp
    obtain rfl : β' = β := wide_unique tm.n5 hq.1 hp.1 hq.2 hp.2
    exact ⟨hja, SevenHaltSix.towards_lev h2, fun k hk hkc => h1 k (ne_of tm hk hp) (inner_of tm hk) hkc⟩
  · rw [ite_eq_right hqp] at hc
    exact absurd (hc.symm.trans (ld _ _ hq)) hja

/-- **The other leader in such a view**: it is on the row of its colour `a`, or at `X`, and at `X` only if `a` is not the smaller colour. -/
theorem call_far (tm : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p d) X) (ld : ∀ β q, Leads x β q → col q = a) (hi : Foll n (x i).1) (hia : col i ≠ a) (h0 : gap col x X i ≠ 0)
    (hg : Foll n (x g).1) (hga : col g = a) (hq : Leads x γ q) (hqp : q ≠ p) (home : (x q).1 = γ) : (x q).2 = row X (rk (palette col) a) ∨ ((x q).2 = X ∧ ¬ a < col i) := by
  have e0 : ∀ j, off (palette col) X (x j, col j) = gap col x X j := fun j => by unfold off gap rowOf row; ring
  have ip := ne_of tm hi hp
  have qa := ld _ _ hq
  have low : a < col i → (x q).2 = row X (rk (palette col) a) := fun h => by
    have h1 := ((hI.1 _ (SevenSeenInside.mem_seenBy ip) hi).2 (by rw [e0]; exact h0)).2.2 γ hq.1 _ (SevenSeenInside.mem_seenBy hqp) hq.2
    have h2 := (h1.2.1 (by rw [qa]; exact h)).2.2
    unfold Right at h2
    simpa [qa] using h2
  by_cases hlt : a < col i
  · exact .inl (low hlt)
  rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hI hq home with ⟨h, -⟩ | h | ⟨h1, h2, f, hf, hc, -, h4⟩ | ⟨h, -⟩
  · rw [ite_eq_right hqp, qa] at h; exact .inl h
  · exact .inr ⟨h, hlt⟩
  · rw [ite_eq_right (ne_of tm hf hp), ite_eq_right hqp, qa] at hc
    rw [ite_eq_right (ne_of tm hf hp), e0] at h4
    refine absurd hc (call_foll tm hp hI ld hi hia h0 hf fun h => ?_).1
    rw [h, abs_zero] at h4; norm_num at h4
  · exact absurd (by rw [ite_eq_right (ne_of tm hg hp), ite_eq_right hqp, qa, hga]) (h g hg)

/-- **The leader `p` itself**, if some follower has the colour that it takes for its own: it is on the row of this colour or higher, and not above `X`. -/
theorem call_near (tm : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p d) X) (hi : Foll n (x i).1) (hid : col i = d) (home : (x p).1 = β) :
    row X (rk (palette col) d) ≤ (x p).2 ∧ (x p).2 ≤ X := by
  have h9 : row X (rk (palette col) d) ≤ X := by unfold row; linarith [(Nat.cast_nonneg (rk (palette col) d) : (0 : ℝ) ≤ _)]
  rcases SevenSeenOver.home_place tm (fun f hf => ne_of tm hf hp) hI hp home with ⟨h, -⟩ | h | ⟨h1, h2, -⟩ | ⟨h, -⟩
  · rw [ite_eq_left rfl] at h; exact ⟨h.ge, h.le.trans h9⟩
  · exact ⟨h9.trans h.ge, h.le⟩
  · rw [ite_eq_left rfl] at h1; exact ⟨h1, h2⟩
  · exact absurd (by rw [ite_eq_right (ne_of tm hi hp), ite_eq_left rfl, hid]) (h i hi)

end view

/-! ## 3. The state at the last step, in numbers -/

/-- **What holds at the last step in case (2) of `LeadRest`, in numbers**: the leaders have the colour with the depth `a`; heights are over `X`; followers `F` in two halves, `ν` the nearest one of a half.  `la`: those of the
leaders' colour are on their rows.  `bd`, `low`, `old`: the others wait on their rows, or one of them is up to `1/4` below its row; it is in the half `h₀` of the leader that looks, and the closest one of its colour.  `call` to `top`:
what the calls since the rest say (`SevenLastManyLeader.levels`).  `far`, `up`, `roof`: the leaders.  `apart`: `lead_high`. -/
structure CallMarks {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z Y : F → ℝ) (K : F → Prop) (ν : Bool → F) (V : Bool → ℝ) (a : ℝ) (h₀ : Bool) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  size : ∀ h, ∃ i j, s i = h ∧ s j = h ∧ i ≠ j ∧ i ≠ ν h ∧ j ≠ ν h
  le : ∀ j, z j ≤ y j
  la : ∀ j, ρ j = a → y j = -a
  bd : ∀ j, -(1 / 4) ≤ y j + ρ j ∧ y j + ρ j ≤ 0
  low : ∀ j, y j + ρ j ≠ 0 → s j = h₀ ∧ ∀ i, ρ i = ρ j → D h₀ j ≤ D h₀ i
  old : ∀ j, ρ j ≠ a → z j < y j
  two : ∃ i j, i ≠ j ∧ ρ i ≠ a ∧ ρ j ≠ a
  call : ∀ j, ¬ K j → z j = y j
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  tgt : ∀ j, K j → Y j - 5 / 2 ≤ z j
  lead : ∀ j, K j → ∀ h, V h ≤ Y j ∨ ∃ i, s i = h ∧ i ≠ ν h ∧ ρ i = 3 / 2
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  far : V (!h₀) = -a ∨ (a = 5 / 2 ∧ V (!h₀) = 0)
  up : a = 5 / 2 → -(3 / 2) ≤ V h₀
  apart : ∀ i j, s i = s j → i ≠ j → z i ≠ y i → y j = -a → V (s i) < -a ∨ -a + 3 / 4 < V (s i)

namespace CallMarks

variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ y z Y : F → ℝ} {K : F → Prop} {ν : Bool → F} {V : Bool → ℝ} {a : ℝ} {h h₀ : Bool} {i j k : F}

/-- In each half there is a follower that is neither the nearest one nor `i`. -/
theorem other (S : CallMarks D s ρ y z Y K ν V a h₀) (h : Bool) (i : F) : ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ i := by
  obtain ⟨k, j, h1, h2, ij, h3, h4⟩ := S.size h
  by_cases h5 : k = i
  · exact ⟨j, h2, h4, fun h6 => ij (h5.trans h6.symm)⟩
  · exact ⟨k, h1, h3, h5⟩

/-- A follower with an old target was called. -/
theorem sent (S : CallMarks D s ρ y z Y K ν V a h₀) (h : z j ≠ y j) : K j := by_contra fun h' => h (S.call j h')

/-- **A follower beside the nearest one that was called under `X`**: the nearest one is below its row. -/
theorem under (S : CallMarks D s ρ y z Y K ν V a h₀) (hK : K j) (hj : j ≠ ν (s j)) (hY : Y j < 0) : y (ν (s j)) + ρ (ν (s j)) ≤ Y j ∧ s j = h₀ ∧ ρ (ν (s j)) ≠ a ∧ ∀ i, ρ i = ρ (ν (s j)) → D h₀ (ν (s j)) ≤ D h₀ i := by
  have h1 := S.near _ j hK (S.own _) (S.first _ j rfl hj)
  have h2 : y (ν (s j)) + ρ (ν (s j)) ≠ 0 := fun h => by linarith
  obtain ⟨h3, h4⟩ := S.low _ h2
  exact ⟨by linarith, (S.own _).symm.trans h3, fun h => h2 (by rw [S.la _ h, h]; ring), h4⟩

/-- **If the leaders have rank `1`, there is no such state.** -/
theorem rank_two (S : CallMarks D s ρ y z Y K ν V (3 / 2) h₀) : False := by
  have dl : ∀ j, ρ j ≠ 3 / 2 → ρ j = 5 / 2 ∧ z j < y j ∧ y j ≤ -(5 / 2) ∧ K j ∧ Y j < 0 := fun j hj => by
    have h1 := (S.rho j).resolve_left hj
    have h2 := S.old j hj
    have h3 := (S.bd j).2
    have h4 := S.sent h2.ne
    have h5 := S.tgt j h4
    rw [h1] at h3
    exact ⟨h1, h2, by linarith, h4, by linarith⟩
  have fr : V (!h₀) = -(3 / 2) := S.far.resolve_right fun h => by norm_num at h
  -- the other half has only followers of the leaders' colour
  have none : ∀ m, ρ m ≠ 3 / 2 → s m = h₀ := fun m hm => by
    by_contra hs
    obtain ⟨m1, m2, m3, m4, m5⟩ := dl m hm
    have mν : m = ν (s m) := by_contra fun h => hs (S.under m4 h m5).2.1
    have me : y m = -(5 / 2) := by
      have := by_contra fun h => hs (S.low m h).1
      rw [m1] at this; linarith
    obtain ⟨k, k1, k2, k3⟩ := S.other (s m) m
    have kν : k ≠ ν (s k) := by rw [k1]; exact k2
    have kr : ρ k = 3 / 2 := by_contra fun h => hs (by
      obtain ⟨-, -, -, h4, h5⟩ := dl k h
      exact k1.symm.trans (S.under h4 kν h5).2.1)
    have kK : ¬ K k := fun h => by
      have h1 := S.near _ k h (S.own _) (S.first _ k rfl kν)
      have h2 := S.top k h kν
      rw [k1, ← mν] at h1 h2
      rw [m1] at h1
      linarith
    have ky := S.la k kr
    have lev : Y m = -(3 / 2) := by
      rcases (S.oth k m m4 k1 k3).resolve_left kK with h | h
      · linarith
      · rw [kr] at h; linarith
    have hv : V (s m) = -(3 / 2) := by
      have : s m = !h₀ := by revert hs; cases s m <;> cases h₀ <;> simp
      rw [this, fr]
    rcases S.apart m k k1.symm k3.symm m2.ne ky with h | h <;> linarith
  -- a follower of the other colour beside the nearest one
  obtain ⟨m, hm, mν⟩ : ∃ m, ρ m ≠ 3 / 2 ∧ m ≠ ν h₀ := by
    obtain ⟨i, j, ij, hi, hj⟩ := S.two
    by_cases h : i = ν h₀
    · exact ⟨j, hj, fun h' => ij (h.trans h'.symm)⟩
    · exact ⟨i, hi, h⟩
  have ms := none m hm
  obtain ⟨m1, m2, m3, m4, m5⟩ := dl m hm
  obtain ⟨u1, -, u3, u4⟩ := S.under m4 (by rw [ms]; exact mν) m5
  rw [ms] at u1 u3 u4
  obtain ⟨n1, n2, n3, n4, n5⟩ := dl _ u3
  have ex : ∀ i, s i = h₀ → i ≠ ν h₀ → y i = -ρ i := fun i h1 h2 => by
    by_contra h3
    have h4 := (S.low i fun h => h3 (by linarith)).2 (ν h₀)
    by_cases h5 : ρ i = 3 / 2
    · exact h3 (by rw [S.la i h5, h5])
    · exact absurd (S.first _ i h1 h2) (not_lt.2 (h4 (n1.trans (dl i h5).1.symm)))
  obtain ⟨k, k1, k2, k3⟩ := S.other h₀ m
  have em := ex m ms mν
  have ek := ex k k1 k2
  have kK : ¬ K k := fun h => by
    rcases S.inj h₀ k m k3 with h1 | h1
    · have := S.near k m m4 (k1.trans ms.symm) (by rw [ms]; exact h1)
      linarith
    · have h2 := S.near m k h (ms.trans k1.symm) (by rw [k1]; exact h1)
      have h3 := S.top k h (by rw [k1]; exact k2)
      rw [k1] at h3
      linarith
  have h1 := (S.bd (ν h₀)).1
  rw [n1] at h1 u1
  rcases (S.oth k m m4 (k1.trans ms.symm) k3).resolve_left kK with h | h
  · rcases S.rho k with h2 | h2 <;> rw [h2] at ek <;> linarith
  · linarith

/-- **An old target of a follower of the leaders' colour, rank `2`**: the follower is in the half `h₀`, its target is at most `1/4` under the lowest row, and it is the nearest one of its colour in this half. -/
theorem la_low (S : CallMarks D s ρ y z Y K ν V (5 / 2) h₀) (hj : ρ j = 5 / 2) (hne : z j ≠ y j) :
    s j = h₀ ∧ -(11 / 4) ≤ z j ∧ ∀ i, s i = s j → ρ i = 5 / 2 → ¬ D (s j) i < D (s j) j := by
  have hK := S.sent hne
  have t1 := S.tgt j hK
  have ey := S.la j hj
  have hz : z j < -(5 / 2) := by rw [← ey]; exact lt_of_le_of_ne (S.le j) hne
  have hY : Y j < 0 := by linarith
  by_cases jν : j = ν (s j)
  swap
  · obtain ⟨h1, h2, -, -⟩ := S.under hK jν hY
    refine ⟨h2, by linarith [(S.bd (ν (s j))).1], fun i h3 h4 h5 => ?_⟩
    have h6 := S.near i j hK h3 h5
    rw [S.la i h4, h4] at h6; linarith
  exfalso
  have none : ∀ k, s k = s j → k ≠ j → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← jν]; exact h2
    have h5 := S.top k h3 h4
    have h6 := S.near _ k h3 (S.own _) (S.first _ k rfl h4)
    rw [h1, ← jν] at h5 h6
    rw [ey, hj] at h6; linarith
  have la : ∀ k, s k = s j → k ≠ j → ρ k = 5 / 2 := fun k h1 h2 => by_contra fun h3 => none k h1 h2 (S.sent (S.old k h3).ne)
  obtain ⟨k, k1, k2, k3⟩ := S.other (s j) j
  have ek := S.la k (la k k1 k3)
  have lev : Y j = -(5 / 2) := by
    rcases (S.oth k j hK k1 k3).resolve_left (none k k1 k3) with h | h
    · linarith
    · rw [la k k1 k3] at h; linarith
  have v1 : V (s j) ≤ -(5 / 2) := by
    rcases S.lead j hK (s j) with h1 | ⟨i, h1, h2, h3⟩
    · linarith
    · rw [← jν] at h2
      have := la i h1 h2
      rw [h3] at this; norm_num at this
  have v2 : -(5 / 2) ≤ V (s j) := by
    by_cases h : s j = h₀
    · rw [h]; linarith [S.up rfl]
    · have : s j = !h₀ := by revert h; cases s j <;> cases h₀ <;> simp
      rw [this]
      rcases S.far with h1 | ⟨-, h1⟩ <;> rw [h1]
      norm_num
  rcases S.apart j k k1.symm k3.symm hne ek with h | h <;> linarith

end CallMarks

/-! ## 4. The state at the last step, from the run -/

/-- **A leader next to the row `R` of a waiting follower**, both halves, at the first last step `t` after the rest at `s₀` (`Stop`): `lead_high`, for the last look of the follower. -/
theorem stop_apart (O : Opn r α c e b b' l l' T) (tT : t ≤ T) (S : Stop r α c b b' l l' s₀ s t) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v)
    (reach : ∀ i, Inner w.1.n (plc r α c t i).1 → R + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i) (hp : Leads (plc r α c t) β p) (hf : f ∈ halfOf (plc r α c t) β) (old : tgt r α c t f ≠ plc r α c t f)
    (hk : k ∈ halfOf (plc r α c t) β) (kf : k ≠ f) (k0 : (plc r α c t k).2 = R) : (plc r α c t p).2 < R ∨ R + 3 / 4 < (plc r α c t p).2 := by
  have D := O.duo
  have tm := team_le D ((JK t (S.root.trans S.late) le_rfl).1.all D)
  have hi := inner_of tm (mem_half.1 hf).1
  obtain ⟨x, x1, x2, x3, x4, -⟩ := S.called f hi old
  have pend := lt_of_le_of_ne (S.loose.sink f hi) (SevenLastManyTrue.height_ne D hi old)
  have re : ∀ γ, ∀ ν ∈ halfOf (plc r α c t) γ, R + 5 / 4 ≤ (plc r α c t ν).2 + below w.1.col ν := fun γ ν hν => reach ν (inner_of tm (mem_half.1 hν).1)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lead_high O.symm x2 tT (fun u h1 h2 => (JK u (x1.trans h1) h2).1.symm) (fun u h1 h2 => (JK u (x1.trans h1) h2).2.loose.sink) (fun u h1 h2 => (JK u (x1.trans h1) h2).2.half)
      (S.first x x1 x2) x3.2.1 x4 (re _) hf pend hk kf k0
  · exact lead_high O x2 tT (fun u h1 h2 => (JK u (x1.trans h1) h2).1) (fun u h1 h2 => (JK u (x1.trans h1) h2).2.loose.sink) (fun u h1 h2 => (JK u (x1.trans h1) h2).2.half')
      (S.first x x1 x2) x3.2.1 x4 (re _) hf pend hk kf k0

/-- **The state at the last step**: `a` is the colour of both leaders and has rank `2`.  As `SevenLastLeadBad.Pose`, but a follower of the other colour may be below its row, and one of the colour `a` may have an old target; then
the leader of its half is on the upper row or higher (`one`). -/
structure CallPose (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  rank : rk (palette w.1.col) a = 2
  mem : a ∈ palette w.1.col
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a
  some : ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a
  la : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a → (plc r α c t k).2 = X - 5 / 2 ∧ X - 11 / 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ X - 5 / 2
  one : ∀ β p k, Leads (plc r α c t) β p → Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k = a → (tgt r α c t k).2 ≠ X - 5 / 2 →
    X - 3 / 2 ≤ (plc r α c t p).2 ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → Own β (plc r α c t i).1 → w.1.col i = a → ¬ |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|
  mu : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → X - 7 / 4 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ X - 3 / 2 ∧ X - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < (plc r α c t j).2
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ X ∧ ((plc r α c t p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t p).2)
  keep : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c t p).2)

/-- **The followers of the other colour wait, and one of them calls**: a follower whose colour is not `a` is off its row; none of them is above its row, and all have old targets; and if `a` has rank `2`, no such target is under the
lowest row, and each half has a follower of the colour `a`. -/
structure CallWait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  off : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0
  down : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) X i ≤ 0
  old : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → tgt r α c t i ≠ plc r α c t i
  aim : rk (palette w.1.col) a = 2 → ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → X - 5 / 2 ≤ (tgt r α c t i).2
  some : rk (palette w.1.col) a = 2 → ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a

set_option maxHeartbeats 1600000 in
/-- **From the run to `CallPose`**, at the first last step `t` after a rest at `s₀`: both leaders have the colour `a`, the leader `p` takes another colour `a'` for its own and has a final view of the level `X`, and the followers of the
other colour are `CallWait`.  If `a` has rank `1`, there is no such run. -/
theorem pose_of_call (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X)
    (ap : (∀ i, Inner w.1.n (plc r α c t i).1 → row X (rk (palette w.1.col) a) + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i) → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β →
      tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = row X (rk (palette w.1.col) a) →
      (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2)
    (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (hg : Inner w.1.n (plc r α c t g).1) (hga : w.1.col g = a) (W : CallWait r α c a X t) : CallPose r α c a X t := by
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p h => (home₂ β p h).1
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have ho := D.even
  have tm₀ := team_le D ((JK s₀ le_rfl st).all D)
  have tm := team_le D ((JK t st le_rfl).all D)
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => inner_of tm h
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  have hfar : ∀ {γ q}, Inner w.1.n (plc r α c t q).1 → far (plc r α c s₀) γ q = |(plc r α c t q).1 - γ| := fun h => by unfold far; rw [D.column s₀ h]
  -- both halves
  let bs : Bool → ℝ := fun h => cond h b' b
  let ld : Bool → Fin w.1.n := fun h => cond h l' l
  let nu : Bool → Fin w.1.n := fun h => cond h ν' ν
  have hL : ∀ h, Leads (plc r α c t) (bs h) (ld h) := fun h => by cases h; exacts [D.lead t, D.lead' t]
  have hL' : ∀ {β p}, Leads (plc r α c t) β p → ∃ h, β = bs h ∧ p = ld h := fun {β p} hp => by
    rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have bne : ∀ {h h'}, h ≠ h' → bs h ≠ bs h' := fun {h h'} hne => by
    cases h <;> cases h' <;> first | exact absurd rfl hne | exact D.ne | exact D.ne.symm
  obtain ⟨q₁, lv, rs⟩ := levels O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still
  obtain ⟨q₂, lv', rs'⟩ := levels O n8 card tT st S S' JK still
  -- the rows
  have hr : ∀ {d}, d ∈ palette w.1.col → (rk (palette w.1.col) d : ℝ) + 1 / 2 = 3 / 2 ∨ (rk (palette w.1.col) d : ℝ) + 1 / 2 = 5 / 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette w.1.col) d
    rw [card] at h2
    have : rk (palette w.1.col) d = 1 ∨ rk (palette w.1.col) d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hcol : ∀ {d d'}, d ∈ palette w.1.col → d' ∈ palette w.1.col → ((rk (palette w.1.col) d : ℝ) + 1 / 2 = rk (palette w.1.col) d' + 1 / 2 ↔ d = d') := fun hd hd' =>
    ⟨fun h => rk_eq_of_mem hd hd' (by have : (rk (palette w.1.col) _ : ℝ) = rk (palette w.1.col) _ := add_right_cancel h
                                      exact_mod_cast this), fun h => by rw [h]⟩
  have mp := mem_palette w.1.col
  have ma : a ∈ palette w.1.col := hga ▸ mp g
  -- the view
  obtain ⟨i₁, hi₁, ci₁, gi₁⟩ := W.off
  have offs' : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j ≠ 0 → _ := fun j hj h0 => call_foll tm hp hI hld hi₁.foll ci₁ gi₁ hj.foll h0
  have on : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = a → gap w.1.col (plc r α c t) X j = 0 := fun j hj hc => by_contra fun h => (offs' j hj h).1 hc
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun j hj => by
    have := SevenSeenInside.final_near hI hj (ne_of tm hj.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  have dn : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j ≤ 0 := fun j hj => by
    by_cases h : w.1.col j = a
    · exact (on j hj h).le
    · exact W.down j hj h
  have mu2 : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a := by
    have key : ∀ j, w.1.col j ≠ a → Inner w.1.n (plc r α c t j).1 := fun j hj β hβ hw => hj (hld β j ⟨hβ, hw⟩)
    obtain ⟨p'', h7, h8⟩ := w.2.2.2 i₁
    have hp'' : w.1.col p'' ≠ a := by rw [h8]; exact ci₁
    exact ⟨p'', i₁, h7, ⟨key _ hp'', hp''⟩, hi₁, ci₁⟩
  have hues : ∀ {i j}, w.1.col i ≠ a → w.1.col j ≠ a → w.1.col i = w.1.col j := fun {i j} hi hj => by
    by_contra h
    have h2 : ({a, w.1.col i, w.1.col j} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [ma, mp _, mp _]
    have h3 := Finset.card_le_card h2
    rw [card, Finset.card_eq_three.2 ⟨a, w.1.col i, w.1.col j, hi.symm, hj.symm, h, rfl⟩] at h3
    omega
  have hreach : ∀ i, Inner w.1.n (plc r α c t i).1 → row X (rk (palette w.1.col) a) + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i := fun i hi => by
    have h1 := (abs_le.1 (near i hi)).1
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ma
    unfold gap rowOf row at h1
    unfold row below; linarith
  have ap := ap hreach
  -- the colour that `p` takes for its own
  have ha' : w.1.col i₁ = a' := by
    obtain ⟨β', q, hq, hc, -⟩ := final_off hI hi₁ (ne_of tm hi₁.foll hp) (SevenHaltSix.lev_ne gi₁)
    by_cases hqp : q = p
    · rw [ite_eq_left hqp] at hc; exact hc.symm
    · rw [ite_eq_right hqp] at hc; exact absurd (hc.symm.trans (hld _ _ hq)) ci₁
  obtain ⟨h₀, rfl, rfl⟩ := hL' hp
  have hopp : ld (!h₀) ≠ ld h₀ := fun h => bne (h := !h₀) (h' := h₀) (by cases h₀ <;> decide) (by
    have h1 := home _ _ (hL (!h₀))
    rw [h, home _ _ (hL h₀)] at h1; exact h1.symm)
  have vfar := call_far tm hp hI hld hi₁.foll ci₁ gi₁ hg.foll hga (hL (!h₀)) hopp (home _ _ (hL _))
  have vnear := call_near tm hp hI hi₁.foll ha' (home _ _ hp)
  -- the followers, with their halves
  let G := {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1}
  let sd : G → Bool := fun j => if Own b (plc r α c t j.1).1 then false else true
  have hs : ∀ (j : G) h, sd j = h ↔ Own (bs h) (plc r α c t j.1).1 := fun j h => by
    by_cases h1 : Own b (plc r α c t j.1).1
    · have h2 : ¬ Own b' (plc r α c t j.1).1 := fun h2 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol j.2.foll) h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
    · have h2 : Own b' (plc r α c t j.1).1 := by
        by_contra h2
        exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
  have hH : ∀ {j : G} {h}, sd j = h → j.1 ∈ halfOf (plc r α c s₀) (bs h) := fun {j h} h1 => hh.2 ⟨j.2.foll, (hs j h).1 h1⟩
  have hin : ∀ {q γ}, q ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c t q).1 := fun h => inn (hh.1 h).1
  have nm : ∀ h, nu h ∈ halfOf (plc r α c s₀) (bs h) := fun h => by cases h; exacts [F.mem, F'.mem]
  let nG : Bool → G := fun h => ⟨nu h, hin (nm h)⟩
  let L : Bool → Fin w.1.n → ℝ → Prop := fun h f Y => (∀ q ∈ halfOf (plc r α c s₀) (bs h), far (plc r α c s₀) (bs h) q < far (plc r α c s₀) (bs h) f → (plc r α c t q).2 ≤ Y - below w.1.col q) ∧
    Y - 5 / 2 ≤ (tgt r α c t f).2 ∧ (∀ h', (plc r α c t (ld h')).2 ≤ Y ∨ Twin r α c (bs h') (nu h') s₀ t Y) ∧
    (∀ q ∈ halfOf (plc r α c s₀) (bs h), q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q) ∧
    (f ≠ nu h → Y ≤ (tgt r α c t (nu h)).2 + 5 / 2)
  have hY : ∀ j : G, ∃ Y, Sent r α c s₀ t j.1 → L (sd j) j.1 Y := fun j => by
    by_cases h : Sent r α c s₀ t j.1
    · have h1 := hH (j := j) rfl
      cases h2 : sd j <;> rw [h2] at h1
      · obtain ⟨Y, hl⟩ := lv j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead', hl.lead], hl.oth, fun h3 => hl.top h3⟩⟩
      · obtain ⟨Y, hl⟩ := lv' j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead, hl.lead'], hl.oth, fun h3 => hl.top h3⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using hY
  have rest : ∀ j : G, ¬ Sent r α c s₀ t j.1 → tgt r α c t j.1 = plc r α c t j.1 := fun j h => by
    have h1 := hH (j := j) rfl
    cases h2 : sd j <;> rw [h2] at h1
    · exact rs j.1 h1 h
    · exact rs' j.1 h1 h
  have ne1 : ∀ {j k : G}, j ≠ k → j.1 ≠ k.1 := fun h h' => h (Subtype.ext h')
  have hB : ∀ h, Base w.1.n (bs h) := fun h => (hL h).1
  have hbel : ∀ j, below w.1.col j = rk (palette w.1.col) (w.1.col j) + 1 / 2 := fun j => rfl
  have e0 : ∀ j, (plc r α c t j).2 - X + (rk (palette w.1.col) (w.1.col j) + 1 / 2) = gap w.1.col (plc r α c t) X j := fun j => by unfold gap rowOf row; ring
  have pend : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → (tgt r α c t j).2 < (plc r α c t j).2 := fun j hj hc => lt_of_le_of_ne (sink j hj) (SevenLastManyTrue.height_ne D hj (W.old j hj hc))
  have marks : CallMarks (F := G) (fun h j => |(plc r α c t j.1).1 - bs h|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => (plc r α c t j.1).2 - X) (fun j => (tgt r α c t j.1).2 - X)
      (fun j => Y j - X) (fun j => Sent r α c s₀ t j.1) nG (fun h => (plc r α c t (ld h)).2 - X) (rk (palette w.1.col) a + 1 / 2) h₀ := by
    constructor
    case rho => exact fun j => hr (mp _)
    case inj =>
      intro h i j ij
      refine lt_or_gt_of_ne fun h1 => ij (Subtype.ext ?_)
      exact closest_one tm ho (hB h) i.2.foll j.2.foll h1.le h1.ge
    case own => exact fun h => (hs _ h).2 (hh.1 (nm h)).2
    case first =>
      intro h i h1 h2
      have h3 := hH h1
      have h4 := ne1 h2
      rw [← hfar i.2, ← hfar (nG h).2]
      cases h
      · exact F.min i.1 h3 h4
      · exact F'.min i.1 h3 h4
    case size =>
      intro h
      have key : ∃ i ∈ halfOf (plc r α c s₀) (bs h), ∃ j ∈ halfOf (plc r α c s₀) (bs h), i ≠ j ∧ i ≠ nu h ∧ j ≠ nu h := by
        cases h
        · obtain ⟨i, h1, h2⟩ := S.ex
          obtain ⟨j, h3, h4, h5⟩ := S.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
        · obtain ⟨i, h1, h2⟩ := S'.ex
          obtain ⟨j, h3, h4, h5⟩ := S'.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
      obtain ⟨i, h1, j, h2, ij, h3, h4⟩ := key
      exact ⟨⟨i, hin h1⟩, ⟨j, hin h2⟩, (hs _ h).2 (hh.1 h1).2, (hs _ h).2 (hh.1 h2).2, fun h' => ij (congrArg Subtype.val h'), fun h' => h3 (congrArg Subtype.val h'), fun h' => h4 (congrArg Subtype.val h')⟩
    case le => exact fun j => by have := sink j.1 j.2; linarith
    case la =>
      intro j hj
      have h1 := on j.1 j.2 ((hcol (mp _) ma).1 hj)
      rw [← e0, hj] at h1; linarith
    case bd =>
      intro j
      rw [e0]
      exact ⟨(abs_le.1 (near j.1 j.2)).1, dn j.1 j.2⟩
    case low =>
      intro j hj
      rw [e0] at hj
      obtain ⟨-, h2, h3⟩ := offs' j.1 j.2 hj
      refine ⟨(hs j h₀).2 ?_, fun i hi => h3 i.1 i.2.foll ((hcol (mp _) (mp _)).1 hi)⟩
      rcases h2 with h2 | h2
      · exact h2.2
      · exact absurd h2.1 (not_lt.2 (dn j.1 j.2))
    case old =>
      intro j hj
      have := pend j.1 j.2 fun h => hj (by rw [h])
      linarith
    case two =>
      obtain ⟨i, j, h1, ⟨h2, h3⟩, h4, h5⟩ := mu2
      exact ⟨⟨i, h2⟩, ⟨j, h4⟩, fun h => h1 (congrArg Subtype.val h), fun h => h3 ((hcol (mp _) ma).1 h), fun h => h5 ((hcol (mp _) ma).1 h)⟩
    case far =>
      rcases vfar with h | ⟨h, h'⟩
      · left; unfold row at h; linarith
      · right
        refine ⟨(hr ma).resolve_left fun h1 => h' ?_, by linarith⟩
        have h2 : rk (palette w.1.col) a = 1 := by
          have : (rk (palette w.1.col) a : ℝ) = 1 := by linarith
          exact_mod_cast this
        exact lt_of_rank ma (mp i₁) h2 ci₁
    case up =>
      intro h
      have h1 := (hr (mp i₁)).resolve_right fun h1 => ci₁ ((hcol (mp _) ma).1 (h1.trans h.symm))
      have h2 := vnear.1
      rw [← ha'] at h2
      unfold row at h2; linarith
    case apart =>
      intro i j h1 h2 h3 h4
      have e : (plc r α c t j.1).2 = row X (rk (palette w.1.col) a) := by unfold row; linarith
      have hj := (hs j (sd i)).1 h1.symm
      rcases ap (bs (sd i)) (ld (sd i)) i.1 j.1 (hL _) (mem_half.2 ⟨i.2.foll, (hs i _).1 rfl⟩) (fun h => h3 (by rw [h])) (mem_half.2 ⟨j.2.foll, hj⟩) (ne1 h2).symm e with h5 | h5 <;> unfold row at h5
      · left; linarith
      · right; linarith
    case call => exact fun j h => by rw [rest j h]
    case near =>
      intro i j hj hij h1
      have h2 := (hY j hj).1 i.1 (hH hij) (by rw [hfar i.2, hfar j.2]; exact h1)
      rw [hbel] at h2; linarith
    case tgt => exact fun j hj => by have := (hY j hj).2.1; linarith
    case lead =>
      intro j hj h
      rcases (hY j hj).2.2.1 h with h1 | ⟨-, -, k, h3, h4, h5, -⟩
      · left; linarith
      · exact .inr ⟨⟨k, hin h3⟩, (hs _ h).2 (hh.1 h3).2, fun h' => h4 (congrArg Subtype.val h'), by simp only; rw [h5]; norm_num⟩
    case oth =>
      intro i j hj hij h1
      rcases (hY j hj).2.2.2.1 i.1 (hH hij) (ne1 h1) with h2 | h2 | h2
      · exact .inl h2
      · right; left; linarith
      · right; right; rw [hbel] at h2; linarith
    case top =>
      intro j hj h1
      have h3 := (hY j hj).2.2.2.2 (ne1 h1)
      simp only [nG]; linarith
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v h1 h2 q hq => D.inner v (hin hq)
  have ra : (rk (palette w.1.col) a : ℝ) + 1 / 2 = 5 / 2 := (hr ma).resolve_left fun r1 => by rw [r1] at marks; exact marks.rank_two
  rw [ra] at marks
  have rka : rk (palette w.1.col) a = 2 := by
    have : (rk (palette w.1.col) a : ℝ) = 2 := by linarith
    exact_mod_cast this
  have ne : ∀ {j}, w.1.col j ≠ a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 3 / 2 := fun {j} hj => (hr (mp j)).resolve_right fun h => hj ((hcol (mp _) ma).1 (h.trans ra.symm))
  have la : ∀ {j}, w.1.col j = a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 := fun h => by rw [h, ra]
  have pla : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = a → (plc r α c t j).2 = X - 5 / 2 := fun j hj hc => by
    have h1 : (plc r α c t j).2 - X = -(5 / 2) := marks.la ⟨j, hj⟩ (la hc)
    linarith
  have un : ∀ h, ∀ k ∈ halfOf (plc r α c s₀) (bs h), ¬ Sent r α c s₀ t k → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 ≤ X - 5 / 2 := fun h k hk hs => by
    have h1 := rest ⟨k, hin hk⟩ hs
    refine ⟨h1, (pla k (hin hk) (by_contra fun hc => W.old k (hin hk) hc h1)).le⟩
  have kp : ∀ h, (tgt r α c t (ld h)).2 ≤ (plc r α c t (ld h)).2 ∧ (X - 3 / 2 ≤ (plc r α c t (ld h)).2 → X - 3 / 2 ≤ (tgt r α c t (ld h)).2) := fun h => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (hL h)
    have h3 := un h
    cases h
    · exact keep_half O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn h1 h2 h3
    · exact keep_half O n8 card tT st S S' JK still hinn h1 h2 h3
  have up : X - 3 / 2 ≤ (plc r α c t (ld h₀)).2 := by have := marks.up rfl; linarith
  refine ⟨rka, ma, mu2, W.some rka, fun k hk hc => ⟨pla k hk hc, ?_, by rw [← pla k hk hc]; exact sink k hk⟩, fun β q k hq hk hown hc hne => ?_, fun j hj hc => ?_, fun β q hq => ?_, fun β q hq => ?_⟩
  · by_cases h : (tgt r α c t k).2 = (plc r α c t k).2
    · rw [h, pla k hk hc]; linarith
    · have h1 := (marks.la_low (j := ⟨k, hk⟩) (la hc) fun h' => h (by simp only at h'; linarith)).2.1
      simp only at h1; linarith
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    have h0 : sd ⟨k, hk⟩ = h := (hs _ h).2 hown
    obtain ⟨h1, -, h3⟩ := marks.la_low (j := ⟨k, hk⟩) (la hc) fun h' => hne (by simp only at h'; linarith [pla k hk hc])
    rw [h0] at h1 h3
    subst h1
    exact ⟨up, fun i hi oi ci => h3 ⟨i, hi⟩ ((hs _ _).2 oi) (la ci)⟩
  · obtain ⟨h1, h2⟩ := marks.bd ⟨j, hj⟩
    simp only [ne hc] at h1 h2
    exact ⟨by linarith, by linarith, W.aim rka j hj hc, pend j hj hc⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    by_cases h1 : h = h₀
    · subst h1; exact ⟨vnear.2, .inr up⟩
    · obtain rfl : h = !h₀ := by revert h1; cases h <;> cases h₀ <;> simp
      rcases marks.far with h2 | ⟨-, h2⟩
      · exact ⟨by linarith, .inl (by linarith)⟩
      · exact ⟨by linarith, .inr (by linarith)⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    exact kp h

/-! ## 5. The end -/

section ends

open SevenLastManyPlaces (side side_base own_side lead_side)
open SevenRowGroups (Fol fol_iff at_col)

/-- What both invariants need of the team: the colours, the ranks, and a follower of the colour `a` in each half. -/
theorem CallPose.team (S : CallPose r α c a X t) (D : Duo r α c e b b' l l') (card : (palette w.1.col).card = 2)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) : ∃ d, d ≠ a ∧ rk (palette w.1.col) d = 1 ∧ (∀ d' ∈ palette w.1.col, d' = d ∨ d' = a) ∧ Team (plc r α c t) w.1.col e ∧
      (∀ j, w.1.col j ≠ a → w.1.col j = d) ∧ ∀ j, ∃ k, (Fol e k ∧ w.1.col k = a) ∧ side e k = side e j := by
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by rw [home β p hp, offs_base (ne_zero hn ho hp.1)]
  obtain ⟨i₀, -, -, ⟨-, ci⟩, -⟩ := S.two
  have mem : ∀ d ∈ palette w.1.col, d = w.1.col i₀ ∨ d = a := fun d hd => by
    have h1 : ({w.1.col i₀, a} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact mem_palette _ _
      · rw [Finset.mem_singleton.1 hd]; exact S.mem
    rw [← Finset.eq_of_subset_of_card_le h1 (by rw [card, Finset.card_pair ci])] at hd
    simpa using hd
  refine ⟨w.1.col i₀, ci, ?_, mem, tm, fun j hj => (mem _ (mem_palette _ _)).resolve_right hj, fun j => ?_⟩
  · have h1 := rk_pos (mem_palette w.1.col i₀)
    have h2 := rk_le (palette w.1.col) (w.1.col i₀)
    have h3 : rk (palette w.1.col) (w.1.col i₀) ≠ 2 := fun h => ci (rk_eq_of_mem (mem_palette _ _) S.mem (h.trans S.rank.symm))
    omega
  · have hb := side_base (e := e) ho j
    obtain ⟨p, hp⟩ : ∃ p, Leads (plc r α c t) (side e j) p := tm.lead_ex hb
    obtain ⟨k, h1, h2, h3⟩ := S.some _ p hp
    have hk := (fol_iff hn hc).2 h1
    rw [at_col hn hc hk, own_side hn ho hb] at h2
    exact ⟨k, ⟨hk, h3⟩, h2.symm⟩

/-- **`CallPose` gives the invariant of `SevenLastTrueLeft`**, if some follower of the colour `a` is not the nearest one of its colour in its half. -/
theorem CallPose.crew (S : CallPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a)
    (mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|) : ∃ C : SevenLastTrueLeft.Crew w.1.col, SevenLastTrueLeft.Op C r α c e b b' l l' T ∧ SevenLastTrueLeft.Inv C X r α c t := by
  have D := O.duo
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  obtain ⟨d, da, rd, mem, tm, oth, some⟩ := S.team D card fun β p h => (home₂ β p h).1
  obtain ⟨i₀, j₀, ij, ⟨hi₀, ci⟩, hj₀, cj⟩ := S.two
  have fo := fun {j} (hj : Inner w.1.n (plc r α c t j).1) => (fol_iff hn hc).2 hj
  have osd : ∀ {β j}, Base w.1.n β → Inner w.1.n (plc r α c t j).1 → Own β (plc r α c t j).1 → β = side e j := fun hβ hj h => by
    rw [at_col hn hc (fo hj), own_side hn ho hβ] at h; exact h
  obtain ⟨C, cm, cla, hon⟩ := SevenLastTrueLeft.crew_ex n8 ho tm hc card rd S.rank mem (fun j hj => hld _ _ ((lead_side hn ho hc).2 ⟨hj, rfl⟩)) some (by
      obtain ⟨β, k, i, hβ, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := mid
      have e1 := osd hβ h1 h2
      have e2 := osd hβ h4 h5
      rw [at_col hn hc (fo h1), at_col hn hc (fo h4), e1] at h7
      exact ⟨k, i, ⟨fo h1, h3⟩, ⟨fo h4, h6⟩, e2.symm.trans e1, h7⟩)
    ⟨i₀, j₀, ij, ⟨fo hi₀, oth _ ci⟩, fo hj₀, oth _ cj⟩
  have O' : SevenLastTrueLeft.Op C r α c e b b' l l' T := ⟨O, fun t => hon _ (D.cells t)⟩
  refine ⟨C, O', ?_⟩
  have hx := O'.on t
  have x0 : ∀ p, C.Ld p → SevenLastTrueLeft.ox C r α c t p = 0 ∧ SevenLastTrueLeft.oy C r α c t p = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (O'.lds t hp)
    unfold SevenLastTrueLeft.ox SevenLastTrueLeft.oy; rw [h1, h2]; exact ⟨offs_base (C.bs_ne p), offs_base (C.bs_ne p)⟩
  have hK := fun k (hk : C.Kd k) => S.la k (hx.inner.2 hk.1) (hk.2.trans cla)
  have hP := fun j (hj : C.Pd j) => S.mu j (hx.inner.2 hj.1) (by rw [hj.2, cm]; exact da)
  have own : ∀ {j}, C.Fo j → Own (C.bs j) (plc r α c t j).1 := fun {j} hj => by
    rw [← C.bs_chief j]; exact (hx.own_iff hj (C.chief_ld j)).2 rfl
  have hO := fun k (hk : C.Kd k) => S.one _ _ k (O'.lds t (C.chief_ld k)) (hx.inner.2 hk.1) ((hx.own_iff hk.1 (C.chief_ld k)).2 rfl) (hk.2.trans cla)
  refine ⟨⟨fun j hj => ?_, fun k hk => ?_, fun k hk _ => (hK k hk).1⟩, fun j hj => ?_, fun j hj _ => (hP j hj).2.2.1, fun j hj h => ?_, fun k hk => (hK k hk).2, fun k hk h => ?_, fun p hp => ?_, fun p hp h => ?_,
    fun p hp h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hP j hj; constructor <;> linarith
  · rw [(hK k hk).1]; constructor <;> linarith
  · obtain ⟨-, h1, h2, h3⟩ := hP j hj; constructor <;> linarith
  · linarith [(hP j hj).1]
  · by_contra h1
    have k3 := C.third_kd k
    have h2 := own k3.1
    rw [← C.bs_chief, C.third_chief] at h2
    refine (hO k hk h1).2 _ (hx.inner.2 k3.1) h2 (k3.2.trans cla) ?_
    rw [C.bs_chief]; exact hx.third_lt hk h
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O'.lds t hp)).1, (S.lead _ _ (O'.lds t hp)).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · exact (S.lead _ _ (O'.lds t hp)).2.imp_right fun h1 => .inl ⟨h1, (S.keep _ _ (O'.lds t hp)).2 h1⟩
  · exact absurd (hK _ (C.third_kd p)).1 h1
  · rcases C.fo_or hf with h | h
    · linarith [(hP f h).1]
    · have h3 := (hO f h h2.ne).1
      exact .inl ⟨h3, (S.keep _ _ (O'.lds t (C.chief_ld f))).2 h3⟩

/-- **`CallPose` gives the invariant of `SevenLastManyPlaces`**, if each half has only one follower of the colour `a`. -/
theorem CallPose.cast (S : CallPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a)
    (one : ∀ β k i, Base w.1.n β → (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a) → (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) → k = i) :
    ∃ C : SevenLastManyPlaces.Cast w.1.col, SevenLastManyPlaces.Op C r α c e b b' l l' T ∧ SevenLastManyPlaces.Inv C X r α c t := by
  have D := O.duo
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  obtain ⟨d, da, rd, mem, tm, oth, some⟩ := S.team D card fun β p h => (home₂ β p h).1
  obtain ⟨C, cm, cla, hon⟩ := SevenLastManyPlaces.cast_ex n8 ho tm hc card rd S.rank mem (fun j hj => hld _ _ ((lead_side hn ho hc).2 ⟨hj, rfl⟩)) some fun j k hj hk hjc hkc hs => by
    have own : ∀ {i}, Fol e i → side e j = side e i → Own (side e j) (plc r α c t i).1 := fun hi h => by
      rw [at_col hn hc hi]; exact (own_side hn ho (side_base ho j) _).2 h
    exact one (side e j) j k (side_base ho j) ⟨(fol_iff hn hc).1 hj, own hj rfl, hjc⟩ ⟨(fol_iff hn hc).1 hk, own hk hs, hkc⟩
  have O' : SevenLastManyPlaces.Op C r α c e b b' l l' T := ⟨O, fun t => hon _ (D.cells t)⟩
  refine ⟨C, O', ?_⟩
  have hx := O'.on t
  have x0 : ∀ p, C.Ld p → SevenLastManyPlaces.ox C r α c t p = 0 ∧ SevenLastManyPlaces.oy C r α c t p = 0 := fun p hp => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (O'.lds t hp)
    unfold SevenLastManyPlaces.ox SevenLastManyPlaces.oy; rw [h1, h2]; exact ⟨offs_base (C.bs_ne p), offs_base (C.bs_ne p)⟩
  have hK := fun k (hk : C.Kd k) => S.la k (hx.inner.2 hk.1) (hk.2.trans cla)
  have hP := fun j (hj : C.Pd j) => S.mu j (hx.inner.2 hj.1) (by rw [hj.2, cm]; exact da)
  have hO := fun k (hk : C.Kd k) => S.one _ _ k (O'.lds t (C.chief_ld k)) (hx.inner.2 hk.1) ((hx.own_iff hk.1 (C.chief_ld k)).2 rfl) (hk.2.trans cla)
  refine ⟨.inl ⟨⟨fun j hj => ?_, fun k hk => ?_⟩, fun j hj => ?_, fun j hj => (hP j hj).2.2.2.le, fun k j hk hj => ?_⟩, fun k hk => ?_, fun p hp => ?_, fun k hk h => ?_, fun k hk h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hP j hj; constructor <;> linarith
  · rw [(hK k hk).1]; constructor <;> linarith
  · obtain ⟨-, h1, h2, h3⟩ := hP j hj; constructor <;> linarith
  · obtain ⟨h1, h2, -⟩ := hK k hk
    have h3 := (hP j hj).2.1
    rw [h1]; constructor <;> linarith
  · obtain ⟨-, h2, h3⟩ := hK k hk; constructor <;> linarith
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O'.lds t hp)).1, (S.lead _ _ (O'.lds t hp)).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · have hp := C.chief_ld k
    exact (S.lead _ _ (O'.lds t hp)).2.imp_right fun h1 => .inl ⟨h1, (S.keep _ _ (O'.lds t hp)).2 h1⟩
  · exact absurd (hK k hk).1 h1
  · rcases C.fo_or hf with h | h
    · linarith [(hP f h).1]
    · have h3 := (hO f h h2.ne).1
      exact .inl ⟨h3, (S.keep _ _ (O'.lds t (C.chief_ld f))).2 h3⟩

/-- **`CallPose` ends the start in time**, every scheduler after `t`. -/
theorem CallPose.ends (S : CallPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a)
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  by_cases mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|
  · obtain ⟨C, O', I⟩ := S.crew O n8 card home₂ hld mid
    exact I.ends O' hH hN hJ (epochs_fewer hE (endEpochs_le J N (SevenStartEnds.size δ w.1)))
  · have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by rw [(home₂ β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)]
    obtain ⟨C, O', I⟩ := S.cast O n8 card home₂ hld fun β k i hβ h1 h2 =>
      closest_one tm D.even hβ h1.1.foll h2.1.foll (not_lt.1 fun h => mid ⟨β, k, i, hβ, h1, h2, h⟩) (not_lt.1 fun h => mid ⟨β, i, k, hβ, h2, h1, h⟩)
    exact I.ends O' hH hN hJ hE

end ends

/-- **Case (2) of `LeadRest`, the part that is closed**, two colours: at the first last step after a rest both leaders are home and have one colour `a`; a leader takes the other colour for its own and has a final view of the level
`X`; and the followers of the other colour are `CallWait`.  Then the start is over in time, for every scheduler after `t`.  If `a` has rank `1`, a run that is still open has no such state. -/
theorem over_of_calling (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X) (pres : Present r α c l l') (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (W : CallWait r α c a X t)
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE' st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE' st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  exact (pose_of_call O n8 card (epochs_le hE) st S₁ S' (fun v h1 h2 => (JK v h1 h2).1) S.rest home S.loose.sink hp hI
    (fun reach β p f k hp hf old hk kf k0 => stop_apart O (epochs_le hE) S JK reach hp hf old hk kf k0) hld (D.inner t hg)
    (hgc.trans (hld _ _ (D.lead t))) W).ends O n8 card hH hN hJ home hld (epochs_fewer hE (Nat.le_add_right _ _))

/-! ## 6. The smaller residual -/

/-- **The second closed part of `LeadBad`** for the level `X`: both leaders have one colour, one of them takes another colour for its own, and the followers of the other colour are `CallWait`. -/
def CallShut (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  w.1.col l = w.1.col l' ∧ CallWait r α c (w.1.col l) X t

/-- **What is left of `LeadRest`**: the same, for a level `X` that is not `CallShut` either. -/
def LeadLess (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ SevenHaltSix.Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))) ∧ ¬ Shut r α c l l' X t ∧ ¬ CallShut r α c l l' X t

/-- It is part of `LeadRest`; so `LeadRest.cases` holds for it. -/
theorem LeadLess.rest (h : LeadLess r α c b b' l l' t) : LeadRest r α c b b' l l' t := by
  obtain ⟨h1, X, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, X, h2, h3, h4, h5, h6, h7⟩

/-- **`LeadRest` with two colours**: the start is over in time, or `LeadLess` holds. -/
theorem over_or_leadLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadRest r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadLess r α c b b' l l' t := by
  obtain ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, h7⟩ := L
  by_cases h : CallShut r α c l l' X t
  · obtain ⟨hc, W⟩ := h
    refine .inl (over_of_calling D n8 hF hH hN hJ card S home hp hI pres (fun β p hp => ?_) W hE)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  · exact .inr ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, h7, h⟩

/-- **What is left of case (2)**, for a level `X` that is not `CallShut`: the leaders have one colour, and a follower of another colour is off its row under `X`.  Then such a follower is above its row, or one is at rest, or the leaders
have rank `2` and such a follower has a target under the lowest row, or they have rank `2` and a half has no follower of their colour. -/
theorem left_of_call (h : ¬ CallShut r α c l l' X t) (hc : w.1.col l = w.1.col l') (off : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l ∧ gap w.1.col (plc r α c t) X i ≠ 0) :
    (∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l ∧ 0 < gap w.1.col (plc r α c t) X i) ∨ (∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l ∧ tgt r α c t i = plc r α c t i) ∨
      (rk (palette w.1.col) (w.1.col l) = 2 ∧ ((∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l ∧ (tgt r α c t i).2 < X - 5 / 2) ∨
        ∃ β p, Leads (plc r α c t) β p ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k ≠ w.1.col l)) := by
  by_contra hno
  push Not at hno
  obtain ⟨h1, h2, h3⟩ := hno
  exact h ⟨hc, off, h1, h2, fun h4 => (h3 h4).1, fun h4 => (h3 h4).2⟩

/-- **What is left with two colours**: `SevenLastLeadBad.BareRest` with `LeadLess` in the place of `LeadRest`. -/
def BareLess (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadLess r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareLess` is part of `BareRest`. -/
theorem BareLess.rest (h : BareLess r α c b b' l l' s T) : BareRest r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.rest, pres⟩⟩]

/-- The epochs of the reductions. -/
def lessEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := restEpochs n κ d H J N S + leadEpochs J N S

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareLess` at the first last step. -/
theorem over_or_bareLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (lessEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareLess r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadBad.over_or_bareRest (T := T') D n8 hF hH hN hJ card K
  have small := fun s₀ t => over_or_leadLess (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ card
  unfold lessEpochs at hE
  generalize restEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize leadEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (small s₀ t S home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareLess (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (lessEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareLess r α c b b' l l' 0 T := by
  have left := over_or_bareLess D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize lessEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-! ## 7. The run of `SevenLastReachStep.step_reached` -/

section run

open Settle (Cells)
open SevenRowsNear (foll_of)
open SevenLooseRun (Run)
open SevenLastHomeOld (five8 odd8 fol8)
open SevenLastManyRoot (hue two_hues twice mem8 sideL sideR BL BR late' late_two late_tgt row_hue rk1 card8 lead_or offs_pt st_ends first first_cells)
open SevenLastReachStep (sunk sunk_cells sunk_team sunk_inner sunk_gaps Reached step_reached)

variable {δ : ℝ} {r : Run five8 twice δ first first_cells} {t T N J : ℕ} {X β : ℝ} {p : Fin 8} {a : Fin 2}

/-- **At the last step of this run every final view of a leader reads the height `0`**, whatever colour it takes for its own: else the followers `2` and `3`, of two colours, would both be off their rows. -/
theorem sunk_reads (hp : Leads sunk β p) (hI : InFinal 8 (palette hue) (seenBy hue sunk p a) X) : X = 0 := by
  by_contra h
  have np : (2 : Fin 8) ≠ p ∧ (3 : Fin 8) ≠ p := by rcases lead_or sunk_cells hp with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  have f2 : Foll 8 (sunk 2).1 := foll_of five8 sunk_cells (fol8.2 (by decide))
  have f3 : Foll 8 (sunk 3).1 := foll_of five8 sunk_cells (fol8.2 (by decide))
  have key : ∀ j : Fin 8, gap hue sunk 0 j = 0 → off (palette hue) X (sunk j, hue j) ≠ 0 := fun j h0 h1 => h (by
    unfold gap rowOf row at h0; unfold off row at h1; simp only at h1; linarith)
  have g2 := (sunk_gaps (j := 2) (by decide)).resolve_left fun h => absurd h.1 (by decide)
  have g3 := (sunk_gaps (j := 3) (by decide)).resolve_left fun h => absurd h.1 (by decide)
  have := ((hI.1 _ (SevenSeenInside.mem_seenBy np.1) f2).2 (key 2 g2.2)).1 _ (SevenSeenInside.mem_seenBy np.2) f3 (key 3 g3.2)
  exact absurd this (by decide)

/-- Follower `1`, of the colour that the leaders do not have, is `1/4` below its row. -/
theorem sunk_one : Inner 8 (sunk 1).1 ∧ hue 1 ≠ hue 0 ∧ gap hue sunk 0 1 = -(1 / 4) := by
  refine ⟨sunk_inner.2 (by decide), by decide, ?_⟩
  rcases sunk_gaps (j := 1) (by decide) with h | h
  exacts [h.2, absurd rfl h.1]

/-- **The state of the last step is `CallShut`** under the height `0`: the part of case (2) that `over_of_calling` closes. -/
theorem reached_shut (h : Reached r t) : CallShut r 1 0 0 7 0 t := by
  have hue4 : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → hue j ≠ hue 0 → j = 1 ∨ j = 2 ∨ j = 5 ∨ j = 6 := by decide
  refine ⟨(by decide : hue 0 = hue 7), ⟨(1 : Fin 8), ?_⟩, fun j hj hc => ?_, fun j hj hc => ?_, fun _ j hj hc => ?_, fun _ β p hp => ?_⟩
  · rw [h.places]
    exact ⟨sunk_one.1, sunk_one.2.1, by rw [show gap _ sunk 0 1 = _ from sunk_one.2.2]; norm_num⟩
  · rw [h.places] at hj ⊢
    rcases sunk_gaps (sunk_inner.1 hj) with h1 | h1
    · exact (show gap hue sunk 0 j = _ from h1.2).le.trans (by norm_num)
    · exact (show gap hue sunk 0 j = _ from h1.2).le
  · rw [h.places] at hj
    exact (h.old j (sunk_inner.1 hj)).2 (hue4 j (sunk_inner.1 hj) hc)
  · rw [h.places] at hj
    rw [h.targets]
    show (0 : ℝ) - 5 / 2 ≤ (late' j).2
    rw [late_tgt (sunk_inner.1 hj)]; norm_num
  · rw [h.places] at hp ⊢
    rcases lead_or sunk_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(4 : Fin 8), sunk_inner.2 (by decide), by show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num, (by decide : hue 4 = hue 0)⟩
    · exact ⟨(3 : Fin 8), sunk_inner.2 (by decide), by show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num, (by decide : hue 3 = hue 0)⟩

/-- **`LeadRest` holds at the first last step of this run**: the closed case `Shut` of `SevenLastLeadBad` does not. -/
theorem reached_rest (h : Reached r t) : LeadRest r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := by
  obtain ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6⟩ := h.leadBad
  refine ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, fun hS => ?_⟩
  rw [h.places] at hp hI
  obtain rfl := sunk_reads hp hI
  have h7 := (hS.2.1 (1 : Fin 8) (by rw [h.places]; exact sunk_one.1) sunk_one.2.1).1
  rw [h.places] at h7
  have h8 : gap hue sunk 0 1 = 0 := h7
  rw [sunk_one.2.2] at h8; norm_num at h8

/-- **Which case of `LeadRest` this run is in: case (2), and no other.**  For every leader `p` with a final view, in whatever colour `a` it sees itself, the height is `0`.  The leaders have one colour (not case 1).  Follower `1` has the other
colour, is off its row, and is the closest one of its colour to the left leader, which reads the height `0` when it takes this colour for its own (case 2).  As this follower is off its row, cases 3 and 4 do not hold; and apart from this, the
followers `3` and `4` outside `offRows` have the colour of the leaders (against case 3), and this colour has rank `2` (against case 4). -/
theorem reached_case (h : Reached r t) :
    (∀ X β, ∀ p : Fin 8, ∀ a, Leads (plc r 1 0 t) β p → InFinal 8 (palette hue) (seenBy hue (plc r 1 0 t) p a) X → X = 0) ∧ hue 0 = hue 7 ∧
      (Leads (plc r 1 0 t) (-(7 / 2)) (0 : Fin 8) ∧ InFinal 8 (palette hue) (seenBy hue (plc r 1 0 t) 0 0) 0 ∧ (0 : Fin 2) ≠ hue 0 ∧ Inner 8 (plc r 1 0 t (1 : Fin 8)).1 ∧ hue 1 = 0 ∧ gap hue (plc r 1 0 t) 0 1 = -(1 / 4) ∧
        ∀ k : Fin 8, Inner 8 (plc r 1 0 t k).1 → hue k = 0 → |(plc r 1 0 t (1 : Fin 8)).1 - -(7 / 2)| ≤ |(plc r 1 0 t k).1 - -(7 / 2)|) ∧
      (Inner 8 (plc r 1 0 t (3 : Fin 8)).1 ∧ (3 : Fin 8) ∉ offRows r 1 0 0 t ∧ hue 3 = hue 0) ∧ rk (palette hue) (hue 0) = 2 := by
  have ho := SevenLastReachStep.off_iff h.places h.targets
  rw [h.places]
  refine ⟨fun X β p a hp hI => sunk_reads hp hI, by decide, ⟨sideL.leads sunk_cells, SevenLastReachStep.sunk_final, by decide, sunk_one.1, by decide, sunk_one.2.2, fun k hk hc => ?_⟩,
    ⟨sunk_inner.2 (by decide), fun h3 => absurd ((ho 3).1 h3) (by decide), by decide⟩, rk1⟩
  have h1 := sunk_inner.1 hk
  show |(-(5 / 2) : ℝ) - -(7 / 2)| ≤ |(sunk k).1 - -(7 / 2)|
  have key : ∀ k : Fin 8, k ≠ 0 ∧ k ≠ 7 → hue k = 0 → k = 1 ∨ k = 2 ∨ k = 5 ∨ k = 6 := by decide
  have h2 := key k h1 hc
  rcases h2 with rfl | rfl | rfl | rfl
  · exact le_rfl
  · show _ ≤ |(-(3 / 2) : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
  · show _ ≤ |(3 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]
  · show _ ≤ |(5 / 2 : ℝ) - -(7 / 2)|; norm_num [abs_of_pos]

/-- **Every run that comes to this last step is over in time**, for every scheduler after `t`. -/
theorem reached_over (h : Reached r t) (hN : 1 + 6 * (2 : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1)) (hJ : 1 + 8 * (2 : ℝ) + 10 ≤ J * (δ / 1))
    (hE : r.EpochsBetween (restEpochs 8 2 (δ / 1) 1 J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice first first_cells).1)) t T) : ∃ v ≤ T, Over r 1 0 v := by
  have card : ((palette hue).card : ℝ) = 2 := by rw [card8]; norm_num
  have hL : Low r 1 0 1 0 7 := by
    refine ⟨by norm_num, fun g => ?_⟩
    rw [h.start.1]
    have h0 : (first 0).2 = -SevenLastManyRoot.t₁ := rfl
    have t1 : 0 < SevenLastManyRoot.t₁ ∧ SevenLastManyRoot.t₁ < 1 / 5 := ⟨SevenLastManyRoot.stops.1.1, SevenLastManyRoot.stops.1.2.trans SevenLastHomeOld.nums.1.2⟩
    have h7 : (first 7).2 = 1 / 2 := rfl
    have hg : ∀ g : Fin 8, -(1 / 2) ≤ (first g).2 := by
      intro g
      fin_cases g
      · exact h0.symm ▸ (by linarith [t1.2])
      iterate 6 exact (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
      · exact h7.symm ▸ (by norm_num)
    have := hg g
    show (first 0).2 ≤ (first g).2 + 1 ∧ (first 7).2 ≤ (first g).2 + 1
    rw [h0, h7]
    constructor <;> linarith [t1.1]
  have hN' : 1 + 6 * (((palette hue).card : ℕ) : ℝ) + 9 + 2 * (δ / 1) ≤ N * (δ / 1) := by rw [card]; exact hN
  have hJ' : 1 + 8 * (((palette hue).card : ℕ) : ℝ) + 10 ≤ J * (δ / 1) := by rw [card]; exact hJ
  obtain ⟨s₀, h1, h2, h3, h4⟩ := h.root
  have K : SevenLastOutsideOld.RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := ⟨s₀, h1.trans (Nat.zero_le t), h2, h3, fun v _ hv => h.none v hv⟩
  have hE₁ : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice first first_cells).1)) t T := epochs_fewer hE (by unfold restEpochs; omega)
  rcases SevenLastLeadBad.over_or_bareRest h.duo (show 8 ≤ 8 from le_rfl) h.frame hL hN' hJ' card8 K (by show r.EpochsBetween (restEpochs 8 (palette hue).card _ _ _ _ _) t T; rw [card8]; exact hE) with h5 | ⟨s₁, t', -, S, -⟩
  · exact h5
  obtain rfl : t' = t := by
    refine le_antisymm (not_lt.1 fun h6 => ?_) S.late
    exact S.first t S.root h6 h.last
  obtain ⟨-, W⟩ := reached_shut h
  refine over_of_calling h.duo (show 8 ≤ 8 from le_rfl) h.frame hL hN' hJ' card8 S h.home (p := (0 : Fin 8)) (β := -(7 / 2)) (a' := (0 : Fin 2)) (X := 0) (by rw [h.places]; exact sideL.leads sunk_cells)
    (by rw [h.places]; exact SevenLastReachStep.sunk_final) h.present (fun β p hp => ?_) W hE₁
  rw [h.places] at hp
  rcases lead_or sunk_cells hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  exacts [(by decide : hue 7 = hue 0), rfl]

/-- **Every such run is over at some time.** -/
theorem reached_ends (hδ : 0 < δ) (h : Reached r t) : ∃ v, Over r 1 0 v := by
  have d : 0 < δ / 1 := by rw [div_one]; exact hδ
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 + 6 * (2 : ℝ) + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((1 + 8 * (2 : ℝ) + 10) / (δ / 1))
  obtain ⟨T, hE⟩ := epochs_exist h.adm.2.1 (restEpochs 8 2 (δ / 1) 1 J N (SevenStartEnds.size δ (SevenNotRich.team five8 hue twice first first_cells).1)) t
  obtain ⟨v, -, hv⟩ := reached_over h ((div_le_iff₀ d).1 hN) ((div_le_iff₀ d).1 hJ) hE
  exact ⟨v, hv⟩

/-- **The case is met, and it is closed there**: for every least move `0 < δ ≤ 1/50` there is an admitted run from rest with `LeadRest` at its first last step, in case (2); and every run that comes to this step is over at some time. -/
theorem case_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : (∃ (r : Run five8 twice δ first first_cells) (t : ℕ), Reached r t ∧ LeadRest r 1 0 (-(7 / 2)) (7 / 2) 0 7 t ∧ CallShut r 1 0 0 7 0 t) ∧
    ∀ (r : Run five8 twice δ first first_cells) (t : ℕ), Reached r t → ∃ v, Over r 1 0 v := by
  obtain ⟨r, t, -, h, -⟩ := step_reached hδ hδ'
  exact ⟨⟨r, t, h, reached_rest h, reached_shut h⟩, fun r t h => reached_ends hδ h⟩

end run

end SevenLastLeadRest

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
