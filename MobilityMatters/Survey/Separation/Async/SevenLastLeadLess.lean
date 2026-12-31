module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadRest

@[expose] public section

/-!
# Even teams, `n ≥ 8`, two colours: case (2) of a last step of a leader with both leaders home is closed

Hub task 7850, after 7842 (`SevenLastLeadRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: case (2) of `LeadRest` is closed, the cases (1), (3), (4) stay open, and `WithinBad`
is not treated.**

`SevenLastLeadRest.LeadLess` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, nobody is called, a leader `p` makes the last step from a final view of the level
`X`, and a target of a follower is forbidden.  Its cases (`SevenLastLeadBad.LeadRest.cases`): (1) leaders of different colours; (2) leaders of one colour `a`, and a follower of the other colour, off its row, calls `p`;
(3) leaders of one colour, the followers outside `offRows` have the other colour; (4) leaders of one colour of rank `1`, kind (2) of `LeadBad`, and a follower of the other colour outside `offRows` with an old target.

## Results

1. **Case (2) ends the start in time** (`over_of_off`), two colours, every even `n ≥ 8`, every scheduler after `t`.  7842 had this under `CallWait`; the four alternatives that it left (`left_of_call`) are answered as follows.
   * *A half without a follower of the leaders' colour, rank `2`*: does not occur (`Facts.tight`, field `some`).
   * *A follower of the other colour at rest*: only the caller itself can rest, under its row; the invariant allows this.  (A computation, below, found this only for `n = 8`.)
   * *A follower of the other colour above its row*: then all followers in the half of the leader that looks have the leaders' colour, and no target of the other colour is under the lowest row (`Facts.tight`, field `high`); the start is over in time.
   * *A target of the other colour under the lowest row, rank `2`*: then the other half has only followers of the leaders' colour, and those of the leaders' colour in the half of `p` rest (`Facts.tight`, field `dive`); the start is over in time.
   * If the leaders have rank `1`, no run that is still open has a state of case (2) (`Facts.rank_two`), whatever the followers of the other colour do.
2. **The smaller residual** `LeadThin`: `LeadLess` without case (2).  `LeadThin.cases` lists what it is: the cases (1), (3), (4).  Reductions `over_or_leadThin`, `over_or_bareThin`, `start_or_bareThin`.
3. For the run of 7837 `LeadThin` does not hold at its first last step (`reached_not_thin`), while `LeadRest` holds there.

## Why

* **Numbers at `t`** (`Facts`).  In case (2) only one follower `f` is off its row.  What the calls since the rest say (`SevenLastManyLeader.levels`) then gives: beside a nearest follower that is not below its row, every call has a
  level `X` or higher (`lev`); of two called followers on their rows in one half, one was called at `X` or higher (`pair`); and an old target under the level `X` beside a follower on its row that was not called puts the leader of this
  half under that row (`alone`), where the final view has no leader.  The kinds (2), (3) and the two old targets (`TwoPending`) are used as well.
* **A wider invariant** (`Wide`): that of 7802 (`SevenLastTrueLeft.Inv`) with two weaker clauses.  A follower of the other colour may be up to `1/4` above its row; since a robot looks only from its target, and this target is under the
  row, it is never above the row after its next look.  And a follower of the other colour may pass `A - 5/2` (`Dive`) while the leader of its half is `Far`, the nearest follower of the leaders' colour there rests on `A - 5/2`, and
  another follower of the other colour is under `A - 3/2`; because of this last one, no follower of the leaders' colour can read a level.
* **The end.**  If some half has two followers of the colour `a`, `Wide` holds at `t` (`LessPose.crew`).  If not, nobody is above its row and no such low target exists, and the invariant of 7779 holds (`LessPose.cast`).

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Two colours* is
`card : (palette w.1.col).card = 2`.  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`,
`κ` the number of colours.  *Stop* is `S : Stop` (`t` is the first last step after a rest at `s₀`).  *Home* is `home` or `home₂`: both leaders are on their base columns with their targets at `t`.  *Read* is `hp`, `hI`: the leader `p` has
a final view of the level `X`, in which it sees itself in some colour.  *One* is `hld`: both leaders have the colour `a`.  *Off* is `off`: a follower whose colour is not `a` is off its row.  *Present* is `pres` (the colours of both leaders
occur among the followers).  *Pending* is `two : TwoPending` (two followers have old targets).  *Halves* is `halves` (each half has a follower outside `offRows`), *Kind* is `kind : Kinds` (one of the kinds (2), (3) of `LeadBad`, without
the far target of kind (3)).  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.  `Op C` is *Open* with the team `C : Crew` of 7802.

| Statement | Hypotheses | Status |
|---|---|---|
| `Facts.other`, `.sent`, `.deep`, `.hue`, `.lev`, `.lone`, `.pair`, `.alone`, `.down`, `.above`, `.triple` | `Facts` (numbers at one time), and the facts named in each | PROVED |
| `Facts.calm`, `Facts.side` | a follower at rest on its row; a half that is not `h₀` | PROVED |
| **`Facts.rank_two`** | `Facts` with `a = 3/2` (rank `1`), `hf` (a follower off its row) | PROVED: impossible |
| **`Facts.tight`** (`tight_down`, `tight_above`) | `Facts` with `a = 5/2` (rank `2`), `hf` | PROVED |
| `strip_step`, `strip_good`, `strip_band` | one configuration: `On` (the team `C`), `Team`, a leader, all leaders on their base columns; and a final view, or `Strip` and a good view; `strip_step`, `strip_band`: its next target, no waiting line | PROVED |
| `Strip.mid` | `Strip` | PROVED |
| `Wide.lead_next`, **`Wide.next`** | `Wide` at `t`, `Op C`, `t ≤ T`, `Calm` | PROVED, one event |
| `Wide.stops` | `Wide` at `s`, `Op C`, `hH`, `hN`, `hJ`, not `Calm`, Epochs: `goneEpochs` | PROVED: the run cannot stay open |
| **`Wide.ends`** | `Wide` at `s`, `Op C`, `hH`, `hN`, `hJ`, Epochs: `endEpochs` | PROVED: the run cannot stay open |
| `bases_sum`, `own_closer` | `n` even, bases, columns of the frame (`own_closer`: `n ≥ 5`) | PROVED |
| `facts_of_off`, **`pose_of_off`** | *Open*, `8 ≤ n`, *Two colours*, `t ≤ T`, `s₀ ≤ t`, `S`, `S' : Side` (both halves), `JK` (`Indoors` from `s₀` to `t`), `still` (all rest at `s₀`), *Home*, `sink` (no target of a follower above its place), *Read*, `ap` (`SevenLastLeadRest.stop_apart`, every height), *Pending*, *Halves*, *Kind*, *One*, `hg`, `hga` (a follower of the colour `a`), *Off* | PROVED, over time |
| `LessPose.team` | `LessPose`, *Duo*, *Two colours*, `home` (the leaders are on their base columns) | PROVED |
| `LessPose.crew` | `LessPose`, *Open*, `8 ≤ n`, *Two colours*, *Home*, *One*, `mid` (some follower of the colour `a` is not the nearest one of its colour in its half) | PROVED |
| `LessPose.cast` | `LessPose`, *Open*, `8 ≤ n`, *Two colours*, *Home*, *One*, `one` (each half has at most one follower of the colour `a`) | PROVED |
| `LessPose.ends` | `LessPose`, *Open*, `8 ≤ n`, *Two colours*, `hH`, `hN`, `hJ`, *Home*, *One*, Epochs: `afterEpochs` | PROVED: the run cannot stay open |
| **`over_of_off`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, *Home*, *Read*, *Present*, *One*, *Pending*, *Halves*, *Kind*, *Off*, Epochs: `leadEpochs` | PROVED, over time |
| **`over_or_leadThin`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*, *Stop*, *Pending*, *Home*, `L : LeadLess`, *Present*, Epochs: `leadEpochs` | PROVED, over time; `LeadThin` is OPEN |
| `LeadThin.less`, `BareThin.less` | the smaller residual | PROVED: it is part of the old one |
| **`LeadThin.cases`** | `LeadThin`, *Duo* | PROVED, one state |
| **`over_or_bareThin`**, **`start_or_bareThin`** | *Duo*, `8 ≤ n`, *Bounds*, *Two colours*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); Epochs: `thinEpochs` | PROVED, over time; `BareThin` is OPEN |
| `reached_not_thin` | `h : Reached` (a run of 7837 at its first last step) | PROVED, one state |
| `Facts`, `Tight`, `Strip`, `Dive`, `Wide`, `Kinds`, `LessPose`, `LeadThin`, `BareThin`, `thinEpochs` | | DEFINED |

All of this is proof.  `strip_good`, `strip_band`, `Wide.stops`, `Wide.lead_next`, `Wide.next`, `Wide.ends` and `LessPose.team`, `.crew`, `.cast`, `.ends` follow the proofs of the same facts in `SevenLastTrueLeft.lean` and
`SevenLastLeadRest.lean` closely; the weaker invariant could replace the older one there.

**A computation, not a proof.**  Before the proof, z3 looked at linear facts of one time that a run has at `t`, for 3, 4 and 5 followers in each half (6 for case (4)); one core, the first of three scripts took 3 s, the others were not timed but are far below the limit of 30 CPU-minutes.  In case (2) it found what is
proved here, and a follower of the other colour at rest only for 3 followers in a half.  For the open cases it found numbers for (1) and (3) with 3, 4 and 5 followers in a half, for (3) not if the leaders have rank `2` and `p`
takes the other colour for its own; and for case (4) with 3 and 4, but not with 5 or 6, and only if `p` takes its own colour.  These numbers are not runs, and nothing is claimed from them.

**Not covered here.**

* **`LeadThin`**, two colours: case (1), leaders of different colours; case (3), leaders of one colour, all followers of the other colour on their rows, and the followers outside `offRows` have the other colour; case (4), leaders of one
  colour of rank `1`, kind (2), and a follower of the other colour outside `offRows` with an old target.  Whether these occur at a first last step after a rest is not known.
* **`LeadBad` with three or more colours**, and **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* `OutFar` and `InLess` (in `HomeSmall`, part of `BareThin`), as `SevenLastBareJoin.lean` leaves them.
* A start that is not `RestRooted`; a start with a leader outside; what a run does after a case that is left.
* Whether the states with a follower above its row, or with a target under the lowest row, are reached by a run: they end the start in time if they are.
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

namespace SevenLastLeadLess

/-! ## 1. The state at the last step, in numbers -/

/-- **What holds at the last step in case (2) of `LeadRest`, in numbers.**  The leaders have the colour with the depth `a`; heights are over `X`; followers `F` in two halves, `ν` the nearest one of a half; `D h` is the distance
to the base of the half `h`; `h₀` is the half of the leader that looks.  `bd` to `high`: a follower off its row does not have the leaders' colour, and it calls the leader that looks.  `call` to `wrong`: what the calls since the rest
say (`SevenLastManyLeader.levels`).  `far`, `up`: the leaders.  `apart`: `SevenLastLeadRest.stop_apart`.  `pend`: `TwoPending`.  `half`, `kind`: the kinds (2) and (3) of `LeadBad`. -/
structure Facts {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z Y : F → ℝ) (K : F → Prop) (ν q₀ : Bool → F) (V : Bool → ℝ) (a : ℝ) (h₀ : Bool) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  flip : ∀ h i j, D h i < D h j → D (!h) j < D (!h) i
  across : ∀ i j, s i ≠ s j → D (s i) i < D (s i) j
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  size : ∀ h, ∃ i j, s i = h ∧ s j = h ∧ i ≠ j ∧ i ≠ ν h ∧ j ≠ ν h
  le : ∀ j, z j ≤ y j
  la : ∀ j, ρ j = a → y j = -ρ j
  bd : ∀ j, -(1 / 4) ≤ y j + ρ j ∧ y j + ρ j ≤ 1 / 4
  low : ∀ j, y j + ρ j < 0 → s j = h₀ ∧ ∀ i, ρ i = ρ j → D h₀ j ≤ D h₀ i
  high : ∀ j, 0 < y j + ρ j → s j = !h₀ ∧ ∀ i, ρ i = ρ j → D h₀ j ≤ D h₀ i
  two : ∃ i j, i ≠ j ∧ ρ i ≠ a ∧ ρ j ≠ a
  pres : ∃ i, ρ i = a
  call : ∀ j, ¬ K j → z j = y j
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  tgt : ∀ j, K j → Y j - 5 / 2 ≤ z j
  lead : ∀ j, K j → ∀ h, V h ≤ Y j ∨ (ρ (ν h) = 3 / 2 ∧ y (ν h) ≤ Y j - 3 / 2)
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  wrong : ∀ j, K j → j ≠ ν (s j) → j ≠ q₀ (s j) → Y j - ρ j ≤ z j
  far : V (!h₀) = -a ∨ (a = 5 / 2 ∧ V (!h₀) = 0)
  up : ∀ f, y f + ρ f ≠ 0 → -ρ f ≤ V h₀
  apart : ∀ i j, s i = s j → i ≠ j → z i ≠ y i → y j = -ρ j → V (s i) < -ρ j ∨ -ρ j + 3 / 4 < V (s i)
  pend : ∃ i j, i ≠ j ∧ z i ≠ y i ∧ z j ≠ y j
  half : ∀ h, ∃ k, s k = h ∧ |z k + ρ k| ≤ 1 / 4
  kind : (∀ k, |z k + ρ k| ≤ 1 / 4 → z k = y k → y k = -ρ k → ρ k = a ∧ ∃ h, ∀ i, |z i + ρ i| ≤ 1 / 4 → ρ i = ρ k → D h k ≤ D h i) ∨ ∀ i j, |z i + ρ i| ≤ 1 / 4 → |z j + ρ j| ≤ 1 / 4 → ρ i = ρ j

namespace Facts

variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ y z Y : F → ℝ} {K : F → Prop} {ν q₀ : Bool → F} {V : Bool → ℝ} {a : ℝ} {h h₀ : Bool} {f i j k : F}

/-- In each half there is a follower that is neither the nearest one nor `i`. -/
theorem other (S : Facts D s ρ y z Y K ν q₀ V a h₀) (h : Bool) (i : F) : ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ i := by
  obtain ⟨k, j, h1, h2, ij, h3, h4⟩ := S.size h
  by_cases h5 : k = i
  · exact ⟨j, h2, h4, fun h6 => ij (h5.trans h6.symm)⟩
  · exact ⟨k, h1, h3, h5⟩

theorem sent (S : Facts D s ρ y z Y K ν q₀ V a h₀) (h : z j ≠ y j) : K j := by_contra fun h' => h (S.call j h')

theorem deep (S : Facts D s ρ y z Y K ν q₀ V a h₀) (j : F) : 3 / 2 ≤ ρ j ∧ ρ j ≤ 5 / 2 := by
  rcases S.rho j with h | h <;> rw [h] <;> norm_num

/-- Two followers without the leaders' colour have one colour. -/
theorem hue (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hi : ρ i ≠ a) (hj : ρ j ≠ a) : ρ i = ρ j := by
  obtain ⟨k, hk⟩ := S.pres
  by_contra hne
  rcases S.rho i with h | h <;> rcases S.rho j with h' | h' <;> rcases S.rho k with h'' | h'' <;>
    first | exact hne (h.trans h'.symm) | exact hi (h.trans (h''.symm.trans hk)) | exact hj (h'.trans (h''.symm.trans hk))

/-- A follower at rest on its row is not in `offRows`. -/
theorem calm (h : z k = y k) (h' : y k = -ρ k) : |z k + ρ k| ≤ 1 / 4 := by rw [h, h']; norm_num

/-- Beside a nearest follower that is not below its row every call has a level `0` or higher. -/
theorem lev (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hK : K j) (hj : j ≠ ν (s j)) (hν : 0 ≤ y (ν (s j)) + ρ (ν (s j))) : 0 ≤ Y j := by
  have := S.near _ j hK (S.own _) (S.first _ j rfl hj)
  linarith

/-- If the nearest follower is not below its row and has a target lower than `-5/2`, nobody else in its half was called. -/
theorem lone (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hj : j = ν (s j)) (hν : 0 ≤ y j + ρ j) (hz : z j < -(5 / 2)) (hs : s k = s j) (hk : k ≠ j) : ¬ K k := fun hK => by
  have kν : k ≠ ν (s k) := by rw [hs, ← hj]; exact hk
  have e : ν (s k) = j := by rw [hs, ← hj]
  have h1 := S.lev hK kν (by rw [e]; exact hν)
  have h2 := S.top k hK kν
  rw [e] at h2; linarith

/-- Of two called followers of one half, both on their rows, one was called at the level `0` or higher. -/
theorem pair (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hi : K i) (hj : K j) (hs : s i = s j) (ne : i ≠ j) (ei : y i = -ρ i) (ej : y j = -ρ j) : 0 ≤ Y i ∨ 0 ≤ Y j := by
  rcases S.inj (s j) i j ne with h | h
  · right; have := S.near i j hj hs h; linarith
  · left; have := S.near j i hi hs.symm (by rw [hs]; exact h); linarith

/-- **An old target under the level `0`, beside a follower on its row that was not called**: the height of this one is the level, both leaders are there or lower, and the leader of this half is lower. -/
theorem alone (S : Facts D s ρ y z Y K ν q₀ V a h₀) (old : z j ≠ y j) (hY : Y j < 0) (hs : s k = s j) (ne : k ≠ j) (hk : ¬ K k) (ek : y k = -ρ k) : (∀ h, V h ≤ -ρ k) ∧ V (s j) < -ρ k := by
  have hK := S.sent old
  have hr := S.deep k
  have e : Y j = -ρ k := by
    rcases (S.oth k j hK hs ne).resolve_left hk with h | h
    · linarith
    · exfalso; linarith
  have all : ∀ h, V h ≤ -ρ k := fun h => by
    rcases S.lead j hK h with h1 | ⟨h1, h2⟩
    · linarith
    · have := (S.bd (ν h)).1; exfalso; linarith
  refine ⟨all, ?_⟩
  rcases S.apart j k hs.symm ne.symm old ek with h | h
  · exact h
  · exfalso; linarith [all (s j)]

theorem side (h1 : h ≠ h₀) : h = !h₀ := by revert h1; cases h <;> cases h₀ <;> simp

/-- **The follower `f` below its row**: it is in the half `h₀`, all others are on their rows, and it is the closest one of its colour. -/
theorem down (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hf : y f + ρ f < 0) : s f = h₀ ∧ ρ f ≠ a ∧ (∀ j, j ≠ f → y j = -ρ j) ∧ ∀ j, ρ j ≠ a → j ≠ f → D h₀ f < D h₀ j := by
  obtain ⟨h1, h2⟩ := S.low f hf
  have ra : ∀ {j}, y j + ρ j ≠ 0 → ρ j ≠ a := fun {j} h h' => h (by rw [S.la j h']; ring)
  have fa := ra hf.ne
  refine ⟨h1, fa, fun j hj => ?_, fun j hj hne => ?_⟩
  · by_contra hne
    have h0 : y j + ρ j ≠ 0 := fun h => hne (by linarith)
    have ja := ra h0
    have e : ρ j = ρ f := by
      exact S.hue ja fa
    rcases lt_or_gt_of_ne h0 with h | h
    · obtain ⟨-, h3⟩ := S.low j h
      rcases S.inj h₀ j f hj with h4 | h4
      · exact absurd (h2 j e) (not_le.2 h4)
      · exact absurd (h3 f e.symm) (not_le.2 h4)
    · obtain ⟨h3, h4⟩ := S.high j h
      have := S.across f j (by rw [h1, h3]; cases h₀ <;> simp)
      rw [h1] at this
      exact absurd (h4 f e.symm) (not_le.2 this)
  · have e : ρ j = ρ f := by
      exact S.hue hj fa
    exact lt_of_le_of_ne (h2 j e) fun h => by rcases S.inj h₀ j f hne with h4 | h4 <;> rw [h] at h4 <;> exact lt_irrefl _ h4

/-- **The follower `f` above its row**: it is in the half of the other leader, with all followers of its colour, and all others are on their rows. -/
theorem above (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hf : 0 < y f + ρ f) : s f = !h₀ ∧ ρ f ≠ a ∧ (∀ j, j ≠ f → y j = -ρ j) ∧ ∀ j, ρ j ≠ a → s j = !h₀ := by
  obtain ⟨h1, h2⟩ := S.high f hf
  have ra : ∀ {j}, y j + ρ j ≠ 0 → ρ j ≠ a := fun {j} h h' => h (by rw [S.la j h']; ring)
  have fa := ra hf.ne'
  have same : ∀ j, ρ j ≠ a → ρ j = ρ f := fun j hj => by
    exact S.hue hj fa
  have all : ∀ j, ρ j ≠ a → s j = !h₀ := fun j hj => side fun h3 => by
    have := S.across j f (by rw [h1, h3]; cases h₀ <;> simp)
    rw [h3] at this
    exact absurd (h2 j (same j hj)) (not_le.2 this)
  refine ⟨h1, fa, fun j hj => ?_, all⟩
  by_contra hne
  have h0 : y j + ρ j ≠ 0 := fun h => hne (by linarith)
  have ja := ra h0
  rcases lt_or_gt_of_ne h0 with h | h
  · have h3 := (S.low j h).1
    rw [all j ja] at h3; revert h3; cases h₀ <;> simp
  · obtain ⟨-, h4⟩ := S.high j h
    rcases S.inj h₀ j f hj with h5 | h5
    · exact absurd (h2 j (same j ja)) (not_le.2 h5)
    · exact absurd (h4 f (same j ja).symm) (not_le.2 h5)

/-- Kind (2) does not allow a half whose followers all have the leaders' colour and rest on their rows. -/
theorem triple (S : Facts D s ρ y z Y K ν q₀ V a h₀) (hk : ∀ k, |z k + ρ k| ≤ 1 / 4 → z k = y k → y k = -ρ k → ρ k = a ∧ ∃ h, ∀ i, |z i + ρ i| ≤ 1 / 4 → ρ i = ρ k → D h k ≤ D h i) (h : Bool)
    (all : ∀ k, s k = h → ρ k = a ∧ z k = y k) : False := by
  have on : ∀ k, s k = h → z k = y k ∧ y k = -ρ k ∧ |z k + ρ k| ≤ 1 / 4 := fun k hs => by
    obtain ⟨h1, h2⟩ := all k hs
    exact ⟨h2, S.la k h1, calm h2 (S.la k h1)⟩
  -- the middle one of three
  have mid : ∀ i j k, s i = h → s j = h → s k = h → D h i < D h j → D h j < D h k → False := fun i j k hi hj hk' h1 h2 => by
    obtain ⟨o1, o2, o3⟩ := on j hj
    obtain ⟨-, h', hm⟩ := hk j o3 o1 o2
    by_cases e : h' = h
    · subst e
      exact absurd (hm i (on i hi).2.2 (by rw [(all i hi).1, (all j hj).1])) (not_le.2 h1)
    · obtain rfl := side e
      exact absurd (hm k (on k hk').2.2 (by rw [(all k hk').1, (all j hj).1])) (not_le.2 (S.flip h j k h2))
  obtain ⟨i, j, h1, h2, ij, h3, h4⟩ := S.size h
  rcases S.inj h i j ij with h5 | h5
  · exact mid _ i j (S.own h) h1 h2 (S.first h i h1 h3) h5
  · exact mid _ j i (S.own h) h2 h1 (S.first h j h2 h4) h5

/-- **If the leaders have rank `1`, there is no such state.** -/
theorem rank_two (S : Facts D s ρ y z Y K ν q₀ V (3 / 2) h₀) (hf : y f + ρ f ≠ 0) : False := by
  have dl : ∀ {j}, ρ j ≠ 3 / 2 → ρ j = 5 / 2 := fun {j} h => (S.rho j).resolve_left h
  have fr : V (!h₀) = -(3 / 2) := S.far.resolve_right fun h => by norm_num at h
  obtain ⟨d₁, d₂, d12, hd₁, hd₂⟩ := S.two
  rcases lt_or_gt_of_ne hf with hf | hf
  · obtain ⟨f1, f2, on, cl⟩ := S.down hf
    have rf := dl f2
    have yf : -(11 / 4) ≤ y f ∧ y f < -(5 / 2) := by have := (S.bd f).1; constructor <;> linarith
    have zf := S.le f
    have fν : ρ (ν h₀) ≠ 3 / 2 → f = ν h₀ := fun h => by_contra fun h' => lt_asymm (cl _ h (Ne.symm h')) (S.first h₀ f f1 h')
    -- the others of its colour rest
    have still : ∀ j, ρ j ≠ 3 / 2 → j ≠ f → z j = y j := fun j hj jf => by
      by_contra old
      have rj := dl hj
      have ej := on j jf
      rw [rj] at ej
      have hz : z j < -(5 / 2) := by rw [← ej]; exact lt_of_le_of_ne (S.le j) old
      have hK := S.sent old
      have hY : Y j < 0 := by linarith [S.tgt j hK]
      by_cases hs : s j = h₀
      · have jν : j ≠ ν (s j) := fun h => by
          rw [hs] at h
          exact jf ((fν (by rw [← h]; exact hj)).trans h.symm).symm
        have e : ν (s j) = f := by
          by_contra h
          exact absurd (S.lev hK jν (by rw [on _ h]; linarith)) (not_le.2 hY)
        have h1 := S.near f j hK (f1.trans hs.symm) (by rw [hs]; exact cl j hj jf)
        rw [rf] at h1
        obtain ⟨k, k1, k2, k3⟩ := S.other h₀ j
        have kf : k ≠ f := by rw [← e, hs]; exact k2
        have ek := on k kf
        have rk := S.deep k
        by_cases kK : K k
        · have h2 := S.top k kK (by rw [k1]; exact k2)
          rw [k1, ← hs, e] at h2
          rcases S.pair kK hK (k1.trans hs.symm) k3 ek (on j jf) with h | h <;> linarith
        · rcases (S.oth k j hK (k1.trans hs.symm) k3).resolve_left kK with h | h <;> linarith
      · have hs := side hs
        have ne : ∀ i, s i = s j → i ≠ f := fun i h h' => by rw [h', f1, hs] at h; revert h; cases h₀ <;> simp
        have nν := on _ (ne _ (S.own (s j)))
        have jν : j = ν (s j) := by_contra fun h => absurd (S.lev hK h (by rw [nν]; linarith)) (not_le.2 hY)
        obtain ⟨k, k1, -, k3⟩ := S.other (s j) j
        have := (S.alone old hY k1 k3 (S.lone jν (by rw [ej, rj]; norm_num) hz k1 k3) (on k (ne k k1))).2
        rw [hs, fr] at this
        linarith [(S.deep k).1]
    obtain ⟨d, hd, hdf⟩ : ∃ d, ρ d ≠ 3 / 2 ∧ d ≠ f := by
      by_cases h : d₁ = f
      · exact ⟨d₂, hd₂, fun h' => d12 (h.trans h'.symm)⟩
      · exact ⟨d₁, hd₁, h⟩
    have dc := calm (still d hd hdf) (on d hdf)
    rcases S.kind with kd | kd
    · exact hd (kd d dc (still d hd hdf) (on d hdf)).1
    -- all followers of the leaders' colour have far targets
    have act : ∀ j, ρ j = 3 / 2 → z j ≠ y j := fun j hj h => hd ((kd d j dc (calm h (S.la j hj))).trans hj)
    by_cases A : ∃ i, s i = h₀ ∧ ρ i = 3 / 2
    · obtain ⟨i, i1, i2⟩ := A
      have hK := S.sent (act i i2)
      have iF : i ≠ f := fun h => f2 (h ▸ i2)
      by_cases e : f = ν h₀
      · have iν : i ≠ ν (s i) := by rw [i1, ← e]; exact iF
        have h1 := S.top i hK iν
        have h2 := S.near _ i hK (S.own _) (S.first _ i rfl iν)
        rw [i1, ← e] at h1 h2
        obtain ⟨k, k1, k2, k3⟩ := S.other h₀ i
        have ek := on k (by rw [e]; exact k2)
        have rk := S.deep k
        by_cases kK : K k
        · have h3 := S.top k kK (by rw [k1]; exact k2)
          rw [k1, ← e] at h3
          rcases S.pair kK hK (k1.trans i1.symm) k3 ek (on i iF) with h | h <;> linarith
        · rcases (S.oth k i hK (k1.trans i1.symm) k3).resolve_left kK with h | h <;> linarith
      · have rν : ρ (ν h₀) = 3 / 2 := by_contra fun h => e (fν h)
        have hν := S.own h₀
        have ν0 : ν h₀ ≠ f := fun h => e h.symm
        have eν := on _ ν0
        have fK : ¬ K f := fun h => by
          have h1 := S.lev h (by rw [f1]; exact e) (by rw [f1, eν]; linarith)
          linarith [S.tgt f h]
        have νK := S.sent (act _ rν)
        have b1 := (S.lead _ νK (!h₀))
        rw [fr] at b1
        have b2 := (S.bd (ν (!h₀))).1
        have h1 : Y (ν h₀) = y f + 5 / 2 := by
          rcases (S.oth f _ νK (f1.trans hν.symm) e).resolve_left fK with h | h
          · exfalso; rcases b1 with h2 | ⟨h2, h3⟩ <;> linarith
          · rw [rf] at h; linarith
        obtain ⟨k, k1, k2, k3⟩ := S.other h₀ f
        have ek := on k k3
        have rk := S.deep k
        by_cases kK : K k
        · have h2 := S.lev kK (by rw [k1]; exact k2) (by rw [k1, eν]; linarith)
          rcases (S.oth f k kK (f1.trans k1.symm) k3.symm).resolve_left fK with h | h
          · linarith
          · rw [rf] at h; linarith
        · rcases (S.oth k _ νK (k1.trans hν.symm) k2).resolve_left kK with h | h <;> linarith
    · push Not at A
      -- only one follower of the leaders' colour, and `f` waits
      have one : ∀ i j, ρ i = 3 / 2 → ρ j = 3 / 2 → i = j := fun i j hi hj => by
        by_contra ne
        have h1 := side fun h => A i h hi
        have h2 := side fun h => A j h hj
        have := S.apart i j (h1.trans h2.symm) ne (act i hi) (S.la j hj)
        rw [h1, fr, hj] at this
        rcases this with h | h <;> linarith
      obtain ⟨i, j, ij, hi, hj⟩ := S.pend
      have fz : z f ≠ y f := by
        by_contra h
        have key : ∀ i, z i ≠ y i → ρ i = 3 / 2 := fun i hi => by_contra fun h' => hi (by
          by_cases e : i = f
          · rw [e]; exact h
          · exact still i h' e)
        exact ij (one i j (key i hi) (key j hj))
      have e := fν (A _ (S.own h₀))
      have fK := S.sent fz
      have hY : Y f < 0 := by linarith [S.tgt f fK]
      obtain ⟨k, m, k1, m1, km, k2, m2⟩ := S.size h₀
      rw [← e] at k2 m2
      have none : ∀ k, s k = h₀ → k ≠ f → K k := fun k k1 k2 => by_contra fun h => by
        have := (S.alone fz hY (k1.trans f1.symm) k2 h (on k k2)).1 (!h₀)
        rw [fr, dl (A k k1)] at this; linarith
      have tp : ∀ k, s k = h₀ → k ≠ f → Y k < 0 := fun k k1 k2 => by
        have := S.top k (none k k1 k2) (by rw [k1, ← e]; exact k2)
        rw [k1, ← e] at this; linarith
      rcases S.pair (none k k1 k2) (none m m1 m2) (k1.trans m1.symm) km (on k k2) (on m m2) with h | h
      · linarith [tp k k1 k2]
      · linarith [tp m m1 m2]
  · obtain ⟨f1, f2, on, all⟩ := S.above hf
    have rf := dl f2
    have yf : -(5 / 2) < y f ∧ y f ≤ -(9 / 4) := by have := (S.bd f).2; constructor <;> linarith
    have up : ∀ j, 0 ≤ y j + ρ j := fun j => by
      by_cases h : j = f
      · rw [h]; exact hf.le
      · rw [on j h]; linarith
    rcases S.kind with kd | kd
    · obtain ⟨j, hj, jf⟩ : ∃ d, ρ d ≠ 3 / 2 ∧ d ≠ f := by
        by_cases h : d₁ = f
        · exact ⟨d₂, hd₂, fun h' => d12 (h.trans h'.symm)⟩
        · exact ⟨d₁, hd₁, h⟩
      have rj := dl hj
      have ej := on j jf
      have old : z j ≠ y j := fun h => hj (kd j (calm h ej) h ej).1
      have hz : z j < -(5 / 2) := by rw [← rj, ← ej]; exact lt_of_le_of_ne (S.le j) old
      have hK := S.sent old
      have hY : Y j < 0 := by linarith [S.tgt j hK]
      have jν : j = ν (s j) := by_contra fun h => absurd (S.lev hK h (up _)) (not_le.2 hY)
      have hs : s f = s j := f1.trans (all j hj).symm
      have fK := S.lone jν (up j) hz hs jf.symm
      obtain ⟨k, k1, k2, k3⟩ := S.other (s j) f
      have kj : k ≠ j := by rw [jν]; exact k2
      have kK := S.lone jν (up j) hz k1 kj
      have ek := on k k3
      have h1 := (S.oth f j hK hs jf.symm).resolve_left fK
      have h2 := (S.oth k j hK k1 kj).resolve_left kK
      rw [rf] at h1
      rcases S.rho k with h | h <;> rw [h] at ek h2 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · obtain ⟨k, k1, k2⟩ := S.half h₀
      have rk : ρ k = 3 / 2 := by_contra fun h => by
        have := all k h
        rw [k1] at this; revert this; cases h₀ <;> simp
      have key : ∀ j, ρ j ≠ 3 / 2 → j = ν (!h₀) := fun j hj => by
        have rj := dl hj
        have h1 : z j < -(11 / 4) := by
          by_contra h
          have h2 : z j ≤ -(9 / 4) := (S.le j).trans (by
            by_cases h : j = f
            · rw [h]; exact yf.2
            · rw [on j h, rj]; norm_num)
          exact hj ((kd j k (by rw [rj, abs_le]; constructor <;> linarith) k2).trans rk)
        have hK := S.sent fun h => by have := (S.bd j).1; rw [rj, ← h] at this; linarith
        by_contra h
        have := S.lev hK (by rw [all j hj]; exact h) (up _)
        linarith [S.tgt j hK]
      exact d12 ((key d₁ hd₁).trans (key d₂ hd₂).symm)

/-- **What is true at the last step in case (2) of `LeadRest`, rank `2`.**  `some`: each half has a follower of the leaders' colour.  `sentd`: every follower of the other colour was called.  `aim`: its target is under the upper row.
`kd`: a follower of the leaders' colour with an old target.  `dive`: a follower of the other colour with a target under the lowest row.  `high`: a follower above its row. -/
structure Tight {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z : F → ℝ) (K : F → Prop) (V : Bool → ℝ) (h₀ : Bool) : Prop where
  up : -(3 / 2) ≤ V h₀
  some : ∀ h, ∃ k, s k = h ∧ ρ k = 5 / 2
  sentd : ∀ j, ¬ K j → ρ j = 5 / 2
  aim : ∀ j, ρ j = 3 / 2 → -(11 / 4) ≤ z j ∧ z j < -(3 / 2)
  kd : ∀ j, ρ j = 5 / 2 → z j ≠ y j → s j = h₀ ∧ -(11 / 4) ≤ z j ∧ ∀ i, s i = s j → ρ i = 5 / 2 → ¬ D (s j) i < D (s j) j
  dive : ∀ j, ρ j = 3 / 2 → z j < -(5 / 2) → s j = h₀ ∧ (∀ k, s k = h₀ → ρ k = 5 / 2 → z k = y k) ∧ (∃ g, ρ g = 3 / 2 ∧ y g < -(3 / 2)) ∧ ∀ k, s k = !h₀ → ρ k = 5 / 2
  high : ∀ j, 0 < y j + ρ j → (∀ k, s k = h₀ → ρ k = 5 / 2) ∧ ∀ i, ρ i = 3 / 2 → -(5 / 2) ≤ z i

/-- **The follower above its row, rank `2`.** -/
theorem tight_above (S : Facts D s ρ y z Y K ν q₀ V (5 / 2) h₀) (hf : 0 < y f + ρ f) : Tight D s ρ y z K V h₀ := by
  have dl : ∀ {j}, ρ j ≠ 5 / 2 → ρ j = 3 / 2 := fun {j} h => (S.rho j).resolve_right h
  have ld : ∀ {j}, ρ j = 3 / 2 → ρ j ≠ 5 / 2 := fun {j} h h' => by rw [h] at h'; norm_num at h'
  obtain ⟨f1, f2, on, all⟩ := S.above hf
  have rf := dl f2
  have yf := (S.bd f).2
  have v0 : -(3 / 2) ≤ V h₀ := by have := S.up f hf.ne'; rw [rf] at this; exact this
  have a0 : ∀ k, s k = h₀ → ρ k = 5 / 2 := fun k hk => by_contra fun h => by
    have := all k h
    rw [hk] at this; revert this; cases h₀ <;> simp
  have up : ∀ j, 0 ≤ y j + ρ j := fun j => by
    by_cases h : j = f
    · rw [h]; exact hf.le
    · rw [on j h]; linarith
  have n0 : ∀ {k}, s k = h₀ → k ≠ f := fun hk h => f2 (h ▸ a0 _ hk)
  -- what an old target of a follower of the leaders' colour says
  have old : ∀ j, ρ j = 5 / 2 → z j ≠ y j → ∃ k, s k = s j ∧ k ≠ f ∧ ¬ K k ∧ (∀ h, V h ≤ -ρ k) := fun j hj h => by
    have ej := S.la j hj
    have hz : z j < -(5 / 2) := by rw [← hj, ← ej]; exact lt_of_le_of_ne (S.le j) h
    have hK := S.sent h
    have hY : Y j < 0 := by linarith [S.tgt j hK]
    have jν : j = ν (s j) := by_contra fun h => absurd (S.lev hK h (up _)) (not_le.2 hY)
    obtain ⟨k, k1, k2, k3⟩ := S.other (s j) f
    have kj : k ≠ j := by rw [jν]; exact k2
    have kK := S.lone jν (up j) hz k1 kj
    exact ⟨k, k1, k3, kK, (S.alone h hY k1 kj kK (on k k3)).1⟩
  have rest0 : ∀ k, s k = h₀ → z k = y k := fun j hj => by_contra fun h => by
    obtain ⟨k, k1, -, -, k4⟩ := old j (a0 j hj) h
    have := k4 h₀
    rw [a0 k (k1.trans hj)] at this; linarith
  have non0 := calm (rest0 _ (S.own h₀)) (S.la _ (a0 _ (S.own h₀)))
  have rest : ∀ k, ρ k = 5 / 2 → z k = y k := fun j hj => by_contra fun h => by
    obtain ⟨k, k1, k2, k3, k4⟩ := old j hj h
    have h1 := k4 h₀
    have rk : ρ k ≠ 5 / 2 := fun h => by rw [h] at h1; linarith
    have ck := calm (S.call k k3) (on k k2)
    rcases S.kind with kd | kd
    · exact rk (kd k ck (S.call k k3) (on k k2)).1
    · exact rk ((kd k _ ck non0).trans (a0 _ (S.own h₀)))
  have kd := S.kind.resolve_left fun kd => S.triple kd h₀ fun k hk => ⟨a0 k hk, rest0 k hk⟩
  have far : ∀ j, ρ j = 3 / 2 → z j < -(7 / 4) := fun j hj => by
    by_contra h
    have h1 : y j ≤ -(5 / 4) := by linarith [(S.bd j).2]
    exact ld hj ((kd j _ (by rw [hj, abs_le]; constructor <;> linarith [S.le j]) non0).trans (a0 _ (S.own h₀)))
  have act : ∀ j, ρ j = 3 / 2 → K j := fun j hj => S.sent fun h => by linarith [far j hj, (S.bd j).1]
  have low : ∀ j, ρ j = 3 / 2 → -(5 / 2) ≤ z j := fun j hj => by
    by_contra h
    have h := not_le.1 h
    have hY : Y j < 0 := by linarith [S.tgt j (act j hj)]
    have jν : j = ν (s j) := by_contra fun h => absurd (S.lev (act j hj) h (up _)) (not_le.2 hY)
    obtain ⟨d₁, d₂, d12, hd₁, hd₂⟩ := S.two
    have key : ∀ d, ρ d ≠ 5 / 2 → d = j := fun d hd => by_contra fun h' => S.lone jν (up j) h ((all d hd).trans (all j (ld hj)).symm) h' (act d (dl hd))
    exact d12 ((key d₁ hd₁).trans (key d₂ hd₂).symm)
  refine ⟨v0, fun h => ?_, fun j hj => by_contra fun h => hj (act j (dl h)), fun j hj => ⟨by linarith [low j hj], by linarith [far j hj]⟩, fun j hj h => absurd (rest j hj) h, fun j hj h => absurd (low j hj) (not_le.2 h),
    fun _ _ => ⟨a0, low⟩⟩
  obtain ⟨k, k1, k2⟩ := S.half h
  exact ⟨k, k1, (kd k _ k2 non0).trans (a0 _ (S.own h₀))⟩

/-- **The follower below its row, rank `2`.** -/
theorem tight_down (S : Facts D s ρ y z Y K ν q₀ V (5 / 2) h₀) (hf : y f + ρ f < 0) : Tight D s ρ y z K V h₀ := by
  have dl : ∀ {j}, ρ j ≠ 5 / 2 → ρ j = 3 / 2 := fun {j} h => (S.rho j).resolve_right h
  have ld : ∀ {j}, ρ j = 3 / 2 → ρ j ≠ 5 / 2 := fun {j} h h' => by rw [h] at h'; norm_num at h'
  obtain ⟨f1, f2, on, cl⟩ := S.down hf
  have rf := dl f2
  have yf : -(7 / 4) ≤ y f ∧ y f < -(3 / 2) := by have := (S.bd f).1; constructor <;> linarith
  have v0 : -(3 / 2) ≤ V h₀ := by have := S.up f hf.ne; rw [rf] at this; exact this
  have hne : ∀ {h}, h ≠ h₀ → h = !h₀ := side
  have fν : ρ (ν h₀) ≠ 5 / 2 → f = ν h₀ := fun h => by_contra fun h' => lt_asymm (cl _ h (Ne.symm h')) (S.first h₀ f f1 h')
  have nf : ∀ {k}, s k = !h₀ → k ≠ f := fun hk h => by rw [h, f1] at hk; revert hk; cases h₀ <;> simp
  have on0 : ∀ {j}, j ≠ f → 0 ≤ y j + ρ j := fun h => by rw [on _ h]; linarith
  -- the nearest follower of a call under the level `0`
  have near : ∀ j, K j → Y j < 0 → j ≠ ν (s j) → ν (s j) = f ∧ s j = h₀ ∧ y f + 3 / 2 ≤ Y j := fun j hK hY hj => by
    have e : ν (s j) = f := by_contra fun h => absurd (S.lev hK hj (on0 h)) (not_le.2 hY)
    have h1 := S.near _ j hK (S.own _) (S.first _ j rfl hj)
    rw [e, rf] at h1
    exact ⟨e, by rw [← S.own (s j), e, f1], by linarith⟩
  have low : ∀ {j}, ρ j = 5 / 2 → z j ≠ y j → K j ∧ Y j < 0 ∧ z j < -(5 / 2) := fun {j} hj h => by
    have hz : z j < -(5 / 2) := by rw [← hj, ← S.la j hj]; exact lt_of_le_of_ne (S.le j) h
    exact ⟨S.sent h, by linarith [S.tgt j (S.sent h)], hz⟩
  -- the followers of the other colour on their rows have old targets
  have act : ∀ j, ρ j ≠ 5 / 2 → j ≠ f → z j ≠ y j := fun d hd hdf rest => by
    have dc := calm rest (on d hdf)
    rcases S.kind with kd | kd
    · exact hd (kd d dc rest (on d hdf)).1
    have key : ∀ j, ρ j = 5 / 2 → s j = !h₀ ∧ j = ν (s j) ∧ (∀ k, s k = s j → k ≠ j → ¬ K k) ∧ V h₀ ≤ -(3 / 2) := fun j hj => by
      have far : z j < -(11 / 4) := by
        by_contra h
        have := S.la j hj
        exact hd ((kd d j dc (by rw [hj, abs_le]; constructor <;> linarith [S.le j])).trans hj)
      have old : z j ≠ y j := fun h => by rw [h, S.la j hj, hj] at far; norm_num at far
      obtain ⟨hK, hY, hz⟩ := low hj old
      have jν : j = ν (s j) := by_contra fun h => by
        obtain ⟨-, -, h1⟩ := near j hK hY h
        linarith [S.tgt j hK]
      have jf : j ≠ f := fun h => f2 (h ▸ hj)
      have L := fun k (h1 : s k = s j) (h2 : k ≠ j) => S.lone jν (on0 jf) hz h1 h2
      obtain ⟨k, k1, k2, k3⟩ := S.other (s j) f
      have kj : k ≠ j := by rw [jν]; exact k2
      have kK := L k k1 kj
      obtain ⟨A, B⟩ := S.alone old hY k1 kj kK (on k k3)
      have rk : ρ k = 3 / 2 := dl fun h => hd ((kd d k dc (calm (S.call k kK) (on k k3))).trans h)
      rw [rk] at A B
      exact ⟨hne fun h => by rw [h] at B; linarith, jν, L, A h₀⟩
    obtain ⟨j, hj⟩ := S.pres
    have vj := (key j hj).2.2.2
    have d0 : ∀ k, s k = h₀ → ρ k ≠ 5 / 2 := fun k hk h => by
      have := (key k h).1
      rw [hk] at this; revert this; cases h₀ <;> simp
    have e := fν (d0 _ (S.own h₀))
    have none : ∀ i, z i ≠ y i → i = ν (!h₀) := fun i hi => by
      by_cases hs : s i = h₀
      · exfalso
        obtain ⟨k, k1, k2, k3⟩ := S.other h₀ i
        have kf : k ≠ f := by rw [e]; exact k2
        have := S.apart i k (hs.trans k1.symm) k3.symm hi (on k kf)
        rw [hs, dl (d0 k k1)] at this
        rcases this with h | h <;> linarith
      · have hs := hne hs
        by_contra h
        obtain ⟨q1, q2, q3, -⟩ := key j hj
        exact q3 i (hs.trans q1.symm) (fun h' => h (by rw [h', ← q1]; exact q2)) (S.sent hi)
    obtain ⟨x, x', ne, hx, hx'⟩ := S.pend
    exact ne ((none x hx).trans (none x' hx').symm)
  have aim : ∀ j, ρ j = 3 / 2 → z j < -(3 / 2) := fun j hj => by
    by_cases h : j = f
    · rw [h]; exact (S.le f).trans_lt yf.2
    · have := on j h
      rw [hj] at this; rw [← this]; exact lt_of_le_of_ne (S.le j) (act j (ld hj) h)
  -- a nearest follower on its row does not go under `-5/2`
  have firm : ∀ j, j ≠ f → j = ν (s j) → z j < -(5 / 2) → False := fun j jf jν hz => by
    have old : z j ≠ y j := fun h => by
      have := on j jf; have := S.deep j; linarith
    have hK := S.sent old
    have hY : Y j < 0 := by linarith [S.tgt j hK]
    obtain ⟨k, k1, k2, k3⟩ := S.other (s j) f
    have kj : k ≠ j := by rw [jν]; exact k2
    have kK := S.lone jν (on0 jf) hz k1 kj
    have rk : ρ k = 5 / 2 := by_contra fun h => act k h k3 (S.call k kK)
    have B := (S.alone old hY k1 kj kK (on k k3)).2
    rw [rk] at B
    by_cases hs : s j = h₀
    · rw [hs] at B; linarith
    · rw [hne hs] at B
      rcases S.far with h | ⟨-, h⟩ <;> rw [h] at B <;> linarith
  -- a call under the level `0`: the other leader is on the lowest row
  have vq : ∀ j, K j → Y j < 0 → V (!h₀) = -(5 / 2) := fun j hK hY => by
    refine S.far.resolve_right fun ⟨_, h⟩ => ?_
    rcases S.lead j hK (!h₀) with h1 | ⟨h1, h2⟩
    · linarith
    · have := on _ (nf (S.own (!h₀)))
      rw [h1] at this; linarith
  have kd : ∀ j, ρ j = 5 / 2 → z j ≠ y j → ν h₀ = f ∧ s j = h₀ ∧ -(11 / 4) ≤ z j := fun j hj h => by
    obtain ⟨hK, hY, hz⟩ := low hj h
    obtain ⟨h1, h2, h3⟩ := near j hK hY fun h' => firm j (fun h => f2 (h ▸ hj)) h' hz
    exact ⟨h2 ▸ h1, h2, by linarith [S.tgt j hK]⟩
  have rest1 : ∀ j, s j = !h₀ → ρ j = 5 / 2 → z j = y j := fun j hj hr => by_contra fun h => by
    have := (kd j hr h).2.1
    rw [hj] at this; revert this; cases h₀ <;> simp
  -- then the other half has only followers of the leaders' colour
  have quiet : ∀ j, K j → Y j < 0 → (∃ k, s k = !h₀ ∧ ρ k = 5 / 2) → ∀ i, s i = !h₀ → ρ i = 5 / 2 := fun j hK hY ⟨k, k1, k2⟩ i hi => by_contra fun h => by
    have := S.apart i k (hi.trans k1.symm) (fun e => h (e ▸ k2)) (act i h (nf hi)) (S.la k k2)
    rw [hi, vq j hK hY, k2] at this
    rcases this with h | h <;> linarith
  have half : ∀ h, ∃ k, s k = h ∧ ρ k = 5 / 2 := fun h => by
    by_contra hno
    push Not at hno
    obtain ⟨k, m, k1, m1, km, k2, m2⟩ := S.size h
    obtain ⟨i, i1, i2, i3⟩ : ∃ i, s i = h ∧ i ≠ ν h ∧ i ≠ q₀ h := by
      by_cases h' : k = q₀ h
      · exact ⟨m, m1, m2, fun h'' => km (h'.trans h''.symm)⟩
      · exact ⟨k, k1, k2, h'⟩
    have iF : i ≠ f := fun e => by
      have hs : h = h₀ := by rw [← i1, e, f1]
      subst hs
      exact i2 (e.trans (fν (hno _ (S.own _))))
    have ri := dl (hno i i1)
    have hK := S.sent (act i (hno i i1) iF)
    have w := S.wrong i hK (by rw [i1]; exact i2) (by rw [i1]; exact i3)
    have hY : Y i < 0 := by have := aim i ri; rw [ri] at w; linarith
    obtain ⟨-, hs, h3⟩ := near i hK hY (by rw [i1]; exact i2)
    have eh : h = h₀ := i1.symm.trans hs
    subst eh
    obtain ⟨j, hj⟩ := S.pres
    have sj : s j = !h := hne fun h' => hno j h' hj
    have Q := quiet i hK hY ⟨j, sj, hj⟩
    rcases S.kind with c2 | c3
    · exact S.triple c2 (!h) fun k hk => ⟨Q k hk, rest1 k hk (Q k hk)⟩
    · refine hno i i1 ((c3 i j ?_ (calm (rest1 j sj hj) (S.la j hj))).trans hj)
      have := aim i ri
      rw [ri] at w ⊢
      rw [abs_le]; constructor <;> linarith
  -- two calls under the level `0` in the half `h₀`
  have twice : ∀ i j, K i → K j → Y i < 0 → Y j < 0 → i ≠ f → j ≠ f → s i = h₀ → s j = h₀ → i = j := fun i j hi hj h1 h2 i2 j2 h3 h4 => by_contra fun ne => by
    rcases S.pair hi hj (h3.trans h4.symm) ne (on i i2) (on j j2) with h | h <;> linarith
  have fK : K f := by
    by_contra fK
    have fc : |z f + ρ f| ≤ 1 / 4 := by rw [S.call f fK, rf, abs_le]; constructor <;> linarith
    rcases S.kind with c2 | c3
    swap
    · obtain ⟨j, hj⟩ := S.pres
      refine f2 ((c3 f j fc ?_).trans hj)
      have ej := S.la j hj
      rw [hj, abs_le]
      by_cases h : z j = y j
      · rw [h, ej, hj]; norm_num
      · have := (kd j hj h).2.2
        constructor <;> linarith [S.le j]
    -- a call beside `f`, which is at rest off its row, has a level under `0`
    have lv : ∀ i, s i = h₀ → i ≠ f → z i ≠ y i → K i ∧ Y i < 0 := fun i hi iF old => by
      have hK := S.sent old
      refine ⟨hK, ?_⟩
      rcases (S.oth f i hK (f1.trans hi.symm) iF.symm).resolve_left fK with h | h <;> linarith
    have un : ∀ i, s i = h₀ → i ≠ f → z i = y i := fun i hi iF => by_contra fun old => by
      obtain ⟨hK, hY⟩ := lv i hi iF old
      have Q := quiet i hK hY (half _)
      have key : ∀ x, z x ≠ y x → x = i := fun x hx => by
        have sx : s x = h₀ := by_contra fun h => hx (rest1 x (hne h) (Q x (hne h)))
        have xf : x ≠ f := fun h => hx (by rw [h]; exact S.call f fK)
        obtain ⟨hK', hY'⟩ := lv x sx xf hx
        exact twice x i hK' hK hY' hY xf iF sx hi
      obtain ⟨x, x', ne, hx, hx'⟩ := S.pend
      exact ne ((key x hx).trans (key x' hx').symm)
    have la0 : ∀ i, s i = h₀ → i ≠ f → ρ i = 5 / 2 := fun i hi iF => by_contra fun h => act i h iF (un i hi iF)
    obtain ⟨m, m1, m2⟩ := half (!h₀)
    have mc := calm (rest1 m m1 m2) (S.la m m2)
    have two : ∀ i j, s i = h₀ → s j = h₀ → i ≠ f → j ≠ f → D h₀ i < D h₀ j → False := fun i j hi hj i2 j2 hlt => by
      have ri := la0 i hi i2
      have rj := la0 j hj j2
      obtain ⟨-, h, hm⟩ := c2 j (calm (un j hj j2) (on j j2)) (un j hj j2) (on j j2)
      by_cases e : h = h₀
      · rw [e] at hm
        exact absurd (hm i (calm (un i hi i2) (on i i2)) (ri.trans rj.symm)) (not_le.2 hlt)
      · obtain rfl := hne e
        have h1 := S.across m j (by rw [m1, hj]; cases h₀ <;> simp)
        rw [m1] at h1
        exact absurd (hm m mc (m2.trans rj.symm)) (not_le.2 h1)
    obtain ⟨i, i1, i2, i3⟩ := S.other h₀ f
    obtain ⟨j, j1, j2, j3⟩ : ∃ j, s j = h₀ ∧ j ≠ i ∧ j ≠ f := by
      by_cases h : ν h₀ = f
      · obtain ⟨j, h1, h2, h3⟩ := S.other h₀ i
        exact ⟨j, h1, h3, by rw [← h]; exact h2⟩
      · exact ⟨ν h₀, S.own h₀, i2.symm, h⟩
    rcases S.inj h₀ i j j2.symm with h | h
    · exact two i j i1 j1 i3 j3 h
    · exact two j i j1 i1 j3 i3 h
  -- targets under the lowest row
  have dive : ∀ j, ρ j = 3 / 2 → z j < -(5 / 2) → j ≠ f ∧ s j = h₀ ∧ Y j < 0 ∧ -(11 / 4) ≤ z j := fun j hj hz => by
    have old : z j ≠ y j := fun h => by have := (S.bd j).1; linarith
    have hK := S.sent old
    have hY : Y j < 0 := by linarith [S.tgt j hK]
    by_cases jν : j = ν (s j)
    · exfalso
      by_cases jf : j = f
      swap
      · exact firm j jf jν hz
      subst jf
      rw [f1] at jν
      have K1 : ∀ k, s k = h₀ → k ≠ j → K k ∧ Y k < 0 := fun k k1 k2 => by
        have kK : K k := by_contra fun h => by
          have := (S.alone old hY (k1.trans f1.symm) k2 h (on k k2)).2
          rw [f1] at this; linarith [(S.deep k).1]
        have := S.top k kK (by rw [k1, ← jν]; exact k2)
        rw [k1, ← jν] at this
        exact ⟨kK, by linarith⟩
      obtain ⟨k, m, k1, m1, km, k2, m2⟩ := S.size h₀
      rw [← jν] at k2 m2
      exact km (twice k m (K1 k k1 k2).1 (K1 m m1 m2).1 (K1 k k1 k2).2 (K1 m m1 m2).2 k2 m2 k1 m1)
    · obtain ⟨h1, h2, h3⟩ := near j hK hY jν
      exact ⟨fun h => jν (h.trans h1.symm), h2, hY, by linarith [S.tgt j hK]⟩
  refine ⟨v0, half, fun j hj => ?_, fun j hj => ⟨?_, aim j hj⟩, fun j hj h => ?_, fun j hj hz => ?_, fun j hj => ?_⟩
  · by_contra h
    by_cases jf : j = f
    · exact hj (jf ▸ fK)
    · exact act j h jf (S.call j hj)
  · by_contra h
    have h := not_le.1 h
    linarith [(dive j hj (by linarith)).2.2.2]
  · obtain ⟨h1, h2, h3⟩ := kd j hj h
    refine ⟨h2, h3, fun i hi ri hlt => ?_⟩
    obtain ⟨hK, hY, -⟩ := low hj h
    have := S.near i j hK hi hlt
    rw [S.la i ri] at this; linarith
  · obtain ⟨h1, h2, h3, -⟩ := dive j hj hz
    have hK := S.sent (j := j) fun h => by have := (S.bd j).1; linarith
    refine ⟨h2, fun k hk rk => by_contra fun h => ?_, ⟨f, rf, yf.2⟩, quiet j hK h3 (half _)⟩
    obtain ⟨kK, kY, -⟩ := low rk h
    have := twice k j kK hK kY h3 (fun h => f2 (h ▸ rk)) h1 hk h2
    rw [this, hj] at rk; norm_num at rk
  · exfalso
    have jf : j ≠ f := fun h => by rw [h] at hj; linarith
    rw [on j jf] at hj; linarith

/-- **Case (2) in numbers, rank `2`.** -/
theorem tight (S : Facts D s ρ y z Y K ν q₀ V (5 / 2) h₀) (hf : y f + ρ f ≠ 0) : Tight D s ρ y z K V h₀ :=
  (lt_or_gt_of_ne hf).elim S.tight_down S.tight_above

end Facts

/-! ## 2. The invariant of `SevenLastTrueLeft`, with two weaker clauses -/

section engine

open SevenLastManyAfter (mix_up mix_dn mix_up' mix_dn')
open SevenLastTrueLeft (Crew On Reads Op ox oy at_base Far Calm dark_ends flat_ends endEpochs final_gap final_far no_final svc_all)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_near final_off)
open SevenSeenOver (lev_gap)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLastFalls (gap_eq Views)

section static

variable {n m : ℕ} {col : Fin n → Fin m} {C : Crew col} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {A β b X ρ : ℝ} {i j k f p q u : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- `SevenLastTrueLeft.final_step` without a bound on the followers of the other colour: `C.mid` is on its row. -/
theorem strip_step (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H) (ha : a ∈ palette col)
    (hM : (x C.mid).2 = A - 5 / 2) (hI : InFinal n (palette col) (seenBy col x p a) X) : z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧
      ((x (C.third p)).2 = A - 5 / 2 → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2) := by
  obtain ⟨-, hk, hg⟩ := final_gap hx hp hI
  have X0 : X = A := by have := (hk _ C.mid_kd).2 C.mid_ne; linarith
  subst X0
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hex : ∃ f, Foll n (x f).1 ∧ gap col x X f = 0 := ⟨C.mid, (hx.inner.2 C.mid_kd.1).foll, by rw [C.gap1 C.mid_kd.2, hM]; ring⟩
  obtain ⟨z1, z2⟩ := SevenHaltSix.final_look tm C.odd hl home hT hW ha hI hex
  have F3 := C.third_kd p
  refine ⟨z1, z2 fun β q hq => ⟨_, (hx.inner.2 F3.1).foll, F3.2.trans (C.ld_col (hx.leads.1 hq).1).symm⟩, fun hk3 xp => ?_⟩
  have hin : ∀ b l, Leads x b l → ¬ Outside b (x l).1 := fun β q hq => by
    rw [home β q hq]; unfold Outside
    rw [ite_eq_right (ne_zero C.n5 C.odd hq.1), sub_self, mul_zero]; exact lt_irrefl _
  have hH : ¬ ∃ H, HomeX x H := by
    rintro ⟨H, -, -, β, q, hq, hne⟩; exact hne (home β q hq)
  obtain ⟨zt, β, b0, b1, rfl, -, hcase⟩ := SevenSeenOver.lead_go tm C.odd hl hT hH hW hin ha hI hex
  suffices h : X - 3 / 2 ≤ zt.2 by
    rw [SevenOver.part_snd]; nlinarith
  rcases hcase with ⟨-, rfl⟩ | ⟨-, -, ⟨f, hf, hF, h⟩ | ⟨-, ⟨rfl, -⟩ | ⟨h, -⟩⟩⟩
  · show X - 3 / 2 ≤ X; linarith
  · have hf' := hx.inner.1 (inner_of tm hf)
    rcases C.fo_or hf' with h0 | hkf
    · rw [h]; unfold rowOf; rw [h0.2, C.row0]
    · exfalso
      have h1 := (hk f hkf).1
      rcases hF with ⟨ho, hq⟩ | ⟨-, hq⟩
      · have e1 := (hx.own_iff hf' hp).1 ho
        have e3 : C.third f = C.third p := C.third_eq (e1.symm.trans (C.chief_of hp).symm)
        have h3 : (x f).2 = X - 5 / 2 := by
          by_cases h : f = C.third f
          · rw [h, e3]; exact hk3
          · exact (hk f hkf).2 h
        rw [C.gap1 hkf.2, h3] at hq; linarith
      · rw [C.gap1 hkf.2] at hq; linarith
  · exact xp
  · rw [h]; linarith

/-- **The band of the followers**: places.  As `SevenLastTrueLeft.Band`, but a follower of the other colour may be up to `1/4` above its row. -/
structure Strip (C : Crew col) (A : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  pd : ∀ j, C.Pd j → A - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ A - 5 / 4
  kd : ∀ k, C.Kd k → A - 11 / 4 ≤ (x k).2 ∧ (x k).2 ≤ A - 5 / 2
  far : ∀ k, C.Kd k → k ≠ C.third k → (x k).2 = A - 5 / 2

theorem Strip.mid (B : Strip C A x) : (x C.mid).2 = A - 5 / 2 := B.far _ C.mid_kd C.mid_ne

/-- In the band a good view of a leader at home is `Level` or one of a final phase. -/
theorem strip_good (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (home : ∀ β p, Leads x β p → (x p).1 = β)
    (hB : Strip C A x) (hS : Snd col x p) : SevenLastTrueLeft.Level C A x ∨ ∃ a ∈ palette col, ∃ X, InFinal n (palette col) (seenBy col x p a) X := by
  have hl : Leads x (C.bs p) p := hx.leads.2 ⟨hp, rfl⟩
  have hM := hB.mid
  have hS' := hS
  obtain ⟨a, ha, -, X, hI | hI⟩ := hS
  swap
  · exact .inr ⟨a, ha, X, hI⟩
  obtain ⟨s1, s2, s3⟩ := svc_all hx tm hp home hI
  have hX := s2 _ C.mid_kd
  rw [hM] at hX
  rcases hX with hX | hX
  · left
    subst hX
    refine ⟨fun f hf => (C.fo_or hf).elim (fun h => (s1 f h).resolve_right fun e => ?_) fun h => (s2 f h).resolve_right fun e => ?_, s3⟩
    · linarith [(hB.pd f h).1]
    · linarith [(hB.kd f h).1]
  · right
    have near : ∀ f, Foll n (x f).1 → |gap col x X f| ≤ 1 / 4 := fun f hf => by
      rcases C.fo_or (hx.inner.1 (inner_of tm hf)) with h | h
      · rw [C.gap0 h.2, (s1 f h).resolve_left fun e => by linarith [(hB.pd f h).2]]; norm_num
      · rw [C.gap1 h.2, (s2 f h).resolve_left fun e => by linarith [(hB.kd f h).2]]; norm_num
    exact SevenHaltSix.final_of_good tm home near hl hS'

theorem strip_band (hx : On C x) (tm : Team x col e) (hp : C.Ld p) (hT : Turn col x p ρ z) (home : ∀ β p, Leads x β p → (x p).1 = β) (hW : ¬ ∃ H, WaitX x H)
    (hB : Strip C A x) (hS : Snd col x p) :
    SevenLastTrueLeft.Level C A x ∨ ((∀ j, C.Pd j → A - 5 / 2 < (x j).2) ∧ z.1 = C.bs p ∧ z.2 ≤ (x p).2 ∧ ((x (C.third p)).2 = A - 5 / 2 → A - 3 / 2 ≤ (x p).2 → A - 3 / 2 ≤ z.2)) :=
  (strip_good hx tm hp home hB hS).imp_right fun ⟨_, ha, _, hI⟩ =>
    ⟨fun _ hj => not_le.1 fun h => no_final hx C.mid_kd hB.mid hj h hp hI, strip_step (A := A) hx tm hp hT home hW ha hB.mid hI⟩

end static

variable {δ H α c b b' A : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {e : Fin w.1.n ≃ Fin w.1.n} {l l' p q i j f k : Fin w.1.n} {C : Crew w.1.col} {s t u T N J : ℕ}

/-- **A follower `j` of the other colour may go under `A - 5/2`**: the leader of its half is `Far`, the nearest follower of this half with the colour of the leaders rests on `A - 5/2`, and another follower `g` of the other
colour is under `A - 3/2`.  Because of `g` no follower with the colour of the leaders reads a level. -/
def Dive (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (j : Fin w.1.n) (t : ℕ) : Prop :=
  Far C A r α c (C.chief j) t ∧ ((plc r α c t (C.third j)).2 = A - 5 / 2 ∧ (tgt r α c t (C.third j)).2 = A - 5 / 2) ∧ ∃ g, C.Pd g ∧ (plc r α c t g).2 < A - 3 / 2

/-- **The invariant**, places and targets: `SevenLastTrueLeft.Inv` with two weaker clauses.  `band`: a follower of the other colour may be up to `1/4` above its row.  `hi`: such a follower above `A - 5/2` may have a target under
this height, if it is a `Dive`. -/
structure Wide (C : Crew w.1.col) (A : ℝ) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop where
  band : Strip C A (plc r α c t)
  aim : ∀ j, C.Pd j → A - 11 / 4 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < A - 3 / 2
  hi : ∀ j, C.Pd j → A - 5 / 2 < (plc r α c t j).2 → A - 5 / 2 ≤ (tgt r α c t j).2 ∨ Dive C A r α c j t
  lo : ∀ j, C.Pd j → (plc r α c t j).2 ≤ A - 5 / 2 → (tgt r α c t j).2 ≤ A - 5 / 2
  kd : ∀ k, C.Kd k → A - 11 / 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ A - 5 / 2
  rest : ∀ k, C.Kd k → k ≠ C.third k → (tgt r α c t k).2 = A - 5 / 2
  lead : ∀ p, C.Ld p → SevenLastTrueLeft.Lead C A r α c p t
  g : ∀ p, C.Ld p → (plc r α c t (C.third p)).2 = A - 5 / 2 → (plc r α c t p).2 ≤ A - 5 / 2 ∨ Far C A r α c p t
  rr : ∀ p, C.Ld p → (plc r α c t (C.third p)).2 ≠ A - 5 / 2 → (tgt r α c t (C.third p)).2 = A - 5 / 2 → (plc r α c t p).2 ≤ A - 5 / 2
  tt : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c t f).2 < A - 5 / 2 → Far C A r α c (C.chief f) t

/-- **If the calm ends, the start is over in time.** -/
theorem Wide.stops (I : Wide C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (h : ¬ Calm C A r α c s)
    (hE : r.EpochsBetween (SevenLastManyAfter.goneEpochs J N) s T) : False := by
  have hsT := epochs_le hE
  have h' : (∃ H, HomeX (plc r α c s) H) ∨ (SevenLastTrueLeft.Level C A (plc r α c s) ∧ ∃ q, C.Ld q ∧ Snd w.1.col (plc r α c s) q) := by
    by_contra hn
    obtain ⟨h1, h2⟩ := not_or.1 hn
    exact h ⟨h1, fun q hq hS hL => h2 ⟨hL, q, hq, hS⟩⟩
  -- all followers are on `A - 5/2`
  have pl : ∀ f, C.Fo f → (plc r α c s f).2 = A - 5 / 2 := by
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have lev : ∀ f, C.Fo f → (plc r α c s f).2 = X := fun f hf => hX.1 f (O.inn s hf)
      have hX := lev _ C.mid_kd.1
      rw [I.band.mid] at hX
      intro f hf; rw [lev f hf, hX]
    · exact hL.1
  have near : ∀ p, C.Ld p → ¬ Far C A r α c p s := fun p hp hZ => by
    have Lp := I.lead p hp
    rcases h' with ⟨X, hX⟩ | ⟨hL, -⟩
    · have h1 : ∀ q, C.Ld q → ox C r α c s q ≤ 2 / 5 ∧ (plc r α c s q).2 = A - 5 / 2 + ox C r α c s q / 4 := fun q hq => by
        obtain ⟨⟨-, h1⟩, h2⟩ := hX.2.1 _ _ (O.lds s hq)
        have hk := (C.third_fo q).1
        have h3 := hX.1 _ (O.inn s hk)
        rw [pl _ hk] at h3
        rw [← h3] at h2; exact ⟨h1, h2⟩
      obtain ⟨a1, a2⟩ := h1 p hp
      have a3 := Lp.out
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · linarith
      · refine O.opn.no_wait hsT ⟨A - 12 / 5, fun b q hq => ?_, fun f hf => ?_⟩
        · obtain ⟨hq', rfl⟩ := (O.on s).leads.1 hq
          obtain ⟨b1, b2⟩ := h1 q hq'
          have e : ox C r α c s q = 2 / 5 := le_antisymm b1 (h q hq').1
          rw [e] at b2
          exact ⟨e, by rw [b2]; ring⟩
        · rw [pl f ((O.on s).inner.1 hf)]; linarith
    · have h1 := hL.2 p hp
      have h2 : ox C r α c s p = 0 := by unfold ox; rw [h1]; exact offs_base (C.bs_ne p)
      have h3 : (plc r α c s p).2 = A - 5 / 2 := by rw [h1]
      rcases hZ with ⟨h, -⟩ | h | ⟨h, -⟩ | h
      · linarith
      · linarith
      · rw [h2] at h; norm_num at h
      · have := (h p hp).1; rw [h2] at this; norm_num at this
  have ta : ∀ f, C.Fo f → (tgt r α c s f).2 = A - 5 / 2 := fun f hf => by
    have le : (tgt r α c s f).2 ≤ A - 5 / 2 := by
      exact (C.fo_or hf).elim (fun h1 => I.lo f h1 (pl f hf).le) fun h1 => (I.kd f h1).2
    exact le_antisymm le (not_lt.1 fun h1 => near _ (C.chief_ld f) (I.tt f hf (pl f hf) h1))
  exact flat_ends O hH hN hJ (fun f hf => ⟨pl f hf, ta f hf⟩) I.lead h' hE

/-- One event of a leader in the calm. -/
theorem Wide.lead_next (I : Wide C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) (hp : C.Ld p) :
    SevenLastTrueLeft.Lead C A r α c p (t + 1) ∧ ((plc r α c t p).2 ≤ A - 5 / 2 → (plc r α c (t + 1) p).2 ≤ A - 5 / 2) ∧
      (((plc r α c t (C.third p)).2 = A - 5 / 2 ∨ ∃ j, C.Pd j ∧ (plc r α c t j).2 ≤ A - 5 / 2) → Far C A r α c p t → Far C A r α c p (t + 1)) := by
  have n5 := O.opn.duo.n5
  have hx := O.on t
  have hW := O.opn.no_wait ht
  obtain ⟨hH, hL⟩ := M
  -- what a look does to a leader
  have key : ∀ q, C.Ld q → (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ox C r α c (t + 1) q = ox C r α c t q + β * (oy C r α c t q - ox C r α c t q) ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 + β * ((tgt r α c t q).2 - (plc r α c t q).2) ∧
      oy C r α c (t + 1) q = oy C r α c t q ∧ (tgt r α c (t + 1) q).2 = (tgt r α c t q).2) ∨
      ((ox C r α c (t + 1) q = ox C r α c t q ∧ (plc r α c (t + 1) q).2 = (plc r α c t q).2 ∧ min (2 / 5) (ox C r α c t q) ≤ oy C r α c (t + 1) q ∧ (tgt r α c (t + 1) q).2 ≤ (plc r α c t q).2) ∧
        ((((∀ p, C.Ld p → ox C r α c t p = 0) ∧ (((plc r α c t (C.third q)).2 = A - 5 / 2 ∨ ∃ j, C.Pd j ∧ (plc r α c t j).2 ≤ A - 5 / 2) → A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2)) ∨
          ((A - 3 / 2 ≤ (plc r α c t q).2 → A - 3 / 2 ≤ (tgt r α c (t + 1) q).2 ∨ (2 / 5 < ox C r α c t q ∧ 2 / 5 < oy C r α c (t + 1) q) ∨ ∀ p, C.Ld p → 2 / 5 ≤ ox C r α c t p) ∧
            (2 / 5 < ox C r α c t q → 2 / 5 < oy C r α c (t + 1) q ∨ (plc r α c t q).2 < A - 5 / 2))))) := fun q hq => by
    rcases O.lead_ev t hq with h | ⟨-, -, e1, e2, hT, bad⟩
    · exact .inl h
    right
    by_cases hS : Snd w.1.col (plc r α c t) q
    · obtain ⟨h1, tm⟩ := O.snd_team hS
      have h0 : ∀ p, C.Ld p → ox C r α c t p = 0 := fun p hp => le_antisymm (h1 p hp) (I.lead p hp).out
      rcases strip_band hx tm hq hT (O.home_of h0) hW I.band hS with h | ⟨nb, z1, z2, z3⟩
      · exact absurd h (hL q hq hS)
      · have y0 : oy C r α c (t + 1) q = 0 := by unfold oy; rw [z1]; exact offs_base (C.bs_ne q)
        refine ⟨⟨e1, e2, ?_, z2⟩, .inl ⟨h0, fun h => z3 (h.resolve_right fun ⟨j, hj, h⟩ => absurd (nb j hj) (not_lt.2 h))⟩⟩
        rw [y0, h0 q hq]; exact min_le_right _ _
    · obtain ⟨m1, m2⟩ := bad hH hS
      have hk := C.third_kd q
      have k3 := (I.band.kd _ hk).2
      refine ⟨⟨e1, e2, m1, m2⟩, .inr ⟨fun hi => ?_, fun hi => ?_⟩⟩
      · rcases SevenLastDown.high_look (R := A) n5 (O.lds t hq) (C.bs_ne q) hT hW hH hS (O.inn t hk.1) k3 hi with h | h | ⟨h, β, j, hne, hj, h', -⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr fun p hp => ?_)
          by_cases hpq : p = q
          · subst hpq; exact h.ge
          · obtain ⟨hj1, rfl⟩ := hx.leads.1 hj
            have e : p = j := by
              rcases O.side hp with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases O.side hq with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rcases O.side hj1 with ⟨-, h3⟩ | ⟨-, h3⟩
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
              · exact h1.trans h3.symm
              · exact absurd (by rw [h2, h3]) hne
              · exact absurd (by rw [h2, h3]) hne
              · exact h1.trans h3.symm
              · exact absurd (h1.trans h2.symm) hpq
              · exact absurd (h1.trans h2.symm) hpq
            subst e; exact h'.ge
      · rcases SevenLastDown.far_look n5 (O.lds t hq) (C.bs_ne q) hT hW hH (O.inn t hk.1) hi with h | h
        · exact .inl h
        · exact .inr (by linarith)
  have Lp := I.lead p hp
  have l1 := Lp.out
  have l2 := Lp.out'
  have l3 := Lp.aim
  have l4 := Lp.down
  have l5 := Lp.top
  refine ⟨?_, ?_, ?_⟩
  · rcases key p hp with ⟨β, b0, b1, e1, e2, e3, e4⟩ | ⟨⟨e1, e2, m1, m2⟩, -⟩
    · refine ⟨by rw [e1]; exact mix_up b0 b1 l1 l2, ?_, by rw [e2, e4]; nlinarith, by rw [e2]; exact mix_dn b0 b1 l5 (l4.trans l5)⟩
      rw [e1, e3]
      rcases min_le_iff.1 l3 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (mix_dn b0 b1 h le_rfl)
    · exact ⟨by rw [e1]; exact l1, by rw [e1]; exact m1, by rw [e2]; exact m2, by rw [e2]; exact l5⟩
  · intro h
    rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
    · rw [e2]; exact mix_dn b0 b1 h (l4.trans h)
    · rw [e2]; exact h
  · intro hcond hZ
    have two : (∀ q, C.Ld q → 2 / 5 ≤ ox C r α c t q) → ∀ q, C.Ld q → 2 / 5 ≤ ox C r α c (t + 1) q ∧ 2 / 5 ≤ oy C r α c (t + 1) q := fun h q hq => by
      have h1 := h q hq
      have h2 : 2 / 5 ≤ oy C r α c t q := by have := (I.lead q hq).aim; rwa [min_eq_left h1] at this
      rcases key q hq with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, -, m1, -⟩, -⟩
      · rw [e1, e3]; exact ⟨mix_up b0 b1 h1 h2, h2⟩
      · rw [min_eq_left h1] at m1; rw [e1]; exact ⟨h1, m1⟩
    rcases hZ with ⟨z1, z2⟩ | z1 | ⟨z1, z2⟩ | z
    · rcases key p hp with ⟨β, b0, b1, -, e2, -, e4⟩ | ⟨⟨e1, e2, -⟩, ⟨-, h⟩ | ⟨h, -⟩⟩
      · left; rw [e2, e4]; exact ⟨mix_up b0 b1 z1 z2, z2⟩
      · left; rw [e2]; exact ⟨z1, h hcond z1⟩
      · rcases h z1 with h | ⟨h, h'⟩ | h
        · left; rw [e2]; exact ⟨z1, h⟩
        · right; right; left; rw [e1]; exact ⟨h, h'⟩
        · right; right; right; exact two h
    · right; left
      rcases key p hp with ⟨β, b0, b1, -, e2, -⟩ | ⟨⟨-, e2, -⟩, -⟩
      · rw [e2]; exact mix_dn' b0 b1 z1 (l4.trans_lt z1)
      · rw [e2]; exact z1
    · rcases key p hp with ⟨β, b0, b1, e1, -, e3, -⟩ | ⟨⟨e1, e2, -⟩, ⟨h, -⟩ | ⟨-, h⟩⟩
      · right; right; left; rw [e1, e3]; exact ⟨mix_up' b0 b1 z1 z2, z2⟩
      · rw [h p hp] at z1; norm_num at z1
      · rcases h z1 with h | h
        · right; right; left; rw [e1]; exact ⟨z1, h⟩
        · right; left; rw [e2]; exact h
    · right; right; right; exact two fun q hq => (z q hq).1

/-- **The invariant lasts as long as the calm.** -/
theorem Wide.next (I : Wide C A r α c t) (O : Op C r α c e b b' l l' T) (ht : t ≤ T) (M : Calm C A r α c t) : Wide C A r α c (t + 1) := by
  have L := fun p (hp : C.Ld p) => I.lead_next O ht M hp
  have ev := fun i (hi : C.Fo i) => O.foll_ev ht hi fun p hp => (I.lead p hp).out
  have BP := I.band.pd
  have BK := I.band.kd
  have hM := I.band.mid
  -- a view is one of the level `A`, and `i` is not above `A - 5/2`
  have rd : ∀ {i v}, C.Fo i → Reads C (plc r α c t) i v → (plc r α c t i).2 ≤ A - 5 / 2 ∧ A - 11 / 4 ≤ (plc r α c t i).2 ∧ ¬ (C.Kd i ∧ i ≠ C.third i) ∧ (C.third i ≠ i → (plc r α c t (C.third i)).2 = A - 5 / 2) ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ ((v = (plc r α c t i).2 + β * (A - 11 / 4 - (plc r α c t i).2) ∧ (plc r α c t (C.chief i)).2 ≠ A - 5 / 2) ∨
        (v = (plc r α c t i).2 + β * (A - 5 / 2 - (plc r α c t i).2) ∧ (plc r α c t (C.chief i)).2 = A - 5 / 2)) := fun {i v} hi ⟨hn, Y, z1, z2, z3, z4, β, b0, b1, hv⟩ => by
    by_cases him : i = C.mid
    · subst him
      exact absurd ⟨C.mid_kd, C.mid_ne⟩ hn
    · have hY : Y = A - 3 / 2 := by have := z4 _ C.mid_kd (Ne.symm him) C.mid_ne; linarith
      subst hY
      have a := z2 i (.inr rfl)
      refine ⟨by linarith [a.2], by linarith [a.1], hn, fun h => by rw [z3 h]; ring, β, b0, b1, ?_⟩
      have e1 : A - 3 / 2 - 5 / 4 = A - 11 / 4 := by ring
      have e2 : A - 3 / 2 - 1 = A - 5 / 2 := by ring
      rw [e1, e2] at hv; exact hv
  have rd2 : ∀ {i v}, C.Fo i → Reads C (plc r α c t) i v → A - 11 / 4 ≤ v ∧ v ≤ A - 5 / 2 := fun {i v} hi h => by
    obtain ⟨a1, a2, -, h⟩ := rd hi h
    obtain ⟨-, β, b0, b1, ⟨hv, -⟩ | ⟨hv, -⟩⟩   := h <;> rw [hv]
    · exact ⟨mix_up b0 b1 a2 le_rfl, mix_dn b0 b1 a1 (by linarith)⟩
    · exact ⟨mix_up b0 b1 a2 (by linarith), mix_dn b0 b1 a1 le_rfl⟩
  -- a `Dive` lasts
  have dv : ∀ j, Dive C A r α c j t → Dive C A r α c j (t + 1) := fun j ⟨d1, ⟨d2, d3⟩, g, hg, d4⟩ => by
    have k3 := C.third_kd j
    refine ⟨(L _ (C.chief_ld j)).2.2 (.inl (by rw [C.third_eq (C.chief_of (C.chief_ld j))]; exact d2)) d1, ?_, g, hg, ?_⟩
    · rcases ev _ k3.1 with ⟨β, -, -, e1, e2⟩ | ⟨-, e1, e2 | ⟨⟨hn, Y, z1, -, -, z4, -⟩, -⟩⟩
      · rw [e1, e2, d2, d3]; exact ⟨by ring, rfl⟩
      · rw [e1, e2]; exact ⟨d2, d2⟩
      · exfalso
        have h1 := z1 g hg (C.not_both hg k3)
        by_cases him : C.third j = C.mid
        · rw [him] at hn; exact hn ⟨C.mid_kd, C.mid_ne⟩
        · have h2 := z4 _ C.mid_kd (Ne.symm him) C.mid_ne
          linarith
    · rcases ev g hg.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · rw [e1]; exact mix_dn' b0 b1 d4 (I.aim g hg).2
      · rw [e1]; exact d4
  -- the followers of the other colour
  have P : ∀ j, C.Pd j → (A - 11 / 4 ≤ (plc r α c (t + 1) j).2 ∧ (plc r α c (t + 1) j).2 ≤ A - 5 / 4) ∧ (A - 11 / 4 ≤ (tgt r α c (t + 1) j).2 ∧ (tgt r α c (t + 1) j).2 < A - 3 / 2) ∧
      (A - 5 / 2 < (plc r α c (t + 1) j).2 → A - 5 / 2 ≤ (tgt r α c (t + 1) j).2 ∨ Dive C A r α c j (t + 1)) ∧ ((plc r α c (t + 1) j).2 ≤ A - 5 / 2 → (tgt r α c (t + 1) j).2 ≤ A - 5 / 2) := fun j hj => by
    obtain ⟨a1, a2⟩ := BP j hj
    obtain ⟨a3, a4⟩ := I.aim j hj
    have h1 := I.hi j hj
    have h2 := I.lo j hj
    rcases ev j hj.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e1, e2]
      refine ⟨⟨mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 (by linarith)⟩, ⟨a3, a4⟩, fun h => ?_, fun h => ?_⟩
      · rcases le_or_gt (plc r α c t j).2 (A - 5 / 2) with h4 | h4
        · exact absurd h (not_lt.2 (mix_dn b0 b1 h4 (h2 h4)))
        · exact (h1 h4).imp_right (dv j)
      · by_contra h3
        have h3 := not_le.1 h3
        rcases le_or_gt (plc r α c t j).2 (A - 5 / 2) with h4 | h4
        · exact absurd (h2 h4) (not_le.2 h3)
        · exact absurd h (not_le.2 (mix_up' b0 b1 h4 h3))
    · rw [e1, e2]; rw [e] at a4; exact ⟨⟨a1, a2⟩, ⟨a1, a4⟩, fun h => .inl h.le, id⟩
    · have a5 := (rd hj.1 h).1
      obtain ⟨a6, a7⟩ := rd2 hj.1 h
      rw [e1]
      exact ⟨⟨a1, a2⟩, ⟨a6, by linarith⟩, fun h => absurd h (not_lt.2 a5), fun _ => a7⟩
  -- the others
  have far' : ∀ k, C.Kd k → k ≠ C.third k → (plc r α c (t + 1) k).2 = A - 5 / 2 ∧ (tgt r α c (t + 1) k).2 = A - 5 / 2 := fun k hk hne => by
    have a1 := I.band.far k hk hne
    have a2 := I.rest k hk hne
    rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e1, e2, a1, a2]; exact ⟨by ring, rfl⟩
    · rw [e1, e2]; exact ⟨a1, a1⟩
    · exact absurd ⟨hk, hne⟩ h.1
  have K : ∀ k, C.Kd k → (A - 11 / 4 ≤ (plc r α c (t + 1) k).2 ∧ (plc r α c (t + 1) k).2 ≤ A - 5 / 2) ∧ A - 11 / 4 ≤ (tgt r α c (t + 1) k).2 ∧ (tgt r α c (t + 1) k).2 ≤ A - 5 / 2 := fun k hk => by
    by_cases hne : k = C.third k
    · obtain ⟨a1, a2⟩ := BK k hk
      obtain ⟨a3, a4⟩ := I.kd k hk
      rcases ev k hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨h, -⟩⟩
      · rw [e1, e2]; exact ⟨⟨mix_up b0 b1 a1 a3, mix_dn b0 b1 a2 a4⟩, a3, a4⟩
      · rw [e1, e2]; exact ⟨⟨a1, a2⟩, a1, a2⟩
      · rw [e1]; exact ⟨⟨a1, a2⟩, rd2 hk.1 h⟩
    · obtain ⟨h1, h2⟩ := far' k hk hne
      rw [h1, h2]; constructor <;> constructor <;> linarith
  -- a follower that goes on from `A - 5/2`
  have on : ∀ f, C.Fo f → (plc r α c t f).2 = A - 5 / 2 → (tgt r α c (t + 1) f).2 < A - 5 / 2 → Reads C (plc r α c t) f (tgt r α c (t + 1) f).2 →
      Far C A r α c (C.chief f) t ∧ (plc r α c t (C.third f)).2 = A - 5 / 2 := fun f hf hx hlt h => by
    obtain ⟨-, -, -, z3, β, b0, b1, hv⟩ := rd hf h
    have k3 : (plc r α c t (C.third f)).2 = A - 5 / 2 := by
      by_cases h : C.third f = f
      · rw [h]; exact hx
      · exact z3 h
    refine ⟨?_, k3⟩
    have ne : (plc r α c t (C.chief f)).2 ≠ A - 5 / 2 := by
      rcases hv with ⟨-, h⟩ | ⟨hv, -⟩
      · exact h
      · exfalso
        have : (tgt r α c (t + 1) f).2 = A - 5 / 2 := by rw [hv, hx]; ring
        exact absurd this hlt.ne
    have := I.g _ (C.chief_ld f) (by rw [C.third_eq (C.chief_of (C.chief_ld f))]; exact k3)
    exact this.elim (fun h => .inr (.inl (lt_of_le_of_ne h ne))) id
  refine ⟨⟨fun j hj => (P j hj).1, fun k hk => (K k hk).1, fun k hk h => (far' k hk h).1⟩, fun j hj => (P j hj).2.1, fun j hj => (P j hj).2.2.1, fun j hj => (P j hj).2.2.2, fun k hk => (K k hk).2,
    fun k hk h => (far' k hk h).2, fun p hp => (L p hp).1, fun p hp hx => ?_, fun p hp hx hy => ?_, fun f hf hx hy => ?_⟩
  · obtain ⟨-, l2, l3⟩ := L p hp
    have hk := C.third_kd p
    have a2 := (I.kd _ hk).2
    have a4 := (BK _ hk).2
    by_cases h : (plc r α c t (C.third p)).2 = A - 5 / 2
    · exact (I.g p hp h).imp l2 (l3 (.inl h))
    · left
      apply l2
      refine I.rr p hp h ?_
      rcases ev _ hk.1 with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
      · by_contra h'
        have := mix_dn' b0 b1 (lt_of_le_of_ne a4 h) (lt_of_le_of_ne a2 h')
        rw [← e1, hx] at this; exact lt_irrefl _ this
      · rw [e1] at hx; exact absurd hx h
  · have l2 := (L p hp).2.1
    apply l2
    have hk := C.third_kd p
    have a4 := (BK _ hk).2
    rcases ev _ hk.1 with ⟨β, b0, b1, e1, e2⟩ | ⟨-, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      refine I.rr p hp (fun h => hx ?_) hy
      rw [e1, h, hy]; ring
    · rw [e1] at hx; rw [e2] at hy; exact absurd hy hx
    · rw [e1] at hx
      have lt := lt_of_le_of_ne a4 hx
      obtain ⟨-, -, -, -, β, b0, b1, hv⟩ := rd hk.1 h
      rw [C.third_chief, C.chief_of hp] at hv
      rcases hv with ⟨hv, -⟩ | ⟨-, e⟩
      · rw [hv] at hy
        have := mix_dn' b0 b1 lt (show A - 11 / 4 < A - 5 / 2 by linarith)
        rw [hy] at this; exact absurd this (lt_irrefl _)
      · exact e.le
  · have l3 := (L _ (C.chief_ld f)).2.2
    rw [C.third_eq (C.chief_of (C.chief_ld f))] at l3
    rcases ev f hf with ⟨β, b0, b1, e1, e2⟩ | ⟨e, e1, e2 | ⟨h, -⟩⟩
    · rw [e2] at hy
      by_cases deep : A - 5 / 2 < (plc r α c t f).2
      · rcases C.fo_or hf with h1 | h1
        · exact (dv f ((I.hi f h1 deep).resolve_left (not_le.2 hy))).1
        · exact absurd (BK f h1).2 (not_le.2 deep)
      have le := not_lt.1 deep
      have hx' : (plc r α c t f).2 = A - 5 / 2 := by
        by_contra h
        have := mix_dn' b0 b1 (lt_of_le_of_ne le h) hy
        rw [← e1, hx] at this; exact lt_irrefl _ this
      refine l3 ?_ (I.tt f hf hx' hy)
      rcases C.fo_or hf with h1 | h1
      · exact .inr ⟨f, h1, le⟩
      · left
        by_cases h : f = C.third f
        · rw [← h]; exact hx'
        · exact absurd (I.rest f h1 h) hy.ne
    · rw [e1] at hx; rw [e2, hx] at hy; exact absurd hy (lt_irrefl _)
    · rw [e1] at hx
      obtain ⟨h1, h2⟩ := on f hf hx hy h
      exact l3 (.inl h2) h1

/-- **From the invariant the start is over in time**, every scheduler. -/
theorem Wide.ends (I : Wide C A r α c s) (O : Op C r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (hE : r.EpochsBetween (endEpochs J N) s T) : False := by
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  obtain ⟨T', hE1, hE2⟩ := epochs_add _ hE
  have h1 := epochs_le hE1
  have h2 := epochs_le hE2
  have hs : s ≤ u' := E.1
  by_cases calm : ∀ τ, s ≤ τ → τ ≤ T' → Calm C A r α c τ
  swap
  · push Not at calm
    obtain ⟨τ, a, b, hc⟩ := calm
    have hex : ∃ τ, s ≤ τ ∧ τ ≤ T' ∧ ¬ Calm C A r α c τ := ⟨τ, a, b, hc⟩
    obtain ⟨a, b, hc⟩ := Nat.find_spec hex
    have inv : ∀ τ, s ≤ τ → τ ≤ Nat.find hex → Wide C A r α c τ := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => exact fun _ => I
      | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (not_not.1 fun h' => Nat.find_min hex (m := τ) (by omega) ⟨hτ, by omega, h'⟩)
    exact (inv _ a le_rfl).stops O hH hN hJ hc (epochs_earlier b hE2)
  have inv : ∀ τ, s ≤ τ → τ ≤ T' → Wide C A r α c τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => I
    | succ τ hτ ih => exact fun h => (ih (by omega)).next O (by omega) (calm τ hτ (by omega))
  have under : ∀ j, C.Pd j → ∀ τ, u ≤ τ → τ ≤ T' → (plc r α c τ j).2 < A - 3 / 2 := fun j hj => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look O.opn.duo E j
    have key : ∀ τ, v ≤ τ → τ ≤ T' → (plc r α c τ j).2 < A - 3 / 2 := by
      intro τ hτ
      induction τ, hτ using Nat.le_induction with
      | base => intro _; rw [v3]; exact (I.aim j hj).2
      | succ τ hτ ih =>
        intro h
        have h3 := ih (by omega)
        have I' := inv τ (by omega) (by omega)
        rcases O.foll_ev (t := τ) (by omega) hj.1 fun p hp => (I'.lead p hp).out with ⟨β, b0, b1, e1, -⟩ | ⟨-, e1, -⟩
        · rw [e1]; exact mix_dn' b0 b1 h3 (I'.aim j hj).2
        · rw [e1]; exact h3
    exact fun τ a b => key τ (by omega) b
  have hl : C.Ld l := ((O.on 0).leads.1 (O.opn.duo.lead 0)).1
  refine dark_ends (s := u) (u := T') (k := C.mid) (F := A - 15 / 4) (y := A - 5 / 2) O hH hN hJ hl C.mid_kd.1 ⟨fun τ a b => (calm τ (by omega) b).1, fun τ a b hS => ?_, fun τ a b i hi => ?_, fun τ a b => ?_⟩ h2 ?_ hE1
  · have I' := inv τ (by omega) b
    obtain ⟨h0, tm⟩ := O.snd_team hS
    have h0 : ∀ p, C.Ld p → ox C r α c τ p = 0 := fun p hp => le_antisymm (h0 p hp) (I'.lead p hp).out
    rcases strip_good (O.on τ) tm hl (O.home_of h0) I'.band hS with h | ⟨a', -, X, hI⟩
    · exact (calm τ (by omega) b).2 l hl hS h
    · have hX := ((final_gap (O.on τ) hl hI).2.1 _ C.mid_kd).2 C.mid_ne
      rw [I'.band.mid] at hX
      obtain ⟨v, hv, h3⟩ := final_far (O.on τ) hl hI
      linarith [under v hv τ a b]
  · have I' := inv τ (by omega) b
    rcases C.fo_or ((O.on τ).inner.1 hi) with h | h
    · linarith [(I'.band.pd i h).1]
    · linarith [(I'.band.kd i h).1]
  · have I' := inv τ (by omega) b
    exact ⟨I'.band.mid, I'.rest _ C.mid_kd C.mid_ne⟩
  · have L := (inv u (by omega) h1).lead l hl
    have := L.top
    have := L.down
    have := hH.1
    constructor <;> linarith

end engine

/-! ## 3. The state at the last step, from the run -/

section run

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base half_pos)
open SevenSeenInside (seenBy final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le AllSink)
open SevenLooseHalt (inner_of ne_of)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of)
open SevenLastManyLeader (Sent Twin levels closest_one)
open SevenLastTrueLeft (keep_half endEpochs_le)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastStepLeft (Mono)
open SevenLastLeadBad (Shut Wait LeadRest leadEpochs)
open SevenLastLeadRest (call_foll call_far call_near lt_of_rank stop_apart LeadLess BareLess CallWait CallShut lessEpochs)

/-- For even `n` the distances to the two bases have the sum `n - 1`. -/
theorem bases_sum {n : ℕ} {β β' u : ℝ} (ho : ¬ Odd n) (hb : Base n β) (hb' : Base n β') (ne : β ≠ β') (hu : |u| ≤ half n) : |u - β| + |u - β'| = 2 * half n := by
  have bb := SevenLastHomeWide.bases ho hb hb' ne
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  rcases (base_even ho).1 hb' with h | h
  · have h' : β = -half n := by linarith
    rw [h, h', abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · have h' : β = half n := by linarith
    rw [h, h', abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- A robot of the half of the base `β` is closer to `β` than one of the other half. -/
theorem own_closer {n : ℕ} {β u v : ℝ} (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n β) (hu : |u| ≤ half n) (hv : |v| ≤ half n) (h : Own β u) (h' : ¬ Own β v) : |u - β| < |v - β| := by
  have p := half_pos hn
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  unfold Own at h h'
  have h' := not_le.1 h'
  rcases (base_even ho).1 hb with e | e <;> rw [e] at h h' ⊢
  · have a1 : 0 ≤ u := nonneg_of_mul_nonneg_left h p
    have a2 : v < 0 := by by_contra h1; exact absurd (mul_nonneg (not_lt.1 h1) p.le) (not_le.2 h')
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · have a1 : u ≤ 0 := by by_contra h1; nlinarith [not_le.1 h1]
    have a2 : 0 < v := by by_contra h1; nlinarith [not_lt.1 h1]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u T N J : ℕ} {H R X : ℝ} {a a' : Fin w.1.m}

/-- **The kinds (2) and (3) of `LeadBad`** for the level `X`: every follower outside `offRows` that rests on its row is `First` beside `offRows`; or the followers outside `offRows` have one colour. -/
def Kinds (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (t : ℕ) : Prop :=
  (∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
    ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t)

/-- **The state at the last step in case (2)**: `a` is the colour of both leaders and has rank `2`.  As `SevenLastLeadRest.CallPose`, but a follower of the other colour may be up to `1/4` above its row (`mu`), it may rest under
its row, and it may have a target up to `1/4` under the lowest row (`dive`); in the last case, and if one is above its row, some half has two followers of the colour `a` (`many`). -/
structure LessPose (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  rank : rk (palette w.1.col) a = 2
  mem : a ∈ palette w.1.col
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a
  some : ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a
  la : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a → (plc r α c t k).2 = X - 5 / 2 ∧ X - 11 / 4 ≤ (tgt r α c t k).2 ∧ (tgt r α c t k).2 ≤ X - 5 / 2
  one : ∀ β p k, Leads (plc r α c t) β p → Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k = a → (tgt r α c t k).2 ≠ X - 5 / 2 →
    X - 3 / 2 ≤ (plc r α c t p).2 ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → Own β (plc r α c t i).1 → w.1.col i = a → ¬ |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|
  mu : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → X - 7 / 4 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ X - 5 / 4 ∧ X - 11 / 4 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < X - 3 / 2 ∧
    (tgt r α c t j).2 ≤ (plc r α c t j).2
  dive : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → (tgt r α c t j).2 < X - 5 / 2 → ∃ β p, Leads (plc r α c t) β p ∧ Own β (plc r α c t j).1 ∧ X - 3 / 2 ≤ (plc r α c t p).2 ∧
    (∀ k, Inner w.1.n (plc r α c t k).1 → Own β (plc r α c t k).1 → w.1.col k = a → (tgt r α c t k).2 = X - 5 / 2) ∧ ∃ g, Inner w.1.n (plc r α c t g).1 ∧ w.1.col g ≠ a ∧ (plc r α c t g).2 < X - 3 / 2
  many : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → ((tgt r α c t j).2 < X - 5 / 2 ∨ X - 3 / 2 < (plc r α c t j).2) → ∃ β i k, Base w.1.n β ∧ i ≠ k ∧
    (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧ Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ X ∧ ((plc r α c t p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t p).2)
  keep : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c t p).2)

set_option maxHeartbeats 1600000 in
/-- **From the run to `Facts`**, at the first last step `t` after a rest at `s₀`: both leaders have the colour `a`, the leader `p` takes some colour `a'` for its own and has a final view of the level `X`, a follower of the other
colour is off its row, and one of the kinds (2), (3) holds. -/
theorem facts_of_off (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X)
    (ap : ∀ R, (∀ i, Inner w.1.n (plc r α c t i).1 → R + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i) → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β →
      tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = R → (plc r α c t p).2 < R ∨ R + 3 / 4 < (plc r α c t p).2)
    (two : TwoPending r α c t) (halves : (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ ∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) (kind : Kinds r α c X t)
    (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (hg : Inner w.1.n (plc r α c t g).1) (hga : w.1.col g = a) (off : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) :
    ∃ (h₀ : Bool) (sd : {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1} → Bool) (K : {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1} → Prop) (Y : {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1} → ℝ)
      (μ q₀ : Bool → {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1}), Facts (fun h j => |(plc r α c t j.1).1 - cond h b' b|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => (plc r α c t j.1).2 - X)
        (fun j => (tgt r α c t j.1).2 - X) Y K μ q₀ (fun h => (plc r α c t (cond h l' l)).2 - X) (rk (palette w.1.col) a + 1 / 2) h₀ ∧ (∀ j h, sd j = h ↔ Own (cond h b' b) (plc r α c t j.1).1) ∧
        (plc r α c t (cond h₀ l' l)).2 ≤ X ∧ ((∀ k, ¬ K k → (plc r α c t k.1).2 ≤ X - 5 / 2) → ∀ h, (tgt r α c t (cond h l' l)).2 ≤ (plc r α c t (cond h l' l)).2 ∧
          (X - 3 / 2 ≤ (plc r α c t (cond h l' l)).2 → X - 3 / 2 ≤ (tgt r α c t (cond h l' l)).2)) := by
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
  obtain ⟨i₁, hi₁, ci₁, gi₁⟩ := off
  have offs' : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j ≠ 0 → _ := fun j hj h0 => call_foll tm hp hI hld hi₁.foll ci₁ gi₁ hj.foll h0
  have on : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = a → gap w.1.col (plc r α c t) X j = 0 := fun j hj hc => by_contra fun h => (offs' j hj h).1 hc
  have near : ∀ j, Inner w.1.n (plc r α c t j).1 → |gap w.1.col (plc r α c t) X j| ≤ 1 / 4 := fun j hj => by
    have := SevenSeenInside.final_near hI hj (ne_of tm hj.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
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
  have hreach : ∀ {ρ : ℝ}, 3 / 2 ≤ ρ → ∀ i, Inner w.1.n (plc r α c t i).1 → X - ρ + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i := fun {ρ} hρ i hi => by
    have h1 := (abs_le.1 (near i hi)).1
    unfold gap rowOf row at h1
    unfold below; linarith
  -- the colour that `p` takes for its own
  have ha' : ∀ j, Inner w.1.n (plc r α c t j).1 → gap w.1.col (plc r α c t) X j ≠ 0 → w.1.col j = a' := fun j hj h0 => by
    obtain ⟨β', q, hq, hc, -⟩ := final_off hI hj (ne_of tm hj.foll hp) (SevenHaltSix.lev_ne h0)
    by_cases hqp : q = p
    · rw [ite_eq_left hqp] at hc; exact hc.symm
    · rw [ite_eq_right hqp] at hc; exact absurd (hc.symm.trans (hld _ _ hq)) (offs' j hj h0).1
  obtain ⟨h₀, rfl, rfl⟩ := hL' hp
  have hopp : ld (!h₀) ≠ ld h₀ := fun h => bne (h := !h₀) (h' := h₀) (by cases h₀ <;> decide) (by
    have h1 := home _ _ (hL (!h₀))
    rw [h, home _ _ (hL h₀)] at h1; exact h1.symm)
  have vfar := call_far tm hp hI hld hi₁.foll ci₁ gi₁ hg.foll hga (hL (!h₀)) hopp (home _ _ (hL _))
  have vnear := fun j hj h0 => call_near tm hp hI (Inner.foll (u := (plc r α c t j).1) hj) (ha' j hj h0) (home _ _ hp)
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
  let qq : Bool → Fin w.1.n := fun h => cond h q₂ q₁
  let L : Bool → Fin w.1.n → ℝ → Prop := fun h f Y => (∀ q ∈ halfOf (plc r α c s₀) (bs h), far (plc r α c s₀) (bs h) q < far (plc r α c s₀) (bs h) f → (plc r α c t q).2 ≤ Y - below w.1.col q) ∧
    Y - 5 / 2 ≤ (tgt r α c t f).2 ∧ (∀ h', (plc r α c t (ld h')).2 ≤ Y ∨ Twin r α c (bs h') (nu h') s₀ t Y) ∧
    (∀ q ∈ halfOf (plc r α c s₀) (bs h), q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q) ∧
    (f ≠ nu h → Y ≤ (tgt r α c t (nu h)).2 + 5 / 2) ∧ (f ≠ nu h → f ≠ qq h → Y - below w.1.col f ≤ (tgt r α c t f).2)
  have hY : ∀ j : G, ∃ Y, Sent r α c s₀ t j.1 → L (sd j) j.1 Y := fun j => by
    by_cases h : Sent r α c s₀ t j.1
    · have h1 := hH (j := j) rfl
      cases h2 : sd j <;> rw [h2] at h1
      · obtain ⟨Y, hl⟩ := lv j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead', hl.lead], hl.oth, fun h3 => hl.top h3, fun h3 h4 => hl.wrong h3 h4⟩⟩
      · obtain ⟨Y, hl⟩ := lv' j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead, hl.lead'], hl.oth, fun h3 => hl.top h3, fun h3 h4 => hl.wrong h3 h4⟩⟩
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
  have still' : ∀ j, Inner w.1.n (plc r α c t j).1 → (tgt r α c t j).2 = (plc r α c t j).2 → tgt r α c t j = plc r α c t j := fun j hj h => by_contra fun old => SevenLastManyTrue.height_ne D hj old h
  have e1 : ∀ j, (tgt r α c t j).2 - X + (rk (palette w.1.col) (w.1.col j) + 1 / 2) = (tgt r α c t j).2 - rowOf w.1.col X j := fun j => by unfold rowOf row; ring
  have non : ∀ j, Inner w.1.n (plc r α c t j).1 → (j ∉ offRows r α c X t ↔ |(tgt r α c t j).2 - X + (rk (palette w.1.col) (w.1.col j) + 1 / 2)| ≤ 1 / 4) := fun j hj => by
    rw [mem_off, e1]
    exact ⟨fun h => not_lt.1 fun h' => h ⟨hj, h'⟩, fun h h' => absurd h'.2 (not_lt.2 h)⟩
  have side0 : ∀ (j : G) h, sd j ≠ h → ¬ Own (bs h) (plc r α c t j.1).1 := fun j h h1 h2 => h1 ((hs j h).2 h2)
  have ab : ∀ j : G, |(plc r α c t j.1).1| ≤ half w.1.n := fun j => onCol_abs (tm.onCol j.2.foll)
  have marks : Facts (F := G) (fun h j => |(plc r α c t j.1).1 - bs h|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => (plc r α c t j.1).2 - X) (fun j => (tgt r α c t j.1).2 - X)
      (fun j => Y j - X) (fun j => Sent r α c s₀ t j.1) nG (fun h => if hh : Inner w.1.n (plc r α c t (qq h)).1 then ⟨qq h, hh⟩ else nG h) (fun h => (plc r α c t (ld h)).2 - X) (rk (palette w.1.col) a + 1 / 2) h₀ := by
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
    case flip =>
      intro h i j h1
      have s1 := bases_sum ho (hB h) (hB (!h)) (bne (by cases h <;> decide)) (ab i)
      have s2 := bases_sum ho (hB h) (hB (!h)) (bne (by cases h <;> decide)) (ab j)
      linarith
    case across =>
      intro i j h1
      exact own_closer D.n5 ho (hB _) (ab i) (ab j) ((hs i _).1 rfl) (side0 j _ (Ne.symm h1))
    case la =>
      intro j hj
      have h1 := on j.1 j.2 ((hcol (mp _) ma).1 hj)
      rw [← e0] at h1; linarith
    case bd =>
      intro j
      rw [e0]
      exact abs_le.1 (near j.1 j.2)
    case low =>
      intro j hj
      rw [e0] at hj
      obtain ⟨-, h2, h3⟩ := offs' j.1 j.2 hj.ne
      refine ⟨(hs j h₀).2 ?_, fun i hi => h3 i.1 i.2.foll ((hcol (mp _) (mp _)).1 hi)⟩
      rcases h2 with h2 | h2
      · exact h2.2
      · exact absurd h2.1 (not_lt.2 hj.le)
    case high =>
      intro j hj
      rw [e0] at hj
      obtain ⟨-, h2, h3⟩ := offs' j.1 j.2 hj.ne'
      refine ⟨Facts.side fun h => ?_, fun i hi => h3 i.1 i.2.foll ((hcol (mp _) (mp _)).1 hi)⟩
      rcases h2 with h2 | h2
      · exact absurd h2.1 (not_lt.2 hj.le)
      · exact h2.2 ((hs j h₀).1 h)
    case two =>
      obtain ⟨i, j, h1, ⟨h2, h3⟩, h4, h5⟩ := mu2
      exact ⟨⟨i, h2⟩, ⟨j, h4⟩, fun h => h1 (congrArg Subtype.val h), fun h => h3 ((hcol (mp _) ma).1 h), fun h => h5 ((hcol (mp _) ma).1 h)⟩
    case pres => exact ⟨⟨g, hg⟩, by simp only [hga]⟩
    case wrong =>
      intro j hj h1 h2
      have h3 := (hY j hj).2.2.2.2.2 (ne1 h1) fun h => h2 (by
        have hq : Inner w.1.n (plc r α c t (qq (sd j))).1 := by rw [← h]; exact j.2
        rw [dite_eq_left hq]; exact Subtype.ext h)
      rw [hbel] at h3; linarith
    case pend =>
      obtain ⟨i, j, h1, h2, h3, h4, h5⟩ := two
      exact ⟨⟨i, h2⟩, ⟨j, h3⟩, fun h => h1 (congrArg Subtype.val h), fun h => h4 (still' i h2 (sub_left_injective h)), fun h => h5 (still' j h3 (sub_left_injective h))⟩
    case half =>
      intro h
      obtain ⟨k, h1, h2⟩ : ∃ k ∈ halfOf (plc r α c t) (bs h), k ∉ offRows r α c X t := by cases h; exacts [halves.1, halves.2]
      obtain ⟨h1, h3⟩ := mem_half.1 h1
      exact ⟨⟨k, inn h1⟩, (hs _ h).2 h3, (non k (inn h1)).1 h2⟩
    case kind =>
      refine kind.imp (fun K k h1 h2 h3 => ?_) fun K i j h1 h2 => ?_
      · obtain ⟨β, p', hp', hc, hm⟩ := K k.1 ((non _ k.2).2 h1) k.2 (still' _ k.2 (sub_left_injective h2)) (by rw [← e0, h3]; ring)
        obtain ⟨h, rfl, rfl⟩ := hL' hp'
        refine ⟨(hcol (mp _) ma).2 (hc.symm.trans (hld _ _ hp')), h, fun i h4 h5 => hm i.1 ((non _ i.2).2 h4) i.2.foll ((hcol (mp _) (mp _)).1 h5)⟩
      · exact (hcol (mp _) (mp _)).2 (by_contra fun h => K ⟨i.1, j.1, ⟨(non _ i.2).2 h1, i.2⟩, ⟨(non _ j.2).2 h2, j.2⟩, h⟩)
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
      intro j h0
      rw [e0] at h0
      have h2 := (vnear j.1 j.2 h0).1
      rw [← ha' j.1 j.2 h0] at h2
      unfold row at h2; linarith
    case apart =>
      intro i j h1 h2 h3 h4
      have e : (plc r α c t j.1).2 = X - ((rk (palette w.1.col) (w.1.col j.1) : ℝ) + 1 / 2) := by linarith
      have hj := (hs j (sd i)).1 h1.symm
      have h6 : (3 : ℝ) / 2 ≤ (rk (palette w.1.col) (w.1.col j.1) : ℝ) + 1 / 2 := by rcases hr (mp j.1) with h | h <;> rw [h]; norm_num
      rcases ap _ (hreach h6) (bs (sd i)) (ld (sd i)) i.1 j.1 (hL _) (mem_half.2 ⟨i.2.foll, (hs i _).1 rfl⟩) (fun h => h3 (by rw [h])) (mem_half.2 ⟨j.2.foll, hj⟩) (ne1 h2).symm e with h5 | h5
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
      rcases (hY j hj).2.2.1 h with h1 | ⟨h1, h2, -⟩
      · left; linarith
      · exact .inr ⟨by simp only [nG]; rw [h1]; norm_num, by show _; linarith⟩
    case oth =>
      intro i j hj hij h1
      rcases (hY j hj).2.2.2.1 i.1 (hH hij) (ne1 h1) with h2 | h2 | h2
      · exact .inl h2
      · right; left; linarith
      · right; right; rw [hbel] at h2; linarith
    case top =>
      intro j hj h1
      have h3 := (hY j hj).2.2.2.2.1 (ne1 h1)
      simp only [nG]; linarith
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v h1 h2 q hq => D.inner v (hin hq)
  refine ⟨h₀, sd, _, _, _, _, marks, hs, (vnear _ hi₁ gi₁).2, fun un h => ?_⟩
  have un : ∀ h, ∀ k ∈ halfOf (plc r α c s₀) (bs h), ¬ Sent r α c s₀ t k → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 ≤ X - 5 / 2 := fun h k hk hs => ⟨rest ⟨k, hin hk⟩ hs, un ⟨k, hin hk⟩ hs⟩
  obtain ⟨h1, h2⟩ := home₂ _ _ (hL h)
  have h3 := un h
  cases h
  · exact keep_half O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn h1 h2 h3
  · exact keep_half O n8 card tT st S S' JK still hinn h1 h2 h3

set_option maxHeartbeats 1600000 in
/-- **From the run to `LessPose`**, at the first last step `t` after a rest at `s₀`: both leaders have the colour `a`, the leader `p` takes some colour `a'` for its own and has a final view of the level `X`, a follower of the
other colour is off its row, and one of the kinds (2), (3) holds.  If `a` has rank `1`, there is no such run. -/
theorem pose_of_off (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : AllSink r α c t) (hp : Leads (plc r α c t) β p) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X)
    (ap : ∀ R, (∀ i, Inner w.1.n (plc r α c t i).1 → R + 5 / 4 ≤ (plc r α c t i).2 + below w.1.col i) → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β →
      tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = R → (plc r α c t p).2 < R ∨ R + 3 / 4 < (plc r α c t p).2)
    (two : TwoPending r α c t) (halves : (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ ∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) (kind : Kinds r α c X t)
    (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (hg : Inner w.1.n (plc r α c t g).1) (hga : w.1.col g = a) (off : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0) :
    LessPose r α c a X t := by
  obtain ⟨h₀, sd, K, Y, μ, q₀, marks, hs, roof, keep⟩ := facts_of_off O n8 card tT st S S' JK still home₂ sink hp hI ap two halves kind hld hg hga off
  have D := O.duo
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p h => (home₂ β p h).1
  have ho := D.even
  have tm := team_le D ((JK t st le_rfl).all D)
  let bs : Bool → ℝ := fun h => cond h b' b
  let ld : Bool → Fin w.1.n := fun h => cond h l' l
  have hL : ∀ h, Leads (plc r α c t) (bs h) (ld h) := fun h => by cases h; exacts [D.lead t, D.lead' t]
  have hL' : ∀ {β p}, Leads (plc r α c t) β p → ∃ h, β = bs h ∧ p = ld h := fun {β p} hp => by
    rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have bne : ∀ {h h'}, h ≠ h' → bs h ≠ bs h' := fun {h h'} hne => by
    cases h <;> cases h' <;> first | exact absurd rfl hne | exact D.ne | exact D.ne.symm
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
  obtain ⟨i₁, hi₁, ci₁, gi₁⟩ := off
  have mu2 : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a := by
    have key : ∀ j, w.1.col j ≠ a → Inner w.1.n (plc r α c t j).1 := fun j hj β hβ hw => hj (hld β j ⟨hβ, hw⟩)
    obtain ⟨p'', h7, h8⟩ := w.2.2.2 i₁
    have hp'' : w.1.col p'' ≠ a := by rw [h8]; exact ci₁
    exact ⟨p'', i₁, h7, ⟨key _ hp'', hp''⟩, hi₁, ci₁⟩
  have e0 : ∀ j, (plc r α c t j).2 - X + (rk (palette w.1.col) (w.1.col j) + 1 / 2) = gap w.1.col (plc r α c t) X j := fun j => by unfold gap rowOf row; ring
  have hB : ∀ h, Base w.1.n (bs h) := fun h => (hL h).1
  have ne1 : ∀ {j k : {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1}}, j ≠ k → j.1 ≠ k.1 := fun h h' => h (Subtype.ext h')
  have hs : ∀ j h, sd j = h ↔ Own (bs h) (plc r α c t j.1).1 := hs
  have roof : (plc r α c t (ld h₀)).2 ≤ X := roof
  have g₁ : (plc r α c t i₁).2 - X + (rk (palette w.1.col) (w.1.col i₁) + 1 / 2) ≠ 0 := by rw [e0]; exact gi₁
  have ra : (rk (palette w.1.col) a : ℝ) + 1 / 2 = 5 / 2 := (hr ma).resolve_left fun r1 => by rw [r1] at marks; exact marks.rank_two (f := ⟨i₁, hi₁⟩) (by exact g₁)
  rw [ra] at marks
  have M := marks.tight (f := ⟨i₁, hi₁⟩) (by exact g₁)
  have rka : rk (palette w.1.col) a = 2 := by
    have : (rk (palette w.1.col) a : ℝ) = 2 := by linarith
    exact_mod_cast this
  have ne : ∀ {j}, w.1.col j ≠ a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 3 / 2 := fun {j} hj => (hr (mp j)).resolve_right fun h => hj ((hcol (mp _) ma).1 (h.trans ra.symm))
  have la : ∀ {j}, w.1.col j = a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 := fun h => by rw [h, ra]
  have al : ∀ {j}, (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 → w.1.col j = a := fun h => (hcol (mp _) ma).1 (h.trans ra.symm)
  have pla : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = a → (plc r α c t j).2 = X - 5 / 2 := fun j hj hc => by
    have h1 : (plc r α c t j).2 - X = -((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2) := marks.la ⟨j, hj⟩ (la hc)
    rw [la hc] at h1; linarith
  have kp : ∀ h, (tgt r α c t (ld h)).2 ≤ (plc r α c t (ld h)).2 ∧ (X - 3 / 2 ≤ (plc r α c t (ld h)).2 → X - 3 / 2 ≤ (tgt r α c t (ld h)).2) := keep fun k hk => (pla k.1 k.2 (al (M.sentd k hk))).le
  have up : X - 3 / 2 ≤ (plc r α c t (ld h₀)).2 := by have := M.up; linarith
  -- a half with all followers of the colour `a` has two of them
  have pairs : ∀ h, (∀ k, sd k = h → (rk (palette w.1.col) (w.1.col k.1) : ℝ) + 1 / 2 = 5 / 2) → ∃ β i k, Base w.1.n β ∧ i ≠ k ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧
      Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a := fun h all => by
    obtain ⟨i, k, h1, h2, h3, -⟩ := marks.size h
    exact ⟨bs h, i.1, k.1, hB h, ne1 h3, ⟨i.2, (hs i h).1 h1, al (all i h1)⟩, k.2, (hs k h).1 h2, al (all k h2)⟩
  refine ⟨rka, ma, mu2, fun β q hq => ?_, fun k hk hc => ⟨pla k hk hc, ?_, by rw [← pla k hk hc]; exact sink k hk⟩, fun β q k hq hk hown hc hne => ?_, fun j hj hc => ?_, fun j hj hc hz => ?_, fun j hj hc hz => ?_,
    fun β q hq => ?_, fun β q hq => ?_⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    obtain ⟨k, h1, h2⟩ := M.some h
    exact ⟨k.1, k.2, (hs k h).1 h1, al h2⟩
  · by_cases h : (tgt r α c t k).2 = (plc r α c t k).2
    · rw [h, pla k hk hc]; linarith
    · have h1 := (M.kd ⟨k, hk⟩ (la hc) fun h' => h (by simp only at h'; linarith)).2.1
      simp only at h1; linarith
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    have h0 : sd ⟨k, hk⟩ = h := (hs _ h).2 hown
    obtain ⟨h1, -, h3⟩ := M.kd ⟨k, hk⟩ (la hc) fun h' => hne (by simp only at h'; linarith [pla k hk hc])
    rw [h0] at h1 h3
    subst h1
    exact ⟨up, fun i hi oi ci => h3 ⟨i, hi⟩ ((hs _ _).2 oi) (la ci)⟩
  · obtain ⟨h1, h2⟩ := marks.bd ⟨j, hj⟩
    obtain ⟨h3, h4⟩ := M.aim ⟨j, hj⟩ (ne hc)
    simp only [ne hc] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, sink j hj⟩
  · obtain ⟨h1, h2, ⟨g', h3, h4⟩, -⟩ := M.dive ⟨j, hj⟩ (ne hc) (by simp only; linarith)
    refine ⟨bs h₀, ld h₀, hL h₀, (hs _ _).1 h1, up, fun k hk ok ck => ?_, g'.1, g'.2, fun h => ?_, by linarith⟩
    · have := h2 ⟨k, hk⟩ ((hs _ _).2 ok) (la ck)
      simp only at this; linarith [pla k hk ck]
    · have := la h; rw [h3] at this; norm_num at this
  · rcases hz with hz | hz
    · exact pairs _ (M.dive ⟨j, hj⟩ (ne hc) (by simp only; linarith)).2.2.2
    · exact pairs _ (M.high ⟨j, hj⟩ (by rw [ne hc]; linarith)).1
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    by_cases h1 : h = h₀
    · subst h1; exact ⟨roof, .inr up⟩
    · obtain rfl := Facts.side h1
      rcases marks.far with h2 | ⟨-, h2⟩
      · exact ⟨by linarith, .inl (by linarith)⟩
      · exact ⟨by linarith, .inr (by linarith)⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hq
    exact kp h

/-! ## 4. The end -/

section ends

open SevenLastManyPlaces (side side_base own_side lead_side)
open SevenRowGroups (Fol fol_iff at_col)

/-- What both invariants need of the team: the colours, the ranks, and a follower of the colour `a` in each half. -/
theorem LessPose.team (S : LessPose r α c a X t) (D : Duo r α c e b b' l l') (card : (palette w.1.col).card = 2)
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

/-- **`LessPose` gives the invariant `Wide`**, if some follower of the colour `a` is not the nearest one of its colour in its half. -/
theorem LessPose.crew (S : LessPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
    (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a)
    (mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|) : ∃ C : SevenLastTrueLeft.Crew w.1.col, SevenLastTrueLeft.Op C r α c e b b' l l' T ∧ Wide C X r α c t := by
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
  refine ⟨⟨fun j hj => ?_, fun k hk => ?_, fun k hk _ => (hK k hk).1⟩, fun j hj => ?_, fun j hj _ => ?_, fun j hj h => ?_, fun k hk => (hK k hk).2, fun k hk h => ?_, fun p hp => ?_, fun p hp h => ?_,
    fun p hp h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hP j hj; constructor <;> linarith
  · rw [(hK k hk).1]; constructor <;> linarith
  · obtain ⟨-, -, h1, h2, -⟩ := hP j hj; exact ⟨h1, h2⟩
  · refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨β, p, hp, ho', up, rest, g, hg, gc, gl⟩ := S.dive j (hx.inner.2 hj.1) (by rw [hj.2, cm]; exact da) (not_le.1 h0)
    obtain ⟨p1, rfl⟩ := hx.leads.1 hp
    obtain rfl := (hx.own_iff hj.1 p1).1 ho'
    have k3 := C.third_kd j
    refine ⟨.inl ⟨up, (S.keep _ _ hp).2 up⟩, ⟨(hK _ k3).1, rest _ (hx.inner.2 k3.1) ((hx.own_iff k3.1 p1).2 (C.third_chief j).symm) (k3.2.trans cla)⟩, g, ⟨hx.inner.1 hg, by rw [cm]; exact oth _ gc⟩, gl⟩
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

/-- **`LessPose` gives the invariant of `SevenLastManyPlaces`**, if each half has only one follower of the colour `a`. -/
theorem LessPose.cast (S : LessPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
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
  -- no follower is above its row, and no target of the other colour is under the lowest row
  have hP : ∀ j, C.Pd j → X - 7 / 4 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ X - 3 / 2 ∧ X - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < X - 3 / 2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 := fun j hj => by
    have hi := hx.inner.2 hj.1
    have hc : w.1.col j ≠ a := by rw [hj.2, cm]; exact da
    obtain ⟨h1, -, -, h4, h5⟩ := S.mu j hi hc
    have no : ¬ ((tgt r α c t j).2 < X - 5 / 2 ∨ X - 3 / 2 < (plc r α c t j).2) := fun h => by
      obtain ⟨β, i, k, hβ, ne, h6, h7⟩ := S.many j hi hc h
      exact ne (one β i k hβ h6 h7)
    push Not at no
    exact ⟨h1, no.2, no.1, h4, h5⟩
  have hO := fun k (hk : C.Kd k) => S.one _ _ k (O'.lds t (C.chief_ld k)) (hx.inner.2 hk.1) ((hx.own_iff hk.1 (C.chief_ld k)).2 rfl) (hk.2.trans cla)
  refine ⟨.inl ⟨⟨fun j hj => ?_, fun k hk => ?_⟩, fun j hj => ?_, fun j hj => (hP j hj).2.2.2.2, fun k j hk hj => ?_⟩, fun k hk => ?_, fun p hp => ?_, fun k hk h => ?_, fun k hk h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hP j hj; constructor <;> linarith
  · rw [(hK k hk).1]; constructor <;> linarith
  · obtain ⟨-, -, h2, h3, -⟩ := hP j hj; exact ⟨h2, h3⟩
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

/-- **`LessPose` ends the start in time**, every scheduler after `t`. -/
theorem LessPose.ends (S : LessPose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a)
    (hE : r.EpochsBetween (SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1)) t T) : False := by
  have D := O.duo
  by_cases mid : ∃ β k i, Base w.1.n β ∧ (Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a) ∧ (Inner w.1.n (plc r α c t i).1 ∧ Own β (plc r α c t i).1 ∧ w.1.col i = a) ∧
      |(plc r α c t i).1 - β| < |(plc r α c t k).1 - β|
  · obtain ⟨C, O', I⟩ := S.crew O n8 card home₂ hld mid
    exact I.ends O' hH hN hJ (epochs_fewer hE (SevenLastTrueLeft.endEpochs_le J N (SevenStartEnds.size δ w.1)))
  · have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by rw [(home₂ β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)]
    obtain ⟨C, O', I⟩ := S.cast O n8 card home₂ hld fun β k i hβ h1 h2 =>
      closest_one tm D.even hβ h1.1.foll h2.1.foll (not_lt.1 fun h => mid ⟨β, k, i, hβ, h1, h2, h⟩) (not_lt.1 fun h => mid ⟨β, i, k, hβ, h2, h1, h⟩)
    exact I.ends O' hH hN hJ hE

end ends

/-- **Case (2) of `LeadRest` is closed**, two colours: at the first last step after a rest both leaders are home and have one colour `a`; a leader has a final view of the level `X`; a follower of another colour is off its row;
two followers have old targets; each half has a follower outside `offRows`; and one of the kinds (2), (3) holds.  Then the start is over in time, for every scheduler after `t`. -/
theorem over_of_off (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hp : Leads (plc r α c t) β p)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X) (pres : Present r α c l l') (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (two : TwoPending r α c t)
    (halves : (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ ∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) (kind : Kinds r α c X t)
    (off : ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a ∧ gap w.1.col (plc r α c t) X i ≠ 0)
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have JK := S.order fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE' st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE' st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  exact (pose_of_off O n8 card (epochs_le hE) st S₁ S' (fun v h1 h2 => (JK v h1 h2).1) S.rest home S.loose.sink hp hI
    (fun R reach β p f k hp hf old hk kf k0 => stop_apart O (epochs_le hE) S JK reach hp hf old hk kf k0) two halves kind hld (D.inner t hg)
    (hgc.trans (hld _ _ (D.lead t))) off).ends O n8 card hH hN hJ home hld (epochs_fewer hE (Nat.le_add_right _ _))

/-! ## 5. The smaller residual -/

/-- **What is left of `LeadLess`**: the same, for a level `X` under which, if both leaders have one colour, all followers of the other colour are on their rows.  So case (2) is gone. -/
def LeadThin (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ SevenHaltSix.Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))) ∧ ¬ Shut r α c l l' X t ∧
    (w.1.col l = w.1.col l' → ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → gap w.1.col (plc r α c t) X i = 0)

/-- It is part of `LeadLess`. -/
theorem LeadThin.less (h : LeadThin r α c b b' l l' t) : LeadLess r α c b b' l l' t := by
  obtain ⟨h1, X, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, X, h2, h3, h4, h5, h6, h7, fun ⟨hc, W⟩ => by
    obtain ⟨i, hi, hic, h0⟩ := W.off
    exact h0 (h8 hc i hi hic)⟩

/-- **`LeadLess` with two colours**: the start is over in time, or `LeadThin` holds. -/
theorem over_or_leadThin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (two : TwoPending r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadLess r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadThin r α c b b' l l' t := by
  obtain ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, h7, -⟩ := L
  by_cases h : w.1.col l = w.1.col l' ∧ ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l ∧ gap w.1.col (plc r α c t) X i ≠ 0
  · obtain ⟨hc, off⟩ := h
    refine .inl (over_of_off D n8 hF hH hN hJ card S home hp hI pres (fun β p hp => ?_) two ⟨h4, h5⟩ (h6.imp (fun h => h.2) fun h => h.1) off hE)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  · exact .inr ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, h7, fun hc i hi hic => by_contra fun h0 => h ⟨hc, i, hi, hic, h0⟩⟩

/-- **`LeadThin` in three cases**, two colours: the cases (1), (3), (4) of `SevenLastLeadBad.LeadRest.cases`.
1. The leaders have different colours.
3. They have one colour, all followers of the other colour are on their rows, the followers outside `offRows` have the other colour, and some target is `3/4` or more below its row.
4. They have one colour, of rank `1`, all followers of the other colour are on their rows with old targets, one of them outside `offRows`, and every follower outside `offRows` that rests on its row is `First` beside `offRows`. -/
theorem LeadThin.cases (h : LeadThin r α c b b' l l' t) (D : Duo r α c e b b' l l') :
    ∃ X β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧ (w.1.col l ≠ w.1.col l' ∨ (w.1.col l = w.1.col l' ∧
      (∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → gap w.1.col (plc r α c t) X i = 0) ∧
        (((∃ d, d ≠ w.1.col l ∧ ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → w.1.col i = d) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∨
          (rk (palette w.1.col) (w.1.col l) ≠ 2 ∧ Wait r α c (w.1.col l) X t ∧ (∃ i, i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l) ∧
            ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
              SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k)))) := by
  obtain ⟨-, X, ⟨β, p, a, hp, ha, hI⟩, -, -, -, kind, open', on⟩ := h
  refine ⟨X, β, p, a, hp, ha, hI, ?_⟩
  by_cases hc : w.1.col l = w.1.col l'
  swap
  · exact .inl hc
  have on := on hc
  refine .inr ⟨hc, on, ?_⟩
  have hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col l := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  have non : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → tgt r α c t i = plc r α c t i → i ∉ offRows r α c X t := fun i hi hic h hM => by
    have h1 := (mem_off.1 hM).2
    have h2 : (plc r α c t i).2 - rowOf w.1.col X i = 0 := on i hi hic
    rw [h, h2, abs_zero] at h1; linarith
  obtain ⟨i, iM, hi, hic⟩ : ∃ i, i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l := by
    by_contra hno
    push Not at hno
    exact open' ⟨hc, fun i hi hic => ⟨on i hi hic, fun h => hic (hno i (non i hi hic h) hi)⟩, .inr fun i hi hic => by_contra fun h => hic (hno i h hi)⟩
  by_cases hues : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  · exact .inl ⟨⟨_, hic, fun j jM hj => by_contra fun h => hues.1 ⟨j, i, ⟨jM, hj⟩, ⟨iM, hi⟩, h⟩⟩, hues.2⟩
  · obtain ⟨-, free⟩ := kind.resolve_right hues
    have W : Wait r α c (w.1.col l) X t := fun j hj hjc => ⟨on j hj hjc, fun h => by
      obtain ⟨β', q, hq, h1, -⟩ := free j (non j hj hjc h) hj h (on j hj hjc)
      exact hjc (h1.symm.trans (hld _ _ hq))⟩
    exact .inr ⟨fun h => open' ⟨hc, W, .inl h⟩, W, ⟨i, iM, hi, hic⟩, free⟩

/-- **What is left with two colours**: `SevenLastLeadRest.BareLess` with `LeadThin` in the place of `LeadLess`. -/
def BareThin (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (SevenLastBareJoin.HomeSmall r α c b b' l l' t ∨ SevenLastBareJoin.HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadThin r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareThin` is part of `BareLess`. -/
theorem BareThin.less (h : BareThin r α c b b' l l' s T) : BareLess r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.less, pres⟩⟩]

/-- The epochs of the reductions. -/
def thinEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := lessEpochs n κ d H J N S + leadEpochs J N S

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareThin` at the first last step. -/
theorem over_or_bareThin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (thinEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareThin r α c b b' l l' s T := by
  have left := fun T' => SevenLastLeadRest.over_or_bareLess (T := T') D n8 hF hH hN hJ card K
  have small := fun s₀ t => over_or_leadThin (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ card
  unfold thinEpochs at hE
  generalize lessEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize leadEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (small s₀ t S two home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareThin (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (thinEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareThin r α c b b' l l' 0 T := by
  have left := over_or_bareThin D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize thinEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **The new residual is smaller for a state of a run**: at the last step of a run of `SevenLastReachStep.step_reached` `LeadRest` holds (`SevenLastLeadRest.reached_rest`), and `LeadThin` does not. -/
theorem reached_not_thin {r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastManyRoot.first SevenLastManyRoot.first_cells} (h : SevenLastReachStep.Reached r t) :
    ¬ LeadThin r 1 0 (-(7 / 2)) (7 / 2) 0 7 t := fun L => by
  obtain ⟨h1, h2, ⟨-, -, h3, h4, h5, h6, -⟩, -⟩ := SevenLastLeadRest.reached_case h
  obtain ⟨-, X, ⟨β, p, a, hp, -, hI⟩, -, -, -, -, -, on⟩ := L
  obtain rfl := h1 X β p a hp hI
  have h7 := on h2 (1 : Fin 8) h4 fun h => h3 (h5.symm.trans h)
  have h8 := h6.symm.trans h7
  norm_num at h8

end run

end SevenLastLeadLess
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
