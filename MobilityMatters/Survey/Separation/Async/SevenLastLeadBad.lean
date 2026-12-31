module

public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLeft

@[expose] public section

/-!
# Even teams, `n ≥ 8`, two colours: a last step of a leader with a forbidden target, both leaders of one colour

Hub task 7836, after 7830 (`SevenLastLeadLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This is a partial result: `LeadBad` becomes smaller, it is not closed, and `WithinBad` is not
treated.**

`SevenLastLeadLeft.LeadBad` is a state at the first last step `t` after a rest at `s₀`: both leaders are on their base columns with their targets, nobody is called, a leader `p` makes the last step from a final view of the
level `X` in which it sees itself in some colour `a'`, and a target of a follower is forbidden.  Its two kinds: (2) the colours of both leaders occur among the followers, and every follower outside `offRows` that rests on its
row is `First` beside `offRows`; (3) a target is `3/4` or more below its row, and the followers outside `offRows` have one colour.  (`offRows`: the followers with a target more than `1/4` off their row.)

## Results, two colours, every even `n ≥ 8`

1. **One case ends the start in time** (`over_of_wait`): both leaders have one colour `a`; every follower of the other colour is on its row and has an old target (`Wait`); and `a` has rank `2`, or all followers of the other
   colour are in `offRows`.  The kind, (2) or (3), and the colour `a'` in which `p` sees itself do not matter.  If `a` has rank `1` this state does not occur in a run that is still open (part of `pose_of_view`).
2. **What is left** (`LeadRest`) is `LeadBad` without this case (`Shut`), and `LeadRest.cases` says what it is.  One of these is true.
   1. The leaders have different colours.
   2. They have one colour, `p` takes the other one for its own, and the closest follower of this other colour is off its row and calls `p`.
   3. They have one colour, the followers of the other colour are on their rows, the followers outside `offRows` have the colour that is **not** that of the leaders, and a target is `3/4` or more below its row.
   4. They have one colour, of rank `1`; the followers of the other colour are on their rows with old targets, one of them outside `offRows`; and the condition on `First` of kind (2) holds.
3. **The reductions with the smaller residual**: `over_or_bareRest`, `start_or_bareRest`.

## Why

* **No called follower is needed.**  In 7802 (`SevenLastTrueLeft.lean`) the state at `t` came from the open gate of a follower called at `t`.  Here nobody is called, but the final view of `p` gives the same facts: who is off its
  row and why (`lead_reads`), and where the leaders are (`lead_spot`).  What the calls since the rest say at `t` (`SevenLastManyLeader.levels`) does not speak of a call at `t`.
* **The followers of the colour `a` rest, and no target is under the lowest row** (`Marks.low_call`), rank `2`.  A follower `j` with such an old target was called under the level `X`, so it is the nearest one of its half and nobody
  else there was called.  The others there have the colour `a` and rest on the lowest row, and this height is the level of the call.  So the leader of this half is there or lower.  `SevenLastJoined.Stop.apart` leaves only
  lower; the final view of `p` puts it there or higher.
* **The end.**  So at `t` one of two known invariants holds: that of 7802 if some follower of the colour `a` is not the nearest one of its colour in its half (`Pose.crew`), and that of 7779 (`SevenLastManyPlaces.lean`) if each
  half has one follower of the colour `a` (`Pose.cast`).  Both end the start in time, for every scheduler after `t`.
* **Rank `1`.**  In the half of a follower of the other colour only the nearest follower was called (`Marks.lone`).  Then `SevenLastTrueLeft.alone_home` puts its leader strictly between two heights where the final view of `p` has no
  leader.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn` (*Duo*, a frame at the start, and the start is not over up to `T`).  *Two* is
`card : (palette w.1.col).card = 2`.  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot), `hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`,
`κ` the number of colours.  *Stop* is `S : Stop` (`t` is the first last step after a rest at `s₀`).  *Home* is `home`: both leaders are on their base columns with their targets at `t`.  *Read* is `hp`, `ha'`, `hI`: the leader
`p` has a final view of the level `X` at `t`, in which it sees itself in the colour `a'` of the palette.  *One* is `hld`: both leaders have the colour `a`.  *Rank* is `R`: `a` has rank `2`, or all followers of the other colour
are in `offRows`.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| `lead_spot` | one configuration: `Team`, *Read*, `all` (each colour occurs among the followers), `hq` (a leader), `home` (it is on its base column) | PROVED |
| `lead_reads` | one configuration: `Team`, a leader `p` with a final view, `ld` (the leaders have the colour of `g`), `on` (followers of other colours are on their rows), `hg` (`g` is a follower) | PROVED |
| `Marks.bd`, `Marks.sunk`, `Marks.ds`, `Marks.other` | `Marks` (numbers at one time); `sunk`: `j` of the other colour; `ds`: `j` is not the nearest one | PROVED |
| `Marks.mu2`, `some2`, `la_le`, `la_far`, `level2`, `la_rest`, `mu_deep`, `lead2` | `Marks` with `a = 5/2` (rank `2`), and the colour of the followers that are named; `la_far`: `hd` (one of this colour is nearer in its half); `level2`: `hK` (called), `hi` (not the nearest one) | PROVED |
| `Marks.low_call` | `Marks` with `a = 5/2`, `hz` (the target of `j` is under the lowest row), `hne` (it is old) | PROVED: impossible |
| `Marks.mu1`, `Marks.lone` | `Marks` with `a = 3/2` (rank `1`), `deep` (targets of the other colour are more than `1/4` below their rows), a follower of the other colour | PROVED |
| **`pose_of_view`** | *Open*, `8 ≤ n`, *Two*, `t ≤ T`, `s₀ ≤ t`, `S`, `S' : Side` (both halves), `JK` (`Indoors` from `s₀` to `t`), `still` (all rest at `s₀`), *Home*, `sink` (no target of a follower above its place), *Read*, `ap` (`Stop.apart`), *One*, `hg`, `hga` (a follower of the colour `a`), `W : Wait`, *Rank* | PROVED, over time |
| `Pose.team` | `Pose`, *Duo*, *Two*, `home` (the leaders are on their base columns) | PROVED |
| `Pose.crew` | `Pose`, *Open*, `8 ≤ n`, *Two*, *Home*, *One*, `mid` (some follower of the colour `a` is not the nearest one of its colour in its half) | PROVED |
| `Pose.cast` | `Pose`, *Open*, `8 ≤ n`, *Two*, *Home*, *One*, `one` (each half has at most one follower of the colour `a`) | PROVED |
| `Pose.ends` | `Pose`, *Open*, `8 ≤ n`, *Two*, `hH`, `hN`, `hJ`, *Home*, *One*, Epochs: `afterEpochs` | PROVED: the run cannot stay open |
| **`over_of_wait`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*, *Stop*, *Home*, *Read*, `pres : Present` (the colours of both leaders occur among the followers), *One*, `W : Wait`, *Rank*, Epochs: `leadEpochs` | PROVED, over time |
| **`over_or_leadRest`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*, *Stop*, *Home*, `L : LeadBad`, `pres : Present`, Epochs: `leadEpochs` | PROVED, over time; `LeadRest` is OPEN |
| `LeadRest.cases` | `LeadRest`, *Duo*, `home` (the leaders are on their base columns), *Two* | PROVED |
| **`over_or_bareRest`**, **`start_or_bareRest`** | *Duo*, `8 ≤ n`, *Bounds*, *Two*; `K : RestRooted` at `s`, or `W` (no leader outside at time `0`); Epochs: `restEpochs` | PROVED, over time; `BareRest` is OPEN |
| `LeadRest.bad`, `BareRest.bad` | the smaller residual | PROVED: it is part of the old one |
| `Marks`, `Pose`, `Wait`, `Shut`, `LeadRest`, `BareRest`, `leadEpochs`, `restEpochs` | | DEFINED |

All of this is proof.

**A computation, not a proof.**  Before the proof, z3 looked at linear facts of one time that a run has at `t` (those of `Marks` and a few more), for a small number of followers in each half; some seconds of CPU time in all.  It
found no counterexample to result 1 (rank `2`: 3, 4 and 5 followers in each half; rank `1`: 3).  For each of the four cases of `LeadRest` it found numbers that satisfy these facts (3 and 4 followers in each half).  These are not
runs, and more is known about a run than these facts.  So nothing is claimed about whether these cases occur.

**Not covered here.**

* **`LeadRest`**, two colours, that is: (1) leaders of different colours; (2) leaders of one colour, `p` takes the other one for its own and a follower of this other colour, off its row, calls it; (3) leaders of one colour, and the
  followers outside `offRows` have the other colour; (4) leaders of one colour of rank `1`, kind (2), and a follower of the other colour outside `offRows` with an old target.  So neither kind (2) nor kind (3) of `LeadBad` is
  closed in full.
* **`LeadBad` with three or more colours**: nothing new is proved.
* **`WithinBad`** (kind (W), three or more colours): nothing new is proved.
* Whether `LeadBad`, `LeadRest` or the closed case occurs at a first last step after a rest.  No run that reaches one of them, and none that is never over, is given here.  That the residual is strictly smaller than the old one is not
  proved.
* `OutFar` and `InLess` (in `HomeSmall`, part of `BareRest`), as `SevenLastBareJoin.lean` leaves them.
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

namespace SevenLastLeadBad

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy final_off)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLooseHalt (inner_of ne_of)
open SevenLastFalls (Views)
open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastPending (Present TwoHues)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (Side side_of)
open SevenLastManyLeader (Sent Twin levels closest_one)
open SevenLastTrueLeft (keep_half alone_home endEpochs_le)
open SevenLastJoined (Stop TwoPending LeadStep Astray)
open SevenLastStepLeft (Mono stepEpochs)
open SevenLastLeadLeft (LeadBad BareBad over_or_bareBad)

/-! ## 1. What the final view of a leader says -/

section view

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {β γ X : ℝ} {p q g : Fin n} {a d : Fin m}

/-- **The heights of the leaders in a final view of the leader `p`**, all leaders at home, if each colour occurs among the followers: for some colour `d`, the leader is on the row of `d`, or at `X`, or between them and then
the closest follower of the colour `d` is `1/4` off its row and calls it. -/
theorem lead_spot (tm : Team x col e) (hp : Leads x β p) (ha : a ∈ palette col) (hI : InFinal n (palette col) (seenBy col x p a) X) (all : ∀ d ∈ palette col, ∃ f, Foll n (x f).1 ∧ col f = d) (hq : Leads x γ q)
    (home : (x q).1 = γ) : ∃ d ∈ palette col, (x q).2 = row X (rk (palette col) d) ∨ (x q).2 = X ∨ (row X (rk (palette col) d) ≤ (x q).2 ∧ (x q).2 ≤ X ∧
      ∃ f, Foll n (x f).1 ∧ col f = d ∧ (Own γ (x f).1 → gap col x X f = -(1 / 4)) ∧ (¬ Own γ (x f).1 → gap col x X f = 1 / 4) ∧ ∀ k, Foll n (x k).1 → col k = d → |(x f).1 - γ| ≤ |(x k).1 - γ|) := by
  have np : ∀ {f}, Foll n (x f).1 → f ≠ p := fun hf => ne_of tm hf hp
  have hd : (if q = p then a else col q) ∈ palette col := by split_ifs; exacts [ha, mem_palette _ _]
  refine ⟨_, hd, ?_⟩
  rcases SevenSeenOver.home_place tm (fun f hf => np hf) hI hq home with ⟨h, -⟩ | h | ⟨h1, h2, f, hf, hc, hC, h4⟩ | ⟨h, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · right; right
    rw [ite_eq_right (np hf)] at hc hC h4
    have e0 : off (palette col) X (x f, col f) = gap col x X f := by unfold off gap rowOf row; ring
    have h5 := hC.2.2
    rw [e0] at h4 h5
    refine ⟨h1, h2, f, hf, hc, fun ho => ?_, fun ho => ?_, fun k hk hkc => hC.2.1 _ (SevenSeenInside.mem_seenBy (np hk)) hk (hkc.trans hc.symm)⟩
    · rcases h5 with ⟨h5, -⟩ | ⟨-, h5⟩
      · rw [abs_of_neg h5] at h4; linarith
      · exact absurd ho h5
    · rcases h5 with ⟨-, h5⟩ | ⟨h5, -⟩
      · exact absurd h5 ho
      · rw [abs_of_pos h5] at h4; exact h4
  · obtain ⟨f, hf, hc⟩ := all _ hd
    exact absurd (by rw [ite_eq_right (np hf)]; exact hc) (h f hf)

/-- **A final view of a leader is a reading of each follower `g` of the colour of the leaders**, if the followers of other colours are on their rows; it does not matter in which colour the leader sees itself. -/
theorem lead_reads (tm : Team x col e) (hp : Leads x β p) (hI : InFinal n (palette col) (seenBy col x p d) X) (ld : ∀ β p, Leads x β p → col p = col g) (on : ∀ i, Foll n (x i).1 → col i ≠ col g → gap col x X i = 0)
    (hg : Foll n (x g).1) : Views col x g (col g) X := by
  have near : ∀ i, Foll n (x i).1 → |gap col x X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI (inner_of tm hi) (ne_of tm hi hp)
    rwa [SevenSeenOver.lev_gap] at this
  have key : ∀ i, Foll n (x i).1 → gap col x X i ≠ 0 → ∃ β q, Leads x β q ∧ col i = col g ∧ Towards x β i (gap col x X i) ∧ ∀ k, Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β| := fun i hi h0 => by
    obtain ⟨β', q, hq, -, h4, h5⟩ := final_off hI (inner_of tm hi) (ne_of tm hi hp) (SevenHaltSix.lev_ne h0)
    exact ⟨β', q, hq, by_contra fun h => h0 (on i hi h), SevenHaltSix.towards_lev h5, fun k hk => h4 k (ne_of tm hk hp) (inner_of tm hk)⟩
  refine ⟨mem_palette _ _, fun f _ hf => ⟨near f hf, fun h0 => ?_⟩, near g hg, fun h0 => ?_⟩
  · obtain ⟨β', q, hq, hc, h1, h2⟩ := key f hf h0
    exact ⟨β', q, hq, (ld _ _ hq).trans hc.symm, h1, fun k _ hk hkc => h2 k hk hkc, fun h => h2 g hg h⟩
  · obtain ⟨β', q, hq, -, h1, h2⟩ := key g hg h0
    exact ⟨β', q, hq, ld _ _ hq, h1, fun k _ hk hkc => h2 k hk hkc⟩

end view

/-! ## 2. The state at the last step, in numbers -/

/-- **What holds at the last step, in numbers**, both leaders of the colour with the depth `a`, for followers `F` in the two halves; heights are over `X`.  `view`, `spot`: the final view of a leader.  `deep`: a follower of
the other colour has an old target.  `call` to `top`: what the calls since the rest say (`SevenLastManyLeader.levels`), `ν` the nearest follower of a half, `q` the one that may have been sent to a wrong row.  `apart`:
`SevenLastManyTrue.lead_apart`.  Most fields are those of `SevenLastTrueLeft.Shot`; there is no called follower here. -/
structure Marks {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ y z Y : F → ℝ) (K : F → Prop) (ν q : Bool → F) (V : Bool → ℝ) (a : ℝ) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  rev : ∀ h i j, D h i < D h j → D (!h) j < D (!h) i
  half : ∀ h i j, s i = h → s j ≠ h → D h i < D h j
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  size : ∀ h, ∃ i j, s i = h ∧ s j = h ∧ i ≠ j ∧ i ≠ ν h ∧ j ≠ ν h
  le : ∀ j, z j ≤ y j
  view : ∀ j, |y j + ρ j| ≤ 1 / 4 ∧ (y j + ρ j = 0 ∨ (ρ j = a ∧ ∃ h, (s j = h → y j + ρ j < 0) ∧ (s j ≠ h → 0 < y j + ρ j) ∧ ∀ i, D h i < D h j → ρ i ≠ ρ j))
  deep : ∀ j, ρ j ≠ a → z j < y j
  call : ∀ j, ¬ K j → z j = y j
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  tgt : ∀ j, K j → Y j - 5 / 2 ≤ z j
  lead : ∀ j, K j → ∀ h, V h ≤ Y j ∨ ∃ i, s i = h ∧ i ≠ ν h ∧ ρ i = 3 / 2
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  wrong : ∀ j, K j → j ≠ ν (s j) → j ≠ q (s j) → Y j - ρ j ≤ z j
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  spot : ∀ h, V h ≤ 0 ∧ (V h = -(5 / 2) ∨ -(3 / 2) ≤ V h ∨ (-(5 / 2) ≤ V h ∧ a = 5 / 2 ∧ ∃ c, ρ c = 5 / 2 ∧ (s c = h → y c + ρ c = -(1 / 4)) ∧ (s c ≠ h → y c + ρ c = 1 / 4) ∧ ∀ i, ρ i = 5 / 2 → D h c ≤ D h i))
  apart : ∀ i j, s i = s j → i ≠ j → z i ≠ y i → y j = -a → V (s i) < -a ∨ -a + 3 / 4 < V (s i)

namespace Marks

variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ y z Y : F → ℝ} {K : F → Prop} {ν q : Bool → F} {V : Bool → ℝ} {a : ℝ} {h : Bool} {i j k : F}

theorem bd (S : Marks D s ρ y z Y K ν q V a) (j : F) : -(1 / 4) ≤ y j + ρ j ∧ y j + ρ j ≤ 1 / 4 := abs_le.1 (S.view j).1

/-- A follower of the other colour is on its row, and it was called. -/
theorem sunk (S : Marks D s ρ y z Y K ν q V a) (h : ρ j ≠ a) : y j + ρ j = 0 ∧ K j := by
  refine ⟨(S.view j).2.resolve_right fun h' => h h'.1, by_contra fun h4 => ?_⟩
  have h1 := S.deep j h
  rw [S.call j h4] at h1; exact lt_irrefl _ h1

theorem ds (S : Marks D s ρ y z Y K ν q V a) (hj : j ≠ ν (s j)) : D (s j) (ν (s j)) < D (s j) j := S.first _ j rfl hj

/-- In each half there is a follower that is neither the nearest one nor `i`. -/
theorem other (S : Marks D s ρ y z Y K ν q V a) (h : Bool) (i : F) : ∃ k, s k = h ∧ k ≠ ν h ∧ k ≠ i := by
  obtain ⟨k, j, h1, h2, ij, h3, h4⟩ := S.size h
  by_cases h5 : k = i
  · exact ⟨j, h2, h4, fun h6 => ij (h5.trans h6.symm)⟩
  · exact ⟨k, h1, h3, h5⟩

/-! ### The colour of the leaders has rank `2` -/

section two

variable (S : Marks D s ρ y z Y K ν q V (5 / 2))
include S

theorem mu2 (h : ρ j = 3 / 2) : y j = -(3 / 2) ∧ z j < -(3 / 2) ∧ K j := by
  have h0 : ρ j ≠ 5 / 2 := by rw [h]; norm_num
  obtain ⟨h1, h3⟩ := S.sunk h0
  have h2 := S.deep j h0
  rw [h] at h1
  exact ⟨by linarith, by linarith, h3⟩

/-- **Each half has a follower of the colour of the leaders**: else two followers beside the nearest one were sent under their rows. -/
theorem some2 (h : Bool) : ∃ k, s k = h ∧ ρ k = 5 / 2 := by
  by_contra hno
  have all : ∀ k, s k = h → ρ k = 3 / 2 := fun k hk => (S.rho k).resolve_right fun h' => hno ⟨k, hk, h'⟩
  obtain ⟨k, rfl, h2, h3⟩ := S.other h (q h)
  obtain ⟨a1, a2, a3⟩ := S.mu2 (all k rfl)
  have b1 := S.near _ k a3 (S.own _) (S.ds h2)
  have b2 := S.wrong k a3 h2 h3
  have c1 := all _ (S.own (s k))
  obtain ⟨c2, -, -⟩ := S.mu2 c1
  rw [c1, c2] at b1
  rw [all k rfl] at b2
  linarith

theorem la_le (h : ρ j = 5 / 2) : y j ≤ -(5 / 2) ∧ -(11 / 4) ≤ y j :=
  SevenLastTrueLeft.AtTwo.la_le ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ h

/-- One of this colour that is not the nearest one of its colour in its half is exactly on its row. -/
theorem la_far (h : ρ j = 5 / 2) (hi : ρ i = 5 / 2) (hd : D (s j) i < D (s j) j) : y j = -(5 / 2) :=
  SevenLastTrueLeft.AtTwo.la_far ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ h hi hd

/-- **A follower beside the nearest one was called at the level `X` or higher.** -/
theorem level2 (hK : K i) (hi : i ≠ ν (s i)) : 0 ≤ Y i :=
  SevenLastTrueLeft.AtTwo.level2 ⟨S.rho, S.inj, S.half, S.own, S.first, S.le, S.view, fun _ hj => (S.mu2 hj).1, S.near, S.oth, S.top, S.some2, S.other⟩ hK hi

/-- **No old target is under the lowest row.**  Who has one was called under the level `X`, so it is the nearest one of its half and nobody else there was called; the others there rest on the lowest row, and this is the level of
the call.  So the leader of this half is there or lower; `apart` says lower, and the final view says there or higher. -/
theorem low_call (hz : z j < -(5 / 2)) (hne : z j ≠ y j) : False := by
  have hK : K j := by_contra fun h' => hne (S.call j h')
  have t1 := S.tgt j hK
  have hY : Y j < 0 := by linarith
  by_cases jν : j = ν (s j)
  swap
  · linarith [S.level2 hK jν]
  have none : ∀ k, s k = s j → k ≠ j → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← jν]; exact h2
    have h5 := S.top k h3 h4
    rw [h1, ← jν] at h5
    linarith [S.level2 h3 h4]
  have la : ∀ k, s k = s j → k ≠ j → ρ k = 5 / 2 := fun k h1 h2 => (S.rho k).resolve_left fun h3 => none k h1 h2 (S.mu2 h3).2.2
  have fit : ∀ k, s k = s j → k ≠ j → y k = Y j ∨ y k = Y j - 5 / 2 := fun k h1 h2 => by
    have := (S.oth k j hK h1 h2).resolve_left (none k h1 h2)
    rwa [la k h1 h2] at this
  -- one of two is exactly on its row, so the level of the call is this row
  have lev : Y j = -(5 / 2) := by
    obtain ⟨k, k', h1, h2, h3, h4, h5⟩ := S.size (s j)
    rw [← jν] at h4 h5
    have key : ∀ k k', s k = s j → s k' = s j → k ≠ j → k' ≠ j → D (s j) k < D (s j) k' → Y j = -(5 / 2) := fun k k' h1 h2 h4 h5 hd => by
      have e := S.la_far (la k' h2 h5) (la k h1 h4) (by rw [h2]; exact hd)
      rcases fit k' h2 h5 with h6 | h6 <;> rw [e] at h6 <;> linarith
    rcases S.inj (s j) k k' h3 with h6 | h6
    · exact key k k' h1 h2 h4 h5 h6
    · exact key k' k h2 h1 h5 h4 h6
  obtain ⟨k, k1, k2, k3⟩ := S.other (s j) j
  have yk : y k = -(5 / 2) := by
    rcases fit k k1 k3 with h3 | h3
    · rw [h3, lev]
    · have := (S.la_le (la k k1 k3)).2
      linarith
  have v1 : V (s j) ≤ -(5 / 2) := by
    rcases S.lead j hK (s j) with h1 | ⟨i, h1, h2, h3⟩
    · linarith
    · rw [← jν] at h2
      have := la i h1 h2
      rw [h3] at this; norm_num at this
  rcases S.apart j k k1.symm k3.symm hne yk with h1 | h1
  · rcases (S.spot (s j)).2 with h2 | h2 | ⟨h2, -⟩ <;> linarith
  · linarith

/-- **The followers of the colour of the leaders are at rest.** -/
theorem la_rest (h : ρ j = 5 / 2) : z j = y j := by
  by_contra hne
  exact S.low_call (by linarith [lt_of_le_of_ne (S.le j) hne, (S.la_le h).1]) hne

/-- **No target of the other colour is under the lowest row.** -/
theorem mu_deep (h : ρ j = 3 / 2) : -(5 / 2) ≤ z j := by
  by_contra hz
  have hz := not_le.1 hz
  exact S.low_call hz (by rw [(S.mu2 h).1]; linarith)

/-- The leaders: on the lowest row, or on the upper row or higher, or the closest follower of their colour is in the same half, `1/4` under its row. -/
theorem lead2 (h : Bool) : V h = -(5 / 2) ∨ -(3 / 2) ≤ V h ∨ ∃ c, s c = h ∧ ρ c = 5 / 2 ∧ y c = -(11 / 4) ∧ ∀ i, ρ i = 5 / 2 → D h c ≤ D h i := by
  refine (S.spot h).2.imp_right (Or.imp_right ?_)
  rintro ⟨-, -, c, r, h1, h2, h3⟩
  have h4 : s c = h := by_contra fun h4 => by
    have := h2 h4
    rw [r] at this; linarith [(S.la_le r).1]
  have := h1 h4
  rw [r] at this
  exact ⟨c, h4, r, by linarith, h3⟩

end two

/-! ### The colour of the leaders has rank `1` -/

section one

variable (S : Marks D s ρ y z Y K ν q V (3 / 2)) (deep : ∀ j, ρ j ≠ 3 / 2 → z j + ρ j < -(1 / 4))
include S deep

theorem mu1 (h : ρ j = 5 / 2) : y j = -(5 / 2) ∧ z j < -(11 / 4) ∧ K j := by
  have h0 : ρ j ≠ 3 / 2 := by rw [h]; norm_num
  obtain ⟨h1, h3⟩ := S.sunk h0
  have h2 := deep j h0
  rw [h] at h1 h2
  exact ⟨by linarith, by linarith, h3⟩

/-- **What a last step would be**: in the half of a follower `m` of the other colour only the nearest follower was called, and all others rest on the upper row. -/
theorem lone {m : F} (hm : ρ m = 5 / 2) : ρ (ν (s m)) = 5 / 2 ∧ z (ν (s m)) < -(11 / 4) ∧ y (ν (s m)) = -(5 / 2) ∧ ∀ k, s k = s m → k ≠ ν (s m) → ¬ K k ∧ y k = -(3 / 2) ∧ ρ k = 3 / 2 := by
  have isν : ∀ m, ρ m = 5 / 2 → m = ν (s m) := fun m hm => by
    by_contra h
    obtain ⟨h1, h2, h3⟩ := S.mu1 deep hm
    have h4 := S.near _ m h3 (S.own _) (S.ds h)
    have h5 := S.tgt m h3
    have h6 := (S.bd (ν (s m))).1
    linarith
  have mν := isν m hm
  obtain ⟨m1, m2, m3⟩ := S.mu1 deep hm
  have la : ∀ k, s k = s m → k ≠ m → ρ k = 3 / 2 := fun k h1 h2 => (S.rho k).resolve_right fun h3 => h2 (by rw [isν k h3, h1, ← mν])
  have none : ∀ k, s k = s m → k ≠ m → ¬ K k := fun k h1 h2 h3 => by
    have h4 : k ≠ ν (s k) := by rw [h1, ← mν]; exact h2
    have h5 := S.top k h3 h4
    have h6 := S.near _ k h3 (S.own _) (S.ds h4)
    rw [h1, ← mν] at h5 h6
    rw [hm, m1] at h6
    linarith
  have fit : ∀ k, s k = s m → k ≠ m → y k = Y m := fun k h1 h2 => by
    rcases (S.oth k m m3 h1 h2).resolve_left (none k h1 h2) with h3 | h3
    · exact h3
    · have h4 := (S.bd k).1
      have h5 := S.tgt m m3
      linarith
  have lev : Y m = -(3 / 2) := by
    obtain ⟨k, k', h1, h2, h3, h4, h5⟩ := S.size (s m)
    rw [← mν] at h4 h5
    have key : ∀ k k', s k = s m → s k' = s m → k ≠ m → k' ≠ m → D (s m) k < D (s m) k' → Y m = -(3 / 2) := fun k k' h1 h2 h4 h5 hd => by
      have r := la k h1 h4
      have r' := la k' h2 h5
      have e := fit k h1 h4
      have e' := fit k' h2 h5
      have up : y k ≤ -(3 / 2) := by
        rcases (S.view k).2 with h6 | ⟨-, h', h6, h7, h8⟩
        · rw [r] at h6; linarith
        · by_cases h9 : s k = h'
          · have := h6 h9; rw [r] at this; linarith
          · have h10 : h' = !(s m) := by rw [h1] at h9; revert h9; cases h' <;> cases s m <;> simp
            subst h10
            exact absurd (r'.trans r.symm) (h8 k' (S.rev _ _ _ hd))
      have dn : -(3 / 2) ≤ y k' := by
        rcases (S.view k').2 with h6 | ⟨-, h', h6, h7, h8⟩
        · rw [r'] at h6; linarith
        · by_cases h9 : s k' = h'
          · rw [← h9, h2] at h8
            exact absurd (r.trans r'.symm) (h8 k hd)
          · have := h7 h9; rw [r'] at this; linarith
      linarith
    rcases S.inj (s m) k k' h3 with h6 | h6
    · exact key k k' h1 h2 h4 h5 h6
    · exact key k' k h2 h1 h5 h4 h6
  refine ⟨by rw [← mν]; exact hm, by rw [← mν]; exact m2, by rw [← mν]; exact m1, fun k h1 h2 => ?_⟩
  rw [← mν] at h2
  exact ⟨none k h1 h2, (fit k h1 h2).trans lev, la k h1 h2⟩

end one

end Marks

/-! ## 3. The state at the last step, from the run -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u T N J : ℕ} {H X : ℝ} {a a' : Fin w.1.m}

/-- **The state at the last step**: `a` is the colour of both leaders and has rank `2`.  As `SevenLastTrueLeft.State`, but without a called follower, and the targets of the other colour are only under the upper row. -/
structure Pose (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  rank : rk (palette w.1.col) a = 2
  mem : a ∈ palette w.1.col
  two : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a
  some : ∀ β p, Leads (plc r α c t) β p → ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a
  la : ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a → tgt r α c t k = plc r α c t k ∧ X - 11 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 ≤ X - 5 / 2
  far : ∀ β j i, Base w.1.n β → Inner w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t i).1 → Own β (plc r α c t j).1 → Own β (plc r α c t i).1 → w.1.col j = a → w.1.col i = a →
    |(plc r α c t i).1 - β| < |(plc r α c t j).1 - β| → (plc r α c t j).2 = X - 5 / 2
  mu : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j ≠ a → (plc r α c t j).2 = X - 3 / 2 ∧ X - 5 / 2 ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 < X - 3 / 2
  lead : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).2 ≤ X ∧ ((plc r α c t p).2 ≤ X - 5 / 2 ∨ X - 3 / 2 ≤ (plc r α c t p).2 ∨ ∃ k, Inner w.1.n (plc r α c t k).1 ∧ Own β (plc r α c t k).1 ∧ w.1.col k = a ∧
    (plc r α c t k).2 = X - 11 / 4 ∧ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i = a → |(plc r α c t k).1 - β| ≤ |(plc r α c t i).1 - β|)
  keep : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 ≤ (plc r α c t p).2 ∧ (X - 3 / 2 ≤ (plc r α c t p).2 → X - 3 / 2 ≤ (tgt r α c t p).2)

/-- **The followers of the other colour wait**: every follower whose colour is not `a` is on its row under `X` and has an old target. -/
def Wait (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) X i = 0 ∧ tgt r α c t i ≠ plc r α c t i

set_option maxHeartbeats 1600000 in
/-- **From the run to `Pose`**, at the first last step `t` after a rest at `s₀`: a leader has a final view of the level `X`, both leaders have the colour `a`, and the others `Wait`.  If `a` has rank `1` and all followers of
the other colour are in `offRows`, there is no such run. -/
theorem pose_of_view (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home₂ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (hp : Leads (plc r α c t) β p) (ha' : a' ∈ palette w.1.col) (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X)
    (ap : ∀ g, Views w.1.col (plc r α c t) g a X → ∀ β p f k, Leads (plc r α c t) β p → f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f →
      (plc r α c t k).2 = row X (rk (palette w.1.col) a) → (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2)
    (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (hg : Inner w.1.n (plc r α c t g).1) (hga : w.1.col g = a) (W : Wait r α c a X t)
    (R : rk (palette w.1.col) a = 2 ∨ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ∈ offRows r α c X t) : Pose r α c a X t := by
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
  have on : ∀ i, Foll w.1.n (plc r α c t i).1 → w.1.col i ≠ a → gap w.1.col (plc r α c t) X i = 0 := fun i hi hc => (W i (inn hi) hc).1
  have view : ∀ g, Foll w.1.n (plc r α c t g).1 → w.1.col g = a → Views w.1.col (plc r α c t) g a X := fun g hg hc => by
    subst hc; exact lead_reads tm hp hI hld on hg
  have V := view g hg.foll hga
  have mu2 : ∃ i j, i ≠ j ∧ (Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ a) ∧ Inner w.1.n (plc r α c t j).1 ∧ w.1.col j ≠ a := by
    have key : ∀ j, w.1.col j ≠ a → Inner w.1.n (plc r α c t j).1 := fun j hj β hβ hw => hj (hld β j ⟨hβ, hw⟩)
    obtain ⟨p', hp'⟩ : ∃ p', w.1.col p' ≠ a := by
      obtain ⟨i₁, i₂, h7⟩ := D.two
      by_cases h8 : w.1.col i₁ = a
      · exact ⟨i₂, fun h9 => h7 (h8.trans h9.symm)⟩
      · exact ⟨i₁, h8⟩
    obtain ⟨p'', h7, h8⟩ := w.2.2.2 p'
    have hp'' : w.1.col p'' ≠ a := by rw [h8]; exact hp'
    exact ⟨p'', p', h7, ⟨key _ hp'', hp''⟩, key _ hp', hp'⟩
  -- both colours occur among the followers
  have all : ∀ d ∈ palette w.1.col, ∃ f, Foll w.1.n (plc r α c t f).1 ∧ w.1.col f = d := fun d hd => by
    by_cases h : d = a
    · exact ⟨g, hg.foll, hga.trans h.symm⟩
    · obtain ⟨i, -, -, ⟨hi, hia⟩, -⟩ := mu2
      refine ⟨i, hi.foll, by_contra fun h1 => ?_⟩
      have h2 : ({a, w.1.col i, d} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        exacts [ma, mp _, hd]
      have h3 := Finset.card_le_card h2
      rw [card, Finset.card_eq_three.2 ⟨a, w.1.col i, d, fun h => hia h.symm, fun h' => h h'.symm, h1, rfl⟩] at h3
      omega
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
  let qf : Bool → Fin w.1.n := fun h => cond h q₂ q₁
  let qG : Bool → G := fun h => if h1 : Inner w.1.n (plc r α c t (qf h)).1 then ⟨qf h, h1⟩ else nG h
  let L : Bool → Fin w.1.n → ℝ → Prop := fun h f Y => (∀ q ∈ halfOf (plc r α c s₀) (bs h), far (plc r α c s₀) (bs h) q < far (plc r α c s₀) (bs h) f → (plc r α c t q).2 ≤ Y - below w.1.col q) ∧
    Y - 5 / 2 ≤ (tgt r α c t f).2 ∧ (∀ h', (plc r α c t (ld h')).2 ≤ Y ∨ Twin r α c (bs h') (nu h') s₀ t Y) ∧
    (∀ q ∈ halfOf (plc r α c s₀) (bs h), q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q) ∧
    (f ≠ nu h → (f ≠ qf h → Y - below w.1.col f ≤ (tgt r α c t f).2) ∧ Y ≤ (tgt r α c t (nu h)).2 + 5 / 2)
  have hY : ∀ j : G, ∃ Y, Sent r α c s₀ t j.1 → L (sd j) j.1 Y := fun j => by
    by_cases h : Sent r α c s₀ t j.1
    · have h1 := hH (j := j) rfl
      cases h2 : sd j <;> rw [h2] at h1
      · obtain ⟨Y, hl⟩ := lv j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead', hl.lead], hl.oth, fun h3 => ⟨hl.wrong h3, hl.top h3⟩⟩⟩
      · obtain ⟨Y, hl⟩ := lv' j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead, hl.lead'], hl.oth, fun h3 => ⟨hl.wrong h3, hl.top h3⟩⟩⟩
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
  have marks : Marks (F := G) (fun h j => |(plc r α c t j.1).1 - bs h|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => (plc r α c t j.1).2 - X) (fun j => (tgt r α c t j.1).2 - X)
      (fun j => Y j - X) (fun j => Sent r α c s₀ t j.1) nG qG (fun h => (plc r α c t (ld h)).2 - X) (rk (palette w.1.col) a + 1 / 2) := by
    constructor
    case rho => exact fun j => hr (mp _)
    case inj =>
      intro h i j ij
      refine lt_or_gt_of_ne fun h1 => ij (Subtype.ext ?_)
      exact closest_one tm ho (hB h) i.2.foll j.2.foll h1.le h1.ge
    case rev =>
      intro h i j h1
      obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol i.2.foll))
      obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol j.2.foll))
      have h2 := bne (h := h) (h' := !h) (by cases h <;> decide)
      rcases (base_even ho).1 (hB h) with h3 | h3 <;> rcases (base_even ho).1 (hB (!h)) with h4 | h4
      · exact absurd (h3.trans h4.symm) h2
      · rw [h3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
        rw [h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [h3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
        rw [h4, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · exact absurd (h3.trans h4.symm) h2
    case half =>
      intro h i j h1 h2
      by_contra h3
      have h4 : sd j = !h := by revert h2; cases sd j <;> cases h <;> simp
      exact SevenLastHomeInside.closer tm ho (hB (!h)) (hB h) (bne (by cases h <;> decide)) ⟨j.2, (hs j _).1 h4⟩ ⟨i.2, (hs i h).1 h1⟩ (not_lt.1 h3)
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
    case deep =>
      intro j hj
      have h1 := SevenLastManyTrue.height_ne D j.2 (W j.1 j.2 fun h => hj (by rw [h])).2
      have h2 := lt_of_le_of_ne (sink j.1 j.2) h1
      linarith
    case view =>
      intro j
      rw [e0]
      have h0 := view g hg.foll hga
      refine ⟨by
        have := SevenSeenInside.final_near hI j.2 (ne_of tm j.2.foll hp)
        rwa [SevenSeenOver.lev_gap] at this, or_iff_not_imp_left.2 fun h => ?_⟩
      have hc : w.1.col j.1 = a := by_contra fun hc => h (on j.1 j.2.foll hc)
      have VV := (view j.1 j.2.foll hc).own.2 (by have : gap w.1.col (plc r α c t) X j.1 = (plc r α c t j.1).2 - row X (rk (palette w.1.col) a) := by rw [← hc]; rfl
                                                  rwa [← this])
      obtain ⟨γ, q, hq, -, tw, hk⟩ := VV
      have e1 : (plc r α c t j.1).2 - row X (rk (palette w.1.col) a) = gap w.1.col (plc r α c t) X j.1 := by rw [← hc]; rfl
      rw [e1] at tw
      obtain ⟨h, rfl, rfl⟩ := hL' hq
      refine ⟨by rw [hc], h, fun h1 => (tw.resolve_right fun h2 => h2.2 ((hs j h).1 h1)).1, fun h1 => (tw.resolve_left fun h2 => h1 ((hs j h).2 h2.2)).1, fun i h1 h2 => ?_⟩
      exact absurd h1 (not_lt.2 (hk i.1 (fun h3 => by rw [h3] at h1; exact lt_irrefl _ h1) i.2.foll (((hcol (mp _) (mp _)).1 h2).trans hc)))
    case spot =>
      intro h
      obtain ⟨d, hd, h1⟩ := lead_spot tm hp ha' hI all (hL h) (home _ _ (hL h))
      have hrow : row X (rk (palette w.1.col) d) = X - (rk (palette w.1.col) d + 1 / 2) := rfl
      rw [hrow] at h1
      rcases h1 with h1 | h1 | ⟨h1, h2, f, hf, hc, h3, h4, h5⟩
      · rcases hr hd with h2 | h2 <;> rw [h2] at h1
        · exact ⟨by linarith, .inr (.inl (by linarith))⟩
        · exact ⟨by linarith, .inl (by linarith)⟩
      · exact ⟨by linarith, .inr (.inl (by linarith))⟩
      · refine ⟨by linarith, ?_⟩
        rcases hr hd with h6 | h6 <;> rw [h6] at h1
        · right; left; linarith
        · right; right
          have h0 : gap w.1.col (plc r α c t) X f ≠ 0 := by
            by_cases h7 : Own (bs h) (plc r α c t f).1
            · rw [h3 h7]; norm_num
            · rw [h4 h7]; norm_num
          have da : d = a := hc.symm.trans (by_contra fun h7 => h0 (on f hf h7))
          refine ⟨by linarith, by rw [← da]; exact h6, ⟨f, inn hf⟩, by simp only; rw [hc]; exact h6, fun h7 => ?_, fun h7 => ?_, fun i hi => h5 i.1 i.2.foll ((hcol (mp _) hd).1 (hi.trans h6.symm))⟩
          · rw [e0]; exact h3 ((hs ⟨f, inn hf⟩ h).1 h7)
          · rw [e0]; exact h4 fun h8 => h7 ((hs ⟨f, inn hf⟩ h).2 h8)
    case apart =>
      intro i j h1 h2 h3 h4
      have e : (plc r α c t j.1).2 = row X (rk (palette w.1.col) a) := by unfold row; linarith
      have hj := (hs j (sd i)).1 h1.symm
      rcases ap g V (bs (sd i)) (ld (sd i)) i.1 j.1 (hL _) (mem_half.2 ⟨i.2.foll, (hs i _).1 rfl⟩) (fun h => h3 (by rw [h])) (mem_half.2 ⟨j.2.foll, hj⟩) (ne1 h2).symm e with h5 | h5 <;> unfold row at h5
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
    case wrong =>
      intro j hj h1 h2
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).1 fun h3 => h2 (Subtype.ext (by
        have : Inner w.1.n (plc r α c t (qf (sd j))).1 := h3 ▸ j.2
        simp only [qG]; rw [dite_eq_left this]; exact h3))
      rw [hbel] at h3; linarith
    case top =>
      intro j hj h1
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).2
      simp only [nG]; linarith
  have hinn : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v h1 h2 q hq => D.inner v (hin hq)
  have hfol : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), Inner w.1.n (plc r α c t q).1 := fun q hq => D.inner t (SevenLooseHalves.mem_folls.1 hq)
  have split : ∀ q ∈ SevenLooseHalves.folls (plc r α c s₀), q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' := fun q hq => by
    have h1 := hH (j := ⟨q, hfol q hq⟩) rfl
    cases h2 : sd ⟨q, hfol q hq⟩ <;> rw [h2] at h1
    · exact .inl h1
    · exact .inr h1
  have ra : (rk (palette w.1.col) a : ℝ) + 1 / 2 = 5 / 2 := by
    refine (hr ma).resolve_left fun r1 => ?_
    have R := R.resolve_left fun h => by rw [h] at r1; norm_num at r1
    rw [r1] at marks
    have deep : ∀ j : G, (rk (palette w.1.col) (w.1.col j.1) : ℝ) + 1 / 2 ≠ 3 / 2 → (tgt r α c t j.1).2 - X + (rk (palette w.1.col) (w.1.col j.1) + 1 / 2) < -(1 / 4) := fun j hj => by
      have hc : w.1.col j.1 ≠ a := fun h => hj (by rw [h]; exact r1)
      have h1 := (mem_off.1 (R j.1 j.2 hc)).2
      have h2 := on j.1 j.2.foll hc
      have h3 := sink j.1 j.2
      have h4 : (tgt r α c t j.1).2 - rowOf w.1.col X j.1 = (tgt r α c t j.1).2 - X + (rk (palette w.1.col) (w.1.col j.1) + 1 / 2) := by unfold rowOf row; ring
      rw [← e0] at h2
      rw [h4] at h1
      by_contra h5
      exact absurd h1 (not_lt.2 (abs_le.2 ⟨not_lt.1 h5, by linarith⟩))
    obtain ⟨i₀, -, -, ⟨hi₀, ci₀⟩, -⟩ := mu2
    have hm : (rk (palette w.1.col) (w.1.col (⟨i₀, hi₀⟩ : G).1) : ℝ) + 1 / 2 = 5 / 2 := (hr (mp _)).resolve_left fun h => ci₀ ((hcol (mp _) ma).1 (h.trans r1.symm))
    obtain ⟨n1, n2, n3, n4⟩ := marks.lone deep hm
    generalize sd ⟨i₀, hi₀⟩ = h at n1 n2 n3 n4
    have lo : ∀ j, Inner w.1.n (plc r α c t j).1 → X - 5 / 2 ≤ (plc r α c t j).2 := fun j hj => by
      have h1 := marks.bd ⟨j, hj⟩
      rcases hr (mp j) with h2 | h2
      · have h1 := h1.1; simp only [h2] at h1; linarith
      · have := (marks.mu1 deep (j := ⟨j, hj⟩) h2).1
        simp only at this; linarith
    have data : ∀ k ∈ halfOf (plc r α c s₀) (bs h), k ≠ nu h → ¬ Sent r α c s₀ t k ∧ tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 = X - 3 / 2 ∧ below w.1.col k = 3 / 2 := fun k hk hkn => by
      obtain ⟨h1, h2, h3⟩ := n4 ⟨k, hin hk⟩ ((hs _ h).2 (hh.1 hk).2) fun h' => hkn (congrArg Subtype.val h')
      exact ⟨h1, rest ⟨k, hin hk⟩ h1, by simp only at h2; linarith, h3⟩
    have n2 : (tgt r α c t (nu h)).2 - X < -(11 / 4) := n2
    have n3 : (plc r α c t (nu h)).2 - X = -(5 / 2) := n3
    have m2 : (tgt r α c t (nu h)).2 < X - 11 / 4 := by linarith
    have m3 : (plc r α c t (nu h)).2 = X - 5 / 2 := by linarith
    have := home _ _ (hL h)
    have key : X - 7 / 4 < (plc r α c t (ld h)).2 ∧ (plc r α c t (ld h)).2 < X - 3 / 2 := by
      cases h
      · exact alone_home O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn (fun q hq => (split q hq).symm) (fun q hq => lo q (hfol q hq)) data n1 m2 m3 this
      · exact alone_home O n8 card tT st S S' JK still hinn split (fun q hq => lo q (hfol q hq)) data n1 m2 m3 this
    rcases (marks.spot h).2 with h1 | h1 | ⟨-, h1, -⟩
    · linarith [key.1]
    · linarith [key.2]
    · norm_num at h1
  rw [ra] at marks
  have rka : rk (palette w.1.col) a = 2 := by
    have : (rk (palette w.1.col) a : ℝ) = 2 := by linarith
    exact_mod_cast this
  have ne : ∀ {j}, w.1.col j ≠ a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 3 / 2 := fun {j} hj => (hr (mp j)).resolve_right fun h => hj ((hcol (mp _) ma).1 (h.trans ra.symm))
  have la : ∀ {j}, w.1.col j = a → (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 := fun h => by rw [h, ra]
  have la' : ∀ {j}, (rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2 = 5 / 2 → w.1.col j = a := fun h => (hcol (mp _) ma).1 (h.trans ra.symm)
  have un : ∀ h, ∀ k ∈ halfOf (plc r α c s₀) (bs h), ¬ Sent r α c s₀ t k → tgt r α c t k = plc r α c t k ∧ (plc r α c t k).2 ≤ X - 5 / 2 := fun h k hk hs => by
    obtain ⟨j, rfl⟩ : ∃ j : G, j.1 = k := ⟨⟨k, hin hk⟩, rfl⟩
    refine ⟨rest j hs, ?_⟩
    rcases hr (mp j.1) with h1 | h1
    · exact absurd (marks.mu2 h1).2.2 hs
    · have h2 : (plc r α c t j.1).2 - X ≤ -(5 / 2) := (marks.la_le h1).1
      linarith
  have kp : ∀ h, (tgt r α c t (ld h)).2 ≤ (plc r α c t (ld h)).2 ∧ (X - 3 / 2 ≤ (plc r α c t (ld h)).2 → X - 3 / 2 ≤ (tgt r α c t (ld h)).2) := fun h => by
    obtain ⟨h1, h2⟩ := home₂ _ _ (hL h)
    have h3 := un h
    cases h
    · exact keep_half O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still hinn h1 h2 h3
    · exact keep_half O n8 card tT st S S' JK still hinn h1 h2 h3
  refine ⟨rka, ma, mu2, fun β p hp => ?_, fun k hk hc => ?_, fun β j i hβ hj hi oj oi cj ci hd => ?_, fun j hj hc => ?_, fun β p hp => ?_, fun β p hp => ?_⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    obtain ⟨k, h1, h2⟩ := marks.some2 h
    exact ⟨k.1, k.2, (hs k h).1 h1, la' h2⟩
  · have h1 := marks.la_rest (j := ⟨k, hk⟩) (la hc)
    have h2 := marks.la_le (j := ⟨k, hk⟩) (la hc)
    simp only at h1 h2
    exact ⟨by_contra fun h => SevenLastManyTrue.height_ne D hk h (by linarith), by linarith [h2.2], by linarith [h2.1]⟩
  · obtain ⟨h, hb⟩ : ∃ h, β = bs h := by
      obtain ⟨p, hp⟩ := tm.lead_ex hβ
      obtain ⟨h, h1, -⟩ := hL' hp; exact ⟨h, h1⟩
    subst hb
    have e : sd ⟨j, hj⟩ = h := (hs _ h).2 oj
    have := marks.la_far (j := ⟨j, hj⟩) (i := ⟨i, hi⟩) (la cj) (la ci) (by rw [e]; exact hd)
    simp only at this; linarith
  · obtain ⟨h1, h2, -⟩ := marks.mu2 (j := ⟨j, hj⟩) (ne hc)
    have h3 := marks.mu_deep (j := ⟨j, hj⟩) (ne hc)
    simp only at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    have h1 := (marks.spot h).1
    refine ⟨by linarith, ?_⟩
    rcases marks.lead2 h with h2 | h2 | ⟨c, h2, h3, h4, h5⟩
    · left; linarith
    · right; left; linarith
    · right; right
      exact ⟨c.1, c.2, (hs c h).1 h2, la' h3, by linarith, fun i hi hc => h5 ⟨i, hi⟩ (la hc)⟩
  · obtain ⟨h, rfl, rfl⟩ := hL' hp
    exact kp h

/-! ## 4. The end -/

section ends

open SevenLastManyPlaces (side side_base own_side lead_side)
open SevenRowGroups (Fol fol_iff at_col)

/-- What both invariants need of the team: the colours, the ranks, and a follower of the colour `a` in each half. -/
theorem Pose.team (S : Pose r α c a X t) (D : Duo r α c e b b' l l') (card : (palette w.1.col).card = 2)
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

/-- **`Pose` gives the invariant of `SevenLastTrueLeft`**, if some follower of the colour `a` is not the nearest one of its colour in its half. -/
theorem Pose.crew (S : Pose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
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
  have hR : ∀ k, C.Kd k → k ≠ C.third k → (plc r α c t k).2 = X - 5 / 2 := fun k hk hne => by
    have k3 := C.third_kd k
    have h1 := own k3.1
    rw [← C.bs_chief, C.third_chief, C.bs_chief] at h1
    exact S.far _ k _ (C.bs_base k) (hx.inner.2 hk.1) (hx.inner.2 k3.1) (own hk.1) h1 (hk.2.trans cla) (k3.2.trans cla) (hx.third_lt hk hne)
  refine ⟨⟨fun j hj => ?_, fun k hk => (hK k hk).2, hR⟩, fun j hj => ?_, fun j hj _ => (hP j hj).2.1, fun j hj h => ?_, fun k hk => ?_, fun k hk h => ?_, fun p hp => ?_, fun p hp h => ?_, fun p hp h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · rw [(hP j hj).1]; constructor <;> linarith
  · obtain ⟨-, h1, h2⟩ := hP j hj; constructor <;> linarith
  · rw [(hP j hj).1] at h; linarith
  · obtain ⟨h1, h2⟩ := hK k hk; rw [h1]; exact h2
  · rw [(hK k hk).1]; exact hR k hk h
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O'.lds t hp)).1, (S.lead _ _ (O'.lds t hp)).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · rcases (S.lead _ _ (O'.lds t hp)).2 with h1 | h1 | ⟨k, h1, h2, h3, h4, h5⟩
    · exact .inl h1
    · exact .inr (.inl ⟨h1, (S.keep _ _ (O'.lds t hp)).2 h1⟩)
    · exfalso
      have hk : C.Kd k := ⟨hx.inner.1 h1, h3.trans cla.symm⟩
      have e1 := (hx.own_iff hk.1 hp).1 h2
      by_cases h6 : k = C.third k
      · have h7 : C.third k = C.third p := C.third_eq (e1.symm.trans (C.chief_of hp).symm)
        rw [← h7, ← h6, h4] at h; linarith
      · have h7 := hx.third_lt hk h6
        have k3 := C.third_kd k
        have h8 := h5 _ (hx.inner.2 k3.1) (k3.2.trans cla)
        rw [e1, C.bs_chief] at h8
        exact absurd h7 (not_lt.2 h8)
  · rw [(hK _ (C.third_kd p)).1] at h2; exact absurd h2 h1
  · exfalso
    rcases C.fo_or hf with h | h
    · rw [(hP f h).1] at h1; linarith
    · rw [(hK f h).1, h1] at h2; exact lt_irrefl _ h2

/-- **`Pose` gives the invariant of `SevenLastManyPlaces`**, if each half has only one follower of the colour `a`. -/
theorem Pose.cast (S : Pose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2)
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
  refine ⟨.inl ⟨⟨fun j hj => ?_, fun k hk => ?_⟩, fun j hj => (hP j hj).2, fun j hj => ?_, fun k j hk hj => ?_⟩, fun k hk => ?_, fun p hp => ?_, fun k hk h => ?_, fun k hk h1 h2 => ?_, fun f hf h1 h2 => ?_⟩
  · rw [(hP j hj).1]; constructor <;> linarith
  · obtain ⟨-, h1, h2⟩ := hK k hk; constructor <;> linarith
  · obtain ⟨h1, -, h2⟩ := hP j hj; rw [h1]; exact h2.le
  · obtain ⟨h1, h2, -⟩ := hK k hk
    rw [h1, (hP j hj).1]; constructor <;> linarith
  · obtain ⟨h1, h2, h3⟩ := hK k hk; rw [h1]; constructor <;> linarith
  · refine ⟨(x0 p hp).1.ge, ?_, (S.keep _ _ (O'.lds t hp)).1, (S.lead _ _ (O'.lds t hp)).1⟩
    rw [(x0 p hp).1, (x0 p hp).2]; exact min_le_right _ _
  · have hp := C.chief_ld k
    rcases (S.lead _ _ (O'.lds t hp)).2 with h1 | h1 | ⟨i, h1, h2, h3, h4, -⟩
    · exact .inl h1
    · exact .inr (.inl ⟨h1, (S.keep _ _ (O'.lds t hp)).2 h1⟩)
    · exfalso
      have e1 : i = k := one _ i k (C.bs_base _) ⟨h1, h2, h3⟩ ⟨hx.inner.2 hk.1, (hx.own_iff hk.1 hp).2 rfl, hk.2.trans cla⟩
      rw [e1, h] at h4; linarith
  · rw [(hK k hk).1] at h2; exact absurd h2 h1
  · exfalso
    rcases C.fo_or hf with h | h
    · rw [(hP f h).1] at h1; linarith
    · rw [(hK f h).1, h1] at h2; exact lt_irrefl _ h2

/-- **`Pose` ends the start in time**, every scheduler after `t`. -/
theorem Pose.ends (S : Pose r α c a X t) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (hH : Low r α c H l l')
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

/-- The epochs that the step needs after `t`. -/
def leadEpochs (J N S : ℕ) : ℕ := SevenLastManyAfter.afterEpochs J N S + (N + 2 + 1)

/-- **The way after a last step of a leader with a final view, two colours**: both leaders are home and have one colour `a`, and all followers of the other colour `Wait`; `a` has rank `2`, or all followers of the other colour
are in `offRows`.  Then the start is over in time.  It does not matter in which colour the leader that looks sees itself. -/
theorem over_of_wait (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (hp : Leads (plc r α c t) β p) (ha' : a' ∈ palette w.1.col)
    (hI : InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a') X) (pres : Present r α c l l') (hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a) (W : Wait r α c a X t)
    (R : rk (palette w.1.col) a = 2 ∨ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ a → i ∈ offRows r α c X t)
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : ∃ u ≤ T, Over r α c u := by
  by_contra hno
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u h1 h2 => hno ⟨u, h1, h2⟩⟩
  have st : s₀ ≤ t := S.root.trans S.late
  have ins : ∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0 := fun β p h => by rw [(home β p h).2, offs_base (ne_zero D.n5 D.even h.1)]
  have JK := S.order ins
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (Nat.le_add_left _ _)
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE' st S.rest JK S.first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE' st S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first
  obtain ⟨g, hg, hgc⟩ := pres l (.inl rfl)
  exact (pose_of_view O n8 card (epochs_le hE) st S₁ S' (fun v h1 h2 => (JK v h1 h2).1) S.rest home S.loose.sink hp ha' hI (fun g V => S.apart ins g a X V) hld (D.inner t hg)
    (hgc.trans (hld _ _ (D.lead t))) W R).ends O n8 card hH hN hJ home hld (epochs_fewer hE (Nat.le_add_right _ _))

/-! ## 5. The smaller residual -/

/-- **The closed part of `LeadBad`** for the level `X`: both leaders have one colour, the followers of the other colour `Wait`, and this colour has rank `2` or all followers of the other one are in `offRows`. -/
def Shut (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  w.1.col l = w.1.col l' ∧ Wait r α c (w.1.col l) X t ∧ (rk (palette w.1.col) (w.1.col l) = 2 ∨ ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → i ∈ offRows r α c X t)

/-- **What is left of `LeadBad`**: the same, for a level `X` that is not `Shut`. -/
def LeadRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ SevenHaltSix.Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      (¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4))) ∧ ¬ Shut r α c l l' X t

/-- It is part of `LeadBad`. -/
theorem LeadRest.bad (h : LeadRest r α c b b' l l' t) : LeadBad r α c b b' l l' t := by
  obtain ⟨h1, X, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨h1, X, h2, h3, h4, h5, h6⟩

/-- **`LeadBad` with two colours**: the start is over in time, or `LeadRest` holds. -/
theorem over_or_leadRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (L : LeadBad r α c b b' l l' t) (pres : Present r α c l l')
    (hE : r.EpochsBetween (leadEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ LeadRest r α c b b' l l' t := by
  obtain ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6⟩ := L
  by_cases h : Shut r α c l l' X t
  · obtain ⟨hc, W, R⟩ := h
    refine .inl (over_of_wait D n8 hF hH hN hJ card S home hp ha hI pres (fun β p hp => ?_) W R hE)
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  · exact .inr ⟨h1, X, ⟨β, p, a, hp, ha, hI⟩, h3, h4, h5, h6, h⟩

/-- **`LeadRest` in four cases**, two colours, for the leader `p` that reads `X` and takes `a` for its own colour.
1. The leaders have different colours.
2. They have one colour, `p` takes the other one for its own, and a follower of the other colour is off its row and calls `p`: it is the closest one of this colour.
3. They have one colour, all others are on their rows, the followers outside `offRows` have one colour, not that of the leaders, and some target is `3/4` or more below its row.
4. They have one colour, of rank `1`, all others are on their rows with old targets, one of them outside `offRows`, and every follower outside `offRows` that rests on its row is `First` beside `offRows`. -/
theorem LeadRest.cases (h : LeadRest r α c b b' l l' t) (D : Duo r α c e b b' l l') (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (card : (palette w.1.col).card = 2) :
    ∃ X β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧ (w.1.col l ≠ w.1.col l' ∨ (w.1.col l = w.1.col l' ∧
      ((a ≠ w.1.col l ∧ ∃ i, Inner w.1.n (plc r α c t i).1 ∧ w.1.col i = a ∧ gap w.1.col (plc r α c t) X i ≠ 0 ∧ ∀ k, Inner w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|) ∨
        ((∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → gap w.1.col (plc r α c t) X i = 0) ∧
          (((∃ d, d ≠ w.1.col l ∧ ∀ i, i ∉ offRows r α c X t → Inner w.1.n (plc r α c t i).1 → w.1.col i = d) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∨
            (rk (palette w.1.col) (w.1.col l) = 1 ∧ Wait r α c (w.1.col l) X t ∧ (∃ i, i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l) ∧
              ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
                SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k)))))) := by
  obtain ⟨-, X, ⟨β, p, a, hp, ha, hI⟩, -, -, -, kind, open'⟩ := h
  refine ⟨X, β, p, a, hp, ha, hI, ?_⟩
  by_cases hc : w.1.col l = w.1.col l'
  swap
  · exact .inl hc
  refine .inr ⟨hc, ?_⟩
  have tm : Team (plc r α c t) w.1.col e := team_le D fun β p hp => by rw [home β p hp, offs_base (ne_zero D.n5 D.even hp.1)]
  have hld : ∀ β p, Leads (plc r α c t) β p → w.1.col p = w.1.col l := fun β p hp => by
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [rfl, hc.symm]
  by_cases on : ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col l → gap w.1.col (plc r α c t) X i = 0
  swap
  · left
    push Not at on
    obtain ⟨i, hi, hic, h0⟩ := on
    obtain ⟨β', q, hq, h1, h2, -⟩ := final_off hI hi (ne_of tm hi.foll hp) (SevenHaltSix.lev_ne h0)
    by_cases hqp : q = p
    · subst hqp
      obtain rfl : β' = β := wide_unique tm.n5 hq.1 hp.1 hq.2 hp.2
      rw [ite_eq_left rfl] at h1
      exact ⟨fun h => hic (h1.symm.trans h), i, hi, h1.symm, h0, fun k hk hkc => h2 k (ne_of tm hk.foll hp) hk (hkc.trans h1)⟩
    · rw [ite_eq_right hqp] at h1
      exact absurd (h1.symm.trans (hld _ _ hq)) hic
  refine .inr ⟨on, ?_⟩
  -- a follower of the other colour outside `offRows`
  have ex : ∃ i, i ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t i).1 ∧ w.1.col i ≠ w.1.col l := by
    by_contra hno
    push Not at hno
    refine open' ⟨hc, fun i hi hic => ⟨on i hi hic, fun h => ?_⟩, .inr fun i hi hic => by_contra fun h => hic (hno i h hi)⟩
    refine hic (hno i (fun hM => ?_) hi)
    have h1 := (mem_off.1 hM).2
    have h2 : (plc r α c t i).2 - rowOf w.1.col X i = 0 := on i hi hic
    rw [h, h2, abs_zero] at h1; linarith
  obtain ⟨i, iM, hi, hic⟩ := ex
  by_cases hues : ¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)
  · exact .inl ⟨⟨_, hic, fun j jM hj => by_contra fun h => hues.1 ⟨j, i, ⟨jM, hj⟩, ⟨iM, hi⟩, h⟩⟩, hues.2⟩
  · right
    obtain ⟨-, free⟩ := kind.resolve_right hues
    have W : Wait r α c (w.1.col l) X t := fun j hj hjc => ⟨on j hj hjc, fun h => by
      have h2 : (plc r α c t j).2 - rowOf w.1.col X j = 0 := on j hj hjc
      obtain ⟨β', q, hq, h1, -⟩ := free j (fun hM => by
        have h1 := (mem_off.1 hM).2
        rw [h, h2, abs_zero] at h1; linarith) hj h (on j hj hjc)
      exact hjc (h1.symm.trans (hld _ _ hq))⟩
    refine ⟨?_, W, ⟨i, iM, hi, hic⟩, free⟩
    have h1 := rk_pos (mem_palette w.1.col l)
    have h2 := rk_le (palette w.1.col) (w.1.col l)
    have h3 : rk (palette w.1.col) (w.1.col l) ≠ 2 := fun h => open' ⟨hc, W, .inl h⟩
    omega

/-! ## 6. The reductions with the smaller residual -/

open SevenLastOutsideOld (RestRooted)
open SevenLastBareJoin (HomeSmall bareEpochs)

/-- **What is left with two colours**: `SevenLastLeadLeft.BareBad` with `LeadRest` in the place of `LeadBad`. -/
def BareRest (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeadRest r α c b b' l l' t ∧ Present r α c l l'))

/-- `BareRest` is part of `BareBad`. -/
theorem BareRest.bad (h : BareRest r α c b b' l l' s T) : BareBad r α c b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩ := h
  exacts [⟨s₀, t, tT, S, .inl h⟩, ⟨s₀, t, tT, S, .inr ⟨two, quiet, home, St, L.bad, pres⟩⟩]

/-- The epochs of the reductions. -/
def restEpochs (n κ : ℕ) (d H : ℝ) (J N S : ℕ) : ℕ := (bareEpochs n κ d H J N S + stepEpochs J N S) + leadEpochs J N S

/-- **From a rest, every even `n ≥ 8`, two colours**: over in time, or `BareRest` at the first last step. -/
theorem over_or_bareRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (restEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareRest r α c b b' l l' s T := by
  have left := fun T' => over_or_bareBad (T := T') D n8 hF hH hN hJ card K
  have small := fun s₀ t => over_or_leadRest (s₀ := s₀) (s := s) (t := t) (T := T) D n8 hF hH hN hJ card
  unfold restEpochs at hE
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + stepEpochs J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize leadEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE small
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, h | ⟨two, quiet, home, St, L, pres⟩⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr ⟨s₀, t, tT.trans T1, S, .inl h⟩
  · exact (small s₀ t S home L pres (epochs_earlier tT hE₂)).imp id fun h => ⟨s₀, t, tT.trans T1, S, .inr ⟨two, quiet, home, St, h, pres⟩⟩

/-- **The same from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_bareRest (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0) (hE : r.EpochsBetween (restEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareRest r α c b b' l l' 0 T := by
  have left := over_or_bareRest D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize restEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastLeadBad

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
