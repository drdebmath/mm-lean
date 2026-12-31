module

public import MobilityMatters.Survey.Separation.Async.SevenLastTrueMixed
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutRest
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInRest
public import MobilityMatters.Survey.Separation.Async.SevenLastJoined
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightRest

@[expose] public section

/-!
# Even teams, `n ≥ 8`: the closed cases joined; over in time, or `OutFar` or `InLess` with both leaders home, or a last step of a leader with two old targets

Hub task 7820, after 7811 (`SevenLastTrueMixed.lean`), 7815 (`SevenLastHomeOutRest.lean`) and 7816 (`SevenLastHomeInRest.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation],
pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **This file only joins results**: it closes no new case.

`t` is the first last step after a time at which all robots rest (`Stop`), and `X` is the height that the robot reads which looks at `t`.  A target is *old* if it is not the place of the robot.

## Results, every even `n ≥ 8`

1. **Case B with both leaders home, any palette** (`over_or_homeSmall`): both leaders are on their base columns at `t` and a target of a leader is off its column.  Then the start is over in time, or `HomeSmall` holds for one of the two leaders:
   `SevenLastHomeOutRest.OutFar` (its target is outside) or `SevenLastHomeInRest.InLess` (its target is strictly inside).  It is part of both earlier residuals (`HomeSmall.homeFar`, `HomeSmall.homeLess`).
2. **Two colours** (`over_or_bareLeft`, and `start_or_bareLeft` from the start of a run): the start is over in time, or `BareLeft` holds.  At `t` this is `StopLeft`: both leaders on their base columns with a target off its column (`Astray`) and
   `HomeSmall` as in 1, or `StepLeft`.  Case C is gone; of (A) in `SevenLastTrueMixed.Bare` only `StepLeft` is left.  `BareLeft` is part of `Bare` (`BareLeft.bare`) and of `SevenLastJoined.JoinedLeft` (`BareLeft.joined`).
3. **Any palette** (`over_or_huesLeft`, and `start_or_huesLeft`): the same with one alternative more, `CrowdLeft`, which needs three or more colours.

**`StepLeft`, the part of (A) that task 7750 does not cover.**  At `t` two followers have old targets, no follower is called, and

* one leader is strictly inside, with any target, and the other one makes the last step (`SevenLastJoined.Within`); or
* both leaders are on their base columns with their targets, and a leader makes the last step (`SevenLastJoined.LeadStep`).

With at most one old target of a follower a last step of these kinds is closed by `SevenLastJoined.over_or_left_joined` (cases A1 and A2.1, and case B with a leader strictly inside).  With two colours the first kind has one form
(`within_two`): all followers have one colour and stand on one row, and both leaders have the other colour.

**`CrowdLeft`, what is left of case C.**  Both leaders are on their base columns with their targets, two followers have old targets, a follower is called, there are three or more colours, and

* `HueLeft`: C2 with the true colour, as it stands in `SevenLastManyLeader.LeaderLeft`; or
* `SevenLastManyHuesSmall.EightLeft`: C1 with `n = 8`; and then none of the four states of `SevenLastManyEightRest.Ready` occurs, for either leader, while `SevenLastManyEightRest.restEpochs` epochs are left.

## Why

All the reductions speak of the first last step after the same time, so of one time `t` (`SevenLastJoined.first_same`).  `over_or_left_joined` gives the cases at `t`.  If a target of a leader is off its column while both are home, item 1 applies, with
any number of old targets.  If both are home with their targets and a follower is called at `t`, neither (A) nor (B) of the other reductions holds; so with two colours `SevenLastTrueMixed.over_or_bare` says that the start is over, and with more
`SevenLastManyEightRest.over_or_never_ready` leaves `HueLeft` or `EightLeft`.  Else no follower is called, and this is `StepLeft`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases).  *Bounds* are `hF : IsFrame` (a frame at the start), `hH : Low` (at the start no leader is more than `H` over a robot),
`hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, `κ` the number of colours.  *Rooted* is `K : RestRooted` at `s`.  *First* is `st : s ≤ t`, `St : LastStep` at `t` and `first` (no last step from `s` on before `t`).  *Epochs* is
`hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homeSmall`** (item 1) | Duo, `8 ≤ n`, Bounds, Rooted, First, `home`, `home'` (both leaders on their base columns at `t`), `off` (the target of a leader is off its base column), Epochs: `SevenLastHomeRest.restEpochs` from `t` | PROVED, over time; `HomeSmall` is OPEN |
| **`over_or_bareLeft`** (item 2) | Duo, `8 ≤ n`, Bounds, `card` (two colours), Rooted, Epochs: `bareEpochs` from `s` | PROVED, over time; `BareLeft` is OPEN |
| **`start_or_bareLeft`** (item 2) | Duo, `8 ≤ n`, Bounds, `card`, `W` (no leader outside at time `0`), Epochs: `bareEpochs` from `0` | PROVED, over time; `BareLeft` is OPEN |
| **`over_or_huesLeft`** (item 3) | Duo, `8 ≤ n`, Bounds, Rooted, Epochs: `bareEpochs` from `s` | PROVED, over time; `HuesLeft` is OPEN |
| **`start_or_huesLeft`** (item 3) | Duo, `8 ≤ n`, Bounds, `W`, Epochs: `bareEpochs` from `0` | PROVED, over time; `HuesLeft` is OPEN |
| `over_or_crowd` | Duo, `8 ≤ n`, Bounds, Rooted, First, `two` (two followers have old targets), `home` (all leaders and their targets on the base columns), `call` (a follower is called at `t`), Epochs: `statesEpochs + SevenLastManyEightRest.restEpochs` from `s` | PROVED, over time; `CrowdLeft` is OPEN |
| `within_two` | Duo, `6 ≤ n`, `card`, `h : Within` | PROVED, one state |
| `HomeSmall.homeFar`, `HomeSmall.homeLess` | `h : HomeSmall` | PROVED |
| `BareLeft.bare`, `BareLeft.joined` | `h : BareLeft` | PROVED |
| `HomeSmall`, `StepLeft`, `HueLeft`, `CrowdLeft`, `StopLeft`, `BareLeft`, `HuesLeft`, `bareEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **`OutFar`** (both leaders home, the target of one outside) and **`InLess`** (the target of one strictly inside), any palette: what follows them, and whether they occur at a first last step.  Their cases are listed in full in
  `SevenLastHomeOutRest.lean` and `SevenLastHomeInRest.lean`.  If the targets of both leaders are off their columns, `HomeSmall` is stated for one of them only.
* **`StepLeft`**, any palette, in both kinds: a leader strictly inside while the other one makes the last step, with two or more old targets of followers; and a last step of a leader with both leaders and their targets home, with two or more old
  targets of followers.  Nothing is proved about them but `within_two`, not even that they occur.
* **`HueLeft`**, C2 with the true colour, with three or more colours.
* **`EightLeft`**, C1 with `n = 8` and three or more colours, when none of the four states of `Ready` occurs in time.
* The cases are not shown to be disjoint, and no run is given here that reaches one of them or that is never over.
* A start that is not `RestRooted`, for example with old targets that do not come from calls after a rest; a start with a leader outside; what a run does after a case that is left.
* `bareEpochs` is a sum, not claimed to be sharp.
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

namespace SevenLastBareJoin

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLooseBreak (Low)
open SevenLooseInner (LastStep)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeOutRest (OutFar over_or_outFar)
open SevenLastHomeInRest (InLess over_or_inLess)
open SevenLastJoined (Stop TwoPending LeadStep Astray Within joinedEpochs over_or_left_joined first_same)
open SevenLastManyStates (statesEpochs)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastManyEightRest (over_or_never_ready)
open SevenLastTrueMixed (Bare over_or_bare)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s₀ s t T N J : ℕ}

/-! ## Item (1): case B with both leaders home -/

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: the robot that looks reads `X`, and `OutFar` (the target is outside) or `InLess` (it is strictly inside). -/
def HomeSmall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutFar r α c b b' l l' X t ∨ InLess r α c b b' l l' X t)

/-- It is part of the residual of `SevenLastHomeOutRest.lean`. -/
theorem HomeSmall.homeFar (h : HomeSmall r α c b b' l l' t) : SevenLastHomeOutRest.HomeFar r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp id fun k => k.old⟩

/-- It is part of the residual of `SevenLastHomeInRest.lean`. -/
theorem HomeSmall.homeLess (h : HomeSmall r α c b b' l l' t) : SevenLastHomeInRest.HomeLess r α c b b' l l' t := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp (fun k => k.rest) id⟩

/-- **Case B with both leaders home, any palette**, even `n ≥ 8`: at the first last step `t` after a rest the target of a leader is off its base column.  Then the start is over in time, or `OutFar` or `InLess` holds at `t` for one of the leaders. -/
theorem over_or_homeSmall (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t := by
  have K' := SevenLastHomeInside.rooted_symm K
  rcases SevenLastHomeRest.over_or_homeRest D n8 hF hH hN hJ K st first St home home' off hE with h | ⟨X, R, h | h⟩ | ⟨X, R, h | h⟩
  · exact .inl h
  · exact (over_or_outFar D n8 hF hH hN hJ K st first hE home home' R h.old).imp id fun h => .inl ⟨X, R, .inl h⟩
  · exact (over_or_inLess D n8 hF hH hN hJ K st first hE home home' R h).imp id fun h => .inl ⟨X, R, .inr h⟩
  · exact (over_or_outFar D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h.old).imp id fun h => .inr ⟨X, R, .inl h⟩
  · exact (over_or_inLess D.symm n8 hF hH.symm hN hJ K' st first hE home' home R h).imp id fun h => .inr ⟨X, R, .inr h⟩

/-! ## What is left -/

/-- **The part of (A) that is left**: at the last step `t` two followers have old targets, no follower is called, and one of these is true.
1. One leader is strictly inside, and the other one makes the last step (`Within`).
2. Both leaders are on their base columns with their targets, and a leader makes the last step (`LeadStep`). -/
structure StepLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  two : TwoPending r α c t
  quiet : ∀ g, ¬ SevenLooseCut.Called r α c t g
  kind : (Within r α c e b b' l l' t ∨ Within r α c e b' b l' l t) ∨
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t

/-- **C2 with the true colour**, as in `SevenLastManyLeader.LeaderLeft`: a called follower reads its own colour and `X`, the followers outside `offRows` have one colour, and some target is `3/4` or more below its row. -/
def HueLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ g X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧ ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
    ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)

/-- **What is left of case C**, only with three or more colours: both leaders are on their base columns with their targets, two followers have old targets, one is called; and `HueLeft` (C2), or `EightLeft` (C1, `n = 8`).
With `EightLeft` none of the four states of `SevenLastManyEightRest.Ready` occurs, for either leader, while enough epochs are left. -/
structure CrowdLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T t : ℕ) : Prop where
  many : 3 ≤ (palette w.1.col).card
  two : TwoPending r α c t
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β
  call : ∃ g, SevenLooseCut.Called r α c t g
  kind : HueLeft r α c t ∨ (EightLeft r α c l l' s T ∧
    ∀ τ, r.EpochsBetween (SevenLastManyEightRest.restEpochs J N) τ T → ¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ)

/-- **Case B or (A)** at the last step `t`: both leaders on their base columns and a target off its column (`Astray`), with `OutFar` or `InLess` for one of the leaders; or `StepLeft`. -/
def StopLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s₀ t : ℕ) : Prop :=
  (Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨ StepLeft r α c e b b' l l' t

/-- **What is left with two colours**, from `RestRooted` at `s`, up to `T`: at the first last step `t`, `StopLeft`. -/
def BareLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ StopLeft r α c e b b' l l' s₀ t

/-- **What is left with any palette**: `StopLeft`, or `CrowdLeft`. -/
def HuesLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (StopLeft r α c e b b' l l' s₀ t ∨ CrowdLeft r α c b b' l l' J N s T t)

/-- `BareLeft` is part of `SevenLastTrueMixed.Bare`: its first case is in (B), and `StepLeft` is in (A). -/
theorem BareLeft.bare (h : BareLeft r α c e b b' l l' s T) : Bare r α c s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  refine ⟨t, S.late, tT, S.step, fun v h1 h2 => S.first v (S.root.trans h1) h2, ?_⟩
  rcases h with ⟨A, -⟩ | h
  · obtain ⟨β, p, h1, h2, -⟩ := A.off
    exact .inr ⟨β, p, h1, h2⟩
  · exact .inl fun ⟨g, h1, _⟩ => h.quiet g h1

/-- It is part of the residual of `SevenLastJoined.lean`. -/
theorem BareLeft.joined (h : BareLeft r α c e b b' l l' s T) : SevenLastJoined.JoinedLeft r α c e b b' l l' s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  refine ⟨s₀, t, tT, S, ?_⟩
  rcases h with ⟨A, -⟩ | h
  · by_cases two : TwoPending r α c t
    · exact .inr ⟨two, .inr (.inl A)⟩
    · exact .inl ⟨A, fun i j hi hj oi oj => by_contra fun ij => two ⟨i, j, ij, hi, hj, oi, oj⟩⟩
  · exact .inr ⟨h.two, h.kind.imp id fun k => .inr ⟨k.1, .inl k.2⟩⟩

/-- **`Within` with two colours**: all followers have one colour, both leaders have the other one, and all followers stand on one row.  (`Within` for the other leader is the same statement with the leaders exchanged.) -/
theorem within_two (D : Duo r α c e b b' l l') (n6 : 6 ≤ w.1.n) (card : (palette w.1.col).card = 2) (h : Within r α c e b b' l l' t) :
    ∃ X a, w.1.col l ≠ a ∧ w.1.col l' = w.1.col l ∧ ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f = a ∧ (plc r α c t f).2 = row X (rk (palette w.1.col) a) := by
  obtain ⟨X, M⟩ := h.midway
  have three : ∀ i j k : Fin w.1.n, w.1.col i ≠ w.1.col j → w.1.col i ≠ w.1.col k → w.1.col j = w.1.col k := fun i j k h1 h2 => by_contra fun h3 => by
    have h4 : 2 < (palette w.1.col).card := Finset.two_lt_card.2 ⟨_, mem_palette w.1.col i, _, mem_palette w.1.col j, _, mem_palette w.1.col k, h1, h2, h3⟩
    omega
  have ab : ∀ f, Inner w.1.n (plc r α c t f).1 → w.1.col f ≠ w.1.col l ∧ w.1.col f ≠ w.1.col l' := fun f hf =>
    ⟨M.absent f (D.inner 0 hf) l (.inl rfl), M.absent f (D.inner 0 hf) l' (.inr rfl)⟩
  obtain ⟨g, -, -, -, hg⟩ := SevenHaltSix.foll_ne M.team n6 D.even l l l
  have hg := SevenLooseHalt.inner_of M.team hg
  have h1 := ab g hg
  refine ⟨X, w.1.col g, h1.1.symm, (three g l l' h1.1 h1.2).symm, fun f hf => ?_⟩
  have h2 : w.1.col f = w.1.col g := (three l f g (ab f hf).1.symm h1.1.symm)
  have h3 := M.rows f hf.foll
  refine ⟨h2, ?_⟩
  rw [← h2]
  unfold gap rowOf at h3
  linarith

/-! ## Items (2) and (3): the reductions -/

/-- **The number of epochs**: those of `SevenLastJoined.over_or_left_joined`, of `SevenLastManyEightRest.over_or_never_ready`, and of `over_or_homeSmall`. -/
def bareEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  joinedEpochs n κ ρ H J N S + ((statesEpochs n κ ρ H J N S + SevenLastManyEightRest.restEpochs J N) + SevenLastHomeRest.restEpochs J N S)

/-- **A call at the first last step, with both leaders on their base columns and their targets too**, any palette: over in time; or there are three or more colours, and `HueLeft` or `EightLeft`. -/
theorem over_or_crowd (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (two : TwoPending r α c t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ CrowdLeft r α c b b' l l' J N s T t := by
  have noA : ¬ ¬ ∃ g, SevenLooseCut.Called r α c t g ∧ SevenLastManyTrue.Home r α c t := fun h => h (call.imp fun g hg => ⟨hg, fun β p hp => (home β p hp).1⟩)
  have noB : ¬ ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β := fun ⟨β, p, hp, h⟩ => h (home β p hp).2
  rcases (SevenLastManyEight.card_ge D).eq_or_lt with card | card
  · refine (over_or_bare D n8 hF hH hN hJ card.symm K (epochs_fewer hE (Nat.le_add_right _ _))).imp id ?_
    rintro ⟨t', a1, -, a3, a4, h⟩
    obtain rfl := first_same st St first a1 a3 a4
    exact (h.elim noA noB).elim
  refine (over_or_never_ready D n8 hF hH hN hJ K hE).imp id ?_
  rintro ⟨calm, T', hT', h⟩
  refine ⟨card, two, home, call, ?_⟩
  rcases h with ⟨t', a1, -, a3, a4, h⟩ | ⟨-, h8, t', a1, a2, h⟩
  · obtain rfl := first_same st St first a1 a3 a4
    rcases h with h | h | ⟨-, h⟩
    exacts [(noA h).elim, (noB h).elim, .inl h]
  · exact .inr ⟨⟨h8, t', a1, a2.trans (epochs_le hT'), h⟩, calm⟩

/-- **Item (3): from a rest, every even `n ≥ 8`, any palette**: over in time, or `HuesLeft` at the first last step. -/
theorem over_or_huesLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesLeft r α c e b b' l l' J N s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have left := fun T' => over_or_left_joined (T := T') D n8 hF hH hN hJ K
  have crowd := fun t => over_or_crowd (t := t) (T := T) D n8 hF hH hN hJ K
  have small := fun t => over_or_homeSmall (t := t) (T := T) D n8 hF hH hN hJ K
  unfold bareEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N = L₂ at hE crowd
  generalize SevenLastHomeRest.restEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE small
  have hE₀ : r.EpochsBetween L₂ s T := epochs_fewer hE (by omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  obtain ⟨s₀, t, tT, S, h⟩ := (left T₁ hE₁).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h1 h2 => S.first v (S.root.trans h1) h2
  refine .inr ⟨s₀, t, tT.trans T1, S, ?_⟩
  have astray : Astray r α c s₀ t → StopLeft r α c e b b' l l' s₀ t := fun A => by
    refine .inl ⟨A, (small t S.late first S.step (A.home b l (D.lead t)) (A.home b' l' (D.lead' t)) ?_ (epochs_earlier tT (epochs_fewer hE₂ (by omega)))).resolve_left hO⟩
    obtain ⟨β, p, hp, off, -⟩ := A.off
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl off, .inr off]
  rcases h with h | ⟨two, h | h | ⟨home, h⟩⟩
  · exact .inl (astray h.toAstray)
  · exact .inl (.inr ⟨two, h.elim (fun k => k.quiet) fun k => k.quiet, .inl h⟩)
  · exact .inl (astray h)
  by_cases call : ∃ g, SevenLooseCut.Called r α c t g
  · exact .inr ((crowd t S.late S.step first two home call hE₀).resolve_left hO)
  · refine .inl (.inr ⟨two, fun g hg => call ⟨g, hg⟩, .inr ⟨home, h.resolve_right ?_⟩⟩)
    rintro ⟨g, a, X, hg, -⟩
    exact call ⟨g, hg⟩

/-- **Item (2): from a rest, every even `n ≥ 8`, two colours**: over in time, or `BareLeft` at the first last step. -/
theorem over_or_bareLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (K : RestRooted r α c b b' l l' s) (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ BareLeft r α c e b b' l l' s T := by
  refine (over_or_huesLeft D n8 hF hH hN hJ K hE).imp id ?_
  rintro ⟨s₀, t, tT, S, h⟩
  refine ⟨s₀, t, tT, S, h.resolve_right fun k => ?_⟩
  have := k.many
  omega

/-- **Item (3) from the start of a run** in a frame with no leader outside at time `0`. -/
theorem start_or_huesLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ HuesLeft r α c e b b' l l' J N 0 T := by
  have left := over_or_huesLeft D n8 hF hH hN hJ
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

/-- **Item (2) from the start of a run** in a frame with no leader outside at time `0`, two colours. -/
theorem start_or_bareLeft (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ BareLeft r α c e b b' l l' 0 T := by
  have left := over_or_bareLeft D n8 hF hH hN hJ card
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastBareJoin

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
