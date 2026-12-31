module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightSameLowLeft
public import MobilityMatters.Survey.Separation.Async.SevenLastHueAfterOld
public import MobilityMatters.Survey.Separation.Async.SevenLastLeadLeft

/-!
# Even teams, eight robots, C1 with three or more colours: the residual `LeaderLeft`, case C2 closed and the other cases made smaller

Hub task 8102, after 8083 (`SevenLastManyEightSameLowLeft.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, `n = 8`, three or more colours, the class `HomeLed`: from a rest the start is over in time, or `HomeRayLeft` (other tasks), or
`LeaderLeftSmall`, which is part of `LeaderLeft` and stays OPEN.  Of the cases of `LeaderLeft`, C2 with the true colour is settled, a leader strictly inside does not occur, and the last step of a leader with both leaders home is smaller.**

`t` is the first last step after a rest, and `X` the level that the robot reads which looks at `t`.  A target is *old* if it is not the place of the robot.  `offRows` is the set of the followers with a target more than `1/4` off the row under `X`.

## The cases of `LeaderLeft`, and the files that treat them

| Case at `t` | Earlier files | Here |
|---|---|---|
| **(A0)** a leader makes the last step, at most one follower has an old target | `SevenLastJoined`, any palette: over in time | used |
| **(W)** a leader makes the last step, the other one is strictly inside, two old targets or more | `SevenLastStepLeft`, `SevenLastLeadLeft`, any palette: `WithinBad` is left | does not occur in `HomeLed` (`leaderLeft_within`) |
| **(L)** a leader makes the last step, both leaders and their targets are home, two old targets or more | the same files, any palette: `LeadBad` is left; `SevenLastLeadBad` to `SevenLastLeadEight` go on, for two colours only | smaller: `LeaderLeftClose` (`leaderLeft_aside`) |
| **(B)** both leaders are home, a target of a leader is off its base column | `SevenLastBareJoin`, any palette: `HomeSmall` is left, that is `OutFar` or `InLess`; the files `SevenLastHomeOut*` and `SevenLastHomeIn*` go on with these | unchanged: `Astray` with `HomeSmall` |
| **(C)** C2 with the true colour, both leaders and their targets home | `SevenLastHueLeft` to `SevenLastHueAfterOld`: over in time, or C1 | settled: over in time without C1 (`leaderLeft_hue`), and with C1 over in time or `HomeRayLeft` (`leaderLeft_ray`) |

## Why

* **(C)**.  By `SevenLastHueAfterOld.over_or_eight` the start is over in time, or C1 holds at `t` too.  With C1 the state at `t` is `HomeState` with `Floors`, whatever else holds, and the reductions of tasks 7931 to 8083 start from this state.  Their joins start from the rest
  and put a state with C1 and C2 into either of the two alternatives, so they are run again here from `t`.
* **(W)**.  If a leader makes a last step while the other one is strictly inside, no follower has the colour of a leader (`Midway.absent`); in `HomeLed` two followers have.
* **(L)**.  `LeadBad` has two kinds: every follower outside `offRows` that rests on its row is `First`; or a target is `3/4` or more below its row, and the followers outside `offRows` have one colour.  In the second kind let some follower outside `offRows` rest on its row and not be `First`.
  If also some follower of `offRows` is `Aside` (its place and its target are on one side of each row on which a service can want it), the start is over by `SevenLastHueLeft.over_of_asideFollower`.  That theorem was used before for a last step of a follower only.

## Status

*Duo* is `D : Duo` (an admitted run of an even team with two leaders `l`, `l'` on the bases `b`, `b'`).  *Bounds* are `hF : IsFrame` at the start, `hH : Low` with the bound `H`, and `hN`, `hJ` (`N`, `J` large for `H`, the number `κ` of colours and `δ / α`); *Bounds+* are the same with `H + 1` in `hN`, `hJ`.
*Rooted* is `K : RestRooted` at `s`.  *First* is `st : s ≤ t`, `St : LastStep` at `t` and `first` (no last step from `s` on before `t`).  *Stopped* is `S : Stop` (the first last step `t` with the rest `s₀` before it).  *Home* is `home`: both leaders and their targets are on the base columns at `t`.
`hE` is always the number of epochs up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_leaderLeft`** | Duo, `n8 : n = 8`, Bounds+, Rooted, `W : HomeLed`, `c3 : 3 ≤ κ`, `leaderLeftEpochs` epochs from `s` | PROVED here, over time: over, or `LeaderLeftSmall`, or `HomeRayLeft`; the last two are OPEN |
| **`leaderLeft_hue`** (case C without C1) | Duo, `n8 : 8 ≤ n`, Bounds, Rooted, First, `many : 3 ≤ κ`, Home, `call` (a follower is called at `t`), `free` (C1 fails at `t` for each reading), epochs from `s` | PROVED here, over time: over |
| **`leaderLeft_ray`** (C1, with or without C2) | Duo, `n8 : n = 8`, Bounds+, Rooted, `W : HomeLed`, `c3 : 3 ≤ κ`, Stopped, Home, `call`, `V : Views`, `c1 : C1`, `hL` (epochs from `s`), `hE` (`rayEpochs` epochs from `t`) | PROVED here, over time: over, or `HomeRayLeft`, which is OPEN |
| **`leaderLeft_within`** (case W) | `W : HomeLed`, `h : Within` | PROVED here, one state: a contradiction |
| **`leaderLeft_aside`** (case L) | Duo, `n8 : 8 ≤ n`, Bounds, Stopped, Home, `pres : Present`, `L : LeadBad`, `J + N + 6` epochs from `t` | PROVED here, over time: over, or `LeaderLeftClose`, which is OPEN |
| `leaderLeft_step` | Duo, `n8 : 8 ≤ n`, Bounds, `W : HomeLed`, Stopped, `h : StepLeft`, epochs from `t` | PROVED here, over time: over, or both leaders home with `LeadStep` and `LeaderLeftClose` |
| **`LeaderLeftSmall.old`** | `h : LeaderLeftSmall` | PROVED here: it is part of `LeaderLeft` |
| `LeaderLeftClose.bad` | `h : LeaderLeftClose` | PROVED here: it is part of `LeadBad` |
| `leaderLeft_present` | `W : HomeLed` | PROVED here |
| `LeaderLeftClose`, `LeaderLeftSmall`, `rayEpochs`, `leaderLeftEpochs` | | DEFINED |

No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **`LeaderLeftSmall`**, OPEN, in both parts:
  * **(B)** `Astray` with `HomeSmall`: both leaders home, a target of a leader outside (`OutFar`) or strictly inside (`InLess`).  Nothing new is proved about it here, and the smaller residuals of the files `SevenLastHomeOut*`, `SevenLastHomeIn*` are not joined in;
  * **(L)** `LeadStep` with `LeaderLeftClose`: a target of a follower is forbidden, and either every follower outside `offRows` that rests on its row is `First`, or a target is `3/4` or more below its row, the followers outside `offRows` have one colour, and no follower of `offRows` is `Aside`.
* **`HomeRayLeft`**: OPEN, of other tasks.  So it is not proved that the start is over in the class `HomeLed`.
* **Whether an admitted run with `n = 8` and three or more colours reaches a state of `LeaderLeft`**, one of the closed cases, or `LeaderLeftSmall`: neither shown nor excluded.  That `LeaderLeftSmall` is strictly smaller than `LeaderLeft` is not proved as a statement on runs.
* Outside `HomeLed`: case (W) stays as `SevenLastLeadLeft.WithinBad`, and C1 as in the earlier files; `leaderLeft_hue` and `leaderLeft_aside` do not need `HomeLed`.
* Two colours only (`κ ≤ 2`); `n ≥ 10` in `over_or_leaderLeft`; starts that are not `RestRooted`; a start with a leader outside.
* An admitted run that is never over: none is given and none is claimed.  The numbers of epochs are not claimed to be sharp.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows and the signals of the leaders on p. 188), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastManyEightLeaderLeft

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenOver (offs_self)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy)
open SevenSeenService (halfOf mem_half)
open SevenHaltSix (Fit)
open SevenLooseBreak (Opn Low)
open SevenLooseHalt (inner_of ne_of)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLoosePending (team_le)
open SevenLastFalls (Views gap_eq)
open SevenLastPending (Present TwoHues Aside leftEpochs)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyStates (statesEpochs)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLastAloneAfter (darkEpochs)
open SevenLastJoined (Stop TwoPending LeadStep Astray Within first_same)
open SevenLastBareJoin (StepLeft HomeSmall bareEpochs)
open SevenLastStepLeft (Mono stepEpochs)
open SevenLastLeadLeft (LeadBad over_or_stepBad)
open SevenLastHueLeft (over_of_asideFollower)
open SevenLastHueAfterOld (over_or_eight over_or_huesEight)
open SevenLastManyEightTwoWear (HomeLed)
open SevenLastManyEightHomeNext (HomeNextWith HomeRayLeft homeNext_of_floors)
open SevenLastManyEightHomeState (HomeFloorsLeft state_with_floors)
open SevenLastManyEightHomeFirst (firstEpochs homeFirst_of_next)
open SevenLastManyEightSameMeets (sameMeets_of_first)
open SevenLastManyEightSameApart (SameApartFloor sameApart_floors sameApart_of_same)
open SevenLastManyEightSameLow (sameLow_of_apart)
open SevenLastManyEightSameLowLeft (sameLowLeft_over)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-! ## 1. A follower is called: case C2, and C1 -/

/-- **C2 at the first last step, without C1**, every even `n ≥ 8`, three or more colours: if a follower is called at `t` while both leaders and their targets are home, and C1 fails for each reading of a called follower, then the start is over in time.  C2 itself is not needed as a
hypothesis: what is not C1 is over. -/
theorem leaderLeft_hue (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (st : s ≤ t) (St : LastStep r α c t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (many : 3 ≤ (palette w.1.col).card)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : ∃ g, SevenLooseCut.Called r α c t g)
    (free : ∀ g a X, SevenLooseCut.Called r α c t g → Views w.1.col (plc r α c t) g a X → ¬ C1 r α c X t)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastManyEightRest.restEpochs J N + SevenLastHueAfter.afterEpochs J N) s T) :
    ∃ u ≤ T, Over r α c u := by
  refine (over_or_eight D n8 hF hH hN hJ K st St first many home call hE).resolve_right ?_
  rintro ⟨-, t', h1, -, h3, h4, -, g, a, X, h5, h6, -, h7, -⟩
  obtain rfl := first_same st St first h1 h3 h4
  exact free g a X h5 h6 h7

/-- The epochs of `leaderLeft_ray` after the first last step. -/
def rayEpochs (J N S : ℕ) : ℕ := darkEpochs J N + (firstEpochs J N S + (2 + SevenLastManyEightCalls.callEpochs J N)) + (N + 2 + 1)

/-- **C1 at the first last step, eight robots, the class `HomeLed`, three or more colours**, whether C2 holds too or not: the start is over in time, or `HomeRayLeft`.  These are the steps of tasks 7931 to 8083, from the state at `t`. -/
theorem leaderLeft_ray (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (S : Stop r α c b b' l l' s₀ s t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (c1 : C1 r α c X t)
    (hL : r.EpochsBetween (leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 2 + 1)) s T)
    (hE : r.EpochsBetween (rayEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ u ≤ T, Over r α c u) ∨ HomeRayLeft r α c b b' e l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  unfold rayEpochs at hE
  have E₁ : r.EpochsBetween (darkEpochs J N) t T := epochs_fewer hE (by omega)
  have E₂ : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1) + (2 + SevenLastManyEightCalls.callEpochs J N)) t T := epochs_fewer hE (by omega)
  have E₃ : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T := epochs_fewer E₂ (Nat.le_add_right _ _)
  have E₄ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (Nat.le_add_left _ _)
  have JK := S.order fun β p hp => by rw [(home β p hp).2, offs_self]
  have st₀ := S.root.trans S.late
  have first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h1 h2 => S.first v (S.root.trans h1) h2
  have e1 := (home b l (D.lead t)).1
  have e2 := (home b' l' (D.lead' t)).1
  have F := state_with_floors O n8 hH hN₀ st₀ S.rest JK S.first (fun β p hp => (home β p hp).1) call V W E₄ c1
  have h₁ : HomeFloorsLeft r α c b b' l l' s t := ⟨t, S.late, le_rfl, S.step, first, home, g, a, X, call, V, c1, F⟩
  have G : HomeNextWith r α c b b' l l' (fun p p' g a X t => a = w.1.col g → SameApartFloor r α c (plc r α c t p).1 (plc r α c t p').1 g X t) s t := by
    refine ⟨t, S.late, le_rfl, S.step, first, home, g, a, X, call, V, c1, ?_⟩
    rcases F with ⟨Z, Y⟩ | ⟨Z, Y⟩
    · exact .inl ⟨Z, Y, fun ag => by rw [e1, e2]; exact sameApart_floors O n8.ge hH hN₀ E₄ st₀ S.rest JK S.first Z ag⟩
    · exact .inr ⟨Z, Y, fun ag => by rw [e1, e2]; exact sameApart_floors O.symm n8.ge hH.symm hN₀ E₄ st₀ S.rest (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) S.first Z ag⟩
  have h₂ := (homeNext_of_floors D n8.ge hF hH hN hJ W h₁ E₁).resolve_left hO
  have h₃ := (homeFirst_of_next D n8.ge hF hH hN hJ h₂ E₃).resolve_left hO
  have h₄ := (sameMeets_of_first D n8.ge hF hH hN hJ h₃ E₃).resolve_left hO
  rcases sameApart_of_same D n8.ge hF hH hN hJ W c3 h₄ G E₂ with h | h | h
  · exact .inl h
  · have h₅ := (sameLow_of_apart D n8.ge hF hH hN₀ hJ₀ K h hL).resolve_left hO
    exact .inl (sameLowLeft_over D n8.ge hF hH hN₀ hJ₀ c3 K h₅ hL)
  · exact .inr h

/-! ## 2. A leader makes the last step -/

/-- In the class `HomeLed` the colours of both leaders occur among the followers. -/
theorem leaderLeft_present (W : HomeLed r α c b b' l l') : Present r α c l l' := by
  obtain ⟨⟨f, h1, -, h2⟩, f', h1', -, h2'⟩ := W
  rintro p (rfl | rfl)
  exacts [⟨f, h1, h2⟩, ⟨f', h1', h2'⟩]

/-- **No last step of a leader while the other one is strictly inside, in the class `HomeLed`**: at such a step no follower has the colour of a leader. -/
theorem leaderLeft_within (W : HomeLed r α c b b' l l') (h : Within r α c e b b' l l' t ∨ Within r α c e b' b l' l t) : False := by
  obtain ⟨f, h1, h2⟩ := leaderLeft_present W l (.inl rfl)
  rcases h with h | h
  · obtain ⟨X, M⟩ := h.midway
    exact M.absent f h1 l (.inl rfl) h2
  · obtain ⟨X, M⟩ := h.midway
    exact M.absent f h1 l (.inr rfl) h2

/-- **What is left of `SevenLastLeadLeft.LeadBad`** if the colours of both leaders occur among the followers, a condition on the state at `t`: a leader reads `X` in a final view, some target of a follower is forbidden (`Fit`), in each half some follower is outside `offRows`, and one of these is true.
1. Every follower outside `offRows` that rests on its row is `First` beside `offRows`.
2. Some target is `3/4` or more below its row, all followers outside `offRows` have one colour, and no follower of `offRows` is `Aside`. -/
def LeaderLeftClose (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Mono r α c l l' ∧ ∃ X, (∃ β p a, Leads (plc r α c t) β p ∧ a ∈ palette w.1.col ∧ InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X) ∧
    (∃ f, Inner w.1.n (plc r α c t f).1 ∧ ¬ Fit w.1.col (plc r α c t) f ((tgt r α c t f).2 - rowOf w.1.col X f)) ∧
    (∃ k ∈ halfOf (plc r α c t) b, k ∉ offRows r α c X t) ∧ (∃ k ∈ halfOf (plc r α c t) b', k ∉ offRows r α c X t) ∧
    ((Present r α c l l' ∧ ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
        SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k) ∨
      ((¬ TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)) ∧
        ∀ j ∈ offRows r α c X t, ¬ Aside r α c j (offRows r α c X t) X (plc r α c t) t))

/-- **Containment**: it is part of `LeadBad`. -/
theorem LeaderLeftClose.bad (h : LeaderLeftClose r α c b b' l l' t) : LeadBad r α c b b' l l' t := by
  obtain ⟨h1, X, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, X, h2, h3, h4, h5, h6.imp id And.left⟩

/-- **`LeadBad` with a follower that is `Aside` ends the start**, every even `n ≥ 8`, any palette, if the colours of both leaders occur among the followers: over in time, or `LeaderLeftClose`. -/
theorem leaderLeft_aside (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : Stop r α c b b' l l' s₀ s t)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (pres : Present r α c l l') (L : LeadBad r α c b b' l l' t)
    (hE : r.EpochsBetween (J + N + 6) t T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeftClose r α c b b' l l' t := by
  refine or_iff_not_imp_left.2 fun hO => ?_
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨mono, X, ⟨β, p, a, hp, ha, hI⟩, bad, ⟨k₁, hk₁, kM₁⟩, ⟨k₂, hk₂, kM₂⟩, h⟩ := L
  refine ⟨mono, X, ⟨β, p, a, hp, ha, hI⟩, bad, ⟨k₁, hk₁, kM₁⟩, ⟨k₂, hk₂, kM₂⟩, ?_⟩
  rcases h with h | ⟨hues, f, hf, far⟩
  · exact .inl h
  by_cases firsts : ∀ k, k ∉ offRows r α c X t → Inner w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → gap w.1.col (plc r α c t) X k = 0 →
      SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k
  · exact .inl ⟨pres, firsts⟩
  refine .inr ⟨⟨hues, f, hf, far⟩, fun j₁ inM out => hO ?_⟩
  push Not at firsts
  obtain ⟨k, kM, hk, kt, k0, free⟩ := firsts
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have sink := S.loose.sink
  have tm := team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  -- a second follower outside `offRows`
  obtain ⟨j, hj, jM, ne⟩ : ∃ j, Inner w.1.n (plc r α c t j).1 ∧ j ∉ offRows r α c X t ∧ j ≠ k := by
    have h12 : k₁ ≠ k₂ := fun h => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hk₁).1) (mem_half.1 hk₁).2 (h ▸ (mem_half.1 hk₂).2))
    by_cases h : k₁ = k
    · exact ⟨k₂, inner_of tm (mem_half.1 hk₂).1, kM₂, fun h' => h12 (h.trans h'.symm)⟩
    · exact ⟨k₁, inner_of tm (mem_half.1 hk₁).1, kM₁, h⟩
  have r0 : ∀ i, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col i) := fun i => by exact_mod_cast rk_pos (mem_palette w.1.col i)
  have near : ∀ i, Inner w.1.n (plc r α c t i).1 → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun i hi => by
    have := SevenSeenInside.final_near hI hi (ne_of tm hi.foll hp)
    rwa [SevenSeenOver.lev_gap] at this
  have e0 : ∀ i, gap w.1.col (plc r α c t) X i = (plc r α c t i).2 - rowOf w.1.col X i := fun i => rfl
  have low : ∀ i, Inner w.1.n (plc r α c t i).1 → (plc r α c t i).2 < X - 1 / 4 ∧ (tgt r α c t i).2 < X - 1 / 4 := fun i hi => by
    have h2 := (abs_le.1 (near i hi)).2
    rw [gap_eq] at h2
    have h1 : (plc r α c t i).2 < X - 1 / 4 := by linarith [r0 i]
    exact ⟨h1, (sink i hi).trans_lt h1⟩
  have dp : ∀ i, Inner w.1.n (plc r α c t i).1 →
      -((palette w.1.col).card + 1 : ℝ) ≤ gap w.1.col (plc r α c t) X i ∧ -((palette w.1.col).card + 1 : ℝ) ≤ (tgt r α c t i).2 - rowOf w.1.col X i := fun i hi => by
    have h2 := (abs_le.1 (near i hi)).1
    have h3 := SevenLastPending.depth O (D.inner 0 hi) t (epochs_le hE)
    have h4 := e0 i
    constructor <;> linarith
  exact over_of_asideFollower (M := offRows r α c X t) (k := k) (j := j) (j₁ := j₁) (f := f) (D₀ := (palette w.1.col).card + 1) (Ξ := X) D (by omega) hF hH hN (by linarith) (by linarith) home
    (fun i hi => (mem_off.1 hi).1) hk kM hj jM ne free k0 (by rw [kt]; exact k0) (fun i hi hi' => ⟨near i hi', not_lt.1 fun h => hi (mem_off.2 ⟨hi', h⟩)⟩) low dp inM out hf
    (le_abs.2 (.inr (by linarith))) hE

/-- **`StepLeft` at the first last step in the class `HomeLed`**, every even `n ≥ 8`, any palette: the start is over in time, or both leaders are home with their targets, a leader makes the last step, and `LeaderLeftClose` holds. -/
theorem leaderLeft_step (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') (S : Stop r α c b b' l l' s₀ s t)
    (h : StepLeft r α c e b b' l l' t) (hE : r.EpochsBetween (stepEpochs J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧ LeaderLeftClose r α c b b' l l' t) := by
  rcases over_or_stepBad D n8 hF hH hN hJ S h hE with h | h
  · exact .inl h
  rcases h.kind with k | ⟨home, St, L⟩
  · exact (leaderLeft_within W (k.imp And.left And.left)).elim
  · exact (leaderLeft_aside D n8 hF hH hN hJ S home (leaderLeft_present W) L (epochs_fewer hE (by unfold stepEpochs; omega))).imp id fun h => ⟨home, St, h⟩

/-! ## 3. The smaller residual -/

/-- **What is left of `LeaderLeft`** in the class `HomeLed`: at the first last step `t` no follower is called or a target of a leader is off its base column, and one of these is true.
1. Both leaders are home, a target of a leader is off its base column (`Astray`), and `HomeSmall` holds for one of the leaders.
2. Two followers have old targets, no follower is called, both leaders are home with their targets, a leader makes the last step, and `LeaderLeftClose` holds. -/
def LeaderLeftSmall (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ ((Astray r α c s₀ t ∧ (HomeSmall r α c b b' l l' t ∨ HomeSmall r α c b' b l' l t)) ∨
    (TwoPending r α c t ∧ (∀ g, ¬ SevenLooseCut.Called r α c t g) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ LeadStep r α c t ∧
      LeaderLeftClose r α c b b' l l' t))

/-- **Containment**: the smaller residual is part of `LeaderLeft`. -/
theorem LeaderLeftSmall.old (h : LeaderLeftSmall r α c b b' l l' s T) : LeaderLeft r α c s T := by
  obtain ⟨s₀, t, tT, S, h⟩ := h
  refine ⟨t, S.late, tT, S.step, fun v h1 h2 => S.first v (S.root.trans h1) h2, ?_⟩
  rcases h with ⟨A, -⟩ | ⟨-, quiet, -⟩
  · obtain ⟨β, p, hp, off, -⟩ := A.off
    exact .inr (.inl ⟨β, p, hp, off⟩)
  · exact .inl fun ⟨g, hg, _⟩ => quiet g hg

/-- The epochs of `over_or_leaderLeft`. -/
def leaderLeftEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ :=
  (bareEpochs n κ ρ H J N S + SevenLastHueAfter.afterEpochs J N) + ((leftEpochs n κ ρ H J N S + (N + 2 + 1)) + (rayEpochs J N S + stepEpochs J N S))

/-- **From a rest, eight robots, the class `HomeLed`, three colours or more**: the start is over in time, or `LeaderLeftSmall`, or `HomeRayLeft`.  It is `over_or_sameLowLeft` of task 8083 with the smaller residual in the place of `LeaderLeft`, and with more epochs. -/
theorem over_or_leaderLeft (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (leaderLeftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeftSmall r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  have hN₀ : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α) := by linarith
  have hJ₀ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α) := by linarith
  have hues := fun T' => over_or_huesEight (T := T') D n8.ge hF hH hN₀ hJ₀ K
  have step := fun s₀ t => leaderLeft_step (s₀ := s₀) (s := s) (t := t) (T := T) D n8.ge hF hH hN₀ hJ₀ W
  have ray := fun s₀ t g a X => leaderLeft_ray (s₀ := s₀) (t := t) (T := T) (g := g) (a := a) (X := X) D n8 hF hH hN hJ K W c3
  unfold leaderLeftEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize bareEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + SevenLastHueAfter.afterEpochs J N = L₁ at hE hues
  generalize leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 2 + 1) = L₂ at hE ray
  generalize rayEpochs J N (SevenStartEnds.size δ w.1) = L₃ at hE ray
  generalize stepEpochs J N (SevenStartEnds.size δ w.1) = L₄ at hE step
  have hL : r.EpochsBetween L₂ s T := epochs_fewer hE (by omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases hues T₁ hE₁ with ⟨u, hu, h⟩ | ⟨s₀, t, tT, S, (h | h) | C⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  · exact .inr (.inl ⟨s₀, t, tT.trans T1, S, .inl h⟩)
  · exact (step s₀ t S h (epochs_earlier tT (epochs_fewer hE₂ (by omega)))).imp id fun k => .inl ⟨s₀, t, tT.trans T1, S, .inr ⟨h.two, h.quiet, k⟩⟩
  · obtain ⟨-, t', h1, -, h3, h4, -, g, a, X, call, V, -, c1, -⟩ := C.eight
    obtain rfl := first_same S.late S.step (fun v h1 h2 => S.first v (S.root.trans h1) h2) h1 h3 h4
    exact (ray s₀ t' g a X S C.home call V c1 hL (epochs_earlier tT (epochs_fewer hE₂ (by omega)))).imp id .inr

end SevenLastManyEightLeaderLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
