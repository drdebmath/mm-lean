module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightState
public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCast
public import MobilityMatters.Survey.Separation.Async.SevenLastHueLast

/-!
# Even teams, C1 with three or more colours: a wider class for which `EightLeft` does not occur, and one residual statement

Hub task 7866, after 7855 (`SevenLastManyEightState.lean`) and 7848 (`SevenLastManyEightCast.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: for the class `NearLed`, which contains `FewLed`, case C1
does not occur at the first last step after a rest; and the results of the two tasks are joined into one residual statement, `ReachLeft`.  For all other colours `EightLeft` stays OPEN.**

## The class: `NearLed`

At most one follower wears the colour of a leader (of either one), and **every follower of higher rank than some leader has a farther follower in its half**, that is, one farther from the base column of the leader of this half.

* `FewLed` (task 7855) asks that no follower has a higher rank than a leader (`near_of_few`).  Task 7855 left "one wearer of a leader's colour and a follower of higher rank" open; here it is closed but for the farthest follower of a half.
* Example, by hand: both leaders have rank `2`, the followers of each half, from the nearest to the farthest, the ranks `1`, `3`, `1`.
* With at most one wearer and any ranks (`OneWears`), C1 leaves one pattern (`farthest_of_one`, `Farthest`): the follower `g` that is called is the farthest one of its half, it reads the colour of a leader, of lower rank than its own, and
  all others of its half are pending.

## The proof

`t` is the first last step, `g` reads the colour `a` and the level `X`.  A follower with an old target is *pending*.  The count is that of `SevenLastManyEightState.count_few`; it uses the ranks at one place only, when the two others `q`, `q'` of
the half of `g` are pending, `q'` the farther one and called wrongly.  Then `a` has a lower rank than `g`, so `g` is at least `3/4` over its row under `X`.

* **`g` is the nearest**: `q` is called rightly, so `g` is not higher over its row than the target of `q` is over the row of `q`, which is less than `1/4`.
* **`g` is between `q` and `q'`** (`between_low`, the new step).  At the last call of `q'`, at `x`, `g` is on its row under the level `Y` of this call, so `Y ≥ X + 3/4`.
  * The open gate of `q'` says that the other half fits `Y` at `x` too (`SevenLastHueLast.call_sees`).  At `t` this half is within `1/4` of its rows under `X`.  Its follower `f` that is neither the nearest one nor called wrongly has sunk,
    so it was called, rightly, at a level `Y₄` within `1/4` of `X`; and after `x`, since the nearest one is on its row under `Y₄` at that call, but not lower than its row under `Y` at `x`.
  * The open gate of `f` says that `g` fits `Y₄`.  It is over its row under `Y₄`.  Its leader is not at the signal point of `g`, by the call of `q'` (`shut_near`).  So `g` is at `Y₄`, which is over its place at `t`: it was called, not
    after `x` (`no_nearer`), and before `x` only for a target not under its place at `x`.  This is impossible.
* **`g` is the farthest: OPEN.**  By hand: `g` may stop above its row, or be called after `q'` at a higher level, and then its leader can come down before the call of `f`.  No such state is known, and none is excluded.

## The residual statement: `ReachLeft`

* Before a time `T'` with `1 + restEpochs` epochs left there is `LeaderLeft`, or `EightFar`: `EightLeft` with three or more colours outside `NearLed`; if at most one follower wears a leader's colour, then with the pattern `Farthest`; if none does, then with
  all followers but the called one exactly on their rows (`SevenLastManyEightCast.eight_bare`).
* And for `Graded` colours, every state `Bunch` with `Sides` with `castEpochs` epochs left has a follower under way or a leader that may climb, and leads to `OldCall` within its first epoch (`over_of_bunch`, `over_or_old_graded`).

## Simulation, evidence and no proof

Nothing was computed for this task.  From task 7855 (scripted runs of task 7805, exact arithmetic, `n = 8`, all colourings, one family of runs): in all 308 states with C1 for three colours and all 5944 for four, two or more followers wear colours of
leaders.  So neither `NearLed` nor the open pattern `Farthest` with one wearer was met.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *Rest* is `st : s₀ ≤ t` and `still`
(all robots rest at `s₀`).  *Way* is `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Halves* are `S`, `S' : Side` (both halves of the run in numbers).  *Home* is `home` (the leaders are
on their base columns at `t`), *call* is `call` (`g` is called at `t`), *view* is `V : Views` (`g` reads `a` and `X`), *sink* says that no follower has a target above its place at `t`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_reach`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time: over, or `ReachLeft`, whose parts `LeaderLeft`, `EightFar`, `OldCall` are OPEN |
| **`over_or_left_near`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : NearLed`, `huesEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, which is OPEN |
| **`no_c1_of_near`** | Open, `8 ≤ n`, Low, `hN`, Rest, Way, Home, call, view, `K : NearLed`, `N + 3` epochs from `t` | PROVED here: not `C1` |
| **`farthest_of_one`** | the same with `K : OneWears`, and `c1 : C1` | PROVED here: `Farthest`, and `a` is the colour of a leader |
| `over_or_left_far` | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs` epochs | PROVED here, over time; `LeaderLeft` and `EightFar` are OPEN |
| `over_or_left_one` | the same with `W : OneWears`, `huesEpochs` epochs | PROVED here, over time; `LeaderLeft` and `FarLeft` are OPEN |
| `between_low` | Open, `8 ≤ n`, `t ≤ T`, Rest, Halves, `JK` (`Indoors` only), `hi` (followers stay followers), `hg`, `hj`, `gj` (`j` is farther than `g` in the half of `b`), `gν` (`g` is not the nearest), `old`, `lo` (`j` is pending, its target is lower), `yj` (`j` at most `1/4` over its row), `yg` (`g` more than `1/4` under `X`), `fit` (the other half within `1/4` of its rows) | PROVED here, over time |
| `between_at` | Open, `8 ≤ n`, `t ≤ T`, Rest, Halves, `JK` (`Indoors` only), sink, view, `hg`, `hi`, `hj`, `ig`, `gj` (`g` is between `i` and `j` in the half of `b`), `old` (`j` is pending) | PROVED here, over time |
| `count_one` | Duo, `tm : Team`, `8 ≤ n`, Home, sink, call, view, `K : OneWears`, `hg` (`g` in the half of `b`), `low`, `third`, `low'` (from `half_pending`), `mid` (from `between_at`), `c1 : C1` | PROVED here, one state |
| `fell` | Duo, `S : Side`, `still`, `hf`, `hi` (a follower of the half), `s₀ ≤ x ≤ m ≤ t`, and `f` is lower at `m` than at `x` | PROVED here, over time |
| `NearLed.not_farthest` | `K : NearLed`, Duo, `tm : Team`, `hi` (`g` is a follower), `hβ` (a base), `ha` (`a` is the colour of a leader) | PROVED here, one state |
| `near_of_few`; `EightFar.hues` | `K : FewLed`; `h : EightFar` | PROVED here, colours and places only |
| `OneWears`, `NearLed`, `Farthest`, `FarLeft`, `EightFar`, `ReachLeft` | | DEFINED |
| From `EightFar` the start is over in time | | OPEN |

Every row marked PROVED is a proof.  No run is given in Lean that satisfies all hypotheses of `over_or_left_near` with three colours.

## Not covered here

* **`EightLeft` with two or more followers that wear colours of leaders**, three or more colours.  All simulated C1 states are of this kind.
* **`EightLeft` with at most one such follower, if `g` is the farthest follower of its half and has a higher rank than the colour of a leader that it reads** (`FarLeft`): not met in the simulation, not excluded.
* **A state with its own target for each follower** that `EightLeft` reaches (item 2 of the task), and that `EightLeft` leads to it in time or that the start is over from it (item 3): not treated.  Instead a class is shown not to occur, which the
  task admits.
* `OldCall`, `OldMove` and `OldLoose` (other tasks); that `EightLeft` leads to a `Bunch`; colours that are not `Graded`, for which `ReachLeft` says nothing about bunches.
* `LeaderLeft`, about which nothing new is proved.
* Starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastManyEightReach

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of statesEpochs wrong_one pending_call)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastManyHuesSmall (EightLeft rung_of_call no_nearer shut_near)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLastManyEightState (Wears FewLed half_pending reads_leader)
open SevenLastManyEightCast (IsFol Graded Bunch BunchLow castEpochs)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightLook (Sides)
open SevenLastManyEightCalls (OldCall)
open SevenLastHueLast (call_sees)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g j p ν ν' : Fin w.1.n} {a : Fin w.1.m} {s₀ s t x T N J : ℕ} {H X : ℝ}

/-! ## 1. A follower between two others of its half -/

/-- **A follower that has sunk was called**, for a target that is not over its place now. -/
theorem fell (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (still : tgt r α c s₀ = plc r α c s₀) (hf : f ∈ halfOf (plc r α c s₀) β) (hi : ∀ u, Inner w.1.n (plc r α c u f).1)
    (h0 : s₀ ≤ x) {m : ℕ} (h : x ≤ m) : m ≤ t → (plc r α c m f).2 < (plc r α c x f).2 →
    ∃ y, s₀ ≤ y ∧ y < m ∧ SevenLooseCut.Called r α c y f ∧ (tgt r α c (y + 1) f).2 ≤ (plc r α c m f).2 := by
  have F := S.flow
  induction m, h using Nat.le_induction with
  | base => exact fun _ h => absurd h (lt_irrefl _)
  | succ m h ih =>
    intro h1 h2
    have h3 : (plc r α c (m + 1) f).2 ≤ (plc r α c m f).2 ∧ (tgt r α c m f).2 ≤ (plc r α c (m + 1) f).2 := F.fall m (by omega) h1 f hf
    by_cases h4 : (plc r α c (m + 1) f).2 = (plc r α c m f).2
    · obtain ⟨y, a1, a2, a3, a4⟩ := ih (by omega) (by rw [← h4]; exact h2)
      exact ⟨y, a1, by omega, a3, by rw [h4]; exact a4⟩
    · obtain ⟨y, a1, a2, a3, a4⟩ := pending_call D (h0.trans h) still (hi m) fun h5 => h4 (le_antisymm h3.1 (by rw [← h5]; exact h3.2))
      exact ⟨y, a1, by omega, a3, by rw [a4]; exact h3.2⟩

/-- **A follower `g` between two others of its half is less than `3/4` over its row**, under any level `X`, if the farther one `j` is pending and not more than `1/4` over its row, `g` is more than `1/4` under `X`, and all followers of
the other half are within `1/4` of their rows. -/
theorem between_low (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (hi : ∀ q β, q ∈ halfOf (plc r α c s₀) β → ∀ u, Inner w.1.n (plc r α c u q).1)
    (hg : g ∈ halfOf (plc r α c s₀) b) (hj : j ∈ halfOf (plc r α c s₀) b) (gj : far (plc r α c s₀) b g < far (plc r α c s₀) b j) (gν : g ≠ ν) (old : tgt r α c t j ≠ plc r α c t j)
    (lo : (tgt r α c t j).2 < (plc r α c t j).2) (yj : (plc r α c t j).2 ≤ X - below w.1.col j + 1 / 4) (yg : (plc r α c t g).2 < X - 1 / 4)
    (fit : ∀ q ∈ halfOf (plc r α c s₀) b', X - below w.1.col q - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ X - below w.1.col q + 1 / 4) :
    (plc r α c t g).2 < X - below w.1.col g + 3 / 4 := by
  by_contra high
  have high := not_lt.1 high
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have bpos : ∀ q, (0 : ℝ) ≤ below w.1.col q := fun q => by unfold below; positivity
  obtain ⟨q₀, W⟩ := wrong_one F S.three S.nn
  obtain ⟨q₁, W'⟩ := wrong_one F' S'.three S'.nn
  have anti : ∀ {q u u'}, q ∈ halfOf (plc r α c s₀) b → s₀ ≤ u → u ≤ u' → u' ≤ t → (plc r α c u' q).2 ≤ (plc r α c u q).2 := fun h h1 h2 h3 => F.anti h h1 h2 h3
  have anti' : ∀ {q u u'}, q ∈ halfOf (plc r α c s₀) b' → s₀ ≤ u → u ≤ u' → u' ≤ t → (plc r α c u' q).2 ≤ (plc r α c u q).2 := fun h h1 h2 h3 => F'.anti h h1 h2 h3
  have νg := F.min g hg gν
  have jν : j ≠ ν := fun h => by rw [h] at gj; exact lt_asymm gj νg
  -- the last call of `j`, at the level `Y`
  obtain ⟨x, h0, h1, call, ez⟩ := pending_call D st still (hi j b hj t) old
  have hC := rung_of_call D S hj h0 h1 call
  obtain ⟨Y, k, k1, k2, -, -, oth, near, -, -⟩ := id hC
  have nν : (plc r α c x ν).2 = Y - below w.1.col ν := near ν F.mem (F.min j hj jν)
  have ng : (plc r α c x g).2 = Y - below w.1.col g := near g hg gj
  have hY : X + 3 / 4 ≤ Y := by linarith [anti hg h0 h1.le le_rfl]
  have gq : g ≠ q₀ := fun h => by
    have h2 : (plc r α c x ν).2 + below w.1.col ν - below w.1.col j ≤ (tgt r α c (x + 1) j).2 := W j hj jν (fun h' => by rw [h, ← h'] at gj; exact lt_irrefl _ gj) x h0 h1 hC
    rw [ez] at h2; linarith
  -- the other half fits `Y` at that call
  obtain ⟨Y₂, _, -, -, -, -, nν₂, -, -, -, see⟩ := call_sees O.symm n8 tT S' S h0 h1 (fun v h2 h3 => (JK v h2 h3).symm) hj call
  obtain rfl : Y₂ = Y := by have := nν₂ jν; linarith
  have up : ∀ q ∈ halfOf (plc r α c s₀) b', Y₂ - below w.1.col q ≤ (plc r α c x q).2 := fun q hq => by
    rcases see q hq with h | h | ⟨h, -⟩
    · have h : (plc r α c x q).2 = Y₂ := h
      linarith [bpos q]
    · exact (show (plc r α c x q).2 = _ from h).ge
    · exact h
  -- a follower of the other half that is neither the nearest one nor called wrongly
  obtain ⟨f, hf, fν, fq⟩ : ∃ f ∈ halfOf (plc r α c s₀) b', f ≠ ν' ∧ f ≠ q₁ := by
    obtain ⟨q, hq, qν⟩ := S'.ex
    by_cases h : q = q₁
    · obtain ⟨f, h2, h3, h4⟩ := S'.three q hq qν
      exact ⟨f, h2, h3, h ▸ h4⟩
    · exact ⟨q, hq, qν, h⟩
  obtain ⟨x₂, i0, i1, call₂, i3⟩ := fell D S' still hf (hi f b' hf) h0 h1.le le_rfl (by linarith [up f hf, (fit f hf).2])
  have hC₂ := rung_of_call D S' hf i0 i1 call₂
  obtain ⟨Y₄, _, -, -, -, -, nν₄, -, -, -, see₄⟩ := call_sees O n8 tT S S' i0 i1 JK hf call₂
  have nν₄ := nν₄ fν
  have h4 : (plc r α c x₂ ν').2 + below w.1.col ν' - below w.1.col f ≤ (tgt r α c (x₂ + 1) f).2 := W' f hf fν fq x₂ i0 i1 hC₂
  have hY₄ : Y₄ ≤ X + 1 / 4 := by linarith [(fit f hf).2]
  have hY₄' : X - 1 / 4 ≤ Y₄ := by linarith [(fit ν' F'.mem).1, anti' F'.mem i0 i1.le le_rfl]
  have xx : x < x₂ := by
    by_contra h
    linarith [up ν' F'.mem, anti' F'.mem i0 (not_lt.1 h) h1.le]
  have g2 := anti hg i0 i1.le le_rfl
  rcases see₄ g hg with h | h | ⟨-, -, h, -⟩
  · have h : (plc r α c x₂ g).2 = Y₄ := h
    obtain ⟨x₃, j0, j1, call₃, j3⟩ := fell D S still hg (hi g b hg) i0 i1.le le_rfl (by linarith)
    have hC₃ := rung_of_call D S hg j0 j1 call₃
    rcases Nat.lt_or_ge x₃ x with h5 | h5
    · have h6 : (plc r α c x₃ ν).2 + below w.1.col ν - below w.1.col g ≤ (tgt r α c (x₃ + 1) g).2 := W g hg gν gq x₃ j0 j1 hC₃
      linarith [anti F.mem j0 h5.le h1.le, anti hg h0 xx.le i1.le]
    · exact no_nearer F hj hg gj h0 hC h5 j1.le hC₃
  · have h : (plc r α c x₂ g).2 = Y₄ - below w.1.col g := h
    linarith
  · have h5 := (shut_near F hj hg gj h0 hC xx.le i1.le _ (F.sg.rk1 g hg) (F.sg.rkM g hg)).1
    rw [← (F.sg.own g hg).1] at h5
    exact h5.ne h

/-! ## 2. The count with one wearer -/

/-- **At most one follower wears the colour of a leader.**  Nothing is asked of the ranks. -/
def OneWears (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop :=
  ∀ f f', IsFol r α c f → IsFol r α c f' → Wears w l l' f → Wears w l l' f' → f = f'

/-- **`g` is the farthest follower of the half of `β`**, it reads a colour `a` of lower rank than its own, and all others of this half are pending. -/
def Farthest (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (g : Fin w.1.n) (a : Fin w.1.m) (t : ℕ) : Prop :=
  g ∈ halfOf (plc r α c t) β ∧ rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) ∧
    ∀ j ∈ halfOf (plc r α c t) β, j ≠ g → far (plc r α c t) β j < far (plc r α c t) β g ∧ tgt r α c t j ≠ plc r α c t j

/-- **One state with C1 and at most one wearer**: `g`, in the half of `b`, is `Farthest`.  `low`, `third`, `low'` are what `half_pending` says of the two halves, and `mid` is what `between_low` says. -/
theorem count_one (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : OneWears r α c l l') (hg : g ∈ halfOf (plc r α c t) b)
    {q₀ q₀' : Fin w.1.n}
    (low : ∀ q ∈ halfOf (plc r α c t) b, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b, far (plc r α c t) b k < far (plc r α c t) b q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q)
    (third : ∀ q ∈ halfOf (plc r α c t) b, q₀ ∈ halfOf (plc r α c t) b → tgt r α c t q₀ ≠ plc r α c t q₀ → far (plc r α c t) b q < far (plc r α c t) b q₀ → tgt r α c t q ≠ plc r α c t q →
      ∀ g ∈ halfOf (plc r α c t) b, g ≠ q₀ → gap w.1.col (plc r α c t) X q ≤ gap w.1.col (plc r α c t) X g)
    (low' : ∀ q ∈ halfOf (plc r α c t) b', q ≠ q₀' → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b', far (plc r α c t) b' k < far (plc r α c t) b' q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q)
    (mid : ∀ i ∈ halfOf (plc r α c t) b, ∀ j ∈ halfOf (plc r α c t) b, far (plc r α c t) b i < far (plc r α c t) b g → far (plc r α c t) b g < far (plc r α c t) b j →
      tgt r α c t j ≠ plc r α c t j → gap w.1.col (plc r α c t) X g < 3 / 4)
    (c1 : C1 r α c X t) : Farthest r α c b g a t ∧ (a = w.1.col l ∨ a = w.1.col l') := by
  have ho := D.even
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  have fo : ∀ {β q}, q ∈ halfOf (plc r α c t) β → Foll w.1.n (plc r α c t q).1 := fun h => (mem_half.1 h).1
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have one : ∀ {j k}, Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t k).1 → Wears w l l' j → Wears w l l' k → j = k := fun hj hk =>
    K _ _ (D.inner 0 (inn hj)) (D.inner 0 (inn hk))
  have fit : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → |gap w.1.col (plc r α c t) X q| ≤ 1 / 4 := fun h1 h2 => (V.others _ h1 h2).1
  have zero : ∀ {j}, j ≠ g → Foll w.1.n (plc r α c t j).1 → ¬ Wears w l l' j → gap w.1.col (plc r α c t) X j = 0 := fun {j} jg hj nj => by
    by_contra h
    obtain ⟨β, p, hp, h3, -⟩ := (V.others j jg hj).2 h
    rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact nj (.inl h3.symm)
    · exact nj (.inr h3.symm)
  have gapd : ∀ q, gap w.1.col (plc r α c t) X q = (plc r α c t q).2 - rowOf w.1.col X q := fun q => rfl
  have sunk : ∀ {q}, Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q → (tgt r α c t q).2 < (plc r α c t q).2 := fun hq old =>
    lt_of_le_of_ne (sink _ (inn hq)) (SevenLastManyTrue.height_ne D (inn hq) old)
  -- who rests beside `g` is outside `offRows`
  have restM : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → q ∉ offRows r α c X t := fun {q} h1 h2 h3 h => by
    have h4 := (mem_off.1 h).2
    rw [h3] at h4
    exact absurd (fit h1 h2) (not_le.2 h4)
  -- C1 for a resting follower that wears no colour of a leader
  have alone : ∀ {k j}, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → ¬ Wears w l l' k → j ∉ offRows r α c X t → Foll w.1.n (plc r α c t j).1 → j ≠ k → False :=
    fun {k j} kg hk rk nk hj fj jk => c1 ⟨k, j, restM kg hk rk, inn hk, rk, fun ⟨β, p, hp, h3, _⟩ => by
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact nk (.inl h3.symm)
      · exact nk (.inr h3.symm), hj, inn fj, jk⟩
  -- a right pair
  have right : ∀ {k q}, k ≠ g → q ≠ g → Foll w.1.n (plc r α c t k).1 → Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q → q ∉ offRows r α c X t ∧ (Wears w l l' k ∨ Wears w l l' q) := fun {k q} kg qg hk hq old h => by
    have lo := sunk hq old
    have f1 := abs_le.1 (fit kg hk)
    have f2 := abs_le.1 (fit qg hq)
    have f3 := gapd q
    refine ⟨fun h5 => absurd (mem_off.1 h5).2 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩)), ?_⟩
    by_contra h5
    push Not at h5
    linarith [zero kg hk h5.1, zero qg hq h5.2]
  have all : ∀ {k q}, k ≠ g → q ≠ g → Foll w.1.n (plc r α c t k).1 → Foll w.1.n (plc r α c t q).1 → tgt r α c t k ≠ plc r α c t k → tgt r α c t q ≠ plc r α c t q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q → ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → tgt r α c t j ≠ plc r α c t j := fun {k q} kg qg hk hq ok oq h j jg hj rj => by
    obtain ⟨h1, h2⟩ := right kg qg hk hq oq h
    refine alone jg hj rj (fun nj => ?_) h1 hq fun h => oq (h ▸ rj)
    rcases h2 with h2 | h2
    · exact ok (one hj hk nj h2 ▸ rj)
    · exact oq (one hj hq nj h2 ▸ rj)
  have dist : ∀ {β i j}, Base w.1.n β → i ∈ halfOf (plc r α c t) β → j ∈ halfOf (plc r α c t) β → i ≠ j → far (plc r α c t) β i ≠ far (plc r α c t) β j := fun hβ hi hj ne h =>
    ne (tm.foll_inj (fo hi) (fo hj) (dist_one ho hβ (tm.onCol (fo hi)) (tm.onCol (fo hj)) h))
  have apart : ∀ {i f}, i ∈ halfOf (plc r α c t) b → f ∈ halfOf (plc r α c t) b' → i ≠ f := fun h2 hf h3 =>
    D.ne (own_unique hb hb' (tm.onCol (fo hf)) (h3 ▸ (mem_half.1 h2).2) (mem_half.1 hf).2)
  have other : ∀ {i}, i ∈ halfOf (plc r α c t) b' → i ≠ g := fun hi h => apart hg hi h.symm
  -- three followers of the other half
  obtain ⟨f₁, f₂, f₃, ⟨h₁, h₂, h₃⟩, ne, l₂, l₃⟩ : ∃ f₁ f₂ f₃, (f₁ ∈ halfOf (plc r α c t) b' ∧ f₂ ∈ halfOf (plc r α c t) b' ∧ f₃ ∈ halfOf (plc r α c t) b') ∧ f₂ ≠ f₃ ∧
      far (plc r α c t) b' f₁ < far (plc r α c t) b' f₂ ∧ far (plc r α c t) b' f₁ < far (plc r α c t) b' f₃ := by
    have h3 := SevenLateSignals.half_three tm ho n8 hb'
    obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (halfOf (plc r α c t) b') (far (plc r α c t) b') (Finset.card_pos.1 (by omega))
    have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) b') (a := i)
    obtain ⟨j, hj, k, hk, jk⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) b').erase i).card)
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
    exact ⟨i, j, k, ⟨hi, j2, k2⟩, jk, lt_of_le_of_ne (hm j j2) (dist hb' hi j2 j1.symm), lt_of_le_of_ne (hm k k2) (dist hb' hi k2 k1.symm)⟩
  -- if two of them are pending, there is a right pair
  have pair : ∀ (_ : tgt r α c t f₂ ≠ plc r α c t f₂) (_ : tgt r α c t f₃ ≠ plc r α c t f₃), ∃ f, f ∈ halfOf (plc r α c t) b' ∧ tgt r α c t f ≠ plc r α c t f ∧
      gap w.1.col (plc r α c t) X f₁ ≤ (tgt r α c t f).2 - rowOf w.1.col X f := fun o2 o3 => by
    by_cases h : f₂ = q₀'
    · exact ⟨f₃, h₃, o3, low' f₃ h₃ (fun h' => ne (h.trans h'.symm)) o3 f₁ h₁ l₃⟩
    · exact ⟨f₂, h₂, o2, low' f₂ h₂ h o2 f₁ h₁ l₂⟩
  have bare : tgt r α c t f₂ ≠ plc r α c t f₂ → tgt r α c t f₃ ≠ plc r α c t f₃ → (∀ f ∈ halfOf (plc r α c t) b', ¬ Wears w l l' f) → False := fun o2 o3 nw => by
    obtain ⟨f, hf, o, h⟩ := pair o2 o3
    exact (right (other h₁) (other hf) (fo h₁) (fo hf) o h).2.elim (nw f₁ h₁) (nw f hf)
  have ha : a = w.1.col l ∨ a = w.1.col l' := by
    by_cases h : Wears w l l' f₂
    · exact reads_leader D tm home call V (other h₃) (fo h₃) fun h' => ne (one (fo h₂) (fo h₃) h h')
    · exact reads_leader D tm home call V (other h₂) (fo h₂) h
  obtain ⟨hi, hlk, -⟩ := call
  have rg : tgt r α c t g = plc r α c t g := (D.look hlk).1
  have own : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
  refine ⟨?_, ha⟩
  by_cases hag : a = w.1.col g
  · exfalso
    have wg : Wears w l l' g := by unfold Wears; rw [← hag]; exact ha
    have gM : g ∉ offRows r α c X t := fun h => by
      have h4 := (mem_off.1 h).2
      rw [rg] at h4
      rw [hag] at own
      exact absurd own (not_le.2 h4)
    have old : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → tgt r α c t j ≠ plc r α c t j := fun j jg hj rj =>
      alone jg hj rj (fun h => jg (one hj hi.foll h wg)) gM hi.foll jg.symm
    exact bare (old _ (other h₂) (fo h₂)) (old _ (other h₃) (fo h₃)) fun f hf h => other hf (one (fo hf) hi.foll h wg)
  -- two followers beside `g` do not both rest, so nobody of the half of `g` does
  have rest2 : ∀ {j k}, j ≠ g → k ≠ g → Foll w.1.n (plc r α c t j).1 → Foll w.1.n (plc r α c t k).1 → j ≠ k → tgt r α c t j = plc r α c t j → tgt r α c t k ≠ plc r α c t k := fun {j k} jg kg hj hk jk rj rk => by
    by_cases h : Wears w l l' j
    · exact alone kg hk rk (fun h' => jk (one hj hk h h')) (restM jg hj rj) hj jk
    · exact alone jg hj rj h (restM kg hk rk) hk jk.symm
  have busy : ∀ {j}, j ∈ halfOf (plc r α c t) b → j ≠ g → tgt r α c t j ≠ plc r α c t j := fun {j} hj jg rj => by
    have o : ∀ {f}, f ∈ halfOf (plc r α c t) b' → tgt r α c t f ≠ plc r α c t f := fun {f} hf => rest2 jg (other hf) (fo hj) (fo hf) (apart hj hf) rj
    obtain ⟨f, hf, of, h⟩ := pair (o h₂) (o h₃)
    exact all (other h₁) (other hf) (fo h₁) (fo hf) (o h₁) of h j jg (fo hj) rj
  have gg : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - (X - ((rk (palette w.1.col) (w.1.col g) : ℝ) + 1 / 2)) := rfl
  -- two others of the half of `g`, `q` nearer than `q'`
  have two : ∀ {q q'}, q ∈ halfOf (plc r α c t) b → q' ∈ halfOf (plc r α c t) b → q ≠ g → q' ≠ g → far (plc r α c t) b q < far (plc r α c t) b q' →
      rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) ∧ far (plc r α c t) b q < far (plc r α c t) b g ∧ far (plc r α c t) b q' < far (plc r α c t) b g := fun {q q'} hq hq' qg qg' hqq => by
    have o := busy hq qg
    have o' := busy hq' qg'
    have h : q' = q₀ := by
      by_contra h
      have h1 := low q' hq' h o' q hq hqq
      have old := all qg qg' (fo hq) (fo hq') o o' h1
      refine bare (old _ (other h₂) (fo h₂)) (old _ (other h₃) (fo h₃)) fun f hf nf => ?_
      rcases (right qg qg' (fo hq) (fo hq') o' h1).2 with h2 | h2
      · exact apart hq hf (one (fo hq) (fo hf) h2 nf)
      · exact apart hq' hf (one (fo hq') (fo hf) h2 nf)
    have fq := abs_le.1 (fit qg (fo hq))
    have own' := abs_le.1 own
    have lt : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) := by
      subst h
      have h1 := third q hq hq' o' hqq o g hg qg'.symm
      have h6 : (rk (palette w.1.col) a : ℝ) < rk (palette w.1.col) (w.1.col g) + 1 := by linarith [fq.1, own'.2]
      have h6 : rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) + 1 := by exact_mod_cast h6
      exact lt_of_le_of_ne (by omega) fun h => hag (rk_eq_of_mem V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ g)) h)
    have lt' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast lt
    have big : 3 / 4 ≤ gap w.1.col (plc r α c t) X g := by linarith [own'.1]
    have near : far (plc r α c t) b q < far (plc r α c t) b g := by
      refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) (dist hb hq hg qg)
      have h3 := low q hq (fun h' => by rw [h, ← h'] at hqq; exact lt_irrefl _ hqq) o g hg h2
      linarith [sunk (fo hq) o, gapd q, fq.2]
    refine ⟨lt, near, lt_of_le_of_ne (not_lt.1 fun h2 => ?_) (dist hb hq' hg qg')⟩
    linarith [mid q hq q' hq' near h2 o']
  have h3 := SevenLateSignals.half_three tm ho n8 hb
  have next : ∀ {j}, j ∈ halfOf (plc r α c t) b → j ≠ g → rk (palette w.1.col) a < rk (palette w.1.col) (w.1.col g) ∧ far (plc r α c t) b j < far (plc r α c t) b g := fun {j} hj jg => by
    have h6 : (({j, g} : Finset (Fin w.1.n))).card ≤ 2 := Finset.card_le_two
    obtain ⟨k, hk, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : (({j, g} : Finset (Fin w.1.n))).card < (halfOf (plc r α c t) b).card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rcases lt_or_gt_of_ne (dist hb hj hk (Ne.symm hn.1)) with h | h
    · have := two hj hk jg hn.2 h; exact ⟨this.1, this.2.1⟩
    · have := two hk hj hn.2 jg h; exact ⟨this.1, this.2.2⟩
  obtain ⟨j, hj, jg⟩ := Finset.exists_mem_ne (by omega : 1 < (halfOf (plc r α c t) b).card) g
  exact ⟨hg, (next hj jg).1, fun j hj jg => ⟨(next hj jg).2, busy hj jg⟩⟩

/-! ## 3. From a rest to the first last step -/

/-- What `between_low` says at `t`, in the numbers of `t`. -/
theorem between_at (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (tT : t ≤ T) (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (sink : SevenLoosePending.AllSink r α c t) (V : Views w.1.col (plc r α c t) g a X) (hg : g ∈ halfOf (plc r α c t) b)
    (i : Fin w.1.n) (hi : i ∈ halfOf (plc r α c t) b) (j : Fin w.1.n) (hj : j ∈ halfOf (plc r α c t) b) (ig : far (plc r α c t) b i < far (plc r α c t) b g)
    (gj : far (plc r α c t) b g < far (plc r α c t) b j) (old : tgt r α c t j ≠ plc r α c t j) : gap w.1.col (plc r α c t) X g < 3 / 4 := by
  have D := O.duo
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hh : ∀ {β q}, q ∈ halfOf (plc r α c t) β ↔ q ∈ halfOf (plc r α c s₀) β := fun {β q} => by rw [same_half tm₀ tm, mem_half]
  have fr : ∀ {β q}, q ∈ halfOf (plc r α c t) β → far (plc r α c t) β q = far (plc r α c s₀) β q := fun {β q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 (hh.1 hq)).1]
  have inn : ∀ {β q}, q ∈ halfOf (plc r α c t) β → Inner w.1.n (plc r α c t q).1 := fun hq => SevenLooseHalt.inner_of tm (mem_half.1 hq).1
  have row : ∀ q, rowOf w.1.col X q = X - below w.1.col q := fun q => rfl
  have fit : ∀ {β q}, q ≠ g → q ∈ halfOf (plc r α c t) β → X - below w.1.col q - 1 / 4 ≤ (plc r α c t q).2 ∧ (plc r α c t q).2 ≤ X - below w.1.col q + 1 / 4 := fun {β q} h1 h2 => by
    have h3 := abs_le.1 (V.others q h1 (mem_half.1 h2).1).1
    unfold gap at h3
    rw [row] at h3
    constructor <;> linarith [h3.1, h3.2]
  have yg : (plc r α c t g).2 < X - 1 / 4 := by
    have h1 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
    have h2 : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos V.mem
    linarith [(abs_le.1 h1).2]
  have jg : j ≠ g := fun h => by rw [h] at gj; exact lt_irrefl _ gj
  have gν : g ≠ ν := fun h => by
    subst h
    rw [fr hi, fr hg] at ig
    by_cases h : i = g
    · rw [h] at ig; exact lt_irrefl _ ig
    · exact lt_asymm ig (S.flow.min i (hh.1 hi) h)
  rw [fr hg, fr hj] at gj
  have := between_low O n8 tT st still S S' JK (fun q β hq u => D.inner u (inn (hh.2 hq))) (hh.1 hg) (hh.1 hj) gj gν old
    (lt_of_le_of_ne (sink _ (inn hj)) (SevenLastManyTrue.height_ne D (inn hj) old)) (fit jg hj).2 yg fun q hq => fit (fun h => by
      subst h
      exact D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hg).1) (mem_half.1 hg).2 (mem_half.1 (hh.2 hq)).2)) (hh.2 hq)
  unfold gap
  rw [row]; linarith

/-- **C1 at the first last step `t` after a rest, with at most one wearer**: the follower that is called is the farthest one of its half, and reads the colour of a leader, of lower rank than its own. -/
theorem farthest_of_one (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : OneWears r α c l l')
    (hE : r.EpochsBetween (N + 2 + 1) t T) (c1 : C1 r α c X t) : ∃ β, Base w.1.n β ∧ Farthest r α c β g a t ∧ (a = w.1.col l ∨ a = w.1.col l') := by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨q₀, h1, h2⟩ := half_pending D S tm₀ tm st sink X
  obtain ⟨q₀', h1', h2'⟩ := half_pending D S' tm₀ tm st sink X
  have hg := call.1.foll
  have tT := epochs_le hE
  by_cases h : Own b (plc r α c t g).1
  · have hg := mem_half.2 ⟨hg, h⟩
    exact ⟨b, (D.lead t).1, count_one D tm n8 home sink call V K hg h1 h2 h1' (between_at O n8 tT st still S S' (fun v h1 h2 => (JK v h1 h2).1) sink V hg) c1⟩
  · have h' : Own b' (plc r α c t g).1 := by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h h')
    have hg := mem_half.2 ⟨hg, h'⟩
    obtain ⟨h3, h4⟩ := count_one D.symm tm n8 home sink call V (fun f f' a1 a2 a3 a4 => K f f' a1 a2 a3.symm a4.symm) hg h1' h2' h1
      (between_at O.symm n8 tT st still S' S (fun v h1 h2 => (JK v h1 h2).1.symm) sink V hg) c1
    exact ⟨b', (D.lead' t).1, h3, h4.symm⟩

/-- **The class of colours and places**: at most one follower wears the colour of a leader, and every follower of higher rank than some leader has a farther follower in its half. -/
structure NearLed (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) : Prop where
  one : OneWears r α c l l'
  near : ∀ f, IsFol r α c f → (rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col f) ∨ rk (palette w.1.col) (w.1.col l') < rk (palette w.1.col) (w.1.col f)) →
    ∃ β j, Base w.1.n β ∧ IsFol r α c j ∧ (Own β (plc r α c 0 f).1 ∧ Own β (plc r α c 0 j).1) ∧ far (plc r α c 0) β f < far (plc r α c 0) β j

/-- `FewLed` of task 7855 is a part of `NearLed`. -/
theorem near_of_few (K : FewLed r α c l l') : NearLed r α c l l' :=
  ⟨K.one, fun f hf h => absurd (K.top f hf) fun ⟨h1, h2⟩ => h.elim (not_lt.2 h1) (not_lt.2 h2)⟩

/-- **`Farthest` does not hold in the class.** -/
theorem NearLed.not_farthest (K : NearLed r α c l l') (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (hi : Inner w.1.n (plc r α c t g).1) (hβ : Base w.1.n β)
    (ha : a = w.1.col l ∨ a = w.1.col l') : ¬ Farthest r α c β g a t := fun ⟨hg, lt, h⟩ => by
  have fixed : ∀ {q}, IsFol r α c q → (plc r α c t q).1 = (plc r α c 0 q).1 := fun hq =>
    (Settle.inner_at D.n5 (D.cells t) (D.inner t hq)).trans (Settle.inner_at D.n5 (D.cells 0) hq).symm
  have g0 : IsFol r α c g := D.inner 0 hi
  obtain ⟨γ, j, hγ, hj, ⟨og, oj⟩, hlt⟩ := K.near g g0 (ha.imp (fun h => by rwa [← h]) fun h => by rwa [← h])
  rw [← fixed g0] at og
  rw [← fixed hj] at oj
  obtain rfl := own_unique hγ hβ (tm.onCol (mem_half.1 hg).1) og (mem_half.1 hg).2
  have jg : j ≠ g := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have h1 := (h j (mem_half.2 ⟨(D.inner t hj).foll, oj⟩) jg).1
  unfold far at h1 hlt
  rw [fixed g0, fixed hj] at h1
  exact lt_asymm h1 hlt

/-- **C1 does not occur for the class `NearLed`** at the first last step `t` after a rest at `s₀`, every even `n ≥ 8`. -/
theorem no_c1_of_near (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : NearLed r α c l l')
    (hE : r.EpochsBetween (N + 2 + 1) t T) : ¬ C1 r α c X t := fun c1 => by
  obtain ⟨β, hβ, h1, h2⟩ := farthest_of_one O n8 hH hN st still JK first home call V K.one hE c1
  exact K.not_farthest O.duo (SevenLoosePending.team_le O.duo ((JK t st le_rfl).1.all O.duo)) call.1 hβ h2 h1

/-! ## 4. The reduction -/

/-- **C1 at the first last step after `s` with the called follower the farthest of its half**, for a colour of a leader of lower rank than its own. -/
def FarLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
    ∃ β g a X, Base w.1.n β ∧ SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧ Farthest r α c β g a t ∧ (a = w.1.col l ∨ a = w.1.col l') ∧
      ¬ NearLed r α c l l'

/-- **From a rest, every even `n ≥ 8`, at most one wearer: the start is over in time, or `LeaderLeft`, or `FarLeft`.** -/
theorem over_or_left_one (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : OneWears r α c l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ FarLeft r α c l l' s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold huesEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  have first' : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, ⟨c1, three, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inl h⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inl h)⟩)
  · have JK' := fun v (h5 : s₀ ≤ v) h6 => JK v (s1.trans h5) h6
    have fst := fun v (h5 : s₀ ≤ v) h6 => first v (s1.trans h5) h6
    have hm := fun β p hp => (home β p hp).1
    have hE' := epochs_earlier tT hE₂
    obtain ⟨β, hβ, h5, h6⟩ := farthest_of_one O n8 hH hN t0 still JK' fst hm call V W hE' c1
    exact .inr (.inr ⟨t, st, tT.trans T1, hL, first', home, β, g, a, X, hβ, call, V, c1, h5, h6, fun K => no_c1_of_near O n8 hH hN t0 still JK' fst hm call V K hE' c1⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

/-- **From a rest, every even `n ≥ 8`, the class `NearLed`: the start is over in time, or `LeaderLeft`.** -/
theorem over_or_left_near (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : NearLed r α c l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T := by
  rcases over_or_left_one D n8 hF hH hN hJ K W.one hE with h | h | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩
  · exact .inl h
  · exact .inr h
  · exact absurd W h

/-- **What is left of `EightLeft`**: three or more colours, not in the class `NearLed`; with at most one wearer also `FarLeft`; and with none, all followers but the called one are exactly on their rows. -/
structure EightFar (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  three : 3 ≤ (palette w.1.col).card
  eight : EightLeft r α c l l' s T
  out : ¬ NearLed r α c l l'
  single : OneWears r α c l l' → FarLeft r α c l l' s T
  bare : (∀ f, IsFol r α c f → ¬ Wears w l l' f) → ∃ t g X, (s ≤ t ∧ t ≤ T) ∧ SevenLooseCut.Called r α c t g ∧ ∀ f, f ≠ g → IsFol r α c f → (plc r α c t f).2 = rowOf w.1.col X f

/-- **What `EightFar` says of the colours**: two followers wear colours of leaders; or at most one does, and some follower of higher rank than a leader has no farther follower in its half. -/
theorem EightFar.hues (h : EightFar r α c l l' s T) : (∃ f f', (IsFol r α c f ∧ IsFol r α c f') ∧ (Wears w l l' f ∧ Wears w l l' f') ∧ f ≠ f') ∨
    ∃ f, IsFol r α c f ∧ (rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col f) ∨ rk (palette w.1.col) (w.1.col l') < rk (palette w.1.col) (w.1.col f)) ∧
      ∀ β j, Base w.1.n β → IsFol r α c j → Own β (plc r α c 0 f).1 → Own β (plc r α c 0 j).1 → far (plc r α c 0) β j ≤ far (plc r α c 0) β f := by
  by_contra h1
  push Not at h1
  refine h.out ⟨fun f f' a1 a2 a3 a4 => h1.1 f f' ⟨a1, a2⟩ ⟨a3, a4⟩, fun f hf hr => ?_⟩
  obtain ⟨β, j, h2, h3, h4, h5, h6⟩ := h1.2 f hf hr
  exact ⟨β, j, h2, h3, ⟨h4, h5⟩, h6⟩

/-- **From a rest, every even `n ≥ 8`, any number of colours: over in time, or `LeaderLeft`, or `EightFar`.** -/
theorem over_or_left_far (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ EightFar r α c l l' s T := by
  have hE' := epochs_fewer hE (SevenLastManyEight.hues_le ..)
  rcases SevenLastManyEight.over_or_left_many D n8 hF hH hN hJ K hE with h | h | ⟨h3, h8⟩
  · exact .inl h
  · exact .inr (.inl h)
  have bare := fun (h : ∀ f, IsFol r α c f → ¬ Wears w l l' f) => SevenLastManyEightCast.eight_bare D h8 fun f hf => not_or.1 (h f hf)
  by_cases W : NearLed r α c l l'
  · exact (over_or_left_near D n8 hF hH hN hJ K W hE').imp_right .inl
  by_cases W1 : OneWears r α c l l'
  · exact (over_or_left_one D n8 hF hH hN hJ K W1 hE').imp_right (.imp_right fun h => ⟨h3, h8, W, fun _ => h, bare⟩)
  · exact .inr (.inr ⟨h3, h8, W, fun h => absurd h W1, bare⟩)

/-- **The one residual statement**: before a time `T'` with `1 + restEpochs` epochs left up to `T`, `LeaderLeft` or `EightFar`; **and**, for `Graded` colours, every `Bunch` with `Sides` that has `castEpochs` epochs left is one with a
follower under way or a leader that may climb, and it comes to an `OldCall` within its first epoch. -/
def ReachLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (J N s T : ℕ) : Prop :=
  (∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧ (LeaderLeft r α c s T' ∨ EightFar r α c l l' s T')) ∧
    (Graded r α c → ∀ τ k' H, r.EpochsBetween (castEpochs J N) τ T → r.Epoch τ k' → Sides r α c b b' l l' τ → Bunch r α c H τ →
      ¬ ((∀ f, IsFol r α c f → tgt r α c τ f = plc r α c τ f) ∧ BunchLow r α c l τ ∧ BunchLow r α c l' τ) ∧
        ∃ t Ξ, (τ ≤ t ∧ t < k') ∧ (Sides r α c b b' l l' t ∧ Bunch r α c H t) ∧ OldCall r α c b b' Ξ l l' τ t)

/-- **The join, from a rest**, every even `n ≥ 8`, any number of colours: the start is over in time, or `ReachLeft`. -/
theorem over_or_reach (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ReachLeft r α c b b' l l' J N s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ⟨?_, fun G τ k' H' h1 h2 S B => ⟨fun ⟨h3, h4⟩ => hO (SevenLastManyEightCast.over_of_bunch D n8 hF hH hN hJ G S B h3 h4 h1), ?_⟩⟩
  · obtain ⟨T', h1, h2⟩ := epochs_add _ hE
    refine ⟨T', h2, (over_or_left_far D n8 hF hH hN hJ K h1).resolve_left ?_⟩
    rintro ⟨u, h3, h4⟩
    exact hO ⟨u, h3.trans (epochs_le h2), h4⟩
  · exact (SevenLastManyEightCast.over_or_old_graded D n8 hF hH hN hJ G S B h2 h1).resolve_left hO

end SevenLastManyEightReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
