module

public import MobilityMatters.Survey.Separation.Async.SevenLastServedAfter
public import MobilityMatters.Survey.Separation.Async.SevenLastOutsideOld
public import MobilityMatters.Survey.Separation.Async.SevenLastManyTrue

@[expose] public section

/-!
# Even teams, `n ≥ 8`: one reduction, over in time, or case B' with both leaders home, or case C'

Hub task 7750, after 7735 (`SevenLastServedAfter.lean`) and 7736 (`SevenLastOutsideOld.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots
without memory in the asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  `n = 6` is not treated.

The cases A1 and D (task 7728), A2.1 (task 7735) and B with a leader strictly inside and at most one old follower target (task 7736) were closed in different files.  This file joins them.

## Results

1. **The reduction** (`over_or_left_joined`): from `RestRooted` the start is over in time, or `JoinedLeft` holds: at the first last step `t` it is case B' or case C'.  `start_left_joined` is the same from the start of a run in a
   frame with no leader outside at time 0.  A1, A2.1 and D do not occur in the statement.
2. **Case B'** (`HomeLeft`): both leaders are exactly on their base columns, one has its target off its column, and at most one follower has an old target.
3. **Case C'** (`ManyLeft`): two or more followers have old targets.  It is one of: a leader strictly inside (`Within`); both leaders home and one target off its column (`Astray`); both home with their targets, and a leader makes the last
   step (`LeadStep`) or a follower is called (`Crowded`, that is C1 or C2 with the true colour).
4. **The number of epochs** is `joinedEpochs`.

**B' and C' are open.**  The reduction does not say that they occur; for B' `SevenLastHomeOld.inside_reached` gives a run for `n = 8`, and `SevenLastHomeOld.over_of_left` closes a special configuration.  Neither is used here.

## What is known in both cases (`Stop`)

`s₀ ≤ s ≤ t`; at the root `s₀` all robots rest and `LooseOrder` holds; `t` is the first last step after `s₀`; `Loose` holds at `t`.  If no leader has its target outside at `t`, then `Indoors` and `LooseOrder` hold from `s₀` to `t`
(`order`); this is so in case C' with both leaders and their targets home.  Each old target of a follower comes from a call after `s₀`, when some leader was off its base column, and the follower did not look since (`called`).  Each leader rests
or is on a leg that began after `s₀` (`legs`).  `apart` is `SevenLastManyTrue.lead_apart`, for any number of pending followers and both halves.  `Stop.rooted` gives `RestRooted` at `t`.

## Why case A2.1 goes away

Each hypothesis of `SevenLastServedAfter.over_of_aloneAfter` follows from the clause (A2.1) of `SevenLastInsideOld.InsideLeft`; no state had to be kept.

| Hypothesis | From |
|---|---|
| `hb`, `hf`, `rest`, `hP : Present` | clauses of A2.1 |
| `one`, `fit` | the clause "colour `a` and `Fit`" |
| `hfa` | the rank of `a` is smaller than the one of the colour of `f` |
| `nf` | the final view of the leader that looks (`SevenSeenInside.final_near`) |
| `far` | the target of `f` is not above its row under the row of `a`, and the rank of `a` is at least `1` |
| `K : LooseOrder` at `t` | `InsideLeft` has it if no leader has its target outside, and `hb` gives this |

The three files speak of the first last step separately; it is the same time (`first_same`).

## Status

`D : Duo` is an admitted run of an even team with at least two colours and `n ≥ 5`, with its two leaders.  *Bounds* are `hF : IsFrame`, `hH : Low` (in the frame each leader is at most `H` above each follower),
`hN : H + 6κ + 9 + 2(δ/α) ≤ N(δ/α)` and `hJ : H + 8κ + 10 ≤ J(δ/α)`, with `κ` the number of colours.  *Epochs* is `hE`: that many epochs follow, up to `T`; "over in time" is `Over` at some `u ≤ T`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_left_joined`** | `D`, `8 ≤ n`, Bounds, `K : RestRooted` at `s`, Epochs: `joinedEpochs` from `s` | PROVED, over time; `HomeLeft` and `ManyLeft` are OPEN |
| **`start_left_joined`** | `D`, `8 ≤ n`, Bounds, `W` (no leader outside at time 0), Epochs: `joinedEpochs` from 0 | PROVED, over time; the same is left |
| `stop_of_first` | `O : Opn` (`D`, a frame, not over up to `T`), `ss`, `st`, `tT` (`s₀ ≤ s ≤ t ≤ T`), `rest` (all rest at `s₀`), `K : LooseOrder` at `s₀`, `St : LastStep` at `t`, `first` (no last step from `s₀` to `t`, `t` not counted), `S : Loose` at `t`, `LO` (the clause `order`) | PROVED, over time |
| `Stop.rooted` | `S : Stop` | PROVED |
| `kind_of_home` | `D`, `6 ≤ n`, `St : LastStep` at `t`, `home` (all leaders on their base columns) | PROVED, one step |
| `astray_of_off` | the same, `legs` (as in `Stop`), `off` (a leader target off its column) | PROVED, one step |
| `within_of_step` | `D`, `8 ≤ n`, `St : LastStep` at `t`, `hin` (`l'` strictly inside) | PROVED, one step |
| `first_same` | `t` and `t'` are both the first last step after `s₀` | PROVED |
| `Stop`, `TwoPending`, `LeadStep`, `Astray`, `HomeLeft`, `Within`, `Crowded`, `ManyLeft`, `JoinedLeft`, `joinedEpochs` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

**Not covered here.**

* **Case B'** (`HomeLeft`), with the target of the leader strictly inside or outside, also of both leaders at once; no more than the state at `t` is given.
* **Case C'** (`ManyLeft`) in all its kinds: a leader strictly inside; both leaders home and a target off its column; a last step of a leader with several old follower targets; C1; C2 with the true colour.
* It is not shown that each of these kinds occurs in a run, and none is given here that is never over.
* **A `LooseOrder` or an `OldRooted` that is not `RestRooted`**; for these `SevenLastServedAfter.over_or_left_served` and `SevenLastInsideOld.over_or_left_inside` are the reductions, each with more cases left.
* After a last step: nothing is said about a run that goes on from a case that is left.
* A start with a leader outside, and a first frame reached with old targets of the rules that act before a frame.
* `joinedEpochs` is not claimed to be sharp.
* `n = 4` and `n = 6`; odd teams; the correctness of the whole program and the headline row for Theorem 2.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenLastJoined

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (ne_zero offs_base)
open SevenSeenInside (seenBy)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep LooseOrder Indoors)
open SevenLooseReturn (Loose)
open SevenLooseHalves (Nearest KeptAt)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows RemainsMany)
open SevenLastInsideOld (Midway midway_of_step)
open SevenLastOutsideOld (RestRooted Leg leg_or_rest over_or_left_outside outsideEpochs home_of_step)
open SevenLastServedAfter (over_of_aloneAfter fallEpochs)
open SevenSeenService (halfOf)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {s₀ s t T N J : ℕ}

/-! ## The states that are left -/

/-- **The first last step `t` after `s`, with its root `s₀ ≤ s`**, a time at which all robots rest: what is known of it in every case that is left. -/
structure Stop (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s₀ s t : ℕ) : Prop where
  root : s₀ ≤ s
  late : s ≤ t
  rest : tgt r α c s₀ = plc r α c s₀
  begins : LooseOrder r α c b b' l l' s₀
  step : LastStep r α c t
  /-- `t` is the first last step after the root, not only after `s`. -/
  first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v
  loose : Loose r α c b b' l l' t
  /-- Unless a leader has its target outside at `t`, no leader was outside or on its way there since the root, and the order was kept. -/
  order : (∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v
  /-- Each old target of a follower comes from a call after the root, when some leader was off its base column; the follower did not look since. -/
  called : ∀ f, Inner w.1.n (plc r α c t f).1 → tgt r α c t f ≠ plc r α c t f →
    ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x f ∧ (∀ y, x < y → y < t → ¬ r.Looks y f) ∧ ∃ β p, Leads (plc r α c x) β p ∧ (plc r α c x p).1 ≠ β
  /-- Each leader rests at `t`, or it is on a leg that began after the root. -/
  legs : ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p ∨ ∃ u, s₀ ≤ u ∧ Leg r α c p u t
  /-- If a follower `g` reads `X` and `a`, and in a half a follower `f` is pending and another one is exactly on the row of `a`, then the leader of this half is under this row or more than `3/4` above it. -/
  apart : (∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ g a X, Views w.1.col (plc r α c t) g a X → ∀ β p f k, Leads (plc r α c t) β p →
    f ∈ halfOf (plc r α c t) β → tgt r α c t f ≠ plc r α c t f → k ∈ halfOf (plc r α c t) β → k ≠ f → (plc r α c t k).2 = row X (rk (palette w.1.col) a) →
    (plc r α c t p).2 < row X (rk (palette w.1.col) a) ∨ row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2

/-- **Two followers have old targets at `t`.** -/
def TwoPending (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ i j, i ≠ j ∧ Inner w.1.n (plc r α c t i).1 ∧ Inner w.1.n (plc r α c t j).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ tgt r α c t j ≠ plc r α c t j

/-- **A leader makes the last step**: `p` rests on its base column, looks at `t`, sees a final phase, and gets a new target on its base column. -/
def LeadStep (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ β p a X, Leads (plc r α c t) β p ∧ (plc r α c t p).1 = β ∧ r.Looks t p ∧ tgt r α c t p = plc r α c t p ∧ a ∈ palette w.1.col ∧
    InFinal w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) p a) X ∧ tgt r α c (t + 1) p ≠ plc r α c t p ∧ (tgt r α c (t + 1) p).1 = β

/-- **Both leaders are exactly on their base columns and one of them, `p`, has its target off its column**: `p` does not look at `t`, it is on a leg that began after the root `s₀`; and the last step is the call of
a follower `g`, which reads `a` and `X`, or the step of the other leader. -/
structure Astray (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s₀ t : ℕ) : Prop where
  home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β
  off : ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β ∧ ¬ r.Looks t p ∧ ∃ u, s₀ ≤ u ∧ Leg r α c p u t
  kind : (∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X) ∨ LeadStep r α c t

/-- **Case B'**, what is known at the first last step: `Astray`, and at most one follower has an old target. -/
structure HomeLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s₀ t : ℕ) : Prop extends Astray r α c s₀ t where
  one : ∀ i j, Inner w.1.n (plc r α c t i).1 → Inner w.1.n (plc r α c t j).1 → tgt r α c t i ≠ plc r α c t i → tgt r α c t j ≠ plc r α c t j → i = j

/-- **The leader `l'` is strictly inside at the last step**: `Midway` holds, `l` makes the last step, and no follower is called.  The target of `l'` is not restricted. -/
structure Within (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop where
  inside : offs b' (plc r α c t l').1 < 0
  midway : ∃ X, Midway r α c e b b' l l' X t
  looks : r.Looks t l
  moves : tgt r α c (t + 1) l ≠ plc r α c t l ∧ (tgt r α c (t + 1) l).1 = b
  quiet : ∀ g, ¬ SevenLooseCut.Called r α c t g

/-- **A follower `g` is called**, and it is C1 or C2 with the true colour, as in the third case of `SevenLastCrossOld.OldLeft`.  `g` reads `a` and `X`.
(C1) `offRows` leaves no two followers `k`, `j` as described, beside any two followers a third one has an old target, and some half is `KeptAt` under a high leader.
(C2) `g` reads its own colour, the followers outside `offRows` have one colour, and some target is `3/4` or more below its row. -/
def Crowded (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t ∧
    (((¬ ∃ k j, k ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t k).1 ∧ tgt r α c t k = plc r α c t k ∧
          ¬ SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k ∧ j ∉ offRows r α c X t ∧ Inner w.1.n (plc r α c t j).1 ∧ j ≠ k) ∧
        (∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
        ∃ β p ν d, Leads (plc r α c t) β p ∧ Nearest (plc r α c t) w.1.col β ν d ∧ KeptAt r α c β p ν d t ∧
          row X (rk (palette w.1.col) a) + 3 / 4 < (plc r α c t p).2 ∧ row X (rk (palette w.1.col) a) + 3 / 4 < (tgt r α c t p).2) ∨
      (a = w.1.col g ∧ ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
        ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))

/-- **Case C'**, what is known at the first last step: two followers have old targets, and one of these is true.
1. A leader is strictly inside, with any target.
2. Both leaders are on their base columns, and one has its target off its column.
3. Both leaders are on their base columns with their targets; and a leader makes the last step, or a follower is called and it is C1 or C2 with the true colour. -/
structure ManyLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s₀ t : ℕ) : Prop where
  two : TwoPending r α c t
  kind : (Within r α c e b b' l l' t ∨ Within r α c e b' b l' l t) ∨ Astray r α c s₀ t ∨
    (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ (LeadStep r α c t ∨ Crowded r α c l l' t)

/-- **What is left of a start from `RestRooted` at `s`**, up to `T`: case B' or case C' at the first last step. -/
def JoinedLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ s₀ t, t ≤ T ∧ Stop r α c b b' l l' s₀ s t ∧ (HomeLeft r α c s₀ t ∨ ManyLeft r α c e b b' l l' s₀ t)

/-! ## What a last step looks like -/

/-- **A last step with all leaders on their base columns**: a follower is called, and it reads some `a` and `X`; or a leader makes the step, and it sees a final phase. -/
theorem kind_of_home (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (St : LastStep r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) :
    (∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X) ∨ LeadStep r α c t := by
  have tm := SevenLoosePending.team_le D fun β p hp => (by rw [home β p hp, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  rcases St with ⟨g, hc, -⟩ | ⟨β, p, hp, h0, hl, hS, hne, hb⟩
  · obtain ⟨hi, hl, hne⟩ := id hc
    rcases SevenLastFalls.look_read tm D.even hi.foll (D.look hl).2.2 home with h | ⟨a, X, V, -⟩
    · exact absurd h hne
    · exact .inl ⟨g, a, X, hc, V⟩
  · obtain ⟨e0, -, hT⟩ := D.look hl
    obtain ⟨a, ha, X, hI⟩ := SevenLastAlone.final_of_step tm hn D.even hp (ne_zero D.n5 D.even hp.1) hT hS h0 hne hb
    exact .inr ⟨β, p, a, X, hp, h0, hl, e0, ha, hI, hne, hb⟩

/-- **A last step with `l'` strictly inside** is a step of `l`. -/
theorem within_of_step (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (St : LastStep r α c t) (hin : offs b' (plc r α c t l').1 < 0) : Within r α c e b b' l l' t := by
  obtain ⟨X, M⟩ := midway_of_step D (by omega) St hin
  have no := M.no_call D n8 hin
  rcases St with ⟨g, hc, -⟩ | ⟨β, p, hp, h0, hl, -, hne, hb⟩
  · exact absurd hc (no g)
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hin, ⟨X, M⟩, hl, ⟨hne, hb⟩, no⟩
  · rw [h0, offs_base D.b0'] at hin
    exact absurd hin (lt_irrefl _)

/-- `Astray` from its first clause, a target off its column, and the ways of the leaders. -/
theorem astray_of_off (D : Duo r α c e b b' l l') (hn : 6 ≤ w.1.n) (St : LastStep r α c t) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (legs : ∀ β p, Leads (plc r α c t) β p → tgt r α c t p = plc r α c t p ∨ ∃ u, s₀ ≤ u ∧ Leg r α c p u t) (off : ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) :
    Astray r α c s₀ t := by
  obtain ⟨β, p, hp, h⟩ := off
  have ne : tgt r α c t p ≠ plc r α c t p := fun h1 => h (by rw [h1]; exact home β p hp)
  exact ⟨home, ⟨β, p, hp, h, fun hl => ne (D.look hl).1, (legs β p hp).resolve_left ne⟩, kind_of_home D hn St home⟩

/-- Two first last steps after `s₀` are the same. -/
theorem first_same {t' : ℕ} (h1 : s₀ ≤ t) (h2 : LastStep r α c t) (h3 : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (h1' : s₀ ≤ t') (h2' : LastStep r α c t')
    (h3' : ∀ v, s₀ ≤ v → v < t' → ¬ LastStep r α c v) : t' = t := by
  rcases Nat.lt_trichotomy t' t with h | h | h
  · exact absurd h2' (h3 t' h1' h)
  · exact h
  · exact absurd h2 (h3' t h1 h)

/-- **`Stop` at the first last step after a rest `s₀`.** -/
theorem stop_of_first (O : Opn r α c e b b' l l' T) (ss : s₀ ≤ s) (st : s ≤ t) (tT : t ≤ T) (rest : tgt r α c s₀ = plc r α c s₀) (K : LooseOrder r α c b b' l l' s₀) (St : LastStep r α c t)
    (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) (S : Loose r α c b b' l l' t)
    (LO : (∀ β p, Leads (plc r α c t) β p → offs β (tgt r α c t p).1 ≤ 0) → ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) :
    Stop r α c b b' l l' s₀ s t := by
  have D := O.duo
  have still : ∀ i, Inner w.1.n (plc r α c s₀ i).1 → tgt r α c s₀ i = plc r α c s₀ i := fun i _ => congrFun rest i
  refine ⟨ss, st, rest, K, St, first, S, LO, fun f hf old => ?_, fun β p hp => ?_, fun hin g a X V β p f k hp hf old hk kf k0 => ?_⟩
  · have ne := SevenLastManyTrue.height_ne D hf old
    obtain ⟨x, x1, x2, x3, x4⟩ := SevenLastManyTrue.last_call D hf (SevenLastManyTrue.renewed_of_still D still (ss.trans st) f hf ne) ne
    refine ⟨x, x1, x2, x3, x4, ?_⟩
    by_contra h
    push Not at h
    exact first x x1 x2 (.inl ⟨f, x3, h⟩)
  · rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact leg_or_rest D.symm (congrFun rest _) t (ss.trans st)
    · exact leg_or_rest D (congrFun rest _) t (ss.trans st)
  · have JK := LO hin
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenLastManyTrue.lead_apart ⟨D.symm, O.2, O.3⟩ (ss.trans st) tT still (fun v h5 h6 => ⟨(JK v h5 h6).1.symm, (JK v h5 h6).2.symm⟩) first V hf old hk kf k0
    · exact SevenLastManyTrue.lead_apart O (ss.trans st) tT still JK first V hf old hk kf k0

/-- `Stop` gives `RestRooted` at `t` itself, so `OldRooted` (`RestRooted.old`), and the theorems from these can be used again. -/
theorem Stop.rooted (S : Stop r α c b b' l l' s₀ s t) : RestRooted r α c b b' l l' t := ⟨s₀, S.root.trans S.late, S.begins, S.rest, S.first⟩

/-! ## The reduction -/

/-- **The number of epochs of the reduction**: those of `SevenLastOutsideOld.over_or_left_outside`, and those of `SevenLastServedAfter.over_of_aloneAfter`. -/
def joinedEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := outsideEpochs n κ ρ H J N S + (fallEpochs n κ ρ H J N S + (J + N + 5))

/-- **From `RestRooted`: the start is over in time, or case B' or case C' at the first last step**, every even `n ≥ 8`.  The cases A1, A2.1 and D do not occur, nor case B with a leader strictly inside and at
most one old target of a follower. -/
theorem over_or_left_joined (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ JoinedLeft r α c e b b' l l' s T := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₀, ss, K₀, rest, before⟩ := K
  have left := fun T' => over_or_left_outside (s := s₀) (T := T') D n8 hF hH hN hJ ⟨s₀, le_rfl, K₀, rest, fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  have alone := fun t f a X => over_of_aloneAfter (t := t) (T := T) (f := f) (a := a) (X := X) D n8 hF hH hN hJ
  unfold joinedEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize outsideEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize fallEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (J + N + 5) = L₂ at hE alone
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  rcases left T₁ (epochs_earlier ss hE₁) with ⟨u, hu, h⟩ | ⟨⟨⟨t₁, a1, -, a3, a4, -, LO, crowd⟩, t₂, b1, -, b3, b4, S, LO₂, -, P⟩, t, st, tT, hL, first, Q⟩
  · exact .inl ⟨u, hu.trans T1, h⟩
  obtain rfl := first_same st hL first a1 a3 a4
  obtain rfl := first_same st hL first b1 b3 b4
  have sst : s ≤ t₂ := not_lt.1 fun h => before t₂ st h hL
  have tT' := tT.trans T1
  have stop := stop_of_first O ss sst tT' rest K₀ hL first S LO
  by_cases two : TwoPending r α c t₂
  · refine .inr ⟨s₀, t₂, tT', stop, .inr ⟨two, ?_⟩⟩
    by_cases i1 : offs b' (plc r α c t₂ l').1 < 0
    · exact .inl (.inl (within_of_step D n8 hL i1))
    by_cases i2 : offs b (plc r α c t₂ l).1 < 0
    · exact .inl (.inr (within_of_step D.symm n8 hL i2))
    have home := home_of_step D hL fun β p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [i2, i1]
    by_cases off : ∃ β p, Leads (plc r α c t₂) β p ∧ (tgt r α c t₂ p).1 ≠ β
    · exact .inr (.inl (astray_of_off D (by omega) hL home stop.legs off))
    refine .inr (.inr ⟨fun β p hp => ⟨home β p hp, by_contra fun h => off ⟨β, p, hp, h⟩⟩, ?_⟩)
    rcases crowd with h | h | ⟨-, g, a, X, i, j, hc, -, -, -, -, -, V, R, h⟩
    · refine .inl ((kind_of_home D (by omega) hL home).resolve_left ?_)
      rintro ⟨g, a, X, hc, -⟩
      exact h ⟨g, hc, home⟩
    · exact absurd h off
    · exact .inr ⟨g, a, X, hc, V, R, h⟩
  have home := Q.resolve_left two
  rcases P with ⟨β, p, f, X, a, hp, -, hb, hf, -, hr, hX, hP, one, lt, cross, -⟩ | h | h
  · -- A2.1: every hypothesis of `over_of_aloneAfter` is among the clauses, or follows from them
    refine .inl ?_
    have tm := SevenLoosePending.team_le D fun β p hp => (by rw [(hb β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t₂ p).1 ≤ 0)
    have nf : |gap w.1.col (plc r α c t₂) X f| ≤ 1 / 4 := by
      obtain ⟨c', -, hX⟩ := hX
      rw [← SevenSeenOver.lev_gap]
      exact SevenSeenInside.final_near hX hf (SevenLooseHalt.ne_of tm hf.foll hp)
    have far : (tgt r α c t₂ f).2 - rowOf w.1.col X f ≤ -(3 / 4) := by
      obtain ⟨j, hj, -, -, hj'⟩ := SevenHaltSix.foll_ne tm (by omega) D.even f f f
      have ha : a ∈ palette w.1.col := by rw [← (one j hj (SevenLooseHalt.inner_of tm hj')).1]; exact mem_palette w.1.col j
      have h : (1 : ℝ) ≤ rk (palette w.1.col) a := by exact_mod_cast rk_pos ha
      unfold rowOf row at cross ⊢
      linarith
    exact alone t₂ f a X (LO₂ fun β p h => by rw [(hb β p h).2, offs_base (ne_zero D.n5 D.even h.1)]) hb hf hr (fun h => by rw [h] at lt; exact lt_irrefl _ lt)
      (fun i h1 h2 => (one i h1 h2).1) (fun i h1 h2 => (one i h1 h2).2) nf hP far (epochs_earlier tT hE₂)
  · exact .inr ⟨s₀, t₂, tT', stop, .inl ⟨astray_of_off D (by omega) hL home stop.legs h, fun i j hi hj oi oj => by_contra fun ij => two ⟨i, j, ij, hi, hj, oi, oj⟩⟩⟩
  · exact absurd h two

/-- **From the start of a run** in a frame with no leader outside at time `0`: the start is over in time, or case B' or case C' at the first last step of the run. -/
theorem start_left_joined (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ JoinedLeft r α c e b b' l l' 0 T := by
  have left := over_or_left_joined D n8 hF hH hN hJ
    (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize joinedEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end SevenLastJoined

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
