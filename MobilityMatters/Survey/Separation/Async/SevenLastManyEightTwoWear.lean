module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightReach

/-!
# Even teams, eight robots, C1 with three or more colours: the state of `EightLeft` when each half has a wearer of the colour of its own leader

Hub task 7893, after 7879 and 7866 (`SevenLastManyEightReach.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result, part of item (1) of the task: for the class `HomeLed` of colours and places, C1 at the first last
step after a rest happens only in one described state, `HomeState`; and one fact on the places holds for all colours.  That `HomeState` leads anywhere in time is NOT shown: `EightLeft` stays OPEN, in the class and outside it.**

## Any colours, every even `n ≥ 8`

`t` is a time at which the leaders are on their base columns, and `g` is called and reads the colour `a` and the level `X`.

* **`reads_closest`**: `g` is the closest follower of colour `a` to a leader of colour `a`.  *Proof.*  `Views` says only that nobody is called wrongly by what `g` sees.  Of any three followers beside `g`, one is the closest one of its colour to no
  leader of this colour, since there are only two bases; so it is exactly on its row under every reading of `g`.  This fixes the level, and then the colour, that the program itself uses (`look_read`), and `g` has a target that is not its place.
* **`off_calls`, `others_on_rows`**: a follower `f ≠ g` that is off its row has the colour of the leader on the other base, and is the closest one to it.  So **all followers beside `g` but at most one are exactly on their rows** (`eight_places`, for `EightLeft`).

## The class: `HomeLed`

Each half has a follower of the colour of its own leader.  So at least two followers wear colours of leaders (`HomeLed.two`).  Example with three colours, by hand: ranks `3 1 1 3 | 1 2 2 1`, the outer two robots being the leaders.

**The state** (`HomeState`), `β` the base of the half of `g`, `p` its leader, `p'` the other leader, `β'` its base:

* **places**: `g` reads the colour of `p`, is the closest one of this colour to `β`, and is at most `1/4` below the row of this colour.  All others of its half are exactly on their rows.  In the other half all are on their rows, but the closest one of the
  colour of `p'` may be lower, by at most `1/4`;
* **targets**: who rests, `g` aside, wears the colour of a leader and is `First`; the target of all others is lower than their place; in the other half some follower that is not the nearest one rests;
* **two cases**: either `g` reads its own colour, is on its row and is not the nearest of its half, and all others but one, `f`, are pending, `f` being in the other half and of the colour of `p'`; or `g` has another colour than the one it reads, is `3/4` or more
  off its row, and another follower of its half rests.

The heights of the targets are not given, only that they are lower than the places.  *Proof* (`home_count`): the wearers at home force `g` to read `p` and put every other follower that is off its row into the other half, below its row.  Then the rules for pending
followers (`half_pending` of task 7855) show that the two farther ones of the other half are not both pending; and if both others of the half of `g` are, that `g` is on its row for its own colour: else `g` would be the farthest one (`between_at`), but a
follower of colour `a` in its half is at least as far.  C1 then gives the rest.  The pattern `Farthest`, left open for one wearer, does not occur in this state (`HomeState.not_farthest`).

## Simulation, evidence and no proof

The scripted runs of task 7805 again (exact arithmetic, `n = 8`, one family of runs), now with a check of the places and targets at C1; 0.3 s of CPU time for three colours, 24.7 s for four.

| Colours | C1 states | with `HomeLed` | without |
|---|---|---|---|
| 3 | 308 | 218 | 90 |
| 4 | 5944 | 3404 | 2540 |

In all of them, with `HomeLed` or without, every follower beside `g` was exactly on its row, `g` read its own colour, both others of its half were pending, and one follower beside `g` rested.  So the second case of `HomeState`, and a follower below its row, were not
met; they are not excluded here.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is `hH : Low` (`H` bounds the
heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *Rest* is `st : s₀ ≤ t` and `still` (all robots rest at `s₀`).  *Way* is `JK` (`Indoors` and `LooseOrder`
from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Team* is `tm : Team` at `t`, *Home* is `home` (the leaders are on their base columns at `t`), *call* is `call` (`g` is called at `t`), *view* is `V : Views` (`g` reads `a` and `X`), *sink* says
that no follower has a target above its place at `t`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_eight_two`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, or `EightTwo`; the last two are OPEN |
| **`over_or_left_home`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `huesEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, or `HomeLedLeft`; the last two are OPEN |
| **`state_of_home`** | Open, `n = 8`, Low, `hN`, Rest, Way, Home, call, view, `K : HomeLed`, `N + 3` epochs from `t`, `c1 : C1` | PROVED here: `HomeState` for one of the halves |
| `home_count` | Duo, Team, `n = 8`, Home, sink, call, view, `K : HomeLed`, `hg` (`g` in the half of `b`), `low`, `third`, `low'`, `third'` (from `half_pending`), `mid` (from `between_at`), `c1 : C1` | PROVED here, one state |
| **`eight_places`** | Duo, `h : EightLeft` | PROVED here, one state, any colours |
| **`reads_closest`**, **`others_on_rows`** | Duo, Team, `8 ≤ n`, Home, call, view | PROVED here, one state, any colours |
| `off_calls` | Duo, Team, view, `hg` (`g` is a follower), `hp`, `pa`, `cl` (`g` is the closest one of colour `a` to the leader `p` of `β`, of this colour), `fg`, `hf`, `h0` (`f ≠ g` is a follower off its row) | PROVED here, one state, any colours |
| `HomeState.not_farthest` | `S : HomeState` | PROVED here, one state |
| `HomeLed.two` | `K : HomeLed`, Duo, `tm : Team` at `0` | PROVED here, places and colours only |
| `same` | Duo, Team, `hβ` (a base), `hi`, `hj` (followers), `h1`, `h2` (neither is farther than the other) | PROVED here, places only |
| `three_in` | Duo, Team, `8 ≤ n`, `hβ` (a base) | PROVED here, places only |
| `apart`; `in_half` | Duo, Team, `hi`, `hf` (one follower in each half); Duo, `hf` (a follower) | PROVED here, places only |
| `HomeLed`, `HomeState`, `HomeLedLeft`, `EightTwo` | | DEFINED |
| From `HomeState`, or from `EightTwo`, the start is over in time | | OPEN |

Every row marked PROVED is a proof.  No run is given in Lean that satisfies all hypotheses of `over_or_left_home` with three colours, nor one that reaches `HomeState`.

## Not covered here

* **What follows `HomeState`**: that it leads to `Bunch`, or to `Cast` with `Sides` and `Sinks`, or that the start is over from it in time (item 2 of the task).
* **The heights of the targets in `HomeState`**, and whether its second case (`g` reads a colour that is not its own) or a follower below its row occurs.
* **`EightLeft` with two or more wearers outside `HomeLed`**: for these colours only `eight_places` is proved, not a state with the targets.
* **`FarLeft`** (at most one wearer, `g` the farthest of its half) and what follows it (item 3 of the task): nothing new.
* `LeaderLeft`, about which nothing new is proved.
* `OldCall`, `OldMove`, `OldLoose` and `PartedLeft` (other tasks); colours that are not `Graded`.
* Starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams, `n = 4` and `n = 6`, `HomeState` for `n ≥ 10`, and what happens after the start is over.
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

namespace SevenLastManyEightTwoWear

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views look_read)
open SevenRowGroups (ne_zero offs_base)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of statesEpochs)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastManyHuesSmall (EightLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenLastManyEightState (Wears half_pending)
open SevenLastManyEightCast (IsFol)
open SevenLastManyEightReach (Farthest EightFar between_at over_or_left_far)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p p' : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-! ## 1. One state, any colours: the called follower and the other ones off their rows -/

/-- Two followers that are not farther from one base than each other are one. -/
theorem same (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {i j : Fin w.1.n} (hβ : Base w.1.n β) (hi : Foll w.1.n (plc r α c t i).1) (hj : Foll w.1.n (plc r α c t j).1)
    (h1 : |(plc r α c t i).1 - β| ≤ |(plc r α c t j).1 - β|) (h2 : |(plc r α c t j).1 - β| ≤ |(plc r α c t i).1 - β|) : i = j :=
  tm.foll_inj hi hj (dist_one D.even hβ (tm.onCol hi) (tm.onCol hj) (le_antisymm h1 h2))

/-- Three followers of a half, in the order of the distance to its base. -/
theorem three_in (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (hβ : Base w.1.n β) :
    ∃ f₁ f₂ f₃, (f₁ ∈ halfOf (plc r α c t) β ∧ f₂ ∈ halfOf (plc r α c t) β ∧ f₃ ∈ halfOf (plc r α c t) β) ∧ far (plc r α c t) β f₁ < far (plc r α c t) β f₂ ∧
      far (plc r α c t) β f₂ < far (plc r α c t) β f₃ := by
  have dist : ∀ {i j}, i ∈ halfOf (plc r α c t) β → j ∈ halfOf (plc r α c t) β → i ≠ j → far (plc r α c t) β i ≠ far (plc r α c t) β j := fun hi hj ne h =>
    ne (same D tm hβ (mem_half.1 hi).1 (mem_half.1 hj).1 h.le h.ge)
  have h3 := SevenLateSignals.half_three tm D.even n8 hβ
  obtain ⟨i, hi, hm⟩ := Finset.exists_min_image (halfOf (plc r α c t) β) (far (plc r α c t) β) (Finset.card_pos.1 (by omega))
  have h4 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c t) β) (a := i)
  obtain ⟨j, hj, k, hk, jk⟩ := Finset.one_lt_card.1 (by omega : 1 < ((halfOf (plc r α c t) β).erase i).card)
  obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
  obtain ⟨k1, k2⟩ := Finset.mem_erase.1 hk
  have m1 := lt_of_le_of_ne (hm j j2) (dist hi j2 j1.symm)
  have m2 := lt_of_le_of_ne (hm k k2) (dist hi k2 k1.symm)
  rcases lt_or_gt_of_ne (dist j2 k2 jk) with h | h
  · exact ⟨i, j, k, ⟨hi, j2, k2⟩, m1, h⟩
  · exact ⟨i, k, j, ⟨hi, k2, j2⟩, m2, h⟩

/-- A follower is in one half only. -/
theorem apart (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) {i f : Fin w.1.n} (hi : i ∈ halfOf (plc r α c t) b) (hf : f ∈ halfOf (plc r α c t) b') : i ≠ f := fun h =>
  D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (mem_half.1 hf).1) (h ▸ (mem_half.1 hi).2) (mem_half.1 hf).2)

/-- A follower is in one of the halves. -/
theorem in_half (D : Duo r α c e b b' l l') {f : Fin w.1.n} (hf : Foll w.1.n (plc r α c t f).1) : f ∈ halfOf (plc r α c t) b ∨ f ∈ halfOf (plc r α c t) b' := by
  by_cases h : Own b (plc r α c t f).1
  · exact .inl (mem_half.2 ⟨hf, h⟩)
  · exact .inr (mem_half.2 ⟨hf, by_contra fun h' => D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h h')⟩)

/-- **The called follower is the closest one of the colour that it reads**, to a leader of this colour, any colours and every even `n ≥ 8`; and if it is off the row of this colour, then to the side that calls this leader.
Among three followers beside `g` one is the closest one of its colour to no leader of this colour; its height fixes the level and the colour of every reading of `g`. -/
theorem reads_closest (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) :
    ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ (∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t g).1 - β| ≤ |(plc r α c t k).1 - β|) ∧
      ((plc r α c t g).2 - row X (rk (palette w.1.col) a) ≠ 0 → Towards (plc r α c t) β g ((plc r α c t g).2 - row X (rk (palette w.1.col) a))) := by
  obtain ⟨hi, hlk, hz⟩ := call
  obtain ⟨e0, e1, hT⟩ := D.look hlk
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := by
    have := SevenLastManyTrue.height_ne D (t := t + 1) (D.inner (t + 1) hi) (by rw [e1]; exact hz)
    rwa [e1] at this
  -- three followers beside `g`
  obtain ⟨f₁, f₂, f₃, ⟨g₁, g₂, g₃⟩, ⟨h₁, h₂, h₃⟩, n12, n13, n23⟩ : ∃ f₁ f₂ f₃, (f₁ ≠ g ∧ f₂ ≠ g ∧ f₃ ≠ g) ∧ (Foll w.1.n (plc r α c t f₁).1 ∧ Foll w.1.n (plc r α c t f₂).1 ∧ Foll w.1.n (plc r α c t f₃).1) ∧
      f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ := by
    have key : ∀ {β}, Base w.1.n β → (∀ f ∈ halfOf (plc r α c t) β, f ≠ g) → ∃ f₁ f₂ f₃, (f₁ ≠ g ∧ f₂ ≠ g ∧ f₃ ≠ g) ∧ (Foll w.1.n (plc r α c t f₁).1 ∧ Foll w.1.n (plc r α c t f₂).1 ∧ Foll w.1.n (plc r α c t f₃).1) ∧
        f₁ ≠ f₂ ∧ f₁ ≠ f₃ ∧ f₂ ≠ f₃ := fun {β} hβ h => by
      obtain ⟨f₁, f₂, f₃, ⟨h1, h2, h3⟩, l1, l2⟩ := three_in D tm n8 hβ
      exact ⟨f₁, f₂, f₃, ⟨h _ h1, h _ h2, h _ h3⟩, ⟨(mem_half.1 h1).1, (mem_half.1 h2).1, (mem_half.1 h3).1⟩, fun h => l1.ne (by rw [h]), fun h => (l1.trans l2).ne (by rw [h]), fun h => l2.ne (by rw [h])⟩
    rcases in_half D hi.foll with h | h
    · exact key (D.lead' t).1 fun f hf => (apart D tm h hf).symm
    · exact key (D.lead t).1 fun f hf => apart D tm hf h
  let Q : Fin w.1.n → Prop := fun i => ∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = w.1.col i ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|
  have two : ∀ {i j β p}, i ≠ g → j ≠ g → Foll w.1.n (plc r α c t i).1 → Foll w.1.n (plc r α c t j).1 → Base w.1.n β →
      (w.1.col p = w.1.col i ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - β| ≤ |(plc r α c t k).1 - β|) →
      (w.1.col p = w.1.col j ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col j → |(plc r α c t j).1 - β| ≤ |(plc r α c t k).1 - β|) → i = j :=
    fun {i j β p} ig jg hi hj hβ h h' => same D tm hβ hi hj (h.2 j jg hj (h'.1.symm.trans h.1)) (h'.2 i ig hi (h.1.symm.trans h'.1))
  obtain ⟨j, jg, hj, nj⟩ : ∃ j, j ≠ g ∧ Foll w.1.n (plc r α c t j).1 ∧ ¬ Q j := by
    by_contra h
    push Not at h
    have side : ∀ i, i ≠ g → Foll w.1.n (plc r α c t i).1 →
        (w.1.col l = w.1.col i ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - b| ≤ |(plc r α c t k).1 - b|) ∨
        (w.1.col l' = w.1.col i ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col i → |(plc r α c t i).1 - b'| ≤ |(plc r α c t k).1 - b'|) := fun i ig hi => by
      obtain ⟨β, p, hp, h1, h2⟩ := h i ig hi
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨h1, h2⟩
    have hb := (D.lead t).1
    have hb' := (D.lead' t).1
    rcases side f₁ g₁ h₁ with s1 | s1 <;> rcases side f₂ g₂ h₂ with s2 | s2
    · exact n12 (two g₁ g₂ h₁ h₂ hb s1 s2)
    · rcases side f₃ g₃ h₃ with s3 | s3
      · exact n13 (two g₁ g₃ h₁ h₃ hb s1 s3)
      · exact n23 (two g₂ g₃ h₂ h₃ hb' s2 s3)
    · rcases side f₃ g₃ h₃ with s3 | s3
      · exact n23 (two g₂ g₃ h₂ h₃ hb s2 s3)
      · exact n13 (two g₁ g₃ h₁ h₃ hb' s1 s3)
    · exact n12 (two g₁ g₂ h₁ h₂ hb' s1 s2)
  have zero : ∀ {a' X'}, Views w.1.col (plc r α c t) g a' X' → gap w.1.col (plc r α c t) X' j = 0 := fun {a' X'} V' => by
    by_contra h
    obtain ⟨β, p, hp, h3, -, h4, -⟩ := (V'.others j jg hj).2 h
    exact nj ⟨β, p, hp, h3, h4⟩
  rcases look_read tm D.even hi.foll hT home with h | ⟨a', X', V', γ, σ, -, -, h1, -, h2⟩
  · exact absurd h hz
  have eX : X = X' := by
    have a1 : (plc r α c t j).2 - (X - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) = 0 := zero V
    have a2 : (plc r α c t j).2 - (X' - ((rk (palette w.1.col) (w.1.col j) : ℝ) + 1 / 2)) = 0 := zero V'
    linarith
  subst eX
  have ea : a = a' := by
    have a1 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a : ℝ) + 1 / 2))| ≤ 1 / 4 := V.own.1
    have a2 : |(plc r α c t g).2 - (X - ((rk (palette w.1.col) a' : ℝ) + 1 / 2))| ≤ 1 / 4 := V'.own.1
    rw [abs_le] at a1 a2
    exact SevenLastFalls.rk_close V.mem V'.mem (abs_lt.2 ⟨by linarith, by linarith⟩)
  subst ea
  by_cases h0 : (plc r α c t g).2 - row X (rk (palette w.1.col) a) = 0
  · have hσ : σ ≠ 0 := fun hσ => hne (by
      rw [h1, hσ, show row X (rk (palette w.1.col) a) + 0 - (plc r α c t g).2 = 0 by linarith]; ring)
    obtain ⟨β, p, hp, h3, h4⟩ := h2 hσ
    exact ⟨β, p, hp, h3, h4, fun h => absurd h0 h⟩
  · obtain ⟨β, p, hp, h3, h4, h5⟩ := V.own.2 h0
    exact ⟨β, p, hp, h3, h5, fun _ => h4⟩

/-- **Who beside `g` is off its row calls the other leader**, any colours: if `g` is the closest one of its colour `a` to the leader `p` of `β`, then a follower `f ≠ g` with a gap has the colour of the leader of the other base, is
the closest one of this colour to it, and is lower in the half of this leader and higher in the other half. -/
theorem off_calls (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (V : Views w.1.col (plc r α c t) g a X) (hg : Foll w.1.n (plc r α c t g).1) (hp : Leads (plc r α c t) β p) (pa : w.1.col p = a)
    (cl : ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t g).1 - β| ≤ |(plc r α c t k).1 - β|) {f : Fin w.1.n} (fg : f ≠ g) (hf : Foll w.1.n (plc r α c t f).1)
    (h0 : gap w.1.col (plc r α c t) X f ≠ 0) :
    ∃ β' p', Leads (plc r α c t) β' p' ∧ β' ≠ β ∧ w.1.col p' = w.1.col f ∧ Towards (plc r α c t) β' f (gap w.1.col (plc r α c t) X f) ∧
      ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col f → |(plc r α c t f).1 - β'| ≤ |(plc r α c t k).1 - β'| := by
  obtain ⟨β', p', hp', h1, h2, h3, h4⟩ := (V.others f fg hf).2 h0
  refine ⟨β', p', hp', fun h => ?_, h1, h2, h3⟩
  subst h
  have pp : p' = p := by
    rcases D.third hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases D.third hp' with ⟨e3, e4⟩ | ⟨e3, e4⟩
    · rw [e2, e4]
    · exact absurd (e1.symm.trans e3) D.ne
    · exact absurd (e3.symm.trans e1) D.ne
    · rw [e2, e4]
  have h5 : a = w.1.col f := by rw [← pa, ← pp, h1]
  exact fg (same D tm hp'.1 hf hg (h4 h5) (cl f fg hf h5.symm))

/-- **At most one follower beside the called one is off its row**, any colours, every even `n ≥ 8`. -/
theorem others_on_rows (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) :
    ∃ f, ∀ k, k ≠ g → k ≠ f → Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k := by
  obtain ⟨β, p, hp, pa, cl, -⟩ := reads_closest D tm n8 home call V
  by_cases h : ∃ f, f ≠ g ∧ Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) X f ≠ 0
  swap
  · push Not at h
    exact ⟨g, fun k kg _ hk => sub_eq_zero.1 (h k kg hk)⟩
  obtain ⟨f, fg, hf, h0⟩ := h
  refine ⟨f, fun k kg kf hk => ?_⟩
  by_contra h1
  obtain ⟨β₁, p₁, hp₁, n1, c1, -, m1⟩ := off_calls D tm V call.1.foll hp pa cl fg hf h0
  obtain ⟨β₂, p₂, hp₂, n2, c2, -, m2⟩ := off_calls D tm V call.1.foll hp pa cl kg hk (sub_ne_zero.2 h1)
  have key : β₂ = β₁ ∧ p₂ = p₁ := by
    rcases D.third hp with ⟨e1, -⟩ | ⟨e1, -⟩ <;> rcases D.third hp₁ with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> rcases D.third hp₂ with ⟨e5, e6⟩ | ⟨e5, e6⟩ <;>
      first
        | exact absurd (e3.trans e1.symm) n1
        | exact absurd (e5.trans e1.symm) n2
        | exact ⟨e5.trans e3.symm, e6.trans e4.symm⟩
  obtain ⟨rfl, rfl⟩ := key
  exact kf (same D tm hp₁.1 hk hf (m2 f fg hf (c1.symm.trans c2)) (m1 k kg hk (c2.symm.trans c1)))

/-! ## 2. The class of colours and the state -/

/-- **The class of colours and places**: each half has a follower of the colour of its own leader.  So two or more followers wear colours of leaders. -/
def HomeLed (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) : Prop :=
  (∃ f, IsFol r α c f ∧ Own b (plc r α c 0 f).1 ∧ w.1.col f = w.1.col l) ∧ ∃ f, IsFol r α c f ∧ Own b' (plc r α c 0 f).1 ∧ w.1.col f = w.1.col l'

/-- In the class two followers wear colours of leaders. -/
theorem HomeLed.two (K : HomeLed r α c b b' l l') (D : Duo r α c e b b' l l') (tm : Team (plc r α c 0) w.1.col e) :
    ∃ f f', (IsFol r α c f ∧ IsFol r α c f') ∧ (Wears w l l' f ∧ Wears w l l' f') ∧ f ≠ f' := by
  obtain ⟨⟨f, h1, h2, h3⟩, f', h1', h2', h3'⟩ := K
  exact ⟨f, f', ⟨h1, h1'⟩, ⟨.inl h3, .inr h3'⟩, apart D tm (mem_half.2 ⟨Inner.foll h1, h2⟩) (mem_half.2 ⟨Inner.foll h1', h2'⟩)⟩

/-- **The state at C1 in the class `HomeLed`**, eight robots, in places and targets at `t`.  `g` is called at the level `X` for the colour `a`; `p` is the leader of its half, with the base `β`, and `p'` the other one, with `β'`.
`cases` says: either `g` is on its row, both others of its half are pending, one of them nearer than `g`, and of all others exactly one, `f`, rests; or `g` is at least `3/4` off its row and another follower of its half rests. -/
structure HomeState (r : SepERun (axesAt δ) program w.1 w.junk) (α c β β' : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop where
  half : g ∈ halfOf (plc r α c t) β
  led : a = w.1.col p
  closest : ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → far (plc r α c t) β g ≤ far (plc r α c t) β k
  own : -(1 / 4) ≤ (plc r α c t g).2 - row X (rk (palette w.1.col) a) ∧ (plc r α c t g).2 ≤ row X (rk (palette w.1.col) a)
  rows : ∀ k ∈ halfOf (plc r α c t) β, k ≠ g → (plc r α c t k).2 = rowOf w.1.col X k
  rows' : ∀ k ∈ halfOf (plc r α c t) β', (plc r α c t k).2 = rowOf w.1.col X k ∨ ((rowOf w.1.col X k - 1 / 4 ≤ (plc r α c t k).2 ∧ (plc r α c t k).2 < rowOf w.1.col X k) ∧ w.1.col k = w.1.col p' ∧
    ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → w.1.col j = w.1.col p' → far (plc r α c t) β' k ≤ far (plc r α c t) β' j)
  rest : ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k
  olds : ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k ≠ plc r α c t k → (tgt r α c t k).2 < (plc r α c t k).2
  some : ∃ f ∈ halfOf (plc r α c t) β', tgt r α c t f = plc r α c t f ∧ ∃ k ∈ halfOf (plc r α c t) β', far (plc r α c t) β' k < far (plc r α c t) β' f
  cases : (a = w.1.col g ∧ (plc r α c t g).2 = rowOf w.1.col X g ∧ (∃ k ∈ halfOf (plc r α c t) β, far (plc r α c t) β k < far (plc r α c t) β g) ∧
      ∃ f ∈ halfOf (plc r α c t) β', w.1.col f = w.1.col p' ∧ tgt r α c t f = plc r α c t f ∧ ∀ k, k ≠ g → k ≠ f → Foll w.1.n (plc r α c t k).1 → tgt r α c t k ≠ plc r α c t k) ∨
    (a ≠ w.1.col g ∧ 3 / 4 ≤ |gap w.1.col (plc r α c t) X g| ∧ ∃ k ∈ halfOf (plc r α c t) β, k ≠ g ∧ tgt r α c t k = plc r α c t k)

/-- **The open pattern `Farthest` of task 7866 does not occur in this state.** -/
theorem HomeState.not_farthest (S : HomeState r α c β β' p p' g a X t) : ¬ Farthest r α c β g a t := fun ⟨_, lt, h⟩ => by
  rcases S.cases with ⟨h1, -⟩ | ⟨-, -, k, hk, kg, rk⟩
  · rw [h1] at lt; exact lt_irrefl _ lt
  · exact (h k hk kg).2 rk

/-- **One state with C1 in the class `HomeLed`, eight robots**, `g` in the half of `b`.  `low`, `third`, `low'`, `third'` are what `half_pending` says of the two halves, and `mid` is `between_at`. -/
theorem home_count (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : w.1.n = 8) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (K : HomeLed r α c b b' l l')
    (hg : g ∈ halfOf (plc r α c t) b) {q₀ q₀' : Fin w.1.n}
    (low : ∀ q ∈ halfOf (plc r α c t) b, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b, far (plc r α c t) b k < far (plc r α c t) b q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q)
    (third : ∀ q ∈ halfOf (plc r α c t) b, q₀ ∈ halfOf (plc r α c t) b → tgt r α c t q₀ ≠ plc r α c t q₀ → far (plc r α c t) b q < far (plc r α c t) b q₀ → tgt r α c t q ≠ plc r α c t q →
      ∀ g ∈ halfOf (plc r α c t) b, g ≠ q₀ → gap w.1.col (plc r α c t) X q ≤ gap w.1.col (plc r α c t) X g)
    (low' : ∀ q ∈ halfOf (plc r α c t) b', q ≠ q₀' → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) b', far (plc r α c t) b' k < far (plc r α c t) b' q →
      gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q)
    (third' : ∀ q ∈ halfOf (plc r α c t) b', q₀' ∈ halfOf (plc r α c t) b' → tgt r α c t q₀' ≠ plc r α c t q₀' → far (plc r α c t) b' q < far (plc r α c t) b' q₀' → tgt r α c t q ≠ plc r α c t q →
      ∀ g ∈ halfOf (plc r α c t) b', g ≠ q₀' → gap w.1.col (plc r α c t) X q ≤ gap w.1.col (plc r α c t) X g)
    (mid : ∀ i ∈ halfOf (plc r α c t) b, ∀ j ∈ halfOf (plc r α c t) b, far (plc r α c t) b i < far (plc r α c t) b g → far (plc r α c t) b g < far (plc r α c t) b j →
      tgt r α c t j ≠ plc r α c t j → gap w.1.col (plc r α c t) X g < 3 / 4)
    (c1 : C1 r α c X t) : HomeState r α c b b' l l' g a X t := by
  have hb := (D.lead t).1
  have hb' := (D.lead' t).1
  have n8' : 8 ≤ w.1.n := n8.ge
  have fo : ∀ {β q}, q ∈ halfOf (plc r α c t) β → Foll w.1.n (plc r α c t q).1 := fun h => (mem_half.1 h).1
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have hgf := fo hg
  have rg : tgt r α c t g = plc r α c t g := (D.look call.2.1).1
  have sunk : ∀ {q}, Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q → (tgt r α c t q).2 < (plc r α c t q).2 := fun hq old =>
    lt_of_le_of_ne (sink _ (inn hq)) (SevenLastManyTrue.height_ne D (inn hq) old)
  have other : ∀ {i}, i ∈ halfOf (plc r α c t) b' → i ≠ g := fun hi h => apart D tm hg hi h.symm
  have nob' : ∀ {i}, i ∈ halfOf (plc r α c t) b → ¬ Own b' (plc r α c t i).1 := fun hi h => apart D tm hi (mem_half.2 ⟨fo hi, h⟩) rfl
  have nob : ∀ {i}, i ∈ halfOf (plc r α c t) b' → ¬ Own b (plc r α c t i).1 := fun hi h => apart D tm (mem_half.2 ⟨fo hi, h⟩) hi rfl
  have closer : ∀ {i j}, i ∈ halfOf (plc r α c t) b → j ∈ halfOf (plc r α c t) b' → |(plc r α c t i).1 - b| < |(plc r α c t j).1 - b| := fun hi hj =>
    own_closer hb (tm.onCol (fo hi)) (mem_half.1 hi).2 (nob hj)
  have closer' : ∀ {i j}, i ∈ halfOf (plc r α c t) b → j ∈ halfOf (plc r α c t) b' → |(plc r α c t j).1 - b'| < |(plc r α c t i).1 - b'| := fun hi hj =>
    own_closer hb' (tm.onCol (fo hj)) (mem_half.1 hj).2 (nob' hi)
  -- the two wearers at home
  obtain ⟨⟨u, hu, uc⟩, u', hu', uc'⟩ : (∃ f ∈ halfOf (plc r α c t) b, w.1.col f = w.1.col l) ∧ ∃ f ∈ halfOf (plc r α c t) b', w.1.col f = w.1.col l' := by
    have fixed : ∀ {q}, IsFol r α c q → (plc r α c t q).1 = (plc r α c 0 q).1 := fun hq =>
      (Settle.inner_at D.n5 (D.cells t) (D.inner t hq)).trans (Settle.inner_at D.n5 (D.cells 0) hq).symm
    obtain ⟨⟨f, h1, h2, h3⟩, f', h1', h2', h3'⟩ := K
    exact ⟨⟨f, mem_half.2 ⟨(D.inner t h1).foll, by rw [fixed h1]; exact h2⟩, h3⟩, f', mem_half.2 ⟨(D.inner t h1').foll, by rw [fixed h1']; exact h2'⟩, h3'⟩
  -- `g` reads the colour of its own leader
  obtain ⟨ha, cl, ho⟩ : w.1.col l = a ∧ (∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t g).1 - b| ≤ |(plc r α c t k).1 - b|) ∧
      ((plc r α c t g).2 - row X (rk (palette w.1.col) a) ≠ 0 → Towards (plc r α c t) b g ((plc r α c t g).2 - row X (rk (palette w.1.col) a))) := by
    obtain ⟨β, p, hp, h1, h2, h3⟩ := reads_closest D tm n8' home call V
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h1, h2, h3⟩
    · exact absurd (h2 u' (other hu') (fo hu') (uc'.trans h1)) (not_le.2 (closer' hg hu'))
  have own := abs_le.1 V.own.1
  have own0 : (plc r α c t g).2 - row X (rk (palette w.1.col) a) ≤ 0 := by
    by_contra h
    rcases ho (by linarith) with ⟨h1, -⟩ | ⟨-, h1⟩
    · linarith
    · exact h1 (mem_half.1 hg).2
  have gg : gap w.1.col (plc r α c t) X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) + ((rk (palette w.1.col) (w.1.col g) : ℝ) - rk (palette w.1.col) a) := by unfold gap rowOf row; ring
  -- who is off its row
  have off : ∀ {f}, f ≠ g → Foll w.1.n (plc r α c t f).1 → gap w.1.col (plc r α c t) X f ≠ 0 → f ∈ halfOf (plc r α c t) b' ∧ gap w.1.col (plc r α c t) X f < 0 ∧ w.1.col f = w.1.col l' ∧
      ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = w.1.col l' → |(plc r α c t f).1 - b'| ≤ |(plc r α c t k).1 - b'| := fun {f} fg hf h0 => by
    obtain ⟨β, p, hp, h1, h2, h3, h4⟩ := off_calls D tm V hgf (D.lead t) ha cl fg hf h0
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl h1
    have hf' : f ∈ halfOf (plc r α c t) β := (in_half D hf).resolve_left fun h => absurd (h4 u' (other hu') (fo hu') (uc'.trans h2)) (not_le.2 (closer' h hu'))
    refine ⟨hf', ?_, h2.symm, fun k h5 h6 h7 => h4 k h5 h6 (h7.trans h2)⟩
    rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
    · exact h3
    · exact absurd (mem_half.1 hf').2 h3
  have zero : ∀ {k}, k ∈ halfOf (plc r α c t) b → k ≠ g → gap w.1.col (plc r α c t) X k = 0 := fun hk kg => by
    by_contra h
    exact apart D tm hk (off kg (fo hk) h).1 rfl
  have le0 : ∀ {k}, k ≠ g → Foll w.1.n (plc r α c t k).1 → gap w.1.col (plc r α c t) X k ≤ 0 := fun kg hk => by
    by_contra h
    exact h (off kg hk (by linarith)).2.1.le
  -- a pending follower with a nearer one not higher over its row than its target
  have right : ∀ {k q}, Foll w.1.n (plc r α c t q).1 → tgt r α c t q ≠ plc r α c t q → gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q →
      gap w.1.col (plc r α c t) X k < gap w.1.col (plc r α c t) X q := fun {k q} hq old h => by
    have h1 : gap w.1.col (plc r α c t) X q = (plc r α c t q).2 - rowOf w.1.col X q := rfl
    linarith [sunk hq old]
  -- the other half: the two farther followers are not both pending
  obtain ⟨f₁, f₂, f₃, ⟨h₁, h₂, h₃⟩, l₂, l₃⟩ := three_in D tm n8' hb'
  have n12 : f₁ ≠ f₂ := fun h => l₂.ne (by rw [h])
  have n13 : f₁ ≠ f₃ := fun h => (l₂.trans l₃).ne (by rw [h])
  have n23 : f₂ ≠ f₃ := fun h => l₃.ne (by rw [h])
  have pair : tgt r α c t f₂ ≠ plc r α c t f₂ → tgt r α c t f₃ ≠ plc r α c t f₃ → False := fun o2 o3 => by
    by_cases h : f₃ = q₀'
    · have h1 := right (fo h₂) o2 (low' f₂ h₂ (h ▸ n23) o2 f₁ h₁ l₂)
      have h2 := third' f₂ h₂ (h ▸ h₃) (h ▸ o3) (h ▸ l₃) o2 f₁ h₁ (h ▸ n13)
      linarith
    · have h1 := right (fo h₃) o3 (low' f₃ h₃ h o3 f₁ h₁ (l₂.trans l₃))
      have h2 := right (fo h₃) o3 (low' f₃ h₃ h o3 f₂ h₂ l₃)
      have h3 := le0 (other h₃) (fo h₃)
      obtain ⟨-, -, c4, m4⟩ := off (other h₁) (fo h₁) (by linarith)
      obtain ⟨-, -, c5, m5⟩ := off (other h₂) (fo h₂) (by linarith)
      exact n12 (same D tm hb' (fo h₁) (fo h₂) (m4 f₂ (other h₂) (fo h₂) c5) (m5 f₁ (other h₁) (fo h₁) c4))
  -- the half of `g` has two others
  have card : (halfOf (plc r α c t) b).card = 3 := by
    have h3 := SevenLateSignals.half_three tm D.even n8' hb
    have h3' := SevenLateSignals.half_three tm D.even n8' hb'
    have dis : Disjoint (halfOf (plc r α c t) b) (halfOf (plc r α c t) b') := Finset.disjoint_left.2 fun i h h' => apart D tm h h' rfl
    have nl : ∀ {β p}, Leads (plc r α c t) β p → p ∉ halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b' := fun hp h => by
      rcases Finset.mem_union.1 h with h | h
      · exact tm.not_foll hp (fo h)
      · exact tm.not_foll hp (fo h)
    have ll : l ≠ l' := fun h => D.ne (wide_unique D.n5 (D.lead t).1 (D.lead' t).1 (D.lead t).2 (h ▸ (D.lead' t).2))
    have h5 := Finset.card_le_univ (insert l (insert l' (halfOf (plc r α c t) b ∪ halfOf (plc r α c t) b')))
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert, not_or]; exact ⟨ll, nl (D.lead t)⟩), Finset.card_insert_of_notMem (nl (D.lead' t)), Finset.card_union_of_disjoint dis,
      Fintype.card_fin] at h5
    omega
  obtain ⟨q₁, q₂, ⟨m₁, m₂⟩, ⟨g₁, g₂⟩, lq, all⟩ : ∃ q₁ q₂, (q₁ ∈ halfOf (plc r α c t) b ∧ q₂ ∈ halfOf (plc r α c t) b) ∧ (q₁ ≠ g ∧ q₂ ≠ g) ∧ far (plc r α c t) b q₁ < far (plc r α c t) b q₂ ∧
      ∀ k ∈ halfOf (plc r α c t) b, k ≠ g → k = q₁ ∨ k = q₂ := by
    have h1 := Finset.card_erase_of_mem hg
    rw [card] at h1
    obtain ⟨i, j, ij, h2⟩ := Finset.card_eq_two.1 h1
    have hi : i ∈ (halfOf (plc r α c t) b).erase g := by rw [h2]; simp
    have hj : j ∈ (halfOf (plc r α c t) b).erase g := by rw [h2]; simp
    obtain ⟨i1, i2⟩ := Finset.mem_erase.1 hi
    obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hj
    have h3 : ∀ k ∈ halfOf (plc r α c t) b, k ≠ g → k = i ∨ k = j := fun k hk kg => by
      have : k ∈ (halfOf (plc r α c t) b).erase g := Finset.mem_erase.2 ⟨kg, hk⟩
      rw [h2] at this
      simpa using this
    rcases lt_or_ge (far (plc r α c t) b i) (far (plc r α c t) b j) with h | h
    · exact ⟨i, j, ⟨i2, j2⟩, ⟨i1, j1⟩, h, h3⟩
    · exact ⟨j, i, ⟨j2, i2⟩, ⟨j1, i1⟩, lt_of_le_of_ne h fun h' => ij (same D tm hb (fo i2) (fo j2) h'.ge h'.le), fun k hk kg => (h3 k hk kg).symm⟩
  -- if both are pending, `g` reads its own colour, is on its row, and is not the nearest one
  have both : tgt r α c t q₁ ≠ plc r α c t q₁ → tgt r α c t q₂ ≠ plc r α c t q₂ → a = w.1.col g ∧ gap w.1.col (plc r α c t) X g = 0 ∧ far (plc r α c t) b q₁ < far (plc r α c t) b g := fun o1 o2 => by
    have z1 := zero m₁ g₁
    have z2 := zero m₂ g₂
    have h : q₂ = q₀ := by
      by_contra h
      have := right (fo m₂) o2 (low q₂ m₂ h o2 q₁ m₁ lq)
      linarith
    have q10 : q₁ ≠ q₀ := fun h' => lq.ne (by rw [h', h])
    have h1 := third q₁ m₁ (h ▸ m₂) (h ▸ o2) (h ▸ lq) o1 g hg (h ▸ g₂.symm)
    rw [z1] at h1
    have near : far (plc r α c t) b q₁ < far (plc r α c t) b g := by
      refine lt_of_le_of_ne (not_lt.1 fun h2 => ?_) fun h' => g₁ (same D tm hb (fo m₁) hgf h'.le h'.ge)
      have := right (fo m₁) o1 (low q₁ m₁ q10 o1 g hg h2)
      linarith
    have ag : a = w.1.col g := by
      by_contra na
      have h2 : (rk (palette w.1.col) a : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := by linarith
      have h2 : rk (palette w.1.col) a ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h2
      have lt := lt_of_le_of_ne h2 fun h => na (rk_eq_of_mem V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ g)) h)
      have lt' : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast lt
      have big : 3 / 4 ≤ gap w.1.col (plc r α c t) X g := by linarith [own.1]
      have far₂ : far (plc r α c t) b q₂ ≤ far (plc r α c t) b g := not_lt.1 fun h3 => by linarith [mid q₁ m₁ q₂ m₂ near h3 o2]
      have ug : u ≠ g := fun h => na (by rw [← h, uc, ha])
      have h4 := cl u ug (fo hu) (uc.trans ha)
      rcases all u hu ug with rfl | rfl
      · exact absurd h4 (not_le.2 near)
      · exact g₂ (same D tm hb (fo m₂) hgf far₂ h4)
    refine ⟨ag, le_antisymm ?_ h1, near⟩
    rw [gg, ← ag, sub_self, add_zero]; exact own0
  -- C1
  have restM : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → tgt r α c t q = plc r α c t q → q ∉ offRows r α c X t := fun {q} h1 h2 h3 h => by
    have h4 := (mem_off.1 h).2
    rw [h3] at h4
    exact absurd (V.others q h1 h2).1 (not_le.2 h4)
  have first : ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k → SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) k := fun k kg hk rk => by
    by_contra nk
    have inM : ∀ {j}, Foll w.1.n (plc r α c t j).1 → j ≠ k → j ∈ offRows r α c X t := fun {j} hj jk => by
      by_contra h
      exact c1 ⟨k, j, restM kg hk rk, inn hk, rk, nk, h, inn hj, jk⟩
    have old : ∀ {j}, j ≠ g → Foll w.1.n (plc r α c t j).1 → j ≠ k → tgt r α c t j ≠ plc r α c t j := fun jg hj jk rj => restM jg hj rj (inM hj jk)
    rcases in_half D hk with h | h
    · exact pair (old (other h₂) (fo h₂) (apart D tm h h₂).symm) (old (other h₃) (fo h₃) (apart D tm h h₃).symm)
    · obtain ⟨-, h1, -⟩ := both (old g₁ (fo m₁) (apart D tm m₁ h)) (old g₂ (fo m₂) (apart D tm m₂ h))
      have h2 := (mem_off.1 (inM hgf kg.symm)).2
      rw [rg] at h2
      have h1 : (plc r α c t g).2 - rowOf w.1.col X g = 0 := h1
      rw [h1, abs_zero] at h2
      linarith
  obtain ⟨f, hf, rf, kf⟩ : ∃ f ∈ halfOf (plc r α c t) b', tgt r α c t f = plc r α c t f ∧ ∃ k ∈ halfOf (plc r α c t) b', far (plc r α c t) b' k < far (plc r α c t) b' f := by
    by_cases h : tgt r α c t f₂ = plc r α c t f₂
    · exact ⟨f₂, h₂, h, f₁, h₁, l₂⟩
    · exact ⟨f₃, h₃, by_contra fun h' => pair h h', f₂, h₂, l₃⟩
  refine ⟨hg, ha.symm, cl, ⟨own.1, by linarith⟩, fun k hk kg => sub_eq_zero.1 (zero hk kg), fun k hk => ?_, first, fun k _ hk old => sunk hk old, ⟨f, hf, rf, kf⟩, ?_⟩
  · by_cases h : gap w.1.col (plc r α c t) X k = 0
    · exact .inl (sub_eq_zero.1 h)
    obtain ⟨-, h1, h2, h3⟩ := off (other hk) (fo hk) h
    have h4 : -(1 / 4) ≤ (plc r α c t k).2 - rowOf w.1.col X k := (abs_le.1 (V.others k (other hk) (fo hk)).1).1
    have h1 : (plc r α c t k).2 - rowOf w.1.col X k < 0 := h1
    exact .inr ⟨⟨by linarith, by linarith⟩, h2, h3⟩
  by_cases ag : a = w.1.col g
  swap
  · refine .inr ⟨ag, ?_, ?_⟩
    · rcases Nat.lt_trichotomy (rk (palette w.1.col) a) (rk (palette w.1.col) (w.1.col g)) with h | h | h
      · have h : (rk (palette w.1.col) a : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col g) := by exact_mod_cast h
        exact le_abs.2 (.inl (by linarith [own.1]))
      · exact absurd (rk_eq_of_mem V.mem (Finset.mem_image_of_mem _ (Finset.mem_univ g)) h) ag
      · have h : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast h
        exact le_abs.2 (.inr (by linarith))
    · by_cases h : tgt r α c t q₁ = plc r α c t q₁
      · exact ⟨q₁, m₁, g₁, h⟩
      · exact ⟨q₂, m₂, g₂, by_contra fun h' => ag (both h h').1⟩
  -- `g` reads its own colour, so it is outside `offRows`
  have gM : g ∉ offRows r α c X t := fun h => by
    have h1 := (mem_off.1 h).2
    rw [rg] at h1
    have h2 : (plc r α c t g).2 - rowOf w.1.col X g = (plc r α c t g).2 - row X (rk (palette w.1.col) a) := by rw [ag]; rfl
    rw [h2] at h1
    exact absurd V.own.1 (not_le.2 h1)
  -- everybody else who rests is `First` for `l'`
  have toR : ∀ {k}, k ≠ g → Foll w.1.n (plc r α c t k).1 → tgt r α c t k = plc r α c t k →
      w.1.col k = w.1.col l' ∧ ∀ j, j ∉ offRows r α c X t → Foll w.1.n (plc r α c t j).1 → w.1.col j = w.1.col k → |(plc r α c t k).1 - b'| ≤ |(plc r α c t j).1 - b'| := fun {k} kg hk rk => by
    obtain ⟨β, p, hp, h1, h2⟩ := first k kg hk rk
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (same D tm hb hk hgf (h2 g gM hgf (ag.symm.trans (ha.symm.trans h1))) (cl k kg hk (h1.symm.trans ha))) kg
    · exact ⟨h1.symm, h2⟩
  have only : ∀ k, k ≠ g → k ≠ f → Foll w.1.n (plc r α c t k).1 → tgt r α c t k ≠ plc r α c t k := fun k kg kf hk rk => by
    obtain ⟨c2, h2⟩ := toR kg hk rk
    obtain ⟨c3, h3⟩ := toR (other hf) (fo hf) rf
    exact kf (same D tm hb' hk (fo hf) (h2 f (restM (other hf) (fo hf) rf) (fo hf) (c3.trans c2.symm)) (h3 k (restM kg hk rk) hk (c2.trans c3.symm)))
  obtain ⟨-, h1, h2⟩ := both (only q₁ g₁ (apart D tm m₁ hf) (fo m₁)) (only q₂ g₂ (apart D tm m₂ hf) (fo m₂))
  exact .inl ⟨ag, sub_eq_zero.1 h1, ⟨q₁, m₁, h2⟩, f, hf, (toR (other hf) (fo hf) rf).1, rf, only⟩

/-! ## 3. From a rest to the first last step -/

/-- **C1 at the first last step `t` after a rest, in the class `HomeLed`, eight robots**: the state is `HomeState`, for the half of `b` or for that of `b'`. -/
theorem state_of_home (O : Opn r α c e b b' l l' T) (n8 : w.1.n = 8) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X)
    (K : HomeLed r α c b b' l l') (hE : r.EpochsBetween (N + 2 + 1) t T) (c1 : C1 r α c X t) : HomeState r α c b b' l l' g a X t ∨ HomeState r α c b' b l' l g a X t := by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O n8.ge hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8.ge hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨q₀, h1, h2⟩ := half_pending D S tm₀ tm st sink X
  obtain ⟨q₀', h1', h2'⟩ := half_pending D S' tm₀ tm st sink X
  have tT := epochs_le hE
  rcases in_half D call.1.foll with hg | hg
  · exact .inl (home_count D tm n8 home sink call V K hg h1 h2 h1' h2' (between_at O n8.ge tT st still S S' (fun v h1 h2 => (JK v h1 h2).1) sink V hg) c1)
  · exact .inr (home_count D.symm tm n8 home sink call V K.symm hg h1' h2' h1 h2 (between_at O.symm n8.ge tT st still S' S (fun v h1 h2 => (JK v h1 h2).1.symm) sink V hg) c1)

/-- **What is left of `EightLeft` in the class `HomeLed`**: C1 at the first last step after `s`, both leaders on their base columns with their targets, in the state `HomeState`. -/
def HomeLedLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
    ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧ (HomeState r α c b b' l l' g a X t ∨ HomeState r α c b' b l' l g a X t)

/-- **From a rest, eight robots, the class `HomeLed`: the start is over in time, or `LeaderLeft`, or C1 in the state `HomeState`.** -/
theorem over_or_left_home (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeLedLeft r α c b b' l l' s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8.ge hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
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
  · exact .inr (.inr ⟨t, st, tT.trans T1, hL, first', home, g, a, X, call, V, c1, state_of_home O n8 hH hN t0 still (fun v h5 h6 => JK v (s1.trans h5) h6) (fun v h5 h6 => first v (s1.trans h5) h6)
      (fun β p hp => (home β p hp).1) call V W (epochs_earlier tT hE₂) c1⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

/-- **What `EightLeft` says of its state for any colours**: the called follower `g` is the closest one of the colour `a` that it reads to a leader of this colour, and all others but at most one are exactly on their rows. -/
theorem eight_places (D : Duo r α c e b b' l l') (h : EightLeft r α c l l' s T) :
    ∃ t g a X, (s ≤ t ∧ t ≤ T) ∧ SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧
      (∃ β p, Leads (plc r α c t) β p ∧ w.1.col p = a ∧ ∀ k, k ≠ g → Foll w.1.n (plc r α c t k).1 → w.1.col k = a → |(plc r α c t g).1 - β| ≤ |(plc r α c t k).1 - β|) ∧
      ∃ f, ∀ k, k ≠ g → k ≠ f → Foll w.1.n (plc r α c t k).1 → (plc r α c t k).2 = rowOf w.1.col X k := by
  obtain ⟨n8, t, h1, h2, -, -, home, g, a, X, call, V, -, c1, -⟩ := h
  have tm := SevenLoosePending.team_le D fun β p hp => (by rw [(home β p hp).1, offs_base (ne_zero D.n5 D.even hp.1)] : offs β (plc r α c t p).1 ≤ 0)
  have hm := fun β p hp => (home β p hp).1
  obtain ⟨β, p, h3, h4, h5, -⟩ := reads_closest D tm n8.ge hm call V
  exact ⟨t, g, a, X, ⟨h1, h2⟩, call, V, c1, ⟨β, p, h3, h4, h5⟩, others_on_rows D tm n8.ge hm call V⟩

/-- **What is left of `EightFar`** of task 7866: in the class `HomeLed` only `HomeLedLeft`. -/
structure EightTwo (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop where
  eight : EightFar r α c l l' s T
  home : HomeLed r α c b b' l l' → HomeLedLeft r α c b b' l l' s T

/-- **From a rest, every even `n ≥ 8`, any number of colours: over in time, or `LeaderLeft`, or `EightTwo`.** -/
theorem over_or_eight_two (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ EightTwo r α c b b' l l' s T := by
  rcases over_or_left_far D n8 hF hH hN hJ K hE with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  by_cases W : HomeLed r α c b b' l l'
  · rcases over_or_left_home D h.eight.1 hF hH hN hJ K W (epochs_fewer hE (SevenLastManyEight.hues_le ..)) with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr ⟨h, fun _ => h'⟩)
  · exact .inr (.inr ⟨h, fun h' => absurd h' W⟩)

end SevenLastManyEightTwoWear

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
