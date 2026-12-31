module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightSameLast

/-!
# Even teams, eight robots, C1 with three or more colours: `SameLast` without `NextLevel`

Hub task 8046, after 8030 (`SevenLastManyEightSameLast.lean`) and 8008 (`SevenLastManyEightSameMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); never the printed algorithm.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Item (1): `SameLast` without `NextLevel` is reached by an admitted run from rest.  Item (2): from such a state
the start is over in time, except in one narrow kind of state, `SameApartLow`, which stays OPEN.  So the residual of the first case becomes smaller.  Items (3) (`NextState` in the second case without `NextLevel`) and (4) (`LeaderLeft`) stay OPEN.**

`HomeState` is the state at C1 in the class `HomeLed`: each half has a follower of the colour of its own leader, all leaders are on their base columns, and at the first last step `t` after a rest the follower `g` is called and reads the colour `a` and the level `X`.
In its first case `a` is the colour of `g`.  `Y` is the row of `a` for `X`, `κ` the number of colours, `h` the closest follower of the colour `a` to the base of the other half.  `SameLast` (8008) lets one follower `x` of another colour have a target up to `Y + 1/4`;
`NextLevel` (7931) says that all targets of other colours are `Y`, and then the state goes to the residual `HomeRayLeft` of that task, or the start is over in time.

## The argument

1. **The run** (`sameApart_reached`).  The run of `sameLast_reached` of task 8030, colours `2 0 1 2 | 2 1 0 2`.  The scheduler may cut a move short, so the pending target of follower `1` can be any point on its way: here `Y + ε` in place of `Y = -7/2`, with `0 < ε ≤ 1/4`.
   Then `SameLast` holds with `v = 0` and `x = 1`, and `NextLevel` fails.  In this run the start is over at a later time, by 2.
2. **The top** (`sameApart_first`).  In an open run the target of `x` is at most `Y`.  `x` leaves its way only when it reads the colour `a`, at a level at most `X`.  If it were over the row of `a` there, it would be the closest one of the colour `a` to the base
   of the half that is not its own; but `g` or `h` is in that half, has the colour `a`, and is closer.
3. **The floor** (`sameApart_floor`).  From a rest on, a pending target is at most `κ + 1/2` under the level for which the nearest follower `ν` of its half is on its row.  Task 7909 has `2/3` less.  For a follower beside `ν` this is the rule for a call.  For `ν` itself:
   if another one was called before, the leader is in the disc or at a true signal point (`spots` of `SevenLastHueLast.lean`); if not, the third follower of the half would be on the rows of two levels less than `1` apart.
4. **One state** (`sameApart_of`).  By 2 and 3 all targets in the half of `g` are at `Y`, and those of the other half are at most `Y` and at least as high as `Y` plus the gap of its nearest follower `ν`.  So `NextLevel` holds, unless `ν` is `h`, rests, and is under `Y`
   by at most `1/4`, and some target in this half is under `Y` too.  This is `SameApartLow`.  It is not settled here, since `h` may go up again by a later look.

## Status

*Duo* is `D : Duo` (even team, two leaders `l`, `l'` on the bases `b`, `b'`).  *Open* is `O : Opn` (Duo, `hF : IsFrame`, not over up to `T`).  *Low* is `hH : Low` with the bound `H`.  *Sizes* is `hN`, `hJ` (`N`, `J` large for `H`, `κ`, `δ / α`).  *Team* is `tm : Team` at `t`.
*Rest* is `still` (all targets are the places at `s₀`), `st : s₀ ≤ t`, `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).  *Pair* is `P : SamePair` (`g` and `h` as above).  *Small* is `0 < δ ≤ 1/50`.
*Call* is `K : SameLastCall C D a d₀` of task 8030.  *Cut* is `hd : d₀ ≤ d ≤ -5/2`.  *At* is `ex`, `ey`: at `t` the places are `sameLastPlace` and the targets `sameLastTarget d`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`sameApart_reached`** | Small, `0 < ε ≤ 1/4` | PROVED here: one run and one time `t` with `SameLastRun`, `SameLast`, not `NextLevel`; `SameMeetsLeft` from `0` to every `T ≥ t`, `SameApartLeft` for no `T`; `Over` at a time after `t` |
| **`over_or_sameApart`** | Duo, `n = 8`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `W : HomeLed`, `c3 : 3 ≤ κ`, `sameApartEpochs` epochs | PROVED here, over time: over, or `LeaderLeft`, or `SameApartLeft`, or `HomeRayLeft`; the last three are OPEN |
| **`sameApart_of_same`** | Duo, `n ≥ 8`, `hF`, Low, Sizes, `W : HomeLed`, `c3 : 3 ≤ κ`, `h : SameMeetsLeft` and `G` (`SameApartFloor` in the first case) up to `T'`, `firstEpochs + (2 + callEpochs)` epochs from `T'` | PROVED here, over time: over, or `SameApartLeft`, or `HomeRayLeft` |
| **`SameApartLeft.old`** | the new residual | PROVED here: containment in `SameMeetsLeft` |
| **`sameApart_of`** | Duo, Team, `S : HomeState`, `one` (leaders of one colour), `home` (`l'` on `b'`), `c3 : 3 ≤ κ`, `last` (`a` is the last colour), `U : SameApartTop`, `G : SameApartFloor` | PROVED here, one state: `NextLevel` or `SameApartLow` |
| **`sameApart_first`** | Open, `n ≥ 8`, Low, Sizes, `home` (leaders and their targets on the bases), `call`, `S : HomeState`, `ag : a = col g`, `one`, `firstEpochs` epochs from `t` | PROVED here: `SameApartTop` at `t` |
| `sameApart_top` | Duo, `n ≥ 8`, `hF`, Low, Sizes, `h : HomeFirstLeft` up to `T'`, `firstEpochs` epochs from `T'` | PROVED here: over, or `SameApartTop` in the first case |
| `sameApart_over_or_floor` | Duo, `n = 8`, `hF`, Low, Sizes, `K : RestRooted`, `W : HomeLed`, `huesEpochs` epochs | PROVED here: over, or `LeaderLeft`, or the state at C1 with `SameApartFloor` in the first case |
| **`sameApart_floor`** | `F : Flow`, `three` (a third follower beside the nearest), `nn` (no target of the leader outside), `st`, `hq`, `old` (`q` is pending), `h` (`q ≠ ν`, or another follower is pending) | PROVED here, numbers |
| `sameApart_half` | Duo, `S : Side`, Team at `s₀` and `t`, `st`, `sink`, `hq`, `old`, `h` | PROVED here, one half |
| `sameApart_floors` | Open, `n ≥ 8`, Low, `hN`, `N + 3` epochs from `t`, Rest, `S : HomeState`, `ag` | PROVED here: `SameApartFloor` |
| `sameApart_under` | Pair, Duo, `L0 : L' ≤ 0`, `U : SameApartUnder` at `τ`, `E` (one event) | PROVED here, one event |
| `sameApart_meets` | `K : Keep`, `A : Trace`, `U : SameApartUnder`, `M : Meet` at `τ`, `fg`, `hq` (`g`, `q` are followers), `qg`, `qh` | PROVED here: the target of `q` at `t` is at most `Y` |
| `sameApart_run` | Pair, `K` (`Kept` and `Sides` at `t`), `sink`, Open, `n ≥ 8`, `hu` (a time of rest for each) | PROVED here: the state is kept up to the first time at which the followers meet |
| `sameApart_ends` | Pair, Open, `n ≥ 8`, Low, Sizes, `sink`, `start` (`Kept` and `Sides` at `t` for every `u`), `firstEpochs` epochs from `t`, `hq`, `qg`, `qh` | PROVED here: the target of `q` at `t` is at most `Y` |
| `sameApart_merge` | Duo, `n ≥ 8`, `h`, `h'` (two residuals of the form `HomeNextWith` from one `s`) | PROVED here: they speak of one state |
| `sameApart_mono` | `hQ` (one condition implies the other), `hT : T ≤ T'`, `h` | PROVED here |
| `sameApart_others` | Duo, Team, `n ≥ 8`, `hβ : Base` | PROVED here |
| `sameApart_holds` | At, `hd : -7/2 ≤ d ≤ -13/4` | PROVED here, one state: `SameLast` |
| `sameApart_over_top` | At, `hd : -7/2 < d` | PROVED here, one state: not `SameApartTop` |
| `sameApart_exists` | Call, `d0 : -7/2 ≤ d`, Cut, Small | PROVED here: a run and a time `t` with `SameLastRun r d t` |
| `sameApart_rightRun`, `sameApart_leftRun`, `sameApart_to_last` | Call, Small; the last two also Cut | PROVED here, a finite run |
| `sameApart_zero` | Call | PROVED here, the start |
| `SameApartFloor`, `SameApartUnder`, `SameApartTop`, `SameApartLow`, `SameApartState`, `SameApartLeft`, `sameApartEpochs` | | DEFINED |
| From a state with `SameApartLow` the start is over in time | | OPEN |
| `NextState` in the second case without `NextLevel` (item 3) | | OPEN |
| `LeaderLeft` (item 4) | | OPEN |

The proofs of `sameApart_first`, `sameApart_ends`, `sameApart_over_or_floor` and the finite run repeat the steps of tasks 8008, 7909 and 8030, since the statements there do not give the time at which the followers meet, the rest `s₀`, or a cut move.
No search and no simulation was made for this file; everything is a proof.

## Not covered here

* **`SameApartLow`**: neither that the start is over from it in time, nor an admitted run that reaches it.
* **`NextState` in the second case** (`a` is not the colour of `g`) without `NextLevel` (item 3).
* **`LeaderLeft`** (item 4).
* **`HomeRayLeft`**: the states with `NextLevel` go there or are over in time; `CallRayLeft` and the later forms are of other tasks.  So it is not proved that the whole first case is over.
* Two colours only (`κ ≤ 2`) at C1; `Bunch`; the floor for the exception of `Floors` (task 7909).
* Whether `SameLast` without `NextLevel` is reached with `v < 0`, or with a follower `h` that is not at rest.
* The runs for other teams: `n ≥ 10`, other colourings or starts, more than three colours, `δ > 1/50`.  `over_or_sameApart` is for `n = 8` only.
* Two or more wearers outside `HomeLed`; colours that are not `Graded`; starts that are not `RestRooted`.
* An admitted run that is never over: none is given and none is claimed.
* Odd teams, `n = 4` and `n = 6`, and what happens after the start is over.
* The printed program.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals of the leaders on p. 188), of which this is a revision.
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

namespace SevenLastManyEightSameApart

/-! ## 1. One half in numbers: a sharper floor for the pending targets -/

section numbers

open SevenLastHomeInside (Cal Flow)
open SevenLastManyStates (same_point)
open SevenLastHueLast (spots)
open SevenLastManyEightHomeState (under_call)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t : ℕ}

/-- **The floor for the target of a pending follower `q`**, without the `2/3` of `pending_floor`: at most `M + 1/2` under the level for which the nearest follower `ν` is on its row at `t`.  If `q` is `ν` itself, another follower is pending.
Then the call of `ν` is after the first call beside `ν`, and the leader is at a true signal point or in the disc; or it is before it, and the third follower would be on the rows of two levels less than `1` apart. -/
theorem sameApart_floor (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (st : s₀ ≤ t) (hq : q ∈ H) (old : z t q < y t q)
    (h : q ≠ ν ∨ ∃ f ∈ H, f ≠ ν ∧ z t f < y t f) : y t ν + ρ ν ≤ z t q + (M + 1 / 2) := by
  obtain ⟨x, h0, h1, hc, h4⟩ := F.last hq st le_rfl old
  obtain ⟨Y, k, k1, k2, e1, e2, oth, near, yq, zq⟩ := id hc
  have kM : (k : ℝ) ≤ M := by exact_mod_cast k2
  have fν := F.anti F.mem h0 h1.le le_rfl
  by_cases qν : q = ν
  swap
  · have := near ν F.mem (F.min q hq qν)
    linarith
  obtain ⟨f, hf, fν', oldf⟩ := h.resolve_left fun h => h qν
  subst qν
  suffices y t q + ρ q ≤ Y by linarith
  have rq := (F.sg.nums hq).2.2.2
  -- the first call of a follower beside `q`
  have hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ q ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) := by
    obtain ⟨x₁, i0, i1, hc₁, i4⟩ := F.last hf st le_rfl oldf
    exact ⟨x₁, i0, i1, f, hf, fν', by rw [i4 (x₁ + 1) (by omega) (by omega)]; exact hc₁⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ q → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1', k2', e1', e2', oth₀, near₀, -, -⟩ := id hc₀
  have rest : ∀ g ∈ H, g ≠ q → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  have yν := near₀ q hq (F.min f₀ hf₀ f0ν)
  by_contra hlt
  have hlt := not_le.1 hlt
  rcases Nat.lt_or_ge x x₀ with hx | hx
  · -- the third follower `j` is at one height at `x` and at `x₀`
    have L1 : Y < L₀ := by linarith [F.anti hq x0 x1.le le_rfl]
    obtain ⟨j, hj, jq, jf⟩ := three f₀ hf₀ f0ν
    have ej : y x j = y x₀ j := (rest j hj jq x h0 hx.le).trans (rest j hj jq x₀ x0 le_rfl).symm
    have ys : ∀ j ∈ H, y x j ≤ Y := fun j hj => by
      by_cases hjq : j = q
      · rw [hjq]; exact yq
      · have := (F.sg.nums hj).2.2.2
        rcases oth j hj hjq with h | h <;> linarith
    have S0 := (F.sg.pos q hq k k1 k2).2.1
    have S1 := F.sg.third hf₀ k1' k2'
    have up : L₀ ≤ Y + 2 / 3 := by
      rcases under_call F h0 (by linarith) ys hx.le x1.le with ⟨h7, -⟩ | ⟨X', h7, h8, -⟩
      · linarith
      · linarith [h8 q hq]
    have rj := (F.sg.nums hj).2.2.2
    rcases oth j hj jq with h5 | h5 <;> rcases oth₀ j hj jf with h6 | h6 <;> linarith
  · have sp := (spots F three nn hf₀ f0ν x0 x1 hc₀ rest k1' k2' e1' e2' oth₀ yν x hx h1.le).1
    rw [e1, e2] at sp
    obtain ⟨c0, c1, c2⟩ := F.sg.pos q hq k k1 k2
    rcases sp with ⟨h, h5, h6, -, h8⟩ | ⟨g, hg, h5, h6⟩ | ⟨h5, -⟩
    · nlinarith
    · rw [(F.sg.own g hg).1] at h5
      obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hq hg k1 k2 (F.sg.rk1 g hg) (F.sg.rkM g hg) h5
      rw [(F.sg.own q hq).2] at h6
      linarith
    · rw [e1'] at h5
      exact f0ν (same_point F.fan F.sg hq hf₀ k1 k2 k1' k2' h5).1.symm

end numbers

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)
open SevenRowGroups (ne_zero)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo Snd)
open SevenOver (HomeX offs_self)
open SevenLoosePending (team_le)
open SevenLastManyEightLook (Sides mix_ge mix_le)
open SevenLastManyEightCast (IsFol)
open SevenLastAloneAfter (darkEpochs)
open SevenLastManyEightTwoWear (HomeLed HomeState same three_in apart in_half)
open SevenLastManyEightHomeNext (HomeNextWith HomeNextLeft NextState NextLevel HomeRayLeft homeNext_level)
open SevenLastManyEightHomeState (Floors half_floor)
open SevenLastManyEightHomeFirst (px py px_eq py_eq Falls Lost Band Hangs Keep Outcome HomeFirstLeft firstEpochs homeFirstEpochs rank_pos own_of_close track_dark)
open SevenLastManyEightHomeNext (homeNextEpochs)
open SevenLastManyEightHomeSame
open SevenLastManyEightSameMeets

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β β' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g k f h p p' i j q ν : Fin w.1.n} {a : Fin w.1.m} {s₀ s t τ T T' N J : ℕ} {H X Y L v : ℝ}

/-! ## 2. The floor in the first case of `HomeState` -/

/-- One half at `t`, any level `X`: `half_floor` of task 7909 without the `2/3`. -/
theorem sameApart_half (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (st : s₀ ≤ t)
    (sink : SevenLoosePending.AllSink r α c t) (X : ℝ) (hq : q ∈ halfOf (plc r α c t) β) (old : tgt r α c t q ≠ plc r α c t q)
    (h : q ≠ ν ∨ ∃ f ∈ halfOf (plc r α c t) β, f ≠ ν ∧ tgt r α c t f ≠ plc r α c t f) :
    X + gap w.1.col (plc r α c t) X ν ≤ (tgt r α c t q).2 + ((palette w.1.col).card + 1 / 2) := by
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) β → q ∈ halfOf (plc r α c s₀) β := fun {q} => by rw [same_half tm₀ tm, mem_half]; exact id
  have lo : ∀ {q}, q ∈ halfOf (plc r α c t) β → tgt r α c t q ≠ plc r α c t q → (tgt r α c t q).2 < (plc r α c t q).2 := fun {q} hq old => by
    have hi := SevenLooseHalt.inner_of tm (mem_half.1 hq).1
    exact lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  have h1 : (plc r α c t ν).2 + below w.1.col ν ≤ (tgt r α c t q).2 + ((palette w.1.col).card + 1 / 2) :=
    sameApart_floor S.flow S.three S.nn st (hh hq) (lo hq old) (h.imp_right fun ⟨f, hf, h2, h3⟩ => ⟨f, hh hf, h2, lo hf h3⟩)
  have h2 : gap w.1.col (plc r α c t) X ν = (plc r α c t ν).2 - (X - below w.1.col ν) := rfl
  rw [h2]; linarith

/-- Two others of a half beside a robot `q`. -/
theorem sameApart_others (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (n8 : 8 ≤ w.1.n) (hβ : Base w.1.n β) (q : Fin w.1.n) :
    ∃ i j, (i ∈ halfOf (plc r α c t) β ∧ j ∈ halfOf (plc r α c t) β) ∧ i ≠ j ∧ i ≠ q ∧ j ≠ q := by
  obtain ⟨f₁, f₂, f₃, ⟨h1, h2, h3⟩, d1, d2⟩ := three_in D tm n8 hβ
  have e12 : f₁ ≠ f₂ := fun h => by rw [h] at d1; exact lt_irrefl _ d1
  have e23 : f₂ ≠ f₃ := fun h => by rw [h] at d2; exact lt_irrefl _ d2
  have e13 : f₁ ≠ f₃ := fun h => by rw [h] at d1; exact lt_asymm d1 d2
  by_cases a1 : f₁ = q
  · exact ⟨f₂, f₃, ⟨h2, h3⟩, e23, fun h => e12 (a1.trans h.symm), fun h => e13 (a1.trans h.symm)⟩
  by_cases a2 : f₂ = q
  · exact ⟨f₁, f₃, ⟨h1, h3⟩, e13, a1, fun h => e23 (a2.trans h.symm)⟩
  · exact ⟨f₁, f₂, ⟨h1, h2⟩, e12, a1, a2⟩

/-- **The sharper floor**, `κ` the number of colours: in the half of `g` a pending target is at most `κ + 1/2` under `X`; in the other half it is at most this much under the level for which its nearest follower `ν` is on its row. -/
def SameApartFloor (r : SepERun (axesAt δ) program w.1 w.junk) (α c β β' : ℝ) (g : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  (∀ q ∈ halfOf (plc r α c t) β, q ≠ g → tgt r α c t q ≠ plc r α c t q → X - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t q).2) ∧
    ∃ ν ∈ halfOf (plc r α c t) β', (∀ k ∈ halfOf (plc r α c t) β', k ≠ ν → far (plc r α c t) β' ν < far (plc r α c t) β' k) ∧
      ∀ q ∈ halfOf (plc r α c t) β', tgt r α c t q ≠ plc r α c t q → X + gap w.1.col (plc r α c t) X ν - ((palette w.1.col).card + 1 / 2) ≤ (tgt r α c t q).2

/-- **The sharper floor holds in the first case** at the first last step after a rest. -/
theorem sameApart_floors (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (S : HomeState r α c b b' p p' g a X t) (ag : a = w.1.col g) : SameApartFloor r α c b b' g X t := by
  have D := O.duo
  obtain ⟨ν', S₂⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S₁⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := team_le D ((JK t st le_rfl).1.all D)
  obtain ⟨n1, -, -⟩ := half_floor D S₁ tm₀ tm st sink X
  obtain ⟨n2, m2, -⟩ := half_floor D S₂ tm₀ tm st sink X
  obtain ⟨-, yg, -, f, hf, -, -, all⟩ := S.cases.resolve_right fun h => h.1 ag
  refine ⟨fun q hq qg old => ?_, ν', n2, m2, fun q hq old => ?_⟩
  · have g0 : gap w.1.col (plc r α c t) X ν = 0 := by
      unfold gap
      by_cases νg : ν = g
      · rw [νg, yg, sub_self]
      · rw [S.rows ν n1 νg, sub_self]
    have h1 := sameApart_half D S₁ tm₀ tm st sink X hq old (by
      by_cases qν : q = ν
      swap
      · exact .inl qν
      right
      obtain ⟨i, j, ⟨hi, hj⟩, ij, iq, jq⟩ := sameApart_others D tm n8 (D.lead t).1 q
      by_cases ig : i = g
      · exact ⟨j, hj, fun h => jq (h.trans qν.symm), all j (fun h => ij (ig.trans h.symm)) (apart D tm hj hf) (mem_half.1 hj).1⟩
      · exact ⟨i, hi, fun h => iq (h.trans qν.symm), all i ig (apart D tm hi hf) (mem_half.1 hi).1⟩)
    rw [g0] at h1; linarith
  · have ng : ∀ {q}, q ∈ halfOf (plc r α c t) b' → q ≠ g := fun h h' => apart D tm S.half h h'.symm
    have h1 := sameApart_half D S₂ tm₀ tm st sink X hq old (by
      by_cases qν : q = ν'
      swap
      · exact .inl qν
      right
      obtain ⟨i, j, ⟨hi, hj⟩, ij, iq, jq⟩ := sameApart_others D tm n8 (D.lead' t).1 q
      by_cases hif : i = f
      · exact ⟨j, hj, fun h => jq (h.trans qν.symm), all j (ng hj) (fun h => ij (hif.trans h.symm)) (mem_half.1 hj).1⟩
      · exact ⟨i, hi, fun h => iq (h.trans qν.symm), all i (ng hi) hif (mem_half.1 hi).1⟩)
    linarith

/-! ## 3. Who leaves its way was not over the row of `a` -/

/-- **Who left its way had its target of time `t` at most on the row of the colour of `g`** for the level `X`. -/
def SameApartUnder (r : SepERun (axesAt δ) program w.1 w.junk) (α c X : ℝ) (g h : Fin w.1.n) (t τ : ℕ) : Prop :=
  ∀ q, IsFol r α c q → q ≠ g → q ≠ h → Way r α c X t q τ ∨ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) (w.1.col g))

/-- **One event keeps this.**  A follower of another colour leaves its way only when it reads the colour of the leaders.  If it were over the row of this colour, it would be the closest one of this colour to the base of the other half; but `g` or `h` is closer. -/
theorem sameApart_under {o : Option (Fin w.1.n)} {L' : ℝ} (P : SamePair r α c b b' l l' g h) (D : Duo r α c e b b' l l') (L0 : L' ≤ 0) (U : SameApartUnder r α c X g h t τ)
    (E : (L' = L ∧ ∀ q, IsFol r α c q → SevenLastManyEightHomeFirst.Quiet r α c X q τ) ∨ ∃ i a, IsFol r α c i ∧ (Views w.1.col (plc r α c τ) i a (X + L') ∧ Team (plc r α c τ) w.1.col e) ∧ SevenLastManyEightHomeFirst.Reading r α c X g h o L L' i a τ ∧
        (Outcome r α c X g h L' i a τ ∧ (a ≠ w.1.col l → py r α c X i (τ + 1) = px r α c X i τ)) ∧ ∀ q, IsFol r α c q → q ≠ i → SevenLastManyEightHomeFirst.Quiet r α c X q τ) : SameApartUnder r α c X g h t (τ + 1) := by
  intro q h1 h2 h3
  rcases U q h1 h2 h3 with W | lt
  swap
  · exact .inr lt
  rcases E with ⟨-, Q⟩ | ⟨i, a, hi, ⟨V, tm⟩, -, ⟨Z, hold⟩, Q⟩
  · exact .inl (way_next (Q q h1) W)
  by_cases qi : q = i
  swap
  · exact .inl (way_next (Q q h1 qi) W)
  subst qi
  obtain ⟨s1, s2⟩ := Z.still
  by_cases ha : a = w.1.col q
  · obtain ⟨h4, h5⟩ := (Z.own ha).2 h2 h3
    exact .inl ⟨by rw [h5, ← h4, ← s1, W.1], by rw [s2]; exact W.2.1, by rw [s2]; exact W.2.2⟩
  by_cases hl : a = w.1.col l
  swap
  · exact .inl ⟨by rw [hold hl, ← s1, W.1], by rw [s2]; exact W.2.1, by rw [s2]; exact W.2.2⟩
  refine .inr ?_
  have cg : w.1.col g = a := P.hue.1.trans hl.symm
  have ch : w.1.col h = a := (P.hue.2.trans P.one.symm).trans hl.symm
  have low : (plc r α c τ q).2 ≤ row (X + L') (rk (palette w.1.col) a) := by
    by_contra hlt
    have h6 : 0 < (plc r α c τ q).2 - row (X + L') (rk (palette w.1.col) a) := sub_pos.2 (not_le.1 hlt)
    obtain ⟨β, p, hp, -, tw, near⟩ := V.own.2 h6.ne'
    have no : ¬ Own β (plc r α c τ q).1 := by
      rcases tw with h | h
      · exact absurd h.1 h6.not_gt
      · exact h.2
    rcases D.third hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact no (own_of_close D.symm tm P.fol.1 (by rw [D.column τ P.fol.1]; exact P.own.1) (near g h2.symm (D.inner τ P.fol.1).foll cg))
    · exact no (own_of_close D tm P.fol.2 (by rw [D.column τ P.fol.2]; exact P.own.2) (near h h3.symm (D.inner τ P.fol.2).foll ch))
  have h4 := W.2.1
  rw [px_eq, py_eq] at h4
  rw [cg]
  unfold row at low ⊢
  linarith

/-- **When the followers meet**, all others have their targets of time `t` at most on the row of the colour of `g`. -/
theorem sameApart_meets {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (K : Keep r α c b' l' g h X u o L τ) (A : Trace r α c X g h t L τ) (U : SameApartUnder r α c X g h t τ) (M : Meet r α c τ) (fg : IsFol r α c g)
    (hq : IsFol r α c q) (qg : q ≠ g) (qh : q ≠ h) : (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) (w.1.col g)) := by
  rcases U q hq qg qh with W | lt
  swap
  · exact lt
  obtain ⟨Z, ⟨k, hk, ek⟩, all⟩ := M
  obtain ⟨⟨t1, t2, -⟩, -⟩ := A
  have hg : L - 1 / 4 ≤ px r α c X g τ ∧ px r α c X g τ ≤ L + 1 / 4 := by
    obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.hang
    exact ⟨by linarith, by linarith⟩
  have top : px r α c X k τ ≤ L + 1 / 4 := by
    by_cases q1 : k = g
    · rw [q1]; exact hg.2
    by_cases q2 : k = h
    · rw [q2]
      rcases ho : o with _ | f
      · obtain ⟨M, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := K.both ho
        linarith
      · obtain ⟨-, L0, -, h5⟩ := K.alone f ho
        rcases h5 with h5 | h5 | h5
        · linarith [h5.2.1]
        · linarith [h5.1]
        · linarith [h5.1.2]
    · rcases K.rest k hk q1 q2 with h4 | h4
      · linarith [h4.2.1]
      · linarith [h4.1]
  have h1 := W.2.1
  rw [px_eq, py_eq] at h1
  rw [px_eq] at hg t2 top
  have rk1 := rank_pos k
  have rkq := rank_pos q
  have hZ : (plc r α c τ q).2 ≤ Z := by rcases all q hq with h | h <;> linarith
  unfold row
  rcases all g fg with h2 | h2 <;> linarith

/-- **The state from `t` on, up to the first time at which the followers meet.** -/
theorem sameApart_run {u : Fin w.1.n → ℕ} {o : Option (Fin w.1.n)} (P : SamePair r α c b b' l l' g h) (K : Kept r α c b' l' g h X u o t t ∧ Sides r α c b b' l l' t) (sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t)
    (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hu : ∀ q, py r α c X q (u q) = px r α c X q (u q)) :
    ∀ τ, t ≤ τ → τ ≤ T → (∀ σ, t ≤ σ → σ < τ → ¬ Meet r α c σ) → (Kept r α c b' l' g h X u o t τ ∧ Sides r α c b b' l l' τ) ∧ SameApartUnder r α c X g h t τ := by
  have D := O.duo
  intro τ h1
  induction τ, h1 using Nat.le_induction with
  | base => exact fun _ _ => ⟨K, fun q h1 h2 _ => .inl ⟨rfl, sink q h1 h2, le_rfl⟩⟩
  | succ τ h1 ih =>
    intro h2 calm
    obtain ⟨⟨⟨L, K, A, B⟩, S⟩, U⟩ := ih (by omega) fun σ a1 a2 => calm σ a1 (by omega)
    obtain ⟨L', K', A', E⟩ := P.next K A O n8 (by omega) S hu
    have B' := P.trace D B E
    exact ⟨⟨⟨L', K', A', B'⟩, P.sides (calm τ h1 (by omega)) O n8 (by omega) S⟩, sameApart_under P D B'.top.1 U E⟩

/-- **From the state `Kept` the followers meet in time**, and then the others had their targets at most on the row of the colour of `g`.  The first part is `sameMeets_ends` of task 8008, with a time at which they meet. -/
theorem sameApart_ends {o : Option (Fin w.1.n)} (P : SamePair r α c b b' l l' g h) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n)
    (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t)
    (start : ∀ u : Fin w.1.n → ℕ, (∀ q, t ≤ u q ∧ py r α c X q (u q) = px r α c X q (u q)) → Kept r α c b' l' g h X u o t t ∧ Sides r α c b b' l l' t)
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) (hq : IsFol r α c q) (qg : q ≠ g) (qh : q ≠ h) : (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) (w.1.col g)) := by
  have D := O.duo
  have looks : ∀ {s s'}, r.Epoch s s' → ∀ q, ∃ v, s ≤ v ∧ v < s' ∧ py r α c X q v = px r α c X q v := fun E q => by
    obtain ⟨v, v1, v2, -, v3, v4⟩ := SevenLooseCut.next_look D E q
    exact ⟨v, v1, v2, by rw [px_eq, py_eq, v3, v4]⟩
  obtain ⟨m, ⟨m', E₁, m1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨s, ⟨s', E₂, s1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨T', hD, hE⟩ := epochs_add _ hE
  have m1 : m' ≤ m := m1
  have s1 : s' ≤ s := s1
  have sT := epochs_le hD
  have TT := epochs_le hE
  choose u u1 u2 u3 using looks E₁
  have both := sameApart_run P (start u fun q => ⟨u1 q, u3 q⟩) sink O n8 u3
  by_cases calm : ∀ τ, t ≤ τ → τ ≤ T → ¬ Meet r α c τ
  swap
  · -- the first time at which they meet
    have hex : ∃ τ, t ≤ τ ∧ τ ≤ T ∧ Meet r α c τ := by push Not at calm; exact calm
    obtain ⟨a1, a2, a3⟩ := Nat.find_spec hex
    obtain ⟨⟨⟨L, K, -, A⟩, -⟩, U⟩ := both _ a1 a2 fun σ b1 b2 b3 => Nat.find_min hex b2 ⟨b1, by omega, b3⟩
    exact sameApart_meets K A U a3 P.fol.1 hq qg qh
  exfalso
  have both : ∀ τ, t ≤ τ → τ ≤ T → Kept r α c b' l' g h X u o t τ ∧ Sides r α c b b' l l' τ := fun τ a1 a2 => (both τ a1 a2 fun σ b1 b2 => calm σ b1 (by omega)).1
  obtain ⟨v, v1, v2, v3⟩ := looks E₂ g
  obtain ⟨v', v1', v2', v3'⟩ := looks E₂ h
  have hu : ∀ q, t ≤ u q ∧ u q ≤ m := fun q => ⟨u1 q, by have := u2 q; omega⟩
  have tm := (hu g).1.trans (hu g).2
  have run : ∀ τ, t ≤ τ → τ ≤ T → SevenLastManyEightHomeFirst.Track r α c b b' l l' g h X u o τ := fun τ a1 a2 => Kept.track (both τ a1 a2)
  have O' : Opn r α c e b b' l l' T' := ⟨D, O.frame, fun x hx => O.opn x (hx.trans TT)⟩
  obtain ⟨k, y, k1, k2, k3⟩ := SamePair.low (s := s) (T := T') (fun τ a1 a2 => run τ a1 (a2.trans TT)) P O' n8 (fun q => ⟨(hu q).1, (hu q).2.trans (by omega)⟩) (by omega) sT
  have nohome : ∀ τ, s ≤ τ → τ ≤ T' → ¬ ∃ H, HomeX (plc r α c τ) H := fun τ a1 a2 => calm_home (calm τ (by omega) (by omega)) P D
  have see : ∃ T₁, (s ≤ T₁ ∧ T₁ ≤ T') ∧ Snd w.1.col (plc r α c T₁) l := by
    by_contra hno
    push Not at hno
    exact track_dark O'.symm hH.symm hN hJ nohome (fun τ a1 a2 => hno τ ⟨a1, a2⟩) k1 k2 k3 hD
  have see' : ∃ T₂, (s ≤ T₂ ∧ T₂ ≤ T') ∧ Snd w.1.col (plc r α c T₂) l' := by
    by_contra hno
    push Not at hno
    exact track_dark O' hH hN hJ nohome (fun τ a1 a2 => hno τ ⟨a1, a2⟩) k1 k2 k3 hD
  obtain ⟨T₁, ⟨a1, a2⟩, a3⟩ := see
  obtain ⟨T₂, ⟨b1, b2⟩, b3⟩ := see'
  exact SamePair.both (s := max T₁ T₂) run calm P O n8 hH hN hJ hu ⟨⟨v1, by omega⟩, v3⟩ ⟨⟨v1', by omega⟩, v3'⟩ (le_max_left _ _) (le_max_right _ _) (by omega) a3 b3 (epochs_earlier (max_le a2 b2) hE)

/-- **The targets of the other colours are at most on the row of `a`**: the condition that an open run gives, on one state. -/
def SameApartTop (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → w.1.col q ≠ a → (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a)

/-- **The first case, leaders of one colour: the start is over in time, or no target of another colour is over the row of `a` at `t`.**  The state at `t` is set up as in `sameMeets_first` of task 8008. -/
theorem sameApart_first (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (call : SevenLooseCut.Called r α c t g) (S : HomeState r α c b b' l l' g a X t) (ag : a = w.1.col g) (one : w.1.col l = w.1.col l')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) t T) : SameApartTop r α c g a X t := by
  intro q₀ q₀g hq₀ cq₀
  have D := O.duo
  have tm := team_le D fun β p hp => by rw [(home β p hp).1, offs_self]
  have fo : ∀ {q}, IsFol r α c q → Foll w.1.n (plc r α c t q).1 := fun hq => (D.inner t hq).foll
  have fi : ∀ {q}, Foll w.1.n (plc r α c t q).1 → IsFol r α c q := fun hq => D.inner 0 (SevenLooseHalt.inner_of tm hq)
  obtain ⟨-, yg, -, f, hf, cf, rf, pend⟩ := S.cases.resolve_right fun h => h.1 ag
  have cg : w.1.col g = w.1.col l := ag.symm.trans S.led
  have hg : IsFol r α c g := fi (mem_half.1 S.half).1
  have ff : IsFol r α c f := fi (mem_half.1 hf).1
  -- the closest follower of the colour of `l'` to `b'`
  obtain ⟨h, hh, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun q => IsFol r α c q ∧ w.1.col q = w.1.col l') (fun q => |(plc r α c 0 q).1 - b'|) ⟨f, by simp [ff, cf]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh hmin
  have oh : Own b' (plc r α c t h).1 := by
    refine own_of_close D tm ff (mem_half.1 hf).2 ?_
    rw [D.column t hh.1, D.column t ff]; exact hmin f ⟨ff, cf⟩
  have P : SamePair r α c b b' l l' g h := by
    refine ⟨one, apart D tm S.half (mem_half.2 ⟨fo hh.1, oh⟩), ⟨hg, hh.1⟩, ⟨cg, hh.2⟩, ⟨by rw [← D.column t hg]; exact (mem_half.1 S.half).2, ?_⟩, fun k hk ck => ?_, fun k hk ck => hmin k ⟨hk, ck⟩⟩
    · rw [← D.column t hh.1]; exact oh
    · by_cases kg : k = g
      · rw [kg]
      · have := S.closest k kg (fo hk) (ck.trans S.led.symm)
        unfold far at this
        rwa [D.column t hg, D.column t hk] at this
  have hg' : h ≠ g := P.apart.symm
  have xg : px r α c X g t = 0 := by unfold px gap; rw [yg, sub_self]
  have rest : ∀ {q}, tgt r α c t q = plc r α c t q → py r α c X q t = px r α c X q t := fun h => by rw [px_eq, py_eq, h]
  -- the places of the others
  have places : ∀ q, IsFol r α c q → q ≠ g → px r α c X q t = 0 ∨ ((-(1 / 4) ≤ px r α c X q t ∧ px r α c X q t < 0) ∧ q = h) := fun q hq qg => by
    unfold px gap
    rcases in_half D (fo hq) with h1 | h1
    · exact .inl (by rw [S.rows q h1 qg, sub_self])
    · rcases S.rows' q h1 with h2 | ⟨h2, h3, h4⟩
      · exact .inl (by rw [h2, sub_self])
      · exact .inr ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, P.symm.eq D.symm tm hq h3 (h4 h hg' (fo hh.1) hh.2)⟩
  have falls : ∀ {u : Fin w.1.n → ℕ}, (∀ q, t ≤ u q ∧ py r α c X q (u q) = px r α c X q (u q)) → ∀ q, IsFol r α c q → q ≠ g → Falls r α c X u 0 q t := fun {u} hu q hq qg => by
    refine ⟨?_, ?_, fun h1 => ?_⟩
    · by_cases h1 : tgt r α c t q = plc r α c t q
      · exact (rest h1).le
      · have := S.olds q qg (fo hq) h1
        rw [px_eq, py_eq]; linarith
    · rcases places q hq qg with h1 | h1
      · exact h1.le
      · exact h1.1.2.le
    · have := (hu q).2
      rwa [le_antisymm h1 (hu q).1] at this
  have sink : ∀ q, IsFol r α c q → q ≠ g → py r α c X q t ≤ px r α c X q t := fun q hq qg => by
    by_cases h1 : tgt r α c t q = plc r α c t q
    · exact (rest h1).le
    · have := S.olds q qg (fo hq) h1
      rw [px_eq, py_eq]; linarith
  have o1 : offs b (plc r α c t l).1 = 0 ∧ offs b (tgt r α c t l).1 = 0 := by
    rw [(home b l (D.lead t)).1, (home b l (D.lead t)).2]; exact ⟨offs_self b, offs_self b⟩
  have o2 : offs b' (plc r α c t l').1 = 0 ∧ offs b' (tgt r α c t l').1 = 0 := by
    rw [(home b' l' (D.lead' t)).1, (home b' l' (D.lead' t)).2]; exact ⟨offs_self b', offs_self b'⟩
  have hang : Hangs r α c X 0 g t := ⟨0, ⟨le_rfl, by norm_num⟩, by unfold Band; rw [rest (D.look call.2.1).1, xg]; norm_num⟩
  rw [ag]
  refine sameApart_ends P (o := if f = h then none else some f) O n8 hH hN hJ sink (fun u hu => ⟨⟨0, ⟨hang, fun q h1 h2 _ => .inl (falls hu q h1 h2), fun ho => ?_, fun f' ho => ?_⟩, ⟨fun q h1 h2 h3 h4 => .inl ?_, fun _ => ⟨g, fun q h1 h2 h3 _ h4 => ?_⟩⟩,
    ⟨⟨le_rfl, xg.le, by rw [rest (D.look call.2.1).1, xg]⟩, g, fun q h1 h2 _ => .inl ⟨rfl, (falls hu q h1 h2).1, le_rfl⟩⟩⟩, ⟨o1.1.ge, o1.2.ge⟩, o2.1.ge, o2.2.ge⟩) hE (D.inner 0 hq₀) q₀g (fun h0 => cq₀ (by rw [h0, ag]; exact hh.2.trans (one.symm.trans cg.symm)))
  · have fh : f = h := by by_contra h1; simp [h1] at ho
    refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
    unfold Band
    rw [rest (fh ▸ rf)]
    rcases places h hh.1 hg' with h1 | h1
    · rw [h1]; norm_num
    · exact ⟨⟨by linarith [h1.1.1], h1.1.2.le⟩, by linarith [h1.1.1], h1.1.2.le⟩
  · by_cases fh : f = h
    · simp [fh] at ho
    · simp only [fh, ite_false, Option.some.injEq] at ho
      subst ho
      have fg : f ≠ g := fun e' => apart D tm S.half hf e'.symm
      have h1 := (places f ff fg).resolve_right fun h => fh h.2
      exact ⟨⟨ff, fh, cf, by rw [← D.column t ff]; exact (mem_half.1 hf).2⟩, rfl, ⟨h1, (rest rf).trans h1⟩, .inl (falls hu h hh.1 hg')⟩
  all_goals
    have h5 := le_antisymm h4 (hu q).1
    intro s h6 h7
    obtain rfl : s = t := by omega
    exact ⟨rfl, (falls hu q h1 h2).2.2 h4⟩

/-! ## 4. One state: `NextLevel`, or the nearest follower of the other half is under its row -/

/-- **What is left of the first case**, a condition on places and targets at one time; `Y` is the row of the colour `a`.  In the half of `p'` the nearest follower `h` has the colour `a`, rests, and is under `Y` by at most `1/4`.  All targets of others
but `g` are from the height of `h` to `Y`, those in the half of `g` are `Y`, and some target in the half of `p'`, of another colour, is under `Y`. -/
def SameApartLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  ∃ h ∈ halfOf (plc r α c t) (plc r α c t p').1, (∀ k ∈ halfOf (plc r α c t) (plc r α c t p').1, k ≠ h → far (plc r α c t) (plc r α c t p').1 h < far (plc r α c t) (plc r α c t p').1 k) ∧
    (w.1.col h = a ∧ tgt r α c t h = plc r α c t h) ∧ (row X (rk (palette w.1.col) a) - 1 / 4 ≤ (plc r α c t h).2 ∧ (plc r α c t h).2 < row X (rk (palette w.1.col) a)) ∧
    (∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → ((plc r α c t h).2 ≤ (tgt r α c t q).2 ∧ (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a)) ∧
      (q ∉ halfOf (plc r α c t) (plc r α c t p').1 → (tgt r α c t q).2 = row X (rk (palette w.1.col) a))) ∧
    ∃ q ∈ halfOf (plc r α c t) (plc r α c t p').1, w.1.col q ≠ a ∧ (tgt r α c t q).2 < row X (rk (palette w.1.col) a)

/-- **One state: the top and the sharper floor give `NextLevel`, or `SameApartLow`.** -/
theorem sameApart_of (D : Duo r α c e b b' l l') (tm : Team (plc r α c t) w.1.col e) (S : HomeState r α c b b' l l' g a X t) (one : w.1.col l = w.1.col l') (home : (plc r α c t l').1 = b')
    (c3 : 3 ≤ (palette w.1.col).card) (last : ∀ i, w.1.col i ≠ a → rk (palette w.1.col) (w.1.col i) < rk (palette w.1.col) a) (U : SameApartTop r α c g a X t) (G : SameApartFloor r α c b b' g X t) :
    NextLevel r α c l l' g a X t ∨ SameApartLow r α c l' g a X t := by
  obtain ⟨G1, ν, n2, m2, G2⟩ := G
  have cl' : w.1.col l' = a := one.symm.trans S.led.symm
  -- `a` is the last colour
  have hκ : (rk (palette w.1.col) a : ℝ) = (palette w.1.col).card := by
    obtain ⟨z, hz⟩ := sameMeets_top w g
    by_cases za : w.1.col z = a
    · rw [za] at hz; exact_mod_cast hz
    · have h1 := last z za
      have h2 : rk (palette w.1.col) a ≤ (palette w.1.col).card := rk_le _ _
      omega
  have eY : row X (rk (palette w.1.col) a) = X - ((palette w.1.col).card + 1 / 2) := by unfold row; rw [hκ]
  have rows : ∀ q, row X (rk (palette w.1.col) a) ≤ rowOf w.1.col X q := fun q => by
    have : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ _
    rw [eY]; unfold rowOf row; linarith
  have rowa : ∀ q, w.1.col q = a → rowOf w.1.col X q = row X (rk (palette w.1.col) a) := fun q h => by unfold rowOf; rw [h]
  have ng : ∀ {q}, q ∈ halfOf (plc r α c t) b' → q ≠ g := fun h h' => apart D tm S.half h h'.symm
  have g1 : gap w.1.col (plc r α c t) X ν = (plc r α c t ν).2 - rowOf w.1.col X ν := rfl
  have gν : gap w.1.col (plc r α c t) X ν ≤ 0 := by
    rw [g1]
    rcases S.rows' ν n2 with h | ⟨⟨-, h⟩, -⟩
    · rw [h, sub_self]
    · linarith
  -- a target is at most at the place
  have down : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → (tgt r α c t q).2 ≤ (plc r α c t q).2 := fun q qg hq => by
    by_cases old : tgt r α c t q = plc r α c t q
    · rw [old]
    · exact (S.olds q qg hq.foll old).le
  have under : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → (plc r α c t q).2 ≤ rowOf w.1.col X q := fun q qg hq => by
    rcases in_half D hq.foll with h | h
    · exact (S.rows q h qg).le
    · rcases S.rows' q h with h | h
      · exact h.le
      · exact h.1.2.le
  have top : ∀ q, q ≠ g → Inner w.1.n (plc r α c t q).1 → (tgt r α c t q).2 ≤ row X (rk (palette w.1.col) a) := fun q qg hq => by
    by_cases qa : w.1.col q = a
    · rw [← rowa q qa]; exact (down q qg hq).trans (under q qg hq)
    · exact U q qg hq qa
  -- the half of `g`
  have left : ∀ q ∈ halfOf (plc r α c t) b, q ≠ g → row X (rk (palette w.1.col) a) ≤ (tgt r α c t q).2 := fun q hq qg => by
    by_cases old : tgt r α c t q = plc r α c t q
    · rw [old, S.rows q hq qg]; exact rows q
    · rw [eY]; exact G1 q hq qg old
  -- the other half
  have gν' : -(1 / 4) ≤ gap w.1.col (plc r α c t) X ν := by
    rw [g1]
    rcases S.rows' ν n2 with h | ⟨⟨h, -⟩, -⟩
    · rw [h, sub_self]; norm_num
    · linarith
  have right : ∀ q ∈ halfOf (plc r α c t) b', w.1.col q ≠ a ∨ gap w.1.col (plc r α c t) X ν < 0 → row X (rk (palette w.1.col) a) + gap w.1.col (plc r α c t) X ν ≤ (tgt r α c t q).2 := fun q hq hc => by
    by_cases old : tgt r α c t q = plc r α c t q
    swap
    · have := G2 q hq old
      rw [eY]; linarith
    rw [old]
    by_cases qν : q = ν
    · rw [qν, g1]; linarith [rows ν]
    rcases S.rows' q hq with h | ⟨-, cq, h⟩
    · rw [h]; linarith [rows q]
    · have g2 := hc.resolve_left fun h => h (cq.trans cl')
      rw [g1] at g2
      have cν := ((S.rows' ν n2).resolve_left fun h => by rw [h, sub_self] at g2; exact lt_irrefl _ g2).2.1
      exact absurd (h ν (ng n2) (mem_half.1 n2).1 cν) (not_le.2 (m2 q hq qν))
  have right' : ∀ q ∈ halfOf (plc r α c t) b', w.1.col q = a → row X (rk (palette w.1.col) a) - 1 / 4 ≤ (tgt r α c t q).2 := fun q hq ca => by
    by_cases old : tgt r α c t q = plc r α c t q
    · rw [old, ← rowa q ca]
      rcases S.rows' q hq with h | h
      · rw [h]; linarith
      · exact h.1.1
    · have := G2 q hq old
      rw [eY]; linarith
  have level : (∀ q ∈ halfOf (plc r α c t) b', w.1.col q ≠ a → row X (rk (palette w.1.col) a) ≤ (tgt r α c t q).2) → NextLevel r α c l l' g a X t := fun hr => by
    refine ⟨c3, ⟨S.led.symm, cl'⟩, fun q hq => ⟨fun ca => ⟨last q ca, fun qg => le_antisymm (top q qg hq) ?_⟩, fun ca qg => ?_⟩⟩
    · rcases in_half D hq.foll with h | h
      exacts [left q h qg, hr q h ca]
    · rcases in_half D hq.foll with h | h
      · linarith [left q h qg]
      · exact right' q h ca
  rcases gν.eq_or_lt with g0 | g0
  · exact .inl (level fun q hq ca => by have := right q hq (.inl ca); rw [g0] at this; linarith)
  by_cases ex : ∃ q ∈ halfOf (plc r α c t) b', w.1.col q ≠ a ∧ (tgt r α c t q).2 < row X (rk (palette w.1.col) a)
  swap
  · push Not at ex
    exact .inl (level ex)
  right
  have g2 := g0
  rw [g1] at g2
  have cν : w.1.col ν = a := ((S.rows' ν n2).resolve_left fun h => by rw [h, sub_self] at g2; exact lt_irrefl _ g2).2.1.trans cl'
  have pν : (plc r α c t ν).2 = row X (rk (palette w.1.col) a) + gap w.1.col (plc r α c t) X ν := by rw [g1, rowa ν cν]; ring
  unfold SameApartLow
  rw [home]
  refine ⟨ν, n2, m2, ⟨cν, ?_⟩, ⟨by rw [pν]; linarith, by rw [pν]; linarith⟩, fun q qg hq => ⟨⟨?_, top q qg hq⟩, fun hn => ?_⟩, ex⟩
  · by_contra old
    have h1 := S.olds ν (ng n2) (mem_half.1 n2).1 old
    have h2 := right ν n2 (.inr g0)
    linarith
  · rcases in_half D hq.foll with h | h
    · linarith [left q h qg]
    · rw [pν]; exact right q h (.inr g0)
  · exact le_antisymm (top q qg hq) (left q ((in_half D hq.foll).resolve_right hn) qg)

/-! ## 5. The new residual -/

/-- **The first last step with its caller and reading is unique**: two residuals of this kind from one time `s` speak of one state. -/
theorem sameApart_merge {Q Q' : Fin w.1.n → Fin w.1.n → Fin w.1.n → Fin w.1.m → ℝ → ℕ → Prop} (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (h : HomeNextWith r α c b b' l l' Q s T) (h' : HomeNextWith r α c b b' l l' Q' s T') :
    HomeNextWith r α c b b' l l' (fun p p' g a X t => Q p p' g a X t ∧ Q' p p' g a X t) s T := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  obtain ⟨t', h1', -, h3', h4', -, g', a', X', h6', -, -, h9'⟩ := h'
  obtain rfl : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    exacts [absurd h3 (h4' t h1 h), h, absurd h3' (h4 t' h1' h)]
  obtain rfl : g = g' := by
    have := h6.2.1.1.symm.trans h6'.2.1.1
    injection this
  have tm := team_le D fun β p hp => by rw [(h5 β p hp).1, offs_self]
  have one : ∀ {β β' p p'}, Base w.1.n β → HomeState r α c β β' p p' g a X t → HomeState r α c β β' p p' g a' X' t → a = a' ∧ X = X' := fun {β β' p p'} hβ S S' => by
    refine ⟨S.led.trans S'.led.symm, ?_⟩
    obtain ⟨i, j, ⟨hi, -⟩, -, ig, -⟩ := sameApart_others D tm n8 hβ g
    have h1 := (S.rows i hi ig).symm.trans (S'.rows i hi ig)
    unfold rowOf row at h1
    linarith
  refine ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, ?_⟩
  rcases h9 with ⟨S, F, q⟩ | ⟨S, F, q⟩ <;> rcases h9' with ⟨S', -, q'⟩ | ⟨S', -, q'⟩
  · obtain ⟨rfl, rfl⟩ := one (D.lead t).1 S S'
    exact .inl ⟨S, F, q, q'⟩
  · exact absurd rfl (apart D tm S.half S'.half)
  · exact absurd rfl (apart D tm S'.half S.half)
  · obtain ⟨rfl, rfl⟩ := one (D.lead' t).1 S S'
    exact .inr ⟨S, F, q, q'⟩

/-- **The condition of the new residual**: the one of task 8008, not `NextLevel`, and in the first case `SameApartLow`. -/
def SameApartState (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (p p' g : Fin w.1.n) (a : Fin w.1.m) (X : ℝ) (t : ℕ) : Prop :=
  LastState r α c p p' g a X t ∧ ¬ NextLevel r α c p p' g a X t ∧ (a = w.1.col g → SameApartLow r α c p' g a X t)

/-- **What is left of `SameMeetsLeft`** with three colours or more. -/
def SameApartLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop := HomeNextWith r α c b b' l l' (SameApartState r α c) s T

/-- A residual with a weaker condition. -/
theorem sameApart_mono {Q Q' : Fin w.1.n → Fin w.1.n → Fin w.1.n → Fin w.1.m → ℝ → ℕ → Prop} (hQ : ∀ p p' g a X t, Q p p' g a X t → Q' p p' g a X t) (hT : T ≤ T') (h : HomeNextWith r α c b b' l l' Q s T) :
    HomeNextWith r α c b b' l l' Q' s T' := by
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  exact ⟨t, h1, h2.trans hT, h3, h4, h5, g, a, X, h6, h7, h8, h9.imp (fun h => ⟨h.1, h.2.1, hQ _ _ _ _ _ _ h.2.2⟩) fun h => ⟨h.1, h.2.1, hQ _ _ _ _ _ _ h.2.2⟩⟩

/-- **Containment**: the new residual implies the one of task 8008. -/
theorem SameApartLeft.old (h : SameApartLeft r α c b b' l l' s T) : SameMeetsLeft r α c b b' l l' s T := sameApart_mono (fun _ _ _ _ _ _ h => h.1) le_rfl h

/-- **The targets of the other colours are at most on the row of `a`, or the start is over in time**, for the states of `HomeFirstLeft` of task 7947. -/
theorem sameApart_top (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (h : HomeFirstLeft r α c b b' l l' s T') (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1)) T' T) :
    (∃ u ≤ T, Over r α c u) ∨ HomeNextWith r α c b b' l l' (fun _ _ g a X t => a = w.1.col g → SameApartTop r α c g a X t) s T' := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, by push Not at hO; exact hO⟩
  have one := h.one_colour
  obtain ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, h9⟩ := h
  have hE := epochs_earlier h2 hE
  refine .inr ⟨t, h1, h2, h3, h4, h5, g, a, X, h6, h7, h8, ?_⟩
  rcases h9 with ⟨S, F, -⟩ | ⟨S, F, -⟩
  · exact .inl ⟨S, F, fun ag => sameApart_first O n8 hH hN hJ h5 h6 S ag one hE⟩
  · exact .inr ⟨S, F, fun ag => sameApart_first O.symm n8 hH.symm hN hJ h5 h6 S ag one.symm hE⟩

/-- **From a rest, eight robots, the class `HomeLed`**: the start is over in time, or `LeaderLeft`, or the first last step at C1 has the sharper floor in the first case.  This is `over_or_floors` of task 7909 with `SameApartFloor`. -/
theorem sameApart_over_or_floor (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ HomeNextWith r α c b b' l l' (fun p p' g a X t => a = w.1.col g → SameApartFloor r α c (plc r α c t p).1 (plc r α c t p').1 g X t) s T := by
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
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, ⟨c1, -, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inl h⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inl h)⟩)
  · have hE₃ := epochs_earlier tT hE₂
    have JK' : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v := fun v h5 h6 => JK v (s1.trans h5) h6
    have first₀ : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans h5) h6
    have e1 := (home b l (D.lead t)).1
    have e2 := (home b' l' (D.lead' t)).1
    refine .inr (.inr ⟨t, st, tT.trans T1, hL, first', home, g, a, X, call, V, c1, ?_⟩)
    rcases SevenLastManyEightHomeState.state_with_floors O n8 hH hN t0 still JK' first₀ (fun β p hp => (home β p hp).1) call V W hE₃ c1 with ⟨S, F⟩ | ⟨S, F⟩
    · exact .inl ⟨S, F, fun ag => by rw [e1, e2]; exact sameApart_floors O n8.ge hH hN hE₃ t0 still JK' first₀ S ag⟩
    · exact .inr ⟨S, F, fun ag => by rw [e1, e2]; exact sameApart_floors O.symm n8.ge hH.symm hN hE₃ t0 still (fun v h5 h6 => ⟨(JK' v h5 h6).1.symm, (JK' v h5 h6).2.symm⟩) first₀ S ag⟩
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

/-- **The states of task 8008 with the sharper floor**, three colours or more: the start is over in time, or `SameApartLeft`, or the residual `HomeRayLeft` of task 7931. -/
theorem sameApart_of_same (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : HomeLed r α c b b' l l') (c3 : 3 ≤ (palette w.1.col).card)
    (h : SameMeetsLeft r α c b b' l l' s T') (G : HomeNextWith r α c b b' l l' (fun p p' g a X t => a = w.1.col g → SameApartFloor r α c (plc r α c t p).1 (plc r α c t p').1 g X t) s T')
    (hE : r.EpochsBetween (firstEpochs J N (SevenStartEnds.size δ w.1) + (2 + SevenLastManyEightCalls.callEpochs J N)) T' T) :
    (∃ u ≤ T, Over r α c u) ∨ SameApartLeft r α c b b' l l' s T' ∨ HomeRayLeft r α c b b' e l l' s T := by
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  have T1 := epochs_le hE₁
  obtain ⟨v, hk, hE₃⟩ := epochs_add _ hE₂
  have one := h.old.old.one_colour
  rcases sameApart_top D n8 hF hH hN hJ h.old.old hE₁ with ⟨u, h1, h2⟩ | U
  · exact .inl ⟨u, h1.trans (epochs_le hE₂), h2⟩
  have hn : HomeNextLeft r α c b b' l l' s T' := sameApart_mono (fun _ _ _ _ _ _ h => h.1.1) le_rfl h
  rcases homeNext_level D n8 hF hH (by linarith) (by linarith) W hn (epochs_earlier T1 hk) hE₃ with h1 | h1 | h1
  · exact .inl h1
  · refine .inr (.inl ?_)
    obtain ⟨t, h2, h3, h4, h5, h6, g, a, X, h7, h8, h9, h10⟩ := sameApart_merge D n8 (sameApart_merge D n8 h h1) (sameApart_merge D n8 G U)
    have tm := team_le D fun β p hp => by rw [(h6 β p hp).1, offs_self]
    have e1 := (h6 b l (D.lead t)).1
    have e2 := (h6 b' l' (D.lead' t)).1
    refine ⟨t, h2, h3, h4, h5, h6, g, a, X, h7, h8, h9, ?_⟩
    rcases h10 with ⟨S, F, ⟨q1, -, q2⟩, q3, q4⟩ | ⟨S, F, ⟨q1, -, q2⟩, q3, q4⟩
    · refine .inl ⟨S, F, q1, q2, fun ag => (sameApart_of D tm S one e2 c3 (q1.2 ag).1 (q4 ag) ?_).resolve_left q2⟩
      have := q3 ag; rwa [e1, e2] at this
    · refine .inr ⟨S, F, q1, q2, fun ag => (sameApart_of D.symm tm S one.symm e1 c3 (q1.2 ag).1 (q4 ag) ?_).resolve_left q2⟩
      have := q3 ag; rwa [e1, e2] at this
  · exact .inr (.inr h1)

/-- The epochs of `over_or_sameApart`. -/
def sameApartEpochs (n κ : ℕ) (ρ H : ℝ) (J N : ℕ) (S : ℕ) : ℕ := homeSameEpochs n κ ρ H J N S + (firstEpochs J N S + (2 + SevenLastManyEightCalls.callEpochs J N))

/-- **From a rest, eight robots, the class `HomeLed`, three colours or more**: the start is over in time, or `LeaderLeft`, or `SameApartLeft`, or `HomeRayLeft`.  In the first case only `SameApartLow` is left. -/
theorem over_or_sameApart (D : Duo r α c e b b' l l') (n8 : w.1.n = 8) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 1 + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 1 + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (W : HomeLed r α c b b' l l')
    (c3 : 3 ≤ (palette w.1.col).card) (hE : r.EpochsBetween (sameApartEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ SameApartLeft r α c b b' l l' s T ∨ HomeRayLeft r α c b b' e l l' s T := by
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  have hT := epochs_le h2
  have wide : ∀ {T₀}, T₀ ≤ T → LeaderLeft r α c s T₀ → LeaderLeft r α c s T := fun h0 ⟨t, h3, h4, h5⟩ => ⟨t, h3, h4.trans h0, h5⟩
  have sharp : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨
      HomeNextWith r α c b b' l l' (fun p p' g a X t => a = w.1.col g → SameApartFloor r α c (plc r α c t p).1 (plc r α c t p').1 g X t) s T' := by
    have h3 := h1
    unfold homeSameEpochs homeFirstEpochs homeNextEpochs at h3
    rw [add_assoc, add_assoc] at h3
    obtain ⟨T₀, h4, h5⟩ := epochs_add _ h3
    have h5 := epochs_le h5
    rcases sameApart_over_or_floor D n8 hF hH (by linarith) (by linarith) K W h4 with ⟨u, h6, h7⟩ | h6 | h6
    · exact .inl ⟨u, h6.trans (h5.trans hT), h7⟩
    · exact .inr (.inl (wide (h5.trans hT) h6))
    · exact .inr (.inr (sameApart_mono (fun _ _ _ _ _ _ h => h) h5 h6))
  rcases sharp with h3 | h3 | G
  · exact .inl h3
  · exact .inr (.inl h3)
  rcases over_or_sameMeets D n8 hF hH hN hJ K W h1 with ⟨u, h3, h4⟩ | h3 | h3
  · exact .inl ⟨u, h3.trans hT, h4⟩
  · exact .inr (.inl (wide hT h3))
  · rcases sameApart_of_same D n8.ge hF hH hN hJ W c3 h3 G h2 with h4 | h4 | h4
    · exact .inl h4
    · exact .inr (.inr (.inl (sameApart_mono (fun _ _ _ _ _ _ h => h) hT h4)))
    · exact .inr (.inr (.inr h4))

/-! ## 6. An admitted run that reaches `SameLast` without `NextLevel` -/

export SevenLastManyRoot (pt)

section reached

open Settle (Cells)
open SevenOver (homeAt_iff)
open SevenRowGroups (fol_iff)
open SevenNotRich (framed_points)
open SevenLooseRun (Run Norm vis init look_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 s₁ c₁ nums cell_l cell_r fol8)
open SevenLastManyRoot (sideR sideL offs_pt q₀ st upd st_ends st_foll cells_st lead_or InL inL_pt
  endL endR cell_1 cell_2 cell_3 cell_4 cell_5 cell_6 o₁ stops wv wh wv' wh' full full' in_c more BL BR ends_B)
open SevenLastManyEightWearers (way_down way_down' row_3)
open SevenLastManyEightHomeState
open SevenLastManyEightHomeNext (homeNext_low)
open SevenLastManyEightSameLast

section chain

variable {δ : ℝ} {C D d d₀ : ℝ} {a : Fin 3} {h₀ : Cells (sameLastFirst C) (Equiv.refl _)}

theorem sameApart_zero (K : SameLastCall C D a d₀) (h₀ : Cells (sameLastFirst C) (Equiv.refl _)) (δ d : ℝ) : SameLastComes h₀ δ d (sameLastFirst C) (sameLastFirst C) := by
  obtain ⟨r, g, m⟩ := init five8 each_twiceₕ δ (sameLastFirst C) h₀
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact sameLast_one (inL_pt K.pos K.near.2) (.inl rfl), m⟩

/-- **The right half**, as `sameLast_half` of task 8030, for any final target `d` of follower `1`: the right leader calls `6` and `5` wrongly for rank `3` on its way, then `4` truly, and goes home. -/
theorem sameApart_rightRun (K : SameLastCall C D a d₀) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : SameLastComes h₀ δ d (st (sameLast_park C) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
    (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := K.low
  have a0 := sameApart_zero K h₀ δ d
  have a1 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (1 / 2)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a0.look 7 st_ends.2 st_ends.2 (sameLast_g1 K) (cell_r (endR in_c.1)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_one (inL_pt (by linarith) (by linarith)) (.inl rfl))
  have a2 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0) :=
    a1.move 7 st_ends.2 st_ends.2 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_one (inL_pt (by linarith) (by linarith)) (.inr rfl))
  have a3 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-s₁)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a2.look 6 st_foll.2.2.2 st_foll.2.2.2 (sameLast_g3 K) (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a4 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a5 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 0)
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g5 K) (cell_l (endL K.cell)) (wv' hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a6 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a5.move 6 st_foll.2.2.2 st_foll.2.2.2 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.2 (cells_st ⟨endL K.cell, endR in_c.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a7 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) c₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a6.look 7 st_ends.2 st_ends.2 (sameLast_g7 K) (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a8 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(7 / 2))) :=
    a7.move 7 st_ends.2 st_ends.2 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a9 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) q₀ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a8.look 5 st_foll.2.2.1 st_foll.2.2.1 (sameLast_g9 K) (cell_5 _) (full' δ _ _) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a10 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 0 (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a11 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a10.move 5 st_foll.2.2.1 st_foll.2.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a12 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) o₁ (-q₀)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a11.look 7 st_ends.2 st_ends.2 (sameLast_g12 K) (cell_r (endR in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a13 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(7 / 2)) (-(7 / 2))) :=
    a12.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a14 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 4 st_foll.2.1 st_foll.2.1 (sameLast_g14 K) (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a15 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a14.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st ⟨endL K.cell, endR in_c.2.2.1⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a16 : SameLastComes h₀ δ d (st (sameLast_park C) (pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a15.look 7 st_ends.2 st_ends.2 (sameLast_g16 K) (cell_r (ends_B.2)) (full' δ _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_in (inL_pt (by linarith) (by linarith)) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) (by linarith))
  have a17 : SameLastComes h₀ δ d (st (sameLast_park C) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a16.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  exact a17

/-- **The left half**, as `sameLast_home` of task 8030, but the scheduler stops the move of follower `1` at the height `d`, on the way to `d₀`: the left leader calls `1` for the colour `a`, `2` wrongly for rank `3`, then `3` truly, and goes home.  Followers `1` and `2` stop on their rows. -/
theorem sameApart_leftRun (K : SameLastCall C D a d₀) (hd : d₀ ≤ d ∧ d ≤ -(5 / 2)) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : SameLastComes h₀ δ d sameLastPlace (sameLastTarget d) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨-, -, ⟨m6, m7, m8, m9⟩, -⟩ := more
  obtain ⟨-, o0, o1⟩ := stops
  obtain ⟨t0, t2, t1⟩ := K.depth
  obtain ⟨⟨k0, -⟩, -, k3⟩ := K.nums'
  obtain ⟨-, k1⟩ := K.near
  have low := hd.2
  have low₀ := K.low
  have a0 := sameApart_rightRun (h₀ := h₀) (d := d) K hδ hδ'
  have a1 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a0.move 0 st_ends.1 st_ends.1 (wv (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a2 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-D)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a1.look 1 st_foll.1.1 st_foll.1.1 (sameLast_g19 K) (cell_1 _) (way_down' _ hδ hd.1 (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a3 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR 0 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a2.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a4 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) C (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a3.move 1 st_foll.1.1 st_foll.1.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.1 (cells_st ⟨endL K.cell, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a5 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) C (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a4.look 0 st_ends.1 st_ends.1 (sameLast_g22 K) (cell_l (endL ⟨le_rfl, by norm_num⟩)) (wh' sideL hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a6 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d 0 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a5.move 0 st_ends.1 st_ends.1 (wh (by linarith) (by linarith) (by linarith)) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a7 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) q₀ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a6.look 2 st_foll.1.2.1 st_foll.1.2.1 g24 (cell_2 _) (full' δ _ _) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a8 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) 0 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a7.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a9 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) o₁ (-q₀)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a8.move 2 st_foll.1.2.1 st_foll.1.2.1 (way_down _ (by linarith) (by linarith) (by linarith)) (upd (0, 0) _).2.1.2.1 (cells_st ⟨endL in_c.2.2.2, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a10 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) o₁ (-q₀)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a9.look 0 st_ends.1 st_ends.1 g27 (cell_l (endL in_c.2.2.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a11 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) 0 (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a10.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a12 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) 0 (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a11.look 3 st_foll.1.2.2 st_foll.1.2.2 g29 (cell_3 _) (full' δ _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a13 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st (pt (-(7 / 2)) s₁ (-c₁)) BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a12.move 3 st_foll.1.2.2 st_foll.1.2.2 (full _ _) (upd (0, 0) _).2.1.2.2 (cells_st ⟨endL in_c.2.2.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  have a14 : SameLastComes h₀ δ d (st (pt (-(7 / 2)) s₁ (-c₁)) BR (-(3 / 2)) (-(5 / 2)) (-(7 / 2)) (-(7 / 2)) (-(5 / 2)) (-(3 / 2)))
      (st BL BR d (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2)) (-(7 / 2))) :=
    a13.look 0 st_ends.1 st_ends.1 g31 (cell_l (ends_B.1)) (full' δ _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (sameLast_on (inL_pt (by linarith) (by linarith)) (by linarith) (by linarith))
  exact a14.move 0 st_ends.1 st_ends.1 (full _ _) (upd _ 0).1.1 (cells_st ⟨ends_B.1, ends_B.2⟩) (.inr rfl)

/-- The run up to the last look. -/
theorem sameApart_to_last (K : SameLastCall C D a d₀) (hd : d₀ ≤ d ∧ d ≤ -(5 / 2)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst C) K.cells) (N t : ℕ), SevenLooseRun.Good r ∧ t < N ∧ (∀ s ≤ t, SameLastNow d (vis (r.state s))) ∧
    r.Looks t 3 ∧ vis (r.state t) = (sameLastPlace, sameLastTarget d) ∧ (vis (r.state (t + 1))).2 3 = (-(1 / 2), -(15 / 4)) := by
  obtain ⟨r, N, g, ok, m⟩ := sameApart_leftRun (h₀ := K.cells) K hd hδ hδ'
  obtain ⟨r', N', g', E, -, t, t1, t2, hl, vt, vt', hall⟩ := look_ext (O := fun _ => True) (i := 3) (d := (-(1 / 2), -(15 / 4))) odd8 hues_threeₕ g m sameLast_still.1 sameLast_look
    (cell_3 _) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd (0, 0) _).2.1.2.2 (cells_st ends_B) trivial trivial
  refine ⟨r', N', t, g', t2, fun s hs => ?_, hl, vt, by
    rw [vt']
    exact (st_foll (L := BL) (R := BR) (h₁ := d) (h₂ := -(7 / 2)) (h₃ := -(15 / 4)) (h₄ := -(7 / 2)) (h₅ := -(7 / 2)) (h₆ := -(7 / 2))).1.2.2⟩
  rcases le_total s N with h | h
  · rw [E.old s h]; exact ok s h
  · rw [hall s h hs]; exact .inr rfl

/-- **A run for every point `d` at which the move of follower `1` is cut short**: `SameLastRun` of task 8030 with this target. -/
theorem sameApart_exists (K : SameLastCall C D a d₀) (d0 : -(7 / 2) ≤ d) (hd : d₀ ≤ d ∧ d ≤ -(5 / 2)) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst C) K.cells) (t : ℕ), SameLastRun r d t := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₀, N, t, g, htN, hO, hl, vt, vt'⟩ := sameApart_to_last K hd hδ hδ'
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 hues_threeₕ hδ hr
  have hF := (framed_points five8 K.cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 3 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have nw : ∀ s ≤ t, SameLastNow d (plc r 1 0 s, tgt r 1 0 s) := fun s h => by rw [V s (by omega)]; exact hO s h
  have xt : plc r 1 0 t = sameLastPlace := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = sameLastTarget d := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have zt : tgt r 1 0 (t + 1) 3 = (-(1 / 2), -(15 / 4)) := (congrArg (fun q => q.2 3) (V (t + 1) htN)).trans vt'
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads sameLast_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or sameLast_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => sameLast_open (nw s h)
  have e0 : plc r 1 0 0 = sameLastFirst C := e0
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = sameLastFirst C := O.idle.trans e0
  have nl : ∀ s < t, ¬ LastStep r 1 0 s := fun s h => sameLast_no_last (fun i hi => ⟨(D.look hi).2.1, (D.look hi).1⟩) (nw s h.le) (nw (s + 1) h)
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show sameLastFirst C 7 = _ from st_ends.2, offs_pt sideR]; linarith, by rw [show sameLastFirst C 0 = _ from st_ends.1, offs_pt sideL]; linarith [K.pos]⟩
  have R := SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W
  have home : ∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β := fun β p hp => by
    rw [xt] at hp ⊢
    rw [yt]
    rcases lead_or sameLast_cells hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  have C' : SevenLooseCut.Called r 1 0 t 3 := by
    refine ⟨by rw [xt]; exact sameLast_inner.2 (by decide : (3 : Fin 8) ≠ 0 ∧ (3 : Fin 8) ≠ 7), L, fun h => ?_⟩
    rw [zt, xt] at h
    have h : (-(15 / 4) : ℝ) = -(7 / 2) := congrArg Prod.snd h
    norm_num at h
  have hL : LastStep r 1 0 t := .inl ⟨3, C', fun β p hp => (home β p hp).1⟩
  have inn : ∀ {f : Fin 8}, f ≠ 0 ∧ f ≠ 7 → SevenLastManyEightCast.IsFol r 1 0 f := fun {f} hf => by
    show Inner 8 (plc r 1 0 0 f).1
    rw [e0]; exact (fol_iff five8 K.cells).1 (fol8.2 hf)
  have led : HomeLed r 1 0 (7 / 2) (-(7 / 2)) 7 0 := by
    refine ⟨⟨(4 : Fin 8), inn (by decide), ?_, by show hueₕ 4 = hueₕ 7; decide⟩, (3 : Fin 8), inn (by decide), ?_, by show hueₕ 3 = hueₕ 0; decide⟩
    · rw [e0]; show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
    · rw [e0]; show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, R, led, cardₕ, no, ⟨nl, hL⟩, ⟨xt, yt⟩, home, ⟨C', zt, by rw [xt]; exact sameLast_views⟩,
    ⟨sameLast_C1 hd.2 xt yt, sameLast_state hd.2 xt yt, sameLast_floors ⟨d0, hd.2⟩ xt yt⟩, by decide⟩

end chain

section state

variable {δ d : ℝ} {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 each_twiceₕ δ x₀ h₀} {t : ℕ}

/-- **`SameLast` holds**, with `v = 0` and the exception `1`, if the target `d` of follower `1` is at most `1/4` over the row `-7/2` of the last colour. -/
theorem sameApart_holds (hd : -(7 / 2) ≤ d ∧ d ≤ -(13 / 4)) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) : SameLast r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t := by
  have e1 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  refine ⟨?_, 0, le_rfl, (1 : Fin 8), fun q _ hq => ?_⟩
  · show ∀ i : Fin 8, hueₕ i ≠ 2 → rk (palette hueₕ) (hueₕ i) < rk (palette hueₕ) 2
    intro i hi
    obtain h | h : hueₕ i = 0 ∨ hueₕ i = 1 := by revert i; decide
    · rw [h, rank0ₕ, rank2ₕ]; norm_num
    · rw [h, rank1ₕ, rank2ₕ]; norm_num
  have hq : (q : Fin 8) ≠ 0 ∧ (q : Fin 8) ≠ 7 := sameLast_inner.1 (by rw [← ex]; exact hq)
  have h1 : ((q : Fin 8) = 1 ∧ (tgt r 1 0 t q).2 = d) ∨ ((tgt r 1 0 t q).2 = -(7 / 2) ∧ -(7 / 2) ≤ (plc r 1 0 t q).2) := by
    rw [ex, ey]
    show ((q : Fin 8) = 1 ∧ (sameLastTarget d (q : Fin 8)).2 = d) ∨ ((sameLastTarget d (q : Fin 8)).2 = -(7 / 2) ∧ -(7 / 2) ≤ (sameLastPlace (q : Fin 8)).2)
    generalize (q : Fin 8) = j at hq
    fin_cases j
    · exact absurd rfl hq.1
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(5 / 2); norm_num⟩
    · exact .inr ⟨rfl, le_rfl⟩
    · exact .inr ⟨rfl, le_rfl⟩
    · exact .inr ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(5 / 2); norm_num⟩
    · exact .inr ⟨rfl, by show (-(7 / 2) : ℝ) ≤ -(3 / 2); norm_num⟩
    · exact absurd rfl hq.2
  refine ⟨fun _ _ => rfl, fun _ => ?_, fun _ => ?_⟩
  · show ((tgt r 1 0 t q).2 ≤ row 0 (rk (palette hueₕ) 2) + 0 ∧ row 0 (rk (palette hueₕ) 2) + 0 ≤ (plc r 1 0 t q).2) ∨
      ((q : Fin 8) = 1 ∧ hueₕ q ≠ 2 ∧ row 0 (rk (palette hueₕ) 2) + 0 - 1 / 2 ≤ (tgt r 1 0 t q).2 ∧ (tgt r 1 0 t q).2 ≤ row 0 (rk (palette hueₕ) 2) + 1 / 4)
    rw [e1, add_zero]
    rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inr ⟨h2, by rw [h2]; exact (by decide : hueₕ (1 : Fin 8) ≠ 2), by rw [h3]; linarith [hd.1], by rw [h3]; linarith [hd.2]⟩
    · exact .inl ⟨h2.le, h3⟩
  · show row 0 (rk (palette hueₕ) 2) - 11 / 12 ≤ (tgt r 1 0 t q).2
    rw [e1]
    rcases h1 with ⟨-, h3⟩ | ⟨h3, -⟩ <;> rw [h3] <;> linarith [hd.1]

/-- **The target of follower `1` is over the row of the last colour.** -/
theorem sameApart_over_top (hd : -(7 / 2) < d) (ex : plc r 1 0 t = sameLastPlace) (ey : tgt r 1 0 t = sameLastTarget d) : ¬ SameApartTop r 1 0 (3 : Fin 8) (2 : Fin 3) 0 t := fun h => by
  have e1 : row 0 (rk (palette hueₕ) 2) = -(7 / 2) := by rw [rank2ₕ, row_3]; norm_num
  have h1 : (tgt r 1 0 t (1 : Fin 8)).2 ≤ row 0 (rk (palette hueₕ) 2) :=
    h (1 : Fin 8) (by show (1 : Fin 8) ≠ 3; decide) (by rw [ex]; exact sameLast_inner.2 (by decide)) (show hueₕ (1 : Fin 8) ≠ 2 from (by decide : hueₕ (1 : Fin 8) ≠ 2))
  rw [ey, e1] at h1
  have h1 : d ≤ -(7 / 2) := h1
  linarith

end state

/-- **An admitted run that reaches `SameLast` without `NextLevel`** (item 1), and in this run the start is over at a later time (item 2).  The colours and the start are those of `sameLast_reached` of task 8030; the scheduler cuts the move of follower `1` short,
`ε` over the row of the last colour.  The state is in the residual of task 8008, and it is not in the new one. -/
theorem sameApart_reached {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : ∃ (r : Run five8 each_twiceₕ δ (sameLastFirst c₁) sameLast_three.cells) (t : ℕ), SameLastRun r (-(7 / 2) + ε) t ∧
    (SameLast r 1 0 (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t ∧ ¬ NextLevel r 1 0 (0 : Fin 8) (7 : Fin 8) (3 : Fin 8) (2 : Fin 3) 0 t) ∧ (∀ T, t ≤ T → SameMeetsLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T) ∧
    (∀ T, ¬ SameApartLeft r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 T) ∧ ∃ u, t < u ∧ Over r 1 0 u := by
  obtain ⟨r, t, Z⟩ := sameApart_exists sameLast_three (d := -(7 / 2) + ε) (by linarith) ⟨by linarith, by linarith⟩ hδ hδ'
  have M := sameApart_holds ⟨by linarith, by linarith⟩ Z.at_t.1 Z.at_t.2
  have no := sameApart_over_top (by linarith) Z.at_t.1 Z.at_t.2
  refine ⟨r, t, Z, ⟨M, fun L => no fun q qg hq ca => (((L.2.2 q hq).1 ca).2 qg).le⟩, fun T hT =>
    ⟨t, Nat.zero_le t, hT, Z.first.2, fun v _ h => Z.first.1 v h, Z.home, 3, 2, 0, Z.call.1, Z.call.2.2, Z.state.1, .inr ⟨Z.state.2.1, Z.state.2.2, Z.next, fun _ => M⟩⟩, fun T h => ?_, ?_⟩
  · obtain ⟨h, -, -, -, -, h1, -⟩ := (Z.unique h).2.2 Z.own
    exact no fun q qg hq _ => (h1 q qg hq).1.2
  obtain ⟨H, hH⟩ := homeNext_low r 1 0 7 0
  obtain ⟨N, hN⟩ := exists_nat_ge ((H + 1 + 6 * (palette hueₕ).card + 9 + 2 * (δ / 1)) / (δ / 1))
  obtain ⟨J, hJ⟩ := exists_nat_ge ((H + 1 + 8 * (palette hueₕ).card + 10) / (δ / 1))
  have h1 : 0 < δ / 1 := by simpa using hδ
  rw [div_le_iff₀ h1] at hN hJ
  obtain ⟨T, hE⟩ := epochs_exist Z.adm.2.1 (firstEpochs J N (SevenStartEnds.size δ (SevenNotRich.team five8 hueₕ each_twiceₕ (sameLastFirst c₁) sameLast_three.cells).1)) t
  obtain ⟨u, -, h2⟩ := (sameApart_top Z.duo (by show 8 ≤ 8; norm_num) Z.frame hH hN hJ (Z.left le_rfl) hE).resolve_right fun h => no (Z.unique h Z.own)
  exact ⟨u, not_le.1 fun h => Z.notOver u h h2, h2⟩

end reached

end SevenLastManyEightSameApart

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
