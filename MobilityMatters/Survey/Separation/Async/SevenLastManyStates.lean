module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyPlaces
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInside

/-!
# Even teams, case C1: the state at the first last step after a rest, every even `n ≥ 8`, two colours

Hub task 7783, after 7779 (`SevenLastManyPlaces.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: items (1) and (2) of the task are proved, for the hypothesis `pend` of 7779 (no
pending follower has the colour of a leader).  Item (3), three or more colours, is not touched.**

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`, and it reads the level `X`; a follower with an old target is called pending.

1. **All fields of `SevenLastManyPlaces.Last` hold at `t`** (`last_of_rest`) in case C1: `some`, `deep` and `keep`, which 7779 assumed, are conclusions.  So none of the three states that 7779 left open occurs at such a step:
   not (a) a half without a follower of its leader's colour, not (b) a pending target under `X - 5/2`, not (c) a leader with a bad old target.  In the proof the colour of the leaders has rank `2`; rank `1` is excluded.
2. **Case C1 ends the start in time** (`over_or_left_states`, and `start_left_states` from the start of a run), every even `n ≥ 8`, two colours, unless a pending follower has the colour of a leader.  There is no hypothesis on
   the run after `t`; the number of epochs is `statesEpochs`.
3. **The hypotheses occur** (`rest_reached`): the run of `SevenLastManyRoot.root_reached` has them all at its first last step.

## Why

All of it is proof; there was no search and no simulation.

* **One half in numbers** (section 1), over `SevenLastHomeInside.Flow`: `ν` is the nearest follower, `ρ` the depth of a row, and a call at the level `Ξ` finds the leader on a signal point under `Ξ`.
  * *A call bounds the leader for ever* (`level_own`, `level_other`): after a call at the level `Ξ`, in its own half or in the other one, a leader is at most at `Ξ` at `t`; or, at the call, two followers of rank `1`, one of
    them the nearest, are on their rows under `Ξ`.  A `Roof` stays; the only danger is a leader that is on its way in on a ray under a higher level (`up`), and then all near followers have sunk since its look (`target_le`).
  * *At most one follower beside the nearest one is sent to a wrong row* (`wrong_one`).  From the first call beside `ν` on, the place and the target of the leader are in the open disc of radius `1/3` under the level of `ν`, or
    on its rim at a true signal point, or at the point of that first call while the level is the same.  The disc is convex and the level only sinks, so the leader comes to no other wrong signal point.
  * After such a call a leader at home has its place as its target (`home_still`).
* **The two halves** (section 2).  The gate of a called follower speaks about both halves (`sees_of_gate`): it has read the level of the signal, and the other half fits this level too.
* **The leaders at `t`** (section 3).  Three followers on their rows fix the level of the gate of `g`.  Then the leader of a half is at `X`, or somebody `Beckons` it (`at_level`).  If the other half has a follower of the colour
  of the leaders, nobody beckons the leader of the half of `g`, since else `g` would stay (`not_beckoned`).
* **The end** (`last_of_sides`).  Let the other half have a follower of the leaders' colour `la`.  Then the leader of the half of `g` is at `X`, so every last call of a pending follower was at a level not under `X`; this gives
  `deep` and rank `2` for `la`; a half with followers of the colour `mu` only would have two wrong calls, which gives `some`; and `home_still` gives `keep`.  If the other half had no follower of the colour `la`, C1 would leave no
  such follower at all, one leader would be at `X` (`g` cannot beckon both), and again two calls would be wrong.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by
contradiction.  *Frame* is `hF : IsFrame`; *Low* is `hH : Low` (at time `0` each leader is at most `H` above each robot); *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours;
*Epochs* is `hE`: the number of epochs that is named follows, up to `T`.  *Two colours* is `card : (palette w.1.col).card = 2`.  *Rest* is `still` (at `s₀` all robots rest) and `st : s₀ ≤ t`; *Order* is `JK` (`Indoors`, and where
it is said `LooseOrder`, from `s₀` to `t`); *First* is `first` (no last step from `s₀` to before `t`).  *C1 at `t`* is `home` (places and targets of the leaders on the base columns), `call` (`g` gets a new target), `view` (`g`
reads `X`), `three` (beside any two followers there is a pending one), `c1` (C1), all parts of `SevenLastManyTrue.RootLeft` in case C1; and `pend` (no pending follower has the colour of a leader), which is **not** proved for a
run.  *Half* is `F : Flow` (one half in numbers from a rest at `s₀` to `t`; `side_of` proves it for a run), *Three* is `three` (beside `ν` and any other follower the half has a third one), *Other* is `hq` (the half has another
follower than `ν`), `hM` says that there are two ranks, *Inside* is `nn` (no target of the leader is outside).

| Statement | Hypotheses | Status |
|---|---|---|
| **`last_of_rest`** | Open, `8 ≤ n`, Low, `hN`, Two colours, Rest, Order (with `LooseOrder`), First, C1 at `t` with `pend`, Epochs (`N + 3` after `t`) | PROVED here, over time |
| **`over_or_left_states`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Two colours, `K : RestRooted` at `s`, Epochs (`statesEpochs`); what is left is in the conclusion (`StatesLeft`) | PROVED here, over time |
| **`start_left_states`** | Duo, `8 ≤ n`, Frame, Low, Sizes, Two colours, `W` (no leader outside at time `0`), Epochs (`statesEpochs`); what is left is in the conclusion | PROVED here, over time |
| **`rest_reached`** | `0 < δ ≤ 1/50` | PROVED here, from `SevenLastManyRoot.root_reached`: a run is given |
| `last_of_sides` | Open, `8 ≤ n`, Two colours, `t ≤ T`, Rest, `S`, `S' : Side` (both halves), Order (`Indoors`), `sink` (no target of a follower above its place at `t`), C1 at `t` with `pend`, `go` (`g` is in the half of `b`) | PROVED here, over time |
| `called_level` | Open, `8 ≤ n`, Two colours, `t ≤ T`, `S`, `S' : Side`, `s₀ ≤ x < t`, Order (`Indoors`), `hf` (`f` is in the half of `b'`), `hc` (`f` is called at `x`) | PROVED here, over time |
| `side_of` | Open, `8 ≤ n`, Low, `hN`, Epochs (`N + 3` after `t`), Rest, Order (with `LooseOrder`), First | PROVED here, over time |
| `pending_call` | Duo, Rest, `hi` and `old` (`i` is a pending follower at `t`) | PROVED here, over time |
| `Side.not_all_wrong` | `S : Side`, `h` (each follower of the half but `ν` was called, at a level not under `X`, to a target under its row under `X`); the conclusion is `False` | PROVED here, over time |
| `at_level` | `tm : Team`, `n` even, `home` (leaders on their base columns), `hg` (`g` is a follower), `hc`, `hcf`, `hG` (the open gate of `g`), `mem`, `hr` (two colours, two ranks), `hm`, `og` (the heights of the followers of the colour `mu` and of `g`), `h1`, `h2`, `h3`, `n12`, `n13`, `n23` (three followers of the colour `mu` beside `g`), `hp` (a leader), `hv` (its height is over the rows) | PROVED here, one view |
| `not_beckoned` | `tm`, `n` even, `home`, `hg`, `go` (`g` is in the half of `b`), `hT`, `hz` (`g` looks and gets another height), `V : Views` with the colour `la`, `ml`, `lc` (the leaders have the colour `la`, not `mu`), `hi` (a follower of the colour `mu` beside `g`), `hp`, `hp'`, `ne` (the two leaders), `hv` (the leader of `b` is not on the row of `la`), `hk'` (the other half has a follower of the colour `la`) | PROVED here, one view |
| `sees_of_gate` | `tm : Team`, `n` even, `8 ≤ n`, `hl`, `hl'`, `ne` (the two leaders), `ins` (`l'` strictly inside), `hin` (`l` not outside), `hf` (`f` in the half of `b'`), `hc`, `hcf`, `hG` (the open gate of `f`), `lo`, `hi` (`l'` at most `1/3` under `Ξ`), `oth` (the others of its half fit `Ξ`), `hν`, `min` (`ν` is the nearest of the half of `b`) | PROVED here, one view |
| `reach_le` | `tm`, `n` even, `hβ` (a base), `hc` (the colours are in the palette), `h : Reach` | PROVED here, one view |
| `level_own` | Half, `hM`, Three, Other, `s₀ ≤ x < t`, `hf`, `k1`, `k2`, `e1`, `e2`, `oth`, `near`, `le`, `land` (a call of `f` for the rank `k` at `x`, with all that `Cal` says) | PROVED here, numbers over time |
| `level_other` | Half, `hM`, Three, Other, `s₀ ≤ x ≤ t`, `V : Sees` at `x` | PROVED here, numbers over time |
| `target_le` | Half, `hM`, Three, Other, `s₀ ≤ x ≤ t`, `hv` (the leader is not above `Ξ`), `hν` (`ν` is on its row under `Ξ`), `hR`, `hj` (what holds if the leader is on a ray under a higher level) | PROVED here, numbers over time |
| `Roof.on` | Half, Three, Other, `s₀ ≤ x ≤ w ≤ t`, `R : Roof` at `x` | PROVED here, numbers over time |
| `roof_near` | Half, `hM`, `s₀ ≤ x < t`, `k1`, `k2`, `e1`, `e2`, `oth`, `le`, `land` (a call of `ν` at `x`) | PROVED here, numbers over time |
| `up` | Half, `s₀ ≤ x ≤ t`, `hv`, `hu` (the place of the leader is not above `Ξ`, its target is) | PROVED here, numbers over time |
| `sank` | Half, `hq`, `s₀ ≤ w₀ ≤ x ≤ t`, and `q` is lower at `x` than at `w₀` | PROVED here, numbers over time |
| `low_on` | Half, `hf`, `fν` (`f` is not `ν`), `s₀ ≤ x ≤ w ≤ t`, `hc` (a call of `f` at `x`) | PROVED here, numbers over time |
| `home_still` | Half, `hf`, `fν`, `s₀ ≤ x ≤ t`, `hc`, `p0`, `p0'` (place and target of the leader on the base column at `t`) | PROVED here, numbers over time |
| `wrong_one` | Half, Three, Inside | PROVED here, numbers over time |
| `first_spot` | Half, Three, Inside, `hf`, `fν`, `s₀ ≤ x ≤ t`, `rest` (the followers beside `ν` have not moved), `k1`, `k2`, `e1`, `e2`, `oth`, `yν` (a call of `f` at `x`) | PROVED here, numbers over time |
| `Rim.nums`, `spot_drop`, `spot_mix`, `spot_break` | `F : Fan`, `h₀` (the point `(P₀, v₀)` is on the circle under `L₀`), points in the `Disc` or on the `Rim` (for `Rim.nums` on the `Rim`), and: nothing more; the level sinks; a part `β` of the way; a move inwards that does not pass the base column | PROVED here, numbers |
| `spot_ray` | `F : Fan`, `hg`, `0 ≤ s ≤ 1` | PROVED here, numbers |
| `same_point`, `miss` | `G : Signs`, followers of the half and ranks in the range; `same_point` also `F : Fan` and one abscissa for both points; `miss` also `e1`, `e2`, `h` (the point is on the ray under a higher level) | PROVED here, numbers |

`Side`, `Rung`, `Pair`, `Roof`, `Sees`, `Disc`, `Rim`, `Beckons`, `StatesLeft`, `statesEpochs` are definitions.

## Not covered here

* **A pending follower with the colour of a leader in case C1** (the negation of `pend`): it is left in `StatesLeft`, OPEN.
* **Three or more colours**, item (3) of the task: OPEN; `last_of_rest`, `level_own`, `level_other` and `target_le` use that there are two ranks.
* **C2**, and the cases A (no follower is called at `t` with all leaders on their base columns) and B (a leader with its target off its base column): left in `StatesLeft`, nothing new is proved about them here.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves of the leaders (`SevenLastCrossOld.OldRooted` alone is not enough here: the proof uses that the leaders rest at `s₀`).
* Even teams of 4 or 6 robots, odd teams, and what comes after the start is over (`Over` is not separation).
* So neither the whole start of the program nor Theorem 2 for the revision is proved, and no run that is never over is given.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastManyStates

/-! ## 1. One half in numbers -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLooseHalves (Kept)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {Ξ : ℝ}

/-- A signal point belongs to one follower and one rank. -/
theorem same_point (F : SevenLooseCut.Fan H A d ρ κ) (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) (hj : j ∈ H) {k k' : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) (h1' : 1 ≤ k') (h2' : k' ≤ M) (h : C g k = C j k') :
    g = j ∧ k = k' := by
  have e : g = j := by
    refine F.key g hg j hj (le_antisymm (not_lt.1 fun h3 => ?_) (not_lt.1 fun h3 => ?_))
    · have := G.wide hj hg h1' h2' h1 h2 (G.far j hj g hg h3 _ _ h1' h2' h1 h2); linarith
    · have := G.wide hg hj h1 h2 h1' h2' (G.far g hg j hj h3 _ _ h1 h2 h1' h2'); linarith
  subst e
  refine ⟨rfl, ?_⟩
  rcases Nat.lt_trichotomy k k' with h3 | h3 | h3
  · have := G.wide hg hg h1 h2 h1' h2' (G.turn g hg k k' h1 h2' h3); linarith
  · exact h3
  · have := G.wide hg hg h1' h2' h1 h2 (G.turn g hg k' k h1' h2 h3); linarith

/-- On the ray of `g` under a higher level, a signal point for `g` is one for a smaller rank. -/
theorem miss (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) {σ X' : ℝ} (e1 : C g k = σ * A g) (e2 : Ξ - S g k = X' - σ * d g) (h : Ξ < X') : k < rnk g := by
  by_contra hk
  obtain ⟨a1, a2, -, -⟩ := G.nums hg
  obtain ⟨o1, o2⟩ := G.own g hg
  have h3 : d g ≤ S g k ∧ C g k ≤ A g := by
    rw [o1, o2]
    rcases (not_lt.1 hk).eq_or_lt with h | h
    · rw [h]; exact ⟨le_rfl, le_rfl⟩
    · have := G.turn g hg _ k (G.rk1 g hg) h2 h
      exact ⟨this.le, (G.wide hg hg (G.rk1 g hg) (G.rkM g hg) h1 h2 this).le⟩
  have h4 : (X' - Ξ) * A g = C g k * d g - S g k * A g := by rw [e1]; linear_combination (-(A g)) * e2
  have h5 : 0 < (X' - Ξ) * A g := mul_pos (by linarith) a1
  nlinarith [h3.1, h3.2]

/-- A follower that is lower than before was called for a target not above its place now. -/
theorem sank (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) {w₀ : ℕ} (h0 : s₀ ≤ w₀) (h : w₀ ≤ x) : x ≤ t → y x q < y w₀ q →
    ∃ x', s₀ ≤ x' ∧ x' < x ∧ Cal H ρ κ M C S q (y x') (P x') (v x') (z (x' + 1) q) ∧ z (x' + 1) q ≤ y x q := by
  induction x, h using Nat.le_induction with
  | base => exact fun _ h => absurd h (lt_irrefl _)
  | succ x h ih =>
    intro h1 h2
    obtain ⟨f1, f2⟩ := F.fall x (by omega) h1 q hq
    by_cases h3 : y (x + 1) q = y x q
    · obtain ⟨x', a1, a2, a3, a4⟩ := ih (by omega) (by rw [← h3]; exact h2)
      exact ⟨x', a1, by omega, a3, by rw [h3]; exact a4⟩
    · obtain ⟨x', a1, a2, a3, a4⟩ := F.last hq (by omega) (by omega : x ≤ t) (lt_of_le_of_lt f2 (lt_of_le_of_ne f1 h3))
      have := a4 (x' + 1) (by omega) (by omega)
      exact ⟨x', a1, by omega, by rw [this]; exact a3, by rw [this]; exact f2⟩

/-- **A target above the level**: then the leader goes in on the ray of some `j` under a higher level, at which `j` and all nearer followers were on their rows. -/
theorem up (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (h0 : s₀ ≤ x) (h1 : x ≤ t) (hv : v x ≤ Ξ) (hu : Ξ < v' x) :
    ∃ w₀, s₀ ≤ w₀ ∧ w₀ < x ∧ ∃ X', Ξ < X' ∧ X' ≤ v x + 1 / 3 ∧ ∃ j ∈ H, y w₀ j = X' - ρ j ∧ (∀ q ∈ H, κ q < κ j → y w₀ q = X' - ρ q) ∧
      ∀ w, w₀ ≤ w → w ≤ x → ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ P w = σ * A j ∧ v w = X' - σ * d j := by
  rcases F.leg h0 h1 with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · linarith
  obtain ⟨γ, g0, g1, e1, e2, -⟩ := way x w2.le le_rfl
  rcases m with ⟨-, h⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, near, dir⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [h] at e2 hu; linarith
  · obtain ⟨-, d0, d3, -⟩ := F.sg.nums hj
    have on : ∀ w, w₀ ≤ w → w ≤ x → ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ P w = σ * A j ∧ v w = X' - σ * d j := fun w h2 h3 => by
      obtain ⟨γ, g0, g1, e1, e2, -⟩ := way w h2 h3
      refine ⟨s + γ * (s' - s), ?_, ?_, by rw [e1, b1, b3]; ring, by rw [e2, b2, b4]; ring⟩
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) a0, mul_nonneg g0 a0']
      · nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 a1), mul_nonneg g0 (sub_nonneg.2 a1')]
    obtain ⟨σ, c0, c1, -, c3⟩ := on x w2.le le_rfl
    refine ⟨w₀, w1, w2, X', by nlinarith, by nlinarith, j, hj, ?_, near, on⟩
    rcases dir with ⟨h, -⟩ | ⟨-, h⟩
    · exfalso
      have : v' x ≤ v x := by
        rw [e2, b2, b4]
        nlinarith [mul_nonneg (sub_nonneg.2 g1) (mul_pos (sub_pos.2 h) d0).le]
      linarith
    · exact h
  · rw [h] at e2 hu; linarith
  · have : v' x ≤ v x := by rw [e2]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]
    linarith

/-- The heights under a level `Ξ` that no later level is above: the leader and its target are not above `Ξ`, and the nearest follower is on its row under `Ξ` or lower, or all others rest and fit `Ξ`. -/
def Roof (H : Finset (Fin N)) (ρ : Fin N → ℝ) (ν : Fin N) (Ξ : ℝ) (y z : Fin N → ℝ) (v v' : ℝ) : Prop :=
  v ≤ Ξ ∧ v' ≤ Ξ ∧ (y ν + ρ ν ≤ Ξ ∨ (y ν ≤ Ξ ∧ ∀ g ∈ H, g ≠ ν → z g = y g ∧ (y g = Ξ ∨ y g = Ξ - ρ g)))

/-- **A roof stays.** -/
theorem Roof.on (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hq : q ∈ H ∧ q ≠ ν) (h0 : s₀ ≤ x) (R : Roof H ρ ν Ξ (y x) (z x) (v x) (v' x)) {w : ℕ}
    (h : x ≤ w) : w ≤ t → Roof H ρ ν Ξ (y w) (z w) (v w) (v' w) := by
  induction w, h using Nat.le_induction with
  | base => exact fun _ => R
  | succ w h ih =>
    intro h1
    obtain ⟨r1, r2, r3⟩ := ih (by omega)
    have fν := (F.fall w (by omega) h1 ν F.mem).1
    have rr : ∀ g ∈ H, 3 / 2 ≤ ρ g := fun g hg => (F.sg.nums hg).2.2.2
    have lead : v (w + 1) ≤ Ξ ∧ v' (w + 1) ≤ Ξ := by
      rcases F.lead w (by omega) h1 with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, m⟩
      · refine ⟨?_, by rw [e2]; exact r2⟩
        rw [e4]; nlinarith [mul_nonneg b0 (sub_nonneg.2 r2), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 r1)]
      refine ⟨by rw [e2]; exact r1, ?_⟩
      rcases m with ⟨-, e⟩ | ⟨X', g, hg, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
      · rw [e]; exact r1
      · obtain ⟨n1, n2⟩ := F.ray_near hg (X := X') a0 a1
        obtain ⟨n3, -⟩ := F.ray_near hg (X := X') a0' a1'
        have : X' ≤ Ξ := by
          rcases r3 with r3 | ⟨-, r3⟩
          · have := rr ν F.mem
            rcases all ν F.mem with h | h <;> linarith
          · have := rr q hq.1
            rcases all q hq.1 with h | h <;> rcases (r3 q hq.1 hq.2).2 with h' | h' <;> linarith
        linarith
      · rw [e]; exact r1
      · linarith
    refine ⟨lead.1, lead.2, ?_⟩
    rcases r3 with r3 | ⟨r3, r4⟩
    · exact .inl (by linarith)
    by_cases hc : ∃ f ∈ H, f ≠ ν ∧ z (w + 1) f ≠ z w f
    · obtain ⟨f, hf, fν', hz⟩ := hc
      obtain ⟨X, k, k1, k2, -, e2, oth, near, -⟩ := (F.foll w (by omega) h1 f hf).resolve_left hz
      obtain ⟨i, hi, iν, ne⟩ := three f hf fν'
      have c1 := F.sg.third hf k1 k2
      have c2 := near ν F.mem (F.min f hf fν')
      have := rr i hi
      left
      rcases oth i hi ne with h5 | h5 <;> rcases (r4 i hi iν).2 with h6 | h6 <;> linarith
    · refine .inr ⟨by linarith, fun g hg gν => ?_⟩
      have h5 : z (w + 1) g = z w g := by_contra fun h' => hc ⟨g, hg, gν, h'⟩
      obtain ⟨h6, h7⟩ := F.fall w (by omega) h1 g hg
      obtain ⟨h8, h9⟩ := r4 g hg gν
      have h10 : y (w + 1) g = y w g := by linarith
      rw [h5, h10]; exact ⟨h8, h9⟩

/-- **A call of the nearest follower sets a roof.** -/
theorem roof_near (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (h0 : s₀ ≤ x) (h1 : x < t) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C ν k) (e2 : v x = Ξ - S ν k)
    (oth : ∀ q ∈ H, q ≠ ν → y x q = Ξ ∨ y x q = Ξ - ρ q) (le : y x ν ≤ Ξ) (land : Ξ - (k + 1 / 2) ≤ z (x + 1) ν) : Roof H ρ ν Ξ (y x) (z x) (v x) (v' x) := by
  have c0 := (F.sg.pos ν F.mem k k1 k2).2.1
  have hv : v x ≤ Ξ := by linarith
  obtain ⟨sp, own⟩ := F.sg.sep F.mem F.min
  refine ⟨hv, not_lt.1 fun hu => ?_, .inr ⟨le, fun g hg gν => ⟨?_, oth g hg gν⟩⟩⟩
  · obtain ⟨w₀, w1, w2, X', x1, x2, j, hj, hy, -, on⟩ := up F h0 h1.le hv hu
    obtain ⟨σ, s0, s1, p1, p2⟩ := on x w2.le le_rfl
    by_cases jν : j = ν
    · subst jν
      have h3 := miss F.sg hj k1 k2 (e1.symm.trans p1) (e2.symm.trans p2) x1
      have h4 := F.sg.rkM j hj
      obtain rfl : k = 1 := by omega
      have h5 : rnk j = 2 := by omega
      have h6 := F.sg.row j hj
      rw [h5] at h6; push_cast at h6 land
      have h7 := F.sink (x + 1) (by omega) h1 j hj
      have h8 := (F.fall x h0 h1 j hj).1
      have h9 := F.anti hj w1 w2.le h1.le
      linarith
    · have h3 := sp j hj jν _ (F.sg.rk1 j hj) (F.sg.rkM j hj)
      rw [← (F.sg.own j hj).1] at h3
      have h4 := own k k1 k2
      have h5 := (F.sg.nums hj).1
      rw [← e1, p1] at h4
      nlinarith
  · obtain ⟨a, a1, a2, ⟨-, rest⟩ | K⟩ := F.half x h0 h1.le
    · exact rest g hg gν
    · have := a2 k k1 k2
      rw [← e1] at this
      exact absurd K.2.2.1 (not_lt.2 this)

/-- **The target of the leader when the nearest follower is on its row under `Ξ`**: not above `Ξ`, or two followers of rank `1`, one of them the nearest, are on their rows under `Ξ`. -/
theorem target_le (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hq : q ∈ H ∧ q ≠ ν) (h0 : s₀ ≤ x) (h1 : x ≤ t) (hv : v x ≤ Ξ)
    (hν : y x ν = Ξ - ρ ν) (hR : ∀ σ X', 0 ≤ σ → P x = σ * A ν → v x = X' - σ * d ν → X' ≤ Ξ)
    (hj : ∀ j ∈ H, j ≠ ν → ∀ σ X', 0 ≤ σ → σ ≤ 1 → P x = σ * A j → v x = X' - σ * d j → Ξ < X' → y x j ≤ X' - ρ j → y x j = Ξ - ρ j) :
    v' x ≤ Ξ ∨ ∃ j ∈ H, j ≠ ν ∧ rnk ν = 1 ∧ rnk j = 1 ∧ y x j = Ξ - ρ j := by
  by_contra hno
  obtain ⟨hu, hno⟩ := not_or.1 hno
  have hu := not_le.1 hu
  obtain ⟨w₀, w1, w2, X', x1, x2, j, hjH, hy, near, on⟩ := up F h0 h1 hv hu
  obtain ⟨σ, s0, s1, p1, p2⟩ := on x w2.le le_rfl
  have jν : j ≠ ν := fun h => by subst h; exact absurd (hR σ X' s0 p1 p2) (not_le.2 x1)
  have ν0 := near ν F.mem (F.min j hjH jν)
  have r2 : ∀ g ∈ H, rnk g = 1 ∨ rnk g = 2 := fun g hg => by
    have := F.sg.rk1 g hg; have := F.sg.rkM g hg; omega
  have low : ∀ {k : ℕ}, k ≤ M → (k : ℝ) ≤ 2 := fun h => by rw [hM] at h; exact_mod_cast h
  rcases r2 ν F.mem with rν | rν
  swap
  · obtain ⟨x', a1, a2, ⟨Y, k, k1, k2, e1, e2, oth, -, le, land⟩, a4⟩ := sank F F.mem w1 w2.le h1 (by rw [hν, ν0]; linarith)
    have R := roof_near F hM a1 (by omega) k1 k2 e1 e2 oth le land
    have h3 := (Roof.on F three hq a1 R a2.le h1).2.1
    have h4 := F.sg.row ν F.mem
    rw [rν] at h4; push_cast at h4
    have := low k2
    linarith
  have yj := hj j hjH jν σ X' s0 s1 p1 p2 x1 ((F.anti hjH w1 w2.le h1).trans hy.le)
  rcases r2 j hjH with rj | rj
  · exact hno ⟨j, hjH, jν, rν, rj, yj⟩
  obtain ⟨x', a1, a2, ⟨Y, k, k1, k2, e1, e2, -, near', -, land⟩, a4⟩ := sank F hjH w1 w2.le h1 (by rw [yj, hy]; linarith)
  have h4 := F.sg.row j hjH
  rw [rj] at h4; push_cast at h4
  have h5 := low k2
  have h6 := near' ν F.mem (F.min j hjH jν)
  have h7 := F.anti F.mem a1 a2.le h1
  have eY : Y = Ξ := by linarith
  subst eY
  have h8 : w₀ ≤ x' := by
    by_contra h
    have := F.anti F.mem a1 (not_le.1 h).le (w2.le.trans h1)
    linarith
  obtain ⟨σ', -, -, p1', p2'⟩ := on x' h8 a2.le
  have h9 := miss F.sg hjH k1 k2 (e1.symm.trans p1') (e2.symm.trans p2') x1
  obtain rfl : k = 1 := by omega
  push_cast at land
  linarith

/-- **What a call at the level `Ξ` says of the height of the leader later**, for its own half. -/
theorem level_own (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hq : q ∈ H ∧ q ≠ ν) (h0 : s₀ ≤ x) (h1 : x < t) (hf : f ∈ H) {k : ℕ}
    (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C f k) (e2 : v x = Ξ - S f k) (oth : ∀ q ∈ H, q ≠ f → y x q = Ξ ∨ y x q = Ξ - ρ q) (near : ∀ q ∈ H, κ q < κ f → y x q = Ξ - ρ q) (le : y x f ≤ Ξ)
    (land : Ξ - (k + 1 / 2) ≤ z (x + 1) f) : v t ≤ Ξ ∨ ∃ j ∈ H, j ≠ ν ∧ rnk ν = 1 ∧ rnk j = 1 ∧ y x ν = Ξ - ρ ν ∧ y x j = Ξ - ρ j := by
  by_cases fν : f = ν
  · subst fν
    exact .inl (Roof.on F three hq h0 (roof_near F hM h0 h1 k1 k2 e1 e2 oth le land) h1.le le_rfl).1
  have c0 := (F.sg.pos f hf k k1 k2).2.1
  have hv : v x ≤ Ξ := by linarith
  have yν := near ν F.mem (F.min f hf fν)
  rcases target_le F hM three hq h0 h1.le hv yν (fun σ X' _ p1 p2 => (F.sg.cross F.mem hf (F.min f hf fν) k1 k2 p1 p2 e1 e2).le) (fun j hj jν σ X' s0 s1 p1 p2 hX hy => by
      by_cases jf : j = f
      · subst jf
        exfalso
        have h3 := miss F.sg hj k1 k2 (e1.symm.trans p1) (e2.symm.trans p2) hX
        have h4 := F.sg.rkM j hj
        obtain rfl : k = 1 := by omega
        have h5 : rnk j = 2 := by omega
        have h6 := F.sg.row j hj
        rw [h5] at h6; push_cast at h6 land
        have h7 := F.sink (x + 1) (by omega) h1 j hj
        have h8 := (F.fall x h0 h1 j hj).1
        have h9 := (F.ray_near hj (X := X') s0 s1).2
        linarith
      · have h9 := (F.ray_near hj (X := X') s0 s1).2
        have := (F.sg.nums hj).2.2.2
        exact (oth j hj jf).resolve_left fun h => by linarith) with h | ⟨j, hj, jν, r1, r2, yj⟩
  · exact .inl (Roof.on F three hq h0 ⟨hv, h, .inl (by linarith)⟩ h1.le le_rfl).1
  · exact .inr ⟨j, hj, jν, r1, r2, yν, yj⟩

/-- **What a sound view under `Ξ` says of a half** with the leader at `(P, v)`: the leader is not above the ray of the nearest follower; every follower is at `Ξ`, on its row, or between them with the leader exactly on its
signal point, and then the nearest one, if it is another, is on its row. -/
def Sees (H : Finset (Fin N)) (A d ρ : Fin N → ℝ) (ν : Fin N) (Ξ : ℝ) (y : Fin N → ℝ) (P v : ℝ) : Prop :=
  0 ≤ P ∧ v + P * (d ν / A ν) ≤ Ξ ∧ ∀ q ∈ H, y q = Ξ ∨ y q = Ξ - ρ q ∨ (Ξ - ρ q ≤ y q ∧ y q ≤ Ξ ∧ P = A q ∧ v = Ξ - d q ∧ (q ≠ ν → y ν = Ξ - ρ ν))

/-- **What a call at the level `Ξ` says of the height of the leader of the other half later.** -/
theorem level_other (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hq : q ∈ H ∧ q ≠ ν) (h0 : s₀ ≤ x) (h1 : x ≤ t)
    (V : Sees H A d ρ ν Ξ (y x) (P x) (v x)) : v t ≤ Ξ ∨ ∃ j ∈ H, j ≠ ν ∧ rnk ν = 1 ∧ rnk j = 1 ∧ y x ν = Ξ - ρ ν ∧ y x j = Ξ - ρ j := by
  obtain ⟨P0, ray, see⟩ := V
  obtain ⟨A0, d0, d3, rν⟩ := F.sg.nums F.mem
  obtain ⟨sp, own⟩ := F.sg.sep F.mem F.min
  have hv : v x ≤ Ξ := by
    have : 0 ≤ P x * (d ν / A ν) := mul_nonneg P0 (div_pos d0 A0).le
    linarith
  have hR : ∀ σ X', 0 ≤ σ → P x = σ * A ν → v x = X' - σ * d ν → X' ≤ Ξ := fun σ X' _ p1 p2 => by
    have : P x * (d ν / A ν) = σ * d ν := by rw [p1]; field_simp
    linarith
  have Aj : ∀ j ∈ H, j ≠ ν → A j < A ν := fun j hj jν => by
    rw [(F.sg.own j hj).1]
    have h3 := sp j hj jν _ (F.sg.rk1 j hj) (F.sg.rkM j hj)
    have h4 := own _ (F.sg.rk1 ν F.mem) (F.sg.rkM ν F.mem)
    rw [← (F.sg.own ν F.mem).1] at h4
    linarith
  -- with the nearest follower on its row
  have row : y x ν = Ξ - ρ ν → v t ≤ Ξ ∨ ∃ j ∈ H, j ≠ ν ∧ rnk ν = 1 ∧ rnk j = 1 ∧ y x ν = Ξ - ρ ν ∧ y x j = Ξ - ρ j := fun yν => by
    rcases target_le F hM three hq h0 h1 hv yν hR (fun j hj jν σ X' s0 s1 p1 p2 hX hy => by
        have h9 := (F.ray_near hj (X := X') s0 s1).2
        have := (F.sg.nums hj).2.2.2
        rcases see j hj with h | h | ⟨-, -, h, h', -⟩
        · linarith
        · exact h
        · exfalso
          obtain ⟨a1, a2, -, -⟩ := F.sg.nums hj
          have : σ = 1 := by
            have : (σ - 1) * A j = 0 := by linarith
            rcases mul_eq_zero.1 this with h | h <;> linarith
          subst this; linarith) with h | ⟨j, hj, jν, r1, r2, yj⟩
    · exact .inl (Roof.on F three hq h0 ⟨hv, h, .inl (by linarith)⟩ h1 le_rfl).1
    · exact .inr ⟨j, hj, jν, r1, r2, yν, yj⟩
  by_cases yν : y x ν = Ξ - ρ ν
  · exact row yν
  -- else the others rest and fit the level
  have fit : ∀ q ∈ H, q ≠ ν → y x q = Ξ ∨ y x q = Ξ - ρ q := fun q hq hne => by
    rcases see q hq with h | h | ⟨-, -, -, -, h⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (h hne) yν
  have hyν : y x ν ≤ Ξ := by
    rcases see ν F.mem with h | h | ⟨-, h, -⟩
    · exact h.le
    · exact absurd h yν
    · exact h
  obtain ⟨a, a1, a2, ⟨-, rest⟩ | K⟩ := F.half x h0 h1
  swap
  · exfalso
    have h3 := K.1
    rcases see ν F.mem with h | h | ⟨-, -, h, -⟩
    · linarith
    · exact yν h
    · have := a2 _ (F.sg.rk1 ν F.mem) (F.sg.rkM ν F.mem)
      rw [← (F.sg.own ν F.mem).1, ← h] at this
      exact absurd K.2.2.1 (not_lt.2 this)
  refine .inl (Roof.on F three hq h0 ⟨hv, not_lt.1 fun hu => ?_, .inr ⟨hyν, fun g hg gν => ⟨rest g hg gν, fit g hg gν⟩⟩⟩ h1 le_rfl).1
  obtain ⟨w₀, w1, w2, X', x1, x2, j, hj, hy, near, on⟩ := up F h0 h1 hv hu
  obtain ⟨σ, s0, s1, p1, p2⟩ := on x w2.le le_rfl
  have jν : j ≠ ν := fun h => by subst h; exact absurd (hR σ X' s0 p1 p2) (not_le.2 x1)
  have h3 := near ν F.mem (F.min j hj jν)
  have h4 := F.anti F.mem w1 w2.le h1
  rcases see ν F.mem with h | h | ⟨-, -, h, -⟩
  · linarith
  · exact yν h
  · have h5 := Aj j hj jν
    have h6 := (F.sg.nums hj).1
    rw [p1] at h
    nlinarith

/-- **After a call of another follower the nearest one is low for ever**: as if it were on its row at most `1/3` above the leader and its target. -/
theorem low_on (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (fν : f ≠ ν) {z' : ℝ} (h0 : s₀ ≤ x) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') {w : ℕ} (h : x ≤ w) : w ≤ t →
    y w ν + ρ ν ≤ v w + 1 / 3 ∧ y w ν + ρ ν ≤ v' w + 1 / 3 := by
  have rν := (F.sg.nums F.mem).2.2.2
  induction w, h using Nat.le_induction with
  | base =>
    intro h1
    obtain ⟨X, k, k1, k2, e1, e2, -, near, -⟩ := hc
    obtain ⟨h3, h4, -⟩ := F.at_call hf fν h0 h1 k1 k2 e1 e2 near
    have := near ν F.mem (F.min f hf fν)
    constructor <;> linarith
  | succ w h ih =>
    intro h1
    obtain ⟨h3, h4⟩ := ih (by omega)
    have h5 := (F.fall w (by omega) h1 ν F.mem).1
    rcases F.lead w (by omega) h1 with ⟨⟨-, e2⟩, β, b0, b1, -, e4⟩ | ⟨⟨-, e2⟩, -, m⟩
    · have := SevenLooseHalves.le_mix' (a := y w ν + ρ ν - 1 / 3) b0 b1 (by linarith : _ ≤ v w) (by linarith : _ ≤ v' w)
      exact ⟨by rw [e4]; linarith, by rw [e2]; linarith⟩
    refine ⟨by rw [e2]; linarith, ?_⟩
    rcases m with ⟨-, e⟩ | ⟨X', g, hg, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨-, b4⟩, all, -⟩ | ⟨e, -⟩ | ⟨-, -, e⟩
    · rw [e]; linarith
    · obtain ⟨n1, n2⟩ := F.ray_near hg (X := X') a0 a1
      obtain ⟨n3, n4⟩ := F.ray_near hg (X := X') a0' a1'
      rcases all ν F.mem with h6 | h6 <;> linarith
    · rw [e]; linarith
    · linarith [e ν (F.sub F.mem)]

/-- **A leader at home keeps its height** once another follower than the nearest was called: its target on the base column is its place. -/
theorem home_still (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (fν : f ≠ ν) {z' : ℝ} (h0 : s₀ ≤ x) (h1 : x ≤ t) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') (p0 : P t = 0)
    (p0' : P' t = 0) : v' t = v t := by
  rcases F.leg (h0.trans h1) le_rfl with ⟨⟨-, h⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · exact h
  obtain ⟨γ, g0, g1, e1, e2, -⟩ := way t w2.le le_rfl
  rcases m with ⟨-, h⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, -⟩ | ⟨h, -⟩ | ⟨h, -, h'⟩
  · rw [h] at e2 ⊢; linarith
  · have A0 := (F.sg.nums hj).1
    have h3 : s' = 0 := (mul_eq_zero.1 (b3.symm.trans p0')).resolve_right A0.ne'
    have h4 : s + γ * (s' - s) = 0 := by
      refine (mul_eq_zero.1 (?_ : (s + γ * (s' - s)) * A j = 0)).resolve_right A0.ne'
      rw [← p0, e1, b1, b3]; ring
    rw [e2, b2, b4]; linear_combination d j * h4 - d j * h3
  · rw [h] at e2 ⊢; linarith
  · exfalso
    have q0 : P w₀ = 0 := h.symm.trans p0'
    have rν := (F.sg.nums F.mem).2.2.2
    rcases Nat.lt_or_ge x w₀ with h3 | h3
    · have := (low_on F hf fν h0 hc h3.le w2.le).1
      linarith [h' ν (F.sub F.mem)]
    · obtain ⟨γ', -, -, e3, -⟩ := way x h3 h1
      obtain ⟨X, k, k1, k2, c1, -⟩ := hc
      have := (F.sg.pos f hf k k1 k2).1
      rw [← c1, e3, p0', q0] at this
      norm_num at this

/-! ### At most one follower beside the nearest is sent to a wrong row -/

/-- Strictly in the disc of radius `1/3` under the level `L`, or above it. -/
def Disc (L P v : ℝ) : Prop := ∃ h, 0 ≤ h ∧ L - v ≤ h ∧ 0 ≤ P ∧ P ^ 2 + h ^ 2 < 1 / 9

/-- On the circle, at the signal point for a true rank, or at the one point `(P₀, v₀)` while the level is still `L₀`. -/
def Rim (H : Finset (Fin N)) (A d : Fin N → ℝ) (P₀ v₀ L₀ L P v : ℝ) : Prop := (∃ g ∈ H, P = A g ∧ v = L - d g) ∨ (P = P₀ ∧ v = v₀ ∧ L = L₀)

variable {P₀ v₀ L₀ L L' p u p' u' β : ℝ}

theorem Rim.nums (F : SevenLooseCut.Fan H A d ρ κ) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (h : Rim H A d P₀ v₀ L₀ L p u) : 0 < p ∧ u < L ∧ p ^ 2 + (L - u) ^ 2 = 1 / 9 := by
  rcases h with ⟨g, hg, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := F.pos g hg
    exact ⟨h1, by linarith, by rw [← F.norm g hg]; ring⟩
  · exact h₀

/-- The level sinks. -/
theorem spot_drop (F : SevenLooseCut.Fan H A d ρ κ) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (hL : L' ≤ L) (h : Disc L p u ∨ Rim H A d P₀ v₀ L₀ L p u) :
    Disc L' p u ∨ Rim H A d P₀ v₀ L₀ L' p u := by
  rcases h with ⟨h, h1, h2, h3, h4⟩ | h
  · exact .inl ⟨h, h1, by linarith, h3, h4⟩
  rcases hL.eq_or_lt with rfl | hL
  · exact .inr h
  obtain ⟨h1, h2, h3⟩ := h.nums F h₀
  refine .inl ⟨max (L' - u) 0, le_max_right _ _, le_max_left _ _, h1.le, ?_⟩
  rcases le_total (L' - u) 0 with h4 | h4
  · rw [max_eq_right h4]; nlinarith
  · rw [max_eq_left h4]; nlinarith

/-- On the way between two such points. -/
theorem spot_mix (F : SevenLooseCut.Fan H A d ρ κ) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (b0 : 0 ≤ β) (b1 : β ≤ 1) (h : Disc L p u ∨ Rim H A d P₀ v₀ L₀ L p u)
    (h' : Disc L p' u' ∨ Rim H A d P₀ v₀ L₀ L p' u') : Disc L (p + β * (p' - p)) (u + β * (u' - u)) ∨ Rim H A d P₀ v₀ L₀ L (p + β * (p' - p)) (u + β * (u' - u)) := by
  rcases b0.eq_or_lt with rfl | b0
  · simpa using h
  rcases b1.eq_or_lt with rfl | b1
  · simpa using h'
  have mix : ∀ {k k' : ℝ}, 0 ≤ k → 0 ≤ k' → L - u ≤ k → L - u' ≤ k' → 0 ≤ p → 0 ≤ p' → (1 - β) * (p ^ 2 + k ^ 2) + β * (p' ^ 2 + k' ^ 2) - β * (1 - β) * ((p - p') ^ 2 + (k - k') ^ 2) < 1 / 9 →
      Disc L (p + β * (p' - p)) (u + β * (u' - u)) := fun {k k'} a1 a2 a3 a4 a5 a6 a7 => by
    refine ⟨(1 - β) * k + β * k', by nlinarith, by nlinarith, by nlinarith, ?_⟩
    calc _ = _ := by ring
      _ < _ := a7
  have pos : 0 < β * (1 - β) := mul_pos b0 (sub_pos.2 b1)
  rcases h with ⟨k, a1, a2, a3, a4⟩ | h <;> rcases h' with ⟨k', a1', a2', a3', a4'⟩ | h'
  · exact .inl (mix a1 a1' a2 a2' a3 a3' (by nlinarith [mul_nonneg pos.le (add_nonneg (sq_nonneg (p - p')) (sq_nonneg (k - k')))]))
  · obtain ⟨c1, c2, c3⟩ := h'.nums F h₀
    exact .inl (mix a1 (sub_pos.2 c2).le a2 le_rfl a3 c1.le (by nlinarith [mul_nonneg pos.le (add_nonneg (sq_nonneg (p - p')) (sq_nonneg (k - (L - u'))))]))
  · obtain ⟨c1, c2, c3⟩ := h.nums F h₀
    exact .inl (mix (sub_pos.2 c2).le a1' le_rfl a2' c1.le a3' (by nlinarith [mul_nonneg pos.le (add_nonneg (sq_nonneg (p - p')) (sq_nonneg (L - u - k')))]))
  · by_cases e : p = p' ∧ u = u'
    · obtain ⟨rfl, rfl⟩ := e
      simpa using .inr h
    obtain ⟨c1, c2, c3⟩ := h.nums F h₀
    obtain ⟨c1', c2', c3'⟩ := h'.nums F h₀
    refine .inl (mix (sub_pos.2 c2).le (sub_pos.2 c2').le le_rfl le_rfl c1.le c1'.le ?_)
    have : 0 < (p - p') ^ 2 + (L - u - (L - u')) ^ 2 := by
      by_contra h3
      have h4 : (p - p') ^ 2 = 0 := by nlinarith [sq_nonneg (p - p'), sq_nonneg (L - u - (L - u'))]
      have h5 : (L - u - (L - u')) ^ 2 = 0 := by nlinarith [sq_nonneg (p - p'), sq_nonneg (L - u - (L - u'))]
      exact e ⟨by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h4], by linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h5]⟩
    rw [c3, c3']
    nlinarith [mul_pos pos this]

/-- A target on a ray under the level `L`. -/
theorem spot_ray (F : SevenLooseCut.Fan H A d ρ κ) (hg : g ∈ H) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : Disc L (s * A g) (L - s * d g) ∨ Rim H A d P₀ v₀ L₀ L (s * A g) (L - s * d g) := by
  obtain ⟨h1, h2⟩ := F.pos g hg
  rcases s1.eq_or_lt with rfl | s1
  · exact .inr (.inl ⟨g, hg, by ring, by ring⟩)
  · refine .inl ⟨s * d g, by positivity, by linarith, by positivity, ?_⟩
    have : (s * A g) ^ 2 + (s * d g) ^ 2 = s ^ 2 * (1 / 9) := by rw [← F.norm g hg]; ring
    rw [this]; nlinarith

/-- A target straight inwards at one height. -/
theorem spot_break (F : SevenLooseCut.Fan H A d ρ κ) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (h : Disc L p u ∨ Rim H A d P₀ v₀ L₀ L p u) (h1 : p' ≤ p) (h2 : 0 ≤ p') :
    Disc L p' u ∨ Rim H A d P₀ v₀ L₀ L p' u := by
  rcases h1.eq_or_lt with rfl | h1
  · exact h
  rcases h with ⟨k, a1, a2, a3, a4⟩ | h
  · exact .inl ⟨k, a1, a2, h2, by nlinarith⟩
  · obtain ⟨c1, c2, c3⟩ := h.nums F h₀
    exact .inl ⟨L - u, (sub_pos.2 c2).le, le_rfl, h2, by nlinarith⟩

/-- **At the first call of a follower beside the nearest one** the target of the leader is in the disc or on its rim. -/
theorem first_spot (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) (hf : f ∈ H) (fν : f ≠ ν) (h0 : s₀ ≤ x) (h1 : x ≤ t)
    (rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x → y w g = y s₀ g) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C f k) (e2 : v x = L - S f k) (oth : ∀ q ∈ H, q ≠ f → y x q = L ∨ y x q = L - ρ q)
    (yν : y x ν = L - ρ ν) : Disc L (P' x) (v' x) ∨ Rim H A d (P x) (v x) L L (P' x) (v' x) := by
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have h₀ : 0 < P x ∧ v x < L ∧ P x ^ 2 + (L - v x) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have self : Disc L (P x) (v x) ∨ Rim H A d (P x) (v x) L L (P x) (v x) := .inr (.inr ⟨rfl, rfl, rfl⟩)
  rcases F.leg h0 h1 with ⟨⟨h, h'⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · rw [h, h']; exact self
  obtain ⟨γ, g0, g1, p1, p2, -⟩ := way x w2.le le_rfl
  rcases m with ⟨h, h'⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨h, h', -⟩ | ⟨h, h', h3⟩
  · have q1 : P' x = P x := by rw [p1, h]; ring
    have q2 : v' x = v x := by rw [p2, h']; ring
    rw [q1, q2]; exact self
  · obtain ⟨q, hq, qν, qf⟩ := three f hf fν
    have rq := (F.sg.nums hq).2.2.2
    have d0 := (F.sg.nums hj).2.1
    have d3 := (F.sg.nums hj).2.2.1
    have hv : v x ≤ X' ∧ X' - 1 / 3 ≤ v x := by
      obtain ⟨n1, n2⟩ := F.ray_near hj (X := X') a0 a1
      obtain ⟨n3, n4⟩ := F.ray_near hj (X := X') a0' a1'
      rw [p2, b2, b4]
      constructor <;> nlinarith
    have eX : X' = L := by
      have := (rest q hq qν w₀ w1 w2.le).trans (rest q hq qν x h0 le_rfl).symm
      rcases all q hq with h | h <;> rcases oth q hq qf with h' | h' <;> linarith
    subst eX
    rw [b3, b4]; exact spot_ray F.fan hj a0' a1'
  · have q2 : v' x = v x := by rw [p2, h]; ring
    have q1 : P' x ≤ P x := by rw [p1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h')]
    rw [q2]; exact spot_break F.fan h₀ self q1 (nn x h0 h1)
  · -- a dive does not end in a call beside the nearest follower
    exfalso
    have rν := (F.sg.nums F.mem).2.2.2
    have hP : ∀ w, w₀ ≤ w → w ≤ x → P w = P w₀ := fun w h4 h5 => by
      obtain ⟨γ', -, -, e, -⟩ := way w h4 h5
      rw [e, h]; ring
    have hvx : v x ≤ v w₀ := by rw [p2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h')]
    obtain ⟨sp, own⟩ := F.sg.sep F.mem F.min
    have same := F.same F.mem w1 w2.le h1 fun w h4 h5 => fun ⟨X, k', k1', k2', e, _⟩ => by
      have := own k' k1' k2'
      rw [← e, hP w h4 h5.le, ← hP x w2.le le_rfl, e1] at this
      exact absurd (sp f hf fν k k1 k2) (not_lt.2 this)
    have dν := h3 ν (F.sub F.mem)
    have sx := F.sink x h0 h1 ν F.mem
    have pa : ∀ {a}, (∀ g ∈ H, g ≠ ν → ∀ k, 1 ≤ k → k ≤ M → C g k < a) → P w₀ < a := fun h4 => by rw [← hP x w2.le le_rfl, e1]; exact h4 f hf fν k k1 k2
    obtain ⟨a, a1, -, ⟨T, -⟩ | K⟩ := F.half w₀ w1 (w2.le.trans h1)
    · rcases (F.sink w₀ w1 (w2.le.trans h1) ν F.mem).eq_or_lt with h4 | h4
      · rw [same, h4] at sx; linarith
      · rcases T.pend h4 with h5 | ⟨X₁, x1, -, x3, x4 | ⟨-, x4⟩⟩
        · linarith [h5.1]
        · rw [same] at sx; linarith
        · obtain ⟨-, -, -, g, hg, h5⟩ := x4 (pa a1)
          linarith [h3 g hg]
    · linarith [K.1]

/-- **At most one follower beside the nearest one is called for a wrong rank** from a rest on. -/
theorem wrong_one (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P' w) :
    ∃ q₀, ∀ f ∈ H, f ≠ ν → f ≠ q₀ → ∀ x, s₀ ≤ x → x < t → Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) → y x ν + ρ ν - ρ f ≤ z (x + 1) f := by
  by_cases hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ ν ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f)
  swap
  · exact ⟨ν, fun f hf fν _ x h0 h1 hc => absurd ⟨x, h0, h1, f, hf, fν, hc⟩ hex⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := id hc₀
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  have yν := near ν F.mem (F.min f₀ hf₀ f0ν)
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have h₀ : 0 < P x₀ ∧ v x₀ < L₀ ∧ P x₀ ^ 2 + (L₀ - v x₀) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have hL₀ : y x₀ ν + ρ ν = L₀ := by rw [yν]; ring
  have rν := (F.sg.nums F.mem).2.2.2
  have spots : ∀ w, x₀ ≤ w → w ≤ t → (Disc (y w ν + ρ ν) (P w) (v w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P w) (v w)) ∧
      (Disc (y w ν + ρ ν) (P' w) (v' w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P' w) (v' w)) := by
    intro w h
    induction w, h using Nat.le_induction with
    | base =>
      intro _
      rw [hL₀]
      exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), first_spot F three nn hf₀ f0ν x0 x1.le rest k1 k2 e1 e2 oth yν⟩
    | succ w h ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hL : y (w + 1) ν + ρ ν ≤ y w ν + ρ ν := by linarith [(F.fall w (by omega) h1 ν F.mem).1]
      rcases F.lead w (by omega) h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
      · rw [a1, a2, a3, a4]
        exact ⟨spot_drop F.fan h₀ hL (spot_mix F.fan h₀ b0 b1 i1 i2), spot_drop F.fan h₀ hL i2⟩
      rw [a1, a2]
      refine ⟨spot_drop F.fan h₀ hL i1, spot_drop F.fan h₀ hL ?_⟩
      have lw := (low_on F hf₀ f0ν x0 hc₀ h (by omega)).1
      rcases m with ⟨m1, m2⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨-, -, m3⟩
      · rw [m1, m2]; exact i1
      · have : X' = y w ν + ρ ν := by
          have := (F.ray_near hj (X := X') a0 a1).1
          rcases all ν F.mem with h5 | h5 <;> linarith
        subst this
        rw [b3, b4]; exact spot_ray F.fan hj a0' a1'
      · rw [m1]; exact spot_break F.fan h₀ i1 m2 (nn _ (by omega) h1)
      · linarith [m3 ν (F.sub F.mem)]
  refine ⟨f₀, fun f hf fν ff x h1 h2 hc => ?_⟩
  have h3 : x₀ ≤ x := not_lt.1 fun h => before x h1 h f hf fν hc
  obtain ⟨X, k, k1', k2', e1', e2', -, near', -, land⟩ := hc
  have eX : y x ν + ρ ν = X := by rw [near' ν F.mem (F.min f hf fν)]; ring
  obtain ⟨c0', c1', c2'⟩ := F.sg.pos f hf k k1' k2'
  have hs := (spots x h3 h2.le).1
  rw [eX, e1', e2'] at hs
  rw [eX, F.sg.row f hf]
  rcases hs with ⟨h, h5, h6, -, h7⟩ | ⟨g, hg, h5, -⟩ | ⟨h5, -⟩
  · exfalso; nlinarith
  · rw [(F.sg.own g hg).1] at h5
    obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hf hg k1' k2' (F.sg.rk1 g hg) (F.sg.rkM g hg) h5
    exact land
  · rw [e1] at h5
    exact absurd (same_point F.fan F.sg hf hf₀ k1' k2' k1 k2 h5).1 ff

end numbers

/-! ## 2. The two halves of a run -/

section runs

open SevenLooseCut (inA fan_of on_in)
open SevenSeenService (halfOf mem_half below far sigD on_iff same_half)
open SevenLooseHalves (folls mem_folls nearest_ex)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastHomeInside (ptC ptS raw_of Flow Cal)
open SevenLastBadInside (Shown gate svc_foll reach_ge others_of)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

/-- A leader in a service is not above the level. -/
theorem reach_le {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {β X v : ℝ} {q : ℝ × ℝ} (tm : Team x col e) (ho : ¬ Odd n) (hβ : Base n β) (hc : ∀ j, c j ∈ palette col)
    (h : Reach n (palette col) (Shown x c v) β X q) : q.2 ≤ X := by
  rcases h with rfl | ⟨q', hq, hf, hw, ⟨s, s0, s1, -, h2⟩, -⟩
  · exact le_rfl
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have h3 : (sigOf n (palette col) β X (((x j).1, (x j).2 - v), c j)).2 < X := (SevenRowGroups.sig_point tm.n5 ho hβ (tm.onCol hf) hw hf (rk_pos (hc j)) (rk_le _ _)).2.1
    nlinarith

/-- **What the open gate of `f` says of the other half.**  The leader `l'` of `f` is strictly inside, and the other followers of its half fit `Ξ`.  Then `f` has read `Ξ`, and the half of `b` is as `Sees` says. -/
theorem sees_of_gate {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {c : Fin n → Fin m} {b b' X₀ Ξ : ℝ} {l l' f ν : Fin n} (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l)
    (hl' : Leads x b' l') (ne : b ≠ b') (ins : offs b' (x l').1 < 0) (hin : offs b (x l).1 ≤ 0) (hf : f ∈ halfOf x b') (hc : ∀ j, c j ∈ palette col) (hcf : ∀ q, q ≠ f → Foll n (x q).1 → c q = col q)
    (hG : InService n (palette col) (Shown x c (x f).2) X₀ ∨ InFinal n (palette col) (Shown x c (x f).2) X₀) (lo : Ξ - 1 / 3 ≤ (x l').2) (hi : (x l').2 ≤ Ξ)
    (oth : ∀ q ∈ halfOf x b', q ≠ f → (x q).2 = Ξ ∨ (x q).2 = Ξ - below col q) (hν : ν ∈ halfOf x b) (min : ∀ g ∈ halfOf x b, g ≠ ν → far x b ν < far x b g) :
    Sees (halfOf x b) (inA col x b) (sigD col x b) (below col) ν Ξ (fun g => (x g).2) (-offs b (x l).1) (x l).2 := by
  have h0 := SevenRowGroups.ne_zero tm.n5 ho hl.1
  have h0' := SevenRowGroups.ne_zero tm.n5 ho hl'.1
  have F := fan_of (col := col) tm ho (by omega) hl.1 h0
  have rb : ∀ X q, rowOf col X q = X - below col q := fun X q => by unfold rowOf row below; ring
  have nh : (x l').1 ≠ b' := fun h => by rw [h, offs_base h0'] at ins; exact lt_irrefl _ ins
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X₀ + (x f).2 := ⟨_, rfl⟩
  have right : ∀ q, q ≠ f → Foll n (x q).1 → Right (palette col) X₀ (((x q).1, (x q).2 - (x f).2), c q) → (x q).2 = Y - below col q := fun q hq hqf h => by
    have h : (x q).2 - (x f).2 = row X₀ (rk (palette col) (c q)) := h
    rw [hcf q hq hqf] at h
    unfold row at h; unfold below; rw [hY]; linarith
  -- the leader of `f`, the followers, and the other leader
  obtain ⟨R', foll, lead⟩ : Reach n (palette col) (Shown x c (x f).2) b' X₀ ((x l').1, (x l').2 - (x f).2) ∧
      (∀ q, q ≠ f → Foll n (x q).1 → (x q).2 = Y ∨ (x q).2 = Y - below col q ∨
        ∃ β p, Leads x β p ∧ Own β (x q).1 ∧ x p = signalFor col x β Y q ∧ Y - below col q ≤ (x q).2 ∧ (x q).2 ≤ Y) ∧
      (Reach n (palette col) (Shown x c (x f).2) b X₀ ((x l).1, (x l).2 - (x f).2) ∨
        (x l).1 = b ∧ (x l).2 ≤ Y ∧ ∀ q, q ≠ f → Foll n (x q).1 → (x q).2 = Y - below col q) := by
    rcases hG with hI | hF
    · refine ⟨hI.2.2 b' hl'.1 _ (Shown.mem l') hl'.2, fun q hq hqf => ?_, .inl (hI.2.2 b hl.1 _ (Shown.mem l) hl.2)⟩
      rcases svc_foll (hcf q hq hqf) hqf hI with h | h | ⟨β, p, h1, h2, h3, h4, h5⟩
      · exact .inl (by rw [hY]; exact h)
      · exact .inr (.inl (by rw [hY, ← rb]; exact h))
      · exact .inr (.inr ⟨β, p, h1, h2, by rw [hY]; exact h3, by rw [hY, ← rb]; exact h4.le, by rw [hY]; exact h5.le⟩)
    · obtain ⟨all, h1⟩ : (∀ q ∈ Shown x c (x f).2, Foll n q.1.1 → Right (palette col) X₀ q) ∧ Reach n (palette col) (Shown x c (x f).2) b' X₀ ((x l').1, (x l').2 - (x f).2) := by
        rcases hF.2 b' hl'.1 _ (Shown.mem l') hl'.2 with h | h | h | ⟨h, h1 | h1⟩
        · exact absurd h.2.1 nh
        · exact absurd (congrArg Prod.fst h) nh
        · exact absurd h.1 nh
        · exact ⟨h, h1⟩
        · exact absurd h1.2.1 nh
      have al : ∀ q, q ≠ f → Foll n (x q).1 → (x q).2 = Y - below col q := fun q hq hqf => right q hq hqf (all _ (Shown.mem q) hqf)
      refine ⟨h1, fun q hq hqf => .inr (.inl (al q hq hqf)), ?_⟩
      have rk0 : ∀ k : ℕ, row X₀ k ≤ X₀ := fun k => by unfold row; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
      rcases hF.2 b hl.1 _ (Shown.mem l) hl.2 with h | h | h | ⟨-, h1 | h1⟩
      · have h2 : (x l).2 - (x f).2 = row X₀ _ := h.2.2
        exact .inr ⟨h.2.1, by have := rk0 (rk (palette col) (c l)); rw [hY]; linarith, al⟩
      · have h2 : (x l).2 - (x f).2 = X₀ := congrArg Prod.snd h
        exact .inr ⟨congrArg Prod.fst h, by rw [hY]; linarith, al⟩
      · have h2 : (x l).2 - (x f).2 ≤ X₀ := h.2.2.1
        exact .inr ⟨h.1, by rw [hY]; linarith, al⟩
      · exact .inl h1
      · have h2 : (x l).2 - (x f).2 ≤ X₀ := h1.2.2.2
        exact .inr ⟨h1.2.1, by rw [hY]; linarith, al⟩
  -- the level is `Ξ`
  have eY : Y = Ξ := by
    have r1 : X₀ - 1 / 3 ≤ (x l').2 - (x f).2 := reach_ge R'
    have r2 : (x l').2 - (x f).2 ≤ X₀ := reach_le tm ho hl'.1 hc R'
    obtain ⟨q₁, q₂, q12, q1f, q2f, ⟨f1, o1⟩, f2, o2⟩ := others_of tm ho n8 hl'.1 f
    have key : ∀ q, q ≠ f → Foll n (x q).1 → Own b' (x q).1 → Y = Ξ ∨ x l' = signalFor col x b' Y q := fun q hq hqf hqo => by
      have rq : (3 / 2 : ℝ) ≤ below col q := by
        have : (1 : ℝ) ≤ rk (palette col) (col q) := SevenLastBadInside.rank_ge col q
        unfold below; linarith
      have h1 := oth q (mem_half.2 ⟨hqf, hqo⟩) hq
      rcases foll q hq hqf with h | h | ⟨β, p, hp, h2, h3, -⟩
      · left; rcases h1 with h1 | h1 <;> linarith
      · left; rcases h1 with h1 | h1 <;> linarith
      · obtain rfl := own_unique hp.1 hl'.1 (tm.onCol hqf) h2 hqo
        obtain rfl := tm.lead_one hp hl'
        exact .inr h3
    rcases key q₁ q1f f1 o1 with h | h
    · exact h
    rcases key q₂ q2f f2 o2 with h' | h'
    · exact h'
    exact absurd (tm.signal_inj (Ξ := Y) hl'.1 f1 o1 f2 o2 zero_le_one le_rfl (by rw [onWay_one, ← h, h'])).2 q12
  have notf : ∀ {q}, q ∈ halfOf x b → q ≠ f := fun hq h => ne (own_unique hl.1 hl'.1 (tm.onCol (mem_half.1 hq).1) (mem_half.1 hq).2 (h ▸ (mem_half.1 hf).2))
  have P0 : 0 ≤ -offs b (x l).1 := by linarith
  -- the place of the leader as a point of a ray
  have ray : ((x l).1 = b ∧ (x l).2 ≤ Y) ∨ ∃ j ∈ halfOf x b, (∃ s, 0 ≤ s ∧ s ≤ 1 ∧ SevenSeenService.On (inA col x b j) (sigD col x b j) Y s (-offs b (x l).1) (x l).2) ∧
      ∀ q ∈ halfOf x b, far x b q < far x b j → (x q).2 = Y - below col q := by
    rcases lead with h | ⟨h1, h2, -⟩
    swap
    · exact .inl ⟨h1, h2⟩
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, e1, e2⟩, near⟩
    · refine .inl ⟨congrArg Prod.fst h, ?_⟩
      have : (x l).2 - (x f).2 = X₀ := congrArg Prod.snd h
      rw [hY]; linarith
    obtain ⟨j, rfl⟩ := Shown.ex hq
    have hj : j ∈ halfOf x b := mem_half.2 ⟨hqf, hqo⟩
    refine .inr ⟨j, hj, ⟨s, s0, s1, on_in h0 (on_iff.2 ?_)⟩, fun q hq hlt => right q (notf hq) (mem_half.1 hq).1 (near _ (Shown.mem q) (mem_half.1 hq).1 (mem_half.1 hq).2 hlt)⟩
    have e1 : (x l).1 - b = s * ((sigOf n (palette col) b X₀ (((x j).1, (x j).2 - (x f).2), c j)).1 - b) := e1
    have e2 : (x l).2 - (x f).2 - X₀ = s * ((sigOf n (palette col) b X₀ (((x j).1, (x j).2 - (x f).2), c j)).2 - X₀) := e2
    unfold sigOf at e1 e2
    rw [hcf j (notf hj) hqf] at e1 e2
    unfold onWay signalFor
    refine Prod.ext ?_ ?_
    · simp only [sig] at e1 ⊢; linarith
    · simp only [sig] at e2 ⊢; rw [hY]; linarith
  subst eY
  obtain ⟨a0, d0⟩ := F.pos ν hν
  refine ⟨P0, ?_, fun q hq => ?_⟩
  · rcases ray with ⟨h1, h2⟩ | ⟨j, hj, ⟨s, s0, s1, e1, e2⟩, -⟩
    · rw [h1, offs_base h0]; linarith
    · obtain ⟨a1, d1⟩ := F.pos j hj
      have key : sigD col x b ν * inA col x b j ≤ sigD col x b j * inA col x b ν := by
        by_cases h : j = ν
        · rw [h]
        · have h1 := F.turn ν hν j hj (min j hj h)
          have h2 := F.norm ν hν
          have h3 := F.norm j hj
          have h4 : inA col x b j ≤ inA col x b ν := by nlinarith
          nlinarith
      have : inA col x b j * (sigD col x b ν / inA col x b ν) ≤ sigD col x b j := by
        rw [mul_div_assoc', div_le_iff₀ a0]; linarith
      rw [e1, e2]
      have := mul_le_mul_of_nonneg_left this s0
      linarith
  · rcases foll q (notf hq) (mem_half.1 hq).1 with h | h | ⟨β, p, hp, h2, h3, h4, h5⟩
    · exact .inl h
    · exact .inr (.inl h)
    obtain rfl := own_unique hp.1 hl.1 (tm.onCol (mem_half.1 hq).1) h2 (mem_half.1 hq).2
    obtain rfl := tm.lead_one hp hl
    have on1 : SevenSeenService.On (inA col x β q) (sigD col x β q) Y 1 (-offs β (x p).1) (x p).2 := on_in h0 (on_iff.2 (by rw [onWay_one]; exact h3))
    obtain ⟨e1, e2⟩ := on1
    rw [one_mul] at e1 e2
    refine .inr (.inr ⟨h4, h5, e1, e2, fun hne => ?_⟩)
    obtain ⟨a1, d1⟩ := F.pos q hq
    rcases ray with ⟨h6, -⟩ | ⟨j, hj, ⟨s, s0, s1, o1, o2⟩, near⟩
    · rw [h6, offs_base h0] at e1; linarith
    have s0' : 0 < s := s0.lt_of_ne fun h => by rw [← h] at o1; linarith
    obtain ⟨-, rfl⟩ := F.ray hj hq s0' one_pos ⟨o1, o2⟩ ⟨by rw [one_mul]; exact e1, by rw [one_mul]; exact e2⟩
    exact near ν hν (min j hj hne)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ}

/-- **One half of a run in numbers**, from a rest at `s₀` to `t`: the leader `p` on the base `β`, the nearest follower `ν`. -/
structure Side (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p ν : Fin w.1.n) (s₀ t : ℕ) : Prop where
  flow : Flow (halfOf (plc r α c s₀) β) (folls (plc r α c s₀)) (inA w.1.col (plc r α c s₀) β) (sigD w.1.col (plc r α c s₀) β) (below w.1.col) (far (plc r α c s₀) β)
    (fun g => rk (palette w.1.col) (w.1.col g)) (palette w.1.col).card (ptC (plc r α c s₀) w.1.col β) (ptS (plc r α c s₀) w.1.col β) ν
    (fun u g => (plc r α c u g).2) (fun u g => (tgt r α c u g).2) (fun u => -offs β (plc r α c u p).1) (fun u => (plc r α c u p).2) (fun u => -offs β (tgt r α c u p).1) (fun u => (tgt r α c u p).2) s₀ t
  three : ∀ j ∈ halfOf (plc r α c s₀) β, j ≠ ν → ∃ f ∈ halfOf (plc r α c s₀) β, f ≠ ν ∧ f ≠ j
  ex : ∃ q, q ∈ halfOf (plc r α c s₀) β ∧ q ≠ ν
  nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ -offs β (tgt r α c w p).1

/-- A call of `f` at `x` in the half of the leader `p`, in numbers. -/
def Rung (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (p : Fin w.1.n) (s₀ x : ℕ) (f : Fin w.1.n) : Prop :=
  Cal (halfOf (plc r α c s₀) β) (below w.1.col) (far (plc r α c s₀) β) (palette w.1.col).card (ptC (plc r α c s₀) w.1.col β) (ptS (plc r α c s₀) w.1.col β) f
    (fun g => (plc r α c x g).2) (-offs β (plc r α c x p).1) (plc r α c x p).2 (tgt r α c (x + 1) f).2

/-- Two followers of rank `1`, one of them the nearest, on their rows under `X`. -/
def Pair (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (ν : Fin w.1.n) (s₀ x : ℕ) (X : ℝ) : Prop :=
  ∃ j ∈ halfOf (plc r α c s₀) β, j ≠ ν ∧ rk (palette w.1.col) (w.1.col ν) = 1 ∧ rk (palette w.1.col) (w.1.col j) = 1 ∧ (plc r α c x ν).2 = X - below w.1.col ν ∧ (plc r α c x j).2 = X - below w.1.col j

/-- **The half of `l'` from a rest to the first last step.** -/
theorem side_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hE : r.EpochsBetween (N + 2 + 1) t T)
    (st : s₀ ≤ t) (h0 : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v) :
    ∃ ν, Side r α c b' l' ν s₀ t := by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hH
  have R := raw_of (N := N) O (by omega) hB0 hR (by linarith) hE st h0 (fun u h1 h2 => (JK u h1 h2).2.loose) (fun u h1 h2 => ⟨(JK u h1 h2).1.1.1, (JK u h1 h2).1.2.1⟩) first
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  obtain ⟨ν, a, V, q, hq⟩ := nearest_ex tm₀ (D.cells s₀) (by omega) D.even (D.lead' s₀).1
  refine ⟨ν, R.flow V.mem V.min hq, fun j hj jν => ?_, ⟨q, hq⟩, fun w h1 h2 => by linarith [(JK w h1 h2).1.2.2]⟩
  have h5 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
  have h6 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
  have h7 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
  obtain ⟨h8, h9⟩ := Finset.mem_erase.1 hf
  obtain ⟨h9, h10⟩ := Finset.mem_erase.1 h9
  exact ⟨f, h10, h9, h8⟩

/-- **A call at `x` of a follower `f` of the half of `l'`**, before the first last step: its level `X`, and what it says of the heights of both leaders at `t`. -/
theorem called_level (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t) (h0 : s₀ ≤ x) (h1 : x < t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (hf : f ∈ halfOf (plc r α c s₀) b') (hc : SevenLooseCut.Called r α c x f) :
    Rung r α c b' l' s₀ x f ∧ ∃ X, (∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → (plc r α c x q).2 = X ∨ (plc r α c x q).2 = X - below w.1.col q) ∧ (f ≠ ν' → (plc r α c x ν').2 = X - below w.1.col ν') ∧
      (plc r α c x f).2 ≤ X ∧ X - 5 / 2 ≤ (tgt r α c (x + 1) f).2 ∧ ((plc r α c t l').2 ≤ X ∨ Pair r α c b' ν' s₀ x X) ∧ ((plc r α c t l).2 ≤ X ∨ Pair r α c b ν s₀ x X) := by
  have D := O.duo
  obtain ⟨hi, hlk, hz⟩ := hc
  obtain ⟨e0, e1, hT⟩ := D.look hlk
  have F := S'.flow
  have G := S.flow
  have nz : (tgt r α c (x + 1) f).2 ≠ (tgt r α c x f).2 := by
    have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) hi) (by rw [e1]; exact hz)
    rwa [e1, ← e0] at this
  have hC := (F.foll x h0 h1 f hf).resolve_left nz
  refine ⟨hC, ?_⟩
  obtain ⟨X, k, k1, k2, p1, p2, oth, near, le, land⟩ := hC
  have hin := (JK x h0 h1.le).all D
  have tm := SevenLoosePending.team_le D hin
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl (h0.trans h1.le)).all D)
  have colm : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → (plc r α c x q).1 = (plc r α c s₀ q).1 := fun {γ q} hq => D.column x fun β hβ hw => tm₀.not_foll ⟨hβ, hw⟩ (mem_half.1 hq).1
  have hh : ∀ γ, halfOf (plc r α c x) γ = halfOf (plc r α c s₀) γ := fun γ => by ext q; rw [same_half tm₀ tm, mem_half]
  obtain ⟨c0, c1, -⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have k3 : (k : ℝ) ≤ 2 := by rw [card] at k2; exact_mod_cast k2
  have ins : offs b' (plc r α c x l').1 < 0 := by linarith
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait (h1.le.trans tT)) (SevenLooseOver.no_home hin D.even D.n5) hi.foll hT).resolve_left hz
  have V := sees_of_gate (ν := ν) tm D.even n8 (D.lead x) (D.lead' x) D.ne ins (JK x h0 h1.le).1.1 (by rw [hh]; exact hf) hd hdf hG (Ξ := X) (by linarith) (by linarith)
    (fun q hq hqf => oth q (by rwa [hh] at hq) hqf) (by rw [hh]; exact G.mem) (fun q hq hne => by
      rw [hh] at hq
      have := G.min q hq hne
      unfold far at this ⊢
      rwa [colm hq, colm G.mem])
  have V' : Sees (halfOf (plc r α c s₀) b) (inA w.1.col (plc r α c s₀) b) (sigD w.1.col (plc r α c s₀) b) (below w.1.col) ν X (fun g => (plc r α c x g).2) (-offs b (plc r α c x l).1) (plc r α c x l).2 := by
    have num : ∀ q ∈ halfOf (plc r α c s₀) b, _ := fun q hq => SevenLoosePending.sigNum_eq (col := w.1.col) (b := b) (colm hq)
    obtain ⟨v1, v2, v3⟩ := V
    rw [(num ν G.mem).1, (num ν G.mem).2] at v2
    refine ⟨v1, v2, fun q hq => ?_⟩
    have := v3 q (by rw [hh]; exact hq)
    rwa [(num q hq).1, (num q hq).2] at this
  obtain ⟨q, hq⟩ := S.ex
  obtain ⟨q', hq'⟩ := S'.ex
  refine ⟨X, oth, fun h => near ν' F.mem (F.min f hf h), le, by linarith, ?_, ?_⟩
  · exact level_own F card S'.three hq' h0 h1 hf k1 k2 p1 p2 oth near le land |>.imp_right fun ⟨j, h1, h2, h3, h4, h5, h6⟩ => ⟨j, h1, h2, h3, h4, h5, h6⟩
  · exact level_other G card S.three hq h0 h1.le V' |>.imp_right fun ⟨j, h1, h2, h3, h4, h5, h6⟩ => ⟨j, h1, h2, h3, h4, h5, h6⟩

end runs

/-! ## 3. The leaders at the last step, from the gate of `g` -/

section views

open SevenSeenService (halfOf mem_half)
open SevenLastBadInside (Shown svc_foll fin_level Two)
open SevenLastFalls (Views)
open SevenLastDown (look_why)
open SevenMixed (sig_off Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X X₀ ζ : ℝ} {g i₁ i₂ i₃ k k' p p' q : Fin n} {la mu : Fin m} {z : ℝ × ℝ}

/-- `k` gives a last signal to the leader of `β`, if all followers of the colour `la`, and `g`, count: it is the closest of them, `1/4` under the row in its own half, `1/4` above it across. -/
def Beckons (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (la : Fin m) (g : Fin n) (X β : ℝ) (k : Fin n) : Prop :=
  Foll n (x k).1 ∧ (k ≠ g → col k = la) ∧ (∀ j, Foll n (x j).1 → (j = g ∨ col j = la) → |(x k).1 - β| ≤ |(x j).1 - β|) ∧
    (((x k).2 = X - (rk (palette col) la + 1 / 2) - 1 / 4 ∧ Own β (x k).1) ∨ ((x k).2 = X - (rk (palette col) la + 1 / 2) + 1 / 4 ∧ ¬ Own β (x k).1))

/-- **The leader of `β` is at the level `X`, or somebody beckons it**, if it is over the rows as `hv` says.  Three followers beside `g` are on the row of the other colour `mu`. -/
theorem at_level (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ β p, Leads x β p → (x p).1 = β) (hg : Foll n (x g).1) (hc : ∀ j, c j ∈ palette col) (hcf : ∀ q, q ≠ g → Foll n (x q).1 → c q = col q)
    (hG : InService n (palette col) (Shown x c (x g).2) X₀ ∨ InFinal n (palette col) (Shown x c (x g).2) X₀) (mem : ∀ a ∈ palette col, a = mu ∨ a = la)
    (hr : (rk (palette col) la = 1 ∧ rk (palette col) mu = 2) ∨ (rk (palette col) la = 2 ∧ rk (palette col) mu = 1))
    (hm : ∀ j, j ≠ g → Foll n (x j).1 → col j = mu → (x j).2 = X - (rk (palette col) mu + 1 / 2)) (og : |(x g).2 - (X - (rk (palette col) la + 1 / 2))| ≤ 1 / 4)
    (h1 : i₁ ≠ g ∧ Foll n (x i₁).1 ∧ col i₁ = mu) (h2 : i₂ ≠ g ∧ Foll n (x i₂).1 ∧ col i₂ = mu) (h3 : i₃ ≠ g ∧ Foll n (x i₃).1 ∧ col i₃ = mu) (n12 : i₁ ≠ i₂) (n13 : i₁ ≠ i₃) (n23 : i₂ ≠ i₃) (hp : Leads x β p)
    (hv : X - 3 / 2 < (x p).2 ∨ (rk (palette col) la = 2 ∧ X - 5 / 2 < (x p).2 ∧ (x g).2 < X - 5 / 2 ∧ Own β (x g).1)) : (x p).2 = X ∨ ∃ k, Beckons x col la g X β k := by
  obtain ⟨o1, o2⟩ := abs_le.1 og
  have hp1 := home β p hp
  have far : ∀ {γ q k}, Leads x γ q → Foll n (x k).1 → Own γ (x k).1 → ∀ {Z}, (x q).1 ≠ (sig n (palette col).card γ Z (x k).1 (rk (palette col) (c k))).1 := fun {γ q k} hq hk hko {Z} h =>
    sig_off hq.1 (tm.onCol hk) hko hk (rk_pos (hc _)) (rk_le (palette col) _) (h.symm.trans (home _ _ hq))
  have reach : Reach n (palette col) (Shown x c (x g).2) β X₀ ((x p).1, (x p).2 - (x g).2) → X₀ + (x g).2 = X → (x p).2 = X := fun h eX => by
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have e1 : (x p).1 - β = s * ((sig n (palette col).card β X₀ (x j).1 (rk (palette col) (c j))).1 - β) := e1
      have e2 : (x p).2 - (x g).2 - X₀ = s * ((sigOf n (palette col) β X₀ (((x j).1, (x j).2 - (x g).2), c j)).2 - X₀) := e2
      have s0 : s = 0 := by
        rw [hp1, sub_self] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_right fun h => far hp hqf hqo (Z := X₀) (by rw [hp1]; linarith)
      rw [s0, zero_mul] at e2; linarith
  rcases hG with hI | hF
  · left
    refine reach (hI.2.2 β hp.1 _ (Shown.mem p) hp.2) ?_
    have y1 := hm i₁ h1.1 h1.2.1 h1.2.2
    rcases svc_foll (hcf i₁ h1.1 h1.2.1) h1.2.1 hI with h | h | ⟨γ, q, hq, hqo, h, -⟩
    · exfalso
      rcases hI.2.1 _ (Shown.mem g) hg with (h' | h') | ⟨γ, hγ, hgo, -, q, hq, hw, h'⟩
      · have h' : (x g).2 - (x g).2 = X₀ := h'
        rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at o1 o2 <;> rw [r2] at y1 <;> push_cast at o1 o2 y1 <;> linarith
      · have h' : (x g).2 - (x g).2 = X₀ - (rk (palette col) (c g) + 1 / 2) := h'
        have r0 : (1 : ℝ) ≤ rk (palette col) (c g) := by exact_mod_cast rk_pos (hc g)
        rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at o1 o2 <;> rw [r2] at y1 <;> push_cast at o1 o2 y1 <;> linarith
      · obtain ⟨j, rfl⟩ := Shown.ex hq
        exact far ⟨hγ, hw⟩ hg hgo (Z := X₀) (by have h4 := congrArg Prod.fst h'; exact h4)
    · have h : (x i₁).2 = X₀ + (x g).2 - (rk (palette col) (col i₁) + 1 / 2) := h
      rw [h1.2.2] at h; linarith
    · exact absurd (by rw [hcf i₁ h1.1 h1.2.1]; exact congrArg Prod.fst h) (far hq h1.2.1 hqo (Z := X₀ + (x g).2))
  -- the final phase: two of the three are in one half
  have pair : ∀ i j, i ≠ j → (i ≠ g ∧ Foll n (x i).1 ∧ col i = mu) → (j ≠ g ∧ Foll n (x j).1 ∧ col j = mu) → (∃ γ, Base n γ ∧ Own γ (x i).1 ∧ Own γ (x j).1) → X₀ + (x g).2 = X := fun i j ij hi hj hh => by
    have W : Two x (X - (rk (palette col) mu + 1 / 2)) i j := ⟨ij, hi.2.1, hj.2.1, hh, hm i hi.1 hi.2.1 hi.2.2, hm j hj.1 hj.2.1 hj.2.2⟩
    have := fin_level tm ho W (hcf i hi.1 hi.2.1) (hcf j hj.1 hj.2.1) hi.2.2 hj.2.2 hF
    linarith
  have eX : X₀ + (x g).2 = X := by
    obtain ⟨γ, hγ⟩ := Team.base_ex n
    obtain ⟨γ', hγ', hne⟩ : ∃ γ', Base n γ' ∧ γ' ≠ γ := by
      have h0 := SevenRowGroups.half_pos tm.n5
      rcases (base_even ho).1 hγ with h | h
      · exact ⟨-half n, (base_even ho).2 (.inr rfl), by rw [h]; intro h'; linarith⟩
      · exact ⟨half n, (base_even ho).2 (.inl rfl), by rw [h]; intro h'; linarith⟩
    have side : ∀ i, Own γ (x i).1 ∨ Own γ' (x i).1 := fun i => by
      by_contra h
      obtain ⟨h4, h5⟩ := not_or.1 h
      exact hne (not_own_one hγ' hγ h5 h4)
    rcases side i₁ with a1 | a1 <;> rcases side i₂ with a2 | a2 <;> rcases side i₃ with a3 | a3
    · exact pair i₁ i₂ n12 h1 h2 ⟨γ, hγ, a1, a2⟩
    · exact pair i₁ i₂ n12 h1 h2 ⟨γ, hγ, a1, a2⟩
    · exact pair i₁ i₃ n13 h1 h3 ⟨γ, hγ, a1, a3⟩
    · exact pair i₂ i₃ n23 h2 h3 ⟨γ', hγ', a2, a3⟩
    · exact pair i₂ i₃ n23 h2 h3 ⟨γ, hγ, a2, a3⟩
    · exact pair i₁ i₃ n13 h1 h3 ⟨γ', hγ', a1, a3⟩
    · exact pair i₁ i₂ n12 h1 h2 ⟨γ', hγ', a1, a2⟩
    · exact pair i₁ i₂ n12 h1 h2 ⟨γ', hγ', a1, a2⟩
  have offs' : ∀ j, off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - (X - (rk (palette col) (c j) + 1 / 2)) := fun j => by
    unfold off row; simp only; linarith
  -- `g` is shown with the colour of the leaders
  have cg : c g = la := by
    refine (mem _ (hc g)).resolve_left fun h => ?_
    have h4 := (hF.1 _ (Shown.mem g) hg).1
    rw [offs', h] at h4
    obtain ⟨h5, h6⟩ := abs_le.1 h4
    rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at o1 o2 <;> rw [r2] at h5 h6 <;> push_cast at o1 o2 h5 h6 <;> linarith
  rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h | h | ⟨-, -, -, q, hq, hqf, hqc, hC, hq4⟩ | ⟨-, h | h⟩
  · exfalso
    have h4 : (x p).2 - (x g).2 = X₀ - (rk (palette col) (c p) + 1 / 2) := h.2.2
    have r0 : (1 : ℝ) ≤ rk (palette col) (c p) := by exact_mod_cast rk_pos (hc p)
    rcases hv with h5 | ⟨r2, h5, h6, h7⟩
    · linarith
    have ne : off (palette col) X₀ (((x g).1, (x g).2 - (x g).2), c g) ≠ 0 := by rw [offs', cg, r2]; push_cast; intro h; linarith
    obtain ⟨γ, q, hq, hw, hqc, hC⟩ := ((hF.1 _ (Shown.mem g) hg).2 ne).2.1
    obtain ⟨j, rfl⟩ := Shown.ex hq
    have hγ : γ = β := by
      rcases hC.2.2 with ⟨-, h8⟩ | ⟨h8, -⟩
      · exact own_unique hC.1 hp.1 (tm.onCol hg) h8 h7
      · rw [offs', cg, r2] at h8; push_cast at h8; linarith
    subst hγ
    obtain rfl := tm.lead_one ⟨hC.1, hw⟩ hp
    have hqc : c j = c g := hqc
    rw [hqc, cg, r2] at h4; push_cast at h4; linarith
  · left
    have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
    linarith
  · right
    obtain ⟨k, rfl⟩ := Shown.ex hq
    have ck : c k = la := by
      by_cases h : k = g
      · rw [h]; exact cg
      · refine (mem _ (hc k)).resolve_left fun h4 => ?_
        rw [offs', h4, hm k h hqf (by rw [← hcf k h hqf]; exact h4), sub_self, abs_zero] at hq4
        norm_num at hq4
    refine ⟨k, hqf, fun h => by rw [← hcf k h hqf]; exact ck, fun j hj hjc => hC.2.1 _ (Shown.mem j) hj ?_, ?_⟩
    · show c j = c k
      rw [ck]
      by_cases h : j = g
      · rw [h]; exact cg
      · rw [hcf j h hj]; exact hjc.resolve_left h
    · have h4 := hC.2.2
      rw [offs', ck] at h4 hq4
      rcases h4 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [abs_of_neg h4] at hq4; exact .inl ⟨by linarith, h5⟩
      · rw [abs_of_pos h4] at hq4; exact .inr ⟨by linarith, h5⟩
  · exact .inl (reach h eX)
  · exfalso
    rcases mem _ (hc p) with h4 | h4
    · exact h.1 _ (Shown.mem i₁) h1.2.1 (by show c i₁ = c p; rw [hcf i₁ h1.1 h1.2.1, h1.2.2, h4])
    · exact h.1 _ (Shown.mem g) hg (by show c g = c p; rw [cg, h4])

/-- **Nobody beckons the leader of the half of `g`** if `g` moves, the other half has a follower `k'` of the colour of the leaders, and this leader is not on the row of its colour: else `g` stays. -/
theorem not_beckoned (tm : Team x col e) (ho : ¬ Odd n) (home : ∀ β p, Leads x β p → (x p).1 = β) (hg : Foll n (x g).1) (go : Own b (x g).1) (hT : Turn col x g ζ z) (hz : z.2 ≠ (x g).2) (V : Views col x g la X)
    (ml : mu ≠ la) (lc : ∀ β p, Leads x β p → col p = la) (hi : i₁ ≠ g ∧ Foll n (x i₁).1 ∧ col i₁ = mu) (hp : Leads x b p) (hp' : Leads x b' p') (ne : b ≠ b') (hv : (x p).2 ≠ X - (rk (palette col) la + 1 / 2))
    (hk' : Foll n (x k').1 ∧ Own b' (x k').1 ∧ col k' = la) : ¬ Beckons x col la g X b k := by
  rintro ⟨hk, hkc, cl, hkh⟩
  have rw' : ∀ (Y : ℝ) (j : ℕ), row Y j = Y - (j + 1 / 2) := fun Y j => rfl
  have two : ∀ {γ q}, Leads x γ q → γ = b ∨ γ = b' := fun {γ q} hq => by
    have h0 := SevenRowGroups.half_pos tm.n5
    have a1 := (base_even ho).1 hq.1
    have a2 := (base_even ho).1 hp.1
    have a3 := (base_even ho).1 hp'.1
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> first
      | exact .inl (a1.trans a2.symm)
      | exact .inr (a1.trans a3.symm)
      | exact absurd (a2.trans a3.symm) ne
  have kg' : k' ≠ g := fun h => ne (own_unique hp.1 hp'.1 (tm.onCol hg) go (h ▸ hk'.2.1))
  have inn : ∀ {j}, Foll n (x j).1 → Inner n (x j).1 := fun h => SevenLooseHalt.inner_of tm h
  -- `g` is not the closest one to the other base
  have na : ¬ SevenLastDown.Closest x col la g b' := fun h => SevenLastHomeInside.closer tm ho hp.1 hp'.1 ne ⟨inn hg, go⟩ ⟨inn hk'.1, hk'.2.1⟩ (h k' kg' hk'.1 hk'.2.2)
  -- nor, if somebody else beckons, to its own
  have no : k ≠ g → ¬ SevenLastDown.Closest x col la g b := fun h h' => by
    have d1 := cl g hg (.inl rfl)
    have d2 := h' k h hk (hkc h)
    exact h (tm.foll_inj hk hg (dist_one ho hp.1 (tm.onCol hk) (tm.onCol hg) (le_antisymm d1 d2)))
  have hko : Own b (x k).1 := by
    by_contra h
    have h1 : Own b' (x k).1 := by
      by_contra h'
      exact ne (not_own_one hp.1 hp'.1 h h')
    exact SevenLastHomeInside.closer tm ho hp'.1 hp.1 ne.symm ⟨inn hk, h1⟩ ⟨inn hg, go⟩ (cl g hg (.inl rfl))
  have hkq : (x k).2 = X - (rk (palette col) la + 1 / 2) - 1 / 4 := by
    rcases hkh with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd hko h
  rcases look_why tm ho hg hT home with h | ⟨a, X₁, V₁, ϑ, s, -, -, hs, why⟩
  · exact hz (congrArg Prod.snd h)
  have onrow : ∀ {a Y}, Views col x g a Y → (x i₁).2 - rowOf col Y i₁ = 0 := fun W => by
    by_contra h
    obtain ⟨γ, q, hq, hqc, -⟩ := (W.others _ hi.1 hi.2.1).2 h
    exact ml (hi.2.2.symm.trans (hqc.symm.trans (lc _ _ hq)))
  have eX : X₁ = X := by
    have h1 := onrow V
    have h2 := onrow V₁
    unfold rowOf row at h1 h2; linarith
  subst eX
  have ea : a = la := by
    refine rk_eq_of_mem V₁.mem V.mem ?_
    have h1 := abs_le.1 V.own.1
    have h2 := abs_le.1 V₁.own.1
    rw [rw'] at h1 h2
    rcases Nat.lt_trichotomy (rk (palette col) a) (rk (palette col) la) with h | h | h
    · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) la := by exact_mod_cast h
      linarith [h1.1, h1.2, h2.1, h2.2]
    · exact h
    · have : (rk (palette col) la : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast h
      linarith [h1.1, h1.2, h2.1, h2.2]
  subst ea
  rcases why with ⟨rfl, ⟨γ, q, hq, -, hgo, -, hcl⟩, -⟩ | ⟨-, γ, q, hq, -, hgo, hcl⟩ | ⟨rfl, ⟨γ, q, hq, hlt, -⟩ | hall⟩
  · obtain rfl := own_unique hq.1 hp.1 (tm.onCol hg) hgo go
    have : k = g := by_contra fun h => no h hcl
    subst this
    exact hz (by rw [hs, rw', hkq]; ring)
  · rcases two hq with rfl | rfl
    · exact hgo go
    · exact na hcl
  · rw [lc γ q hq] at hlt; exact lt_irrefl _ hlt
  · by_cases h : k = g
    · subst h
      exact hv (hall b p hp (lc b p hp) fun j _ hj hjc => cl j hj (.inr hjc))
    · have : (x g).2 - row X₁ (rk (palette col) a) = 0 := by
        by_contra h'
        obtain ⟨γ, q, hq, -, -, hcl⟩ := V₁.own.2 h'
        rcases two hq with rfl | rfl
        · exact no h hcl
        · exact na hcl
      exact hz (by rw [hs]; linear_combination (-ϑ) * this)

end views

/-! ## 4. The state at the first last step after a rest -/

section state

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastBadInside (gate ranks)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1 Last)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ}

/-- **Two wrong calls beside the nearest follower**: not all followers beside it can have been called, at a level not under `X`, to a target under their row under `X`. -/
theorem Side.not_all_wrong (S : Side r α c β p ν s₀ t)
    (h : ∀ q ∈ halfOf (plc r α c s₀) β, q ≠ ν → ∃ x, s₀ ≤ x ∧ x < t ∧ Rung r α c β p s₀ x q ∧ X ≤ (plc r α c x ν).2 + below w.1.col ν ∧ (tgt r α c (x + 1) q).2 < X - below w.1.col q) : False := by
  obtain ⟨q₀, W⟩ := wrong_one S.flow S.three S.nn
  obtain ⟨q₁, h1, n1⟩ := S.ex
  obtain ⟨q₂, h2, n2, n12⟩ := S.three q₁ h1 n1
  have key : ∀ q ∈ halfOf (plc r α c s₀) β, q ≠ ν → q = q₀ := fun q hq hne => by
    by_contra hq0
    obtain ⟨x, x0, x1, hR, hX, hz⟩ := h q hq hne
    have := W q hq hne hq0 x x0 x1 hR
    linarith
  exact n12 ((key q₂ h2 n2).trans (key q₁ h1 n1).symm)

/-- The last call of a pending follower. -/
theorem pending_call (D : Duo r α c e b b' l l') (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) :
    ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x i ∧ tgt r α c (x + 1) i = tgt r α c t i := by
  have ne := SevenLastManyTrue.height_ne D hi old
  obtain ⟨x, h1, h2, h3, h4⟩ := SevenLastManyTrue.last_call D hi (SevenLastManyTrue.renewed_of_still D (fun i _ => by rw [still]) st i hi ne) ne
  exact ⟨x, h1, h2, h3, (SevenLastManyTrue.way D (by omega) fun y h5 h6 => h4 y (by omega) h6).1.symm⟩

/-- **The state at the first last step `t` after a rest at `s₀`, in case C1**, if `g` is a follower of the half of `b`: all fields of `Last` hold. -/
theorem last_of_sides (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (view : ∃ a, Views w.1.col (plc r α c t) g a X)
    (three : ∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) (c1 : C1 r α c X t)
    (pend : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → ∀ β p, Leads (plc r α c t) β p → w.1.col i ≠ w.1.col p) (go : Own b (plc r α c t g).1) : Last r α c g X t := by
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have hc := D.cells t
  have ho := D.even
  have hn := D.n5
  have home₁ : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := fun β p h => (home β p h).1
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hgi := call.1
  have hgf := hgi.foll
  obtain ⟨eg, -, hT⟩ := D.look call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at hn hcy (Settle.same_inner hn hc hcy hgi)).trans (Settle.inner_at hn hc hgi).symm) h)
  -- the halves
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have hin : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c t q).1 := fun h => inn (hh.1 h).1
  have hside : ∀ {q}, Inner w.1.n (plc r α c t q).1 → q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' := fun {q} hq => by
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 (fun h => h1 (hh.2 ⟨hq.foll, h⟩)) fun h => h2 (hh.2 ⟨hq.foll, h⟩))
  have hdis : ∀ {q}, q ∈ halfOf (plc r α c s₀) b → q ∈ halfOf (plc r α c s₀) b' → False := fun h h' =>
    D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol (hh.1 h).1) (hh.1 h).2 (hh.1 h').2)
  have gH : g ∈ halfOf (plc r α c s₀) b := hh.2 ⟨hgf, go⟩
  have ng' : ∀ {q}, q ∈ halfOf (plc r α c s₀) b' → q ≠ g := fun h h' => hdis gH (h' ▸ h)
  -- the two colours
  obtain ⟨i₁, i1g, -, hi₁, oi₁⟩ := three g g
  obtain ⟨i₂, i2g, i21, hi₂, oi₂⟩ := three g i₁
  set mu := w.1.col i₁ with hmu
  set la := w.1.col l with hla
  have ml : mu ≠ la := pend i₁ hi₁ oi₁ b l (D.lead t)
  have mem : ∀ a ∈ palette w.1.col, a = mu ∨ a = la := fun a ha => by
    have h1 : ({mu, la} : Finset (Fin w.1.m)) ⊆ palette w.1.col := by
      intro d hd
      rcases Finset.mem_insert.1 hd with rfl | hd
      · exact mem_palette _ _
      · rw [Finset.mem_singleton.1 hd]; exact mem_palette _ _
    rw [← Finset.eq_of_subset_of_card_le h1 (by rw [card, Finset.card_pair ml])] at ha
    simpa using ha
  have two : ∀ j, w.1.col j = mu ∨ w.1.col j = la := fun j => mem _ (mem_palette _ _)
  have lc : ∀ β p, Leads (plc r α c t) β p → w.1.col p = la := fun β p hp => (two p).resolve_left fun h => pend i₁ hi₁ oi₁ _ _ hp h.symm
  have pm : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → w.1.col i = mu := fun hi h => (two _).resolve_right fun h' => pend _ hi h b l (D.lead t) h'
  have onrow : ∀ {a Y i}, Views w.1.col (plc r α c t) g a Y → i ≠ g → Inner w.1.n (plc r α c t i).1 → w.1.col i = mu → (plc r α c t i).2 - rowOf w.1.col Y i = 0 := fun V hig hi hm => by
    by_contra h
    obtain ⟨β, p, hp, hpc, -⟩ := (V.others _ hig hi.foll).2 h
    exact ml ((hm.symm.trans hpc.symm).trans (lc _ _ hp))
  have V : Views w.1.col (plc r α c t) g la X := by
    obtain ⟨a₀, V₀⟩ := view
    rcases SevenLastFalls.look_read tm ho hgf hT home₁ with h | ⟨a, Y, V, β, s, -, -, hz, -, hs⟩
    · exact absurd (congrArg Prod.snd h) hne
    have eX : Y = X := by
      have h1 := onrow V i1g hi₁ rfl
      have h2 := onrow V₀ i1g hi₁ rfl
      unfold rowOf row at h1 h2; linarith
    subst eX
    rcases mem a V.mem with rfl | rfl
    · exfalso
      have s0 : s = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hpc, -⟩ := hs h
        exact ml (hpc.symm.trans (lc _ _ hp))
      have o0 : (plc r α c t g).2 - row Y (rk (palette w.1.col) mu) = 0 := by
        by_contra h
        obtain ⟨β, p, hp, hpc, -⟩ := V.own.2 h
        exact ml (hpc.symm.trans (lc _ _ hp))
      apply hne
      rw [hz, s0]; linear_combination (-β) * o0
    · exact V
  obtain ⟨-, hr⟩ := ranks (g := i₁) (col := w.1.col) ml (fun j => (two j).symm) (mem_palette w.1.col l)
  -- the heights at `t`
  have bel : ∀ {a j}, w.1.col j = a → below w.1.col j = rk (palette w.1.col) a + 1 / 2 := fun h => by unfold below; rw [h]
  have ym : ∀ {j}, j ≠ g → Inner w.1.n (plc r α c t j).1 → w.1.col j = mu → (plc r α c t j).2 = X - (rk (palette w.1.col) mu + 1 / 2) := fun {j} hj hi hm => by
    have := onrow V hj hi hm
    unfold rowOf row at this; rw [hm] at this; linarith
  have yl : ∀ {k}, k ≠ g → Inner w.1.n (plc r α c t k).1 → w.1.col k = la → |(plc r α c t k).2 - (X - (rk (palette w.1.col) la + 1 / 2))| ≤ 1 / 4 := fun {k} hk hi hl => by
    have := (V.others k hk hi.foll).1
    unfold gap rowOf row at this; rw [hl] at this; exact this
  have yg : |(plc r α c t g).2 - (X - (rk (palette w.1.col) la + 1 / 2))| ≤ 1 / 4 := V.own.1
  have low : ∀ {i}, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → (tgt r α c t i).2 < (plc r α c t i).2 := fun hi h => lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi h)
  -- who is in the set of C1
  have kk : ∀ {k}, Inner w.1.n (plc r α c t k).1 → w.1.col k = la → tgt r α c t k = plc r α c t k ∧ k ∉ offRows r α c X t := fun {k} hk hkc => by
    have e1 : tgt r α c t k = plc r α c t k := by
      by_contra h
      exact ml ((pm hk h).symm.trans hkc)
    refine ⟨e1, fun h => absurd (mem_off.1 h).2 (not_lt.2 ?_)⟩
    rw [e1]
    by_cases hkg : k = g
    · subst hkg; unfold rowOf; rw [hkc]; exact V.own.1
    · exact (V.others k hkg hk.foll).1
  have rest_mu : ∀ {k j}, k ≠ g → Inner w.1.n (plc r α c t k).1 → w.1.col k = mu → tgt r α c t k = plc r α c t k → j ≠ k → Inner w.1.n (plc r α c t j).1 → j ∉ offRows r α c X t → False :=
    fun {k j} hkg hk hkc h jk hj hjo => c1 ⟨k, j, fun h' => absurd (mem_off.1 h').2 (by rw [h, onrow V hkg hk hkc]; norm_num), hk, h,
      fun ⟨β, p, hp, hpc, _⟩ => ml ((hkc.symm.trans hpc.symm).trans (lc _ _ hp)), hjo, hj, jk⟩
  -- two of the leaders' colour in one half, and one in the other
  have one : ∀ {γ γ' k₁ k₂ u}, Base w.1.n γ → Base w.1.n γ' → γ ≠ γ' → k₁ ∈ halfOf (plc r α c s₀) γ → k₂ ∈ halfOf (plc r α c s₀) γ → w.1.col k₁ = la → w.1.col k₂ = la → k₁ ≠ k₂ → u ∈ halfOf (plc r α c s₀) γ' →
      w.1.col u = la → False := by
    intro γ γ' k₁ k₂ u hγ hγ' hne' h1 h2 c1' c2 n12 hu cu
    have key : ∀ {k₁ k₂}, k₁ ∈ halfOf (plc r α c s₀) γ → k₂ ∈ halfOf (plc r α c s₀) γ → w.1.col k₁ = la → w.1.col k₂ = la → k₁ ≠ k₂ → |(plc r α c t k₂).1 - γ| < |(plc r α c t k₁).1 - γ| → False := by
      intro k₁ k₂ h1 h2 c1' c2 n12 hlt
      refine c1 ⟨k₁, k₂, (kk (hin h1) c1').2, hin h1, (kk (hin h1) c1').1, fun ⟨β, p, hp, hpc, h⟩ => ?_, (kk (hin h2) c2).2, hin h2, n12.symm⟩
      have hβ : β = γ ∨ β = γ' := by
        by_contra h'
        obtain ⟨h3, h4⟩ := not_or.1 h'
        have h0 := SevenRowGroups.half_pos hn
        have a1 := (base_even ho).1 hp.1
        have a2 := (base_even ho).1 hγ
        have a3 := (base_even ho).1 hγ'
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> rcases a3 with a3 | a3 <;> first
          | exact h3 (a1.trans a2.symm)
          | exact h4 (a1.trans a3.symm)
          | exact hne' (a2.trans a3.symm)
      rcases hβ with rfl | rfl
      · exact absurd hlt (not_lt.2 (h k₂ (kk (hin h2) c2).2 (hh.1 h2).1 (c2.trans c1'.symm)))
      · exact SevenLastHomeInside.closer tm ho hγ hγ' hne' ⟨hin h1, (hh.1 h1).2⟩ ⟨hin hu, (hh.1 hu).2⟩ (h u (kk (hin hu) cu).2 (hh.1 hu).1 (cu.trans c1'.symm))
    rcases lt_trichotomy |(plc r α c t k₂).1 - γ| |(plc r α c t k₁).1 - γ| with h | h | h
    · exact key h1 h2 c1' c2 n12 h
    · exact n12 (tm.foll_inj (hh.1 h1).1 (hh.1 h2).1 (dist_one ho hγ (tm.onCol (hh.1 h1).1) (tm.onCol (hh.1 h2).1) h.symm))
    · exact key h2 h1 c2 c1' n12.symm h
  have oneH : ∀ {k₁ k₂ u}, k₁ ∈ halfOf (plc r α c s₀) b → k₂ ∈ halfOf (plc r α c s₀) b → w.1.col k₁ = la → w.1.col k₂ = la → k₁ ≠ k₂ → u ∈ halfOf (plc r α c s₀) b' → w.1.col u = la → False :=
    one (D.lead t).1 (D.lead' t).1 D.ne
  have oneH' : ∀ {k₁ k₂ u}, k₁ ∈ halfOf (plc r α c s₀) b' → k₂ ∈ halfOf (plc r α c s₀) b' → w.1.col k₁ = la → w.1.col k₂ = la → k₁ ≠ k₂ → u ∈ halfOf (plc r α c s₀) b → w.1.col u = la → False :=
    one (D.lead' t).1 (D.lead t).1 D.ne.symm
  have hrla : (1 : ℝ) ≤ rk (palette w.1.col) la ∧ (rk (palette w.1.col) la : ℝ) ≤ 2 := by rcases hr with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num
  have hrmu : (1 : ℝ) ≤ rk (palette w.1.col) mu ∧ (rk (palette w.1.col) mu : ℝ) ≤ 2 := by rcases hr with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  -- the level of the nearest follower at `t`
  have lev : ∀ {γ ν₁}, ν₁ ∈ halfOf (plc r α c s₀) γ → ν₁ ≠ g → X - 1 / 4 ≤ (plc r α c t ν₁).2 + below w.1.col ν₁ := fun {γ ν₁} h1 h2 => by
    rcases two ν₁ with h | h
    · rw [ym h2 (hin h1) h, bel h]; linarith
    · have := (abs_le.1 (yl h2 (hin h1) h)).1
      rw [bel h]; linarith
  -- the last calls of the pending followers, for both halves
  have callH : ∀ {f}, f ∈ halfOf (plc r α c s₀) b → tgt r α c t f ≠ plc r α c t f → ∃ x, s₀ ≤ x ∧ x < t ∧ Rung r α c b l s₀ x f ∧ (tgt r α c (x + 1) f).2 = (tgt r α c t f).2 ∧
      ∃ Y, (∀ q ∈ halfOf (plc r α c s₀) b, q ≠ f → (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q) ∧ (f ≠ ν → (plc r α c x ν).2 = Y - below w.1.col ν) ∧
        (plc r α c x f).2 ≤ Y ∧ Y - 5 / 2 ≤ (tgt r α c (x + 1) f).2 ∧ ((plc r α c t l).2 ≤ Y ∨ Pair r α c b ν s₀ x Y) ∧ ((plc r α c t l').2 ≤ Y ∨ Pair r α c b' ν' s₀ x Y) := fun {f} hf old => by
    obtain ⟨x, h1, h2, h3, h4⟩ := pending_call D st still (hin hf) old
    obtain ⟨h5, h6⟩ := called_level O.symm n8 card tT S' S h1 h2 (fun v h5 h6 => (JK v h5 h6).symm) hf h3
    exact ⟨x, h1, h2, h5, by rw [h4], h6⟩
  have callH' : ∀ {f}, f ∈ halfOf (plc r α c s₀) b' → tgt r α c t f ≠ plc r α c t f → ∃ x, s₀ ≤ x ∧ x < t ∧ Rung r α c b' l' s₀ x f ∧ (tgt r α c (x + 1) f).2 = (tgt r α c t f).2 ∧
      ∃ Y, (∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → (plc r α c x q).2 = Y ∨ (plc r α c x q).2 = Y - below w.1.col q) ∧ (f ≠ ν' → (plc r α c x ν').2 = Y - below w.1.col ν') ∧
        (plc r α c x f).2 ≤ Y ∧ Y - 5 / 2 ≤ (tgt r α c (x + 1) f).2 ∧ ((plc r α c t l').2 ≤ Y ∨ Pair r α c b' ν' s₀ x Y) ∧ ((plc r α c t l).2 ≤ Y ∨ Pair r α c b ν s₀ x Y) := fun {f} hf old => by
    obtain ⟨x, h1, h2, h3, h4⟩ := pending_call D st still (hin hf) old
    obtain ⟨h5, h6⟩ := called_level O n8 card tT S S' h1 h2 JK hf h3
    exact ⟨x, h1, h2, h5, by rw [h4], h6⟩
  have antiH : ∀ {q x}, q ∈ halfOf (plc r α c s₀) b → s₀ ≤ x → x < t → (plc r α c t q).2 ≤ (plc r α c x q).2 := fun hq h1 h2 => F.anti hq h1 h2.le le_rfl
  have antiH' : ∀ {q x}, q ∈ halfOf (plc r α c s₀) b' → s₀ ≤ x → x < t → (plc r α c t q).2 ≤ (plc r α c x q).2 := fun hq h1 h2 => F'.anti hq h1 h2.le le_rfl
  -- a pair of rank `1` on its rows is not under the level `X`
  have pairH : ∀ {x Y}, s₀ ≤ x → x < t → Pair r α c b ν s₀ x Y → (∀ k₁ ∈ halfOf (plc r α c s₀) b, ∀ k₂ ∈ halfOf (plc r α c s₀) b, w.1.col k₁ = la → w.1.col k₂ = la → k₁ = k₂) → X ≤ Y := by
    rintro x Y h1 h2 ⟨j, hj, jν, r1, r2, y1, y2⟩ hone
    have key : ∀ q ∈ halfOf (plc r α c s₀) b, q ≠ g → w.1.col q = mu → (plc r α c x q).2 = Y - below w.1.col q → X ≤ Y := fun q hq hqg hqm h => by
      have h3 := antiH hq h1 h2
      rw [ym hqg (hin hq) hqm, h, bel hqm] at h3; linarith
    rcases two ν with h | h <;> rcases two j with h' | h'
    · by_cases hg : ν = g
      · exact key j hj (fun h => jν (h.trans hg.symm)) h' y2
      · exact key ν F.mem hg h y1
    · rw [h] at r1; rw [h'] at r2; exact absurd (hr.elim (fun h3 => h3.2.symm.trans r1) fun h3 => h3.1.symm.trans r2) (by norm_num)
    · rw [h] at r1; rw [h'] at r2; exact absurd (hr.elim (fun h3 => h3.2.symm.trans r2) fun h3 => h3.1.symm.trans r1) (by norm_num)
    · exact absurd (hone j hj ν F.mem h' h) jν
  have pairH' : ∀ {x Y}, s₀ ≤ x → x < t → Pair r α c b' ν' s₀ x Y → (∀ k₁ ∈ halfOf (plc r α c s₀) b', ∀ k₂ ∈ halfOf (plc r α c s₀) b', w.1.col k₁ = la → w.1.col k₂ = la → k₁ = k₂) → X ≤ Y := by
    rintro x Y h1 h2 ⟨j, hj, jν, r1, r2, y1, y2⟩ hone
    rcases two ν' with h | h
    · have h3 := antiH' F'.mem h1 h2
      rw [ym (ng' F'.mem) (hin F'.mem) h, y1, bel h] at h3; linarith
    · rcases two j with h' | h'
      · rw [h] at r1; rw [h'] at r2; exact absurd (hr.elim (fun h3 => h3.2.symm.trans r2) fun h3 => h3.1.symm.trans r1) (by norm_num)
      · exact absurd (hone j hj ν' F'.mem h' h) jν
  -- the gate of `g`, for both leaders
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait tT) (SevenLooseOver.no_home ((JK t st le_rfl).all D) ho hn) hgf hT).resolve_left fun h => hne (congrArg Prod.snd h)
  obtain ⟨i₃, i31, i32, hi₃, oi₃⟩ := three i₁ i₂
  have at3 : ∀ {β p}, Leads (plc r α c t) β p → (X - 3 / 2 < (plc r α c t p).2 ∨ (rk (palette w.1.col) la = 2 ∧ X - 5 / 2 < (plc r α c t p).2 ∧ (plc r α c t g).2 < X - 5 / 2 ∧ Own β (plc r α c t g).1)) →
      (plc r α c t p).2 = X ∨ ∃ k, Beckons (plc r α c t) w.1.col la g X β k := fun {β p} hp hv => by
    have hm : ∀ j, j ≠ g → Foll w.1.n (plc r α c t j).1 → w.1.col j = mu → (plc r α c t j).2 = X - (rk (palette w.1.col) mu + 1 / 2) := fun j h1 h2 h3 => ym h1 (inn h2) h3
    have ng : ∀ {i}, tgt r α c t i ≠ plc r α c t i → i ≠ g := fun h h' => h (h' ▸ eg)
    exact at_level tm ho home₁ hgf hd hdf hG mem hr hm yg ⟨ng oi₁, hi₁.foll, rfl⟩ ⟨ng oi₂, hi₂.foll, pm hi₂ oi₂⟩ ⟨ng oi₃, hi₃.foll, pm hi₃ oi₃⟩ (Ne.symm i21) (Ne.symm i31) (Ne.symm i32) hp hv
  -- the leader of the half of `g`, once somebody beside the nearest follower was called
  have highl : (∃ f x, f ∈ halfOf (plc r α c s₀) b ∧ f ≠ ν ∧ s₀ ≤ x ∧ x < t ∧ Rung r α c b l s₀ x f) →
      (X - 3 / 2 < (plc r α c t l).2 ∨ (rk (palette w.1.col) la = 2 ∧ X - 5 / 2 < (plc r α c t l).2 ∧ (plc r α c t g).2 < X - 5 / 2 ∧ Own b (plc r α c t g).1)) := by
    rintro ⟨f, x, hf, fν, h1, h2, hR⟩
    have h3 := (low_on F hf fν h1 hR h2.le le_rfl).1
    have y1 := (abs_le.1 yg).1
    by_cases hg : ν = g
    · rcases two ν with h | h
      · rw [bel h, hg] at h3
        rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at y1 <;> rw [r2] at h3 <;> push_cast at y1 h3
        · left; linarith
        · by_cases h4 : (plc r α c t g).2 < X - 5 / 2
          · exact .inr ⟨r1, by linarith, h4, go⟩
          · left; linarith
      · rw [bel h, hg] at h3; left; linarith
    · left; linarith [lev F.mem hg]
  -- all of a half of the colour `mu` cannot be
  have allmu : (∀ q ∈ halfOf (plc r α c s₀) b, w.1.col q = mu) → rk (palette w.1.col) la = 2 → (∀ q ∈ halfOf (plc r α c s₀) b, q ≠ ν → q ≠ g → tgt r α c t q ≠ plc r α c t q) →
      (∀ {x Y}, s₀ ≤ x → x < t → ((plc r α c t l).2 ≤ Y ∨ Pair r α c b ν s₀ x Y) → ((plc r α c t l').2 ≤ Y ∨ Pair r α c b' ν' s₀ x Y) → X ≤ Y) → False := by
    intro all r2 old hlev
    have rm : rk (palette w.1.col) mu = 1 := hr.elim (fun h => absurd (h.1.symm.trans r2) (by norm_num)) fun h => h.2
    have beside : ∀ q ∈ halfOf (plc r α c s₀) b, q ≠ ν → q ≠ g → ∃ x, s₀ ≤ x ∧ x < t ∧ Rung r α c b l s₀ x q ∧ (tgt r α c (x + 1) q).2 = (tgt r α c t q).2 ∧ X ≤ (plc r α c x ν).2 + below w.1.col ν ∧
        ∀ q' ∈ halfOf (plc r α c s₀) b, q' ≠ q → X - 3 / 2 ≤ (plc r α c x q').2 := fun q hq hqν hqg => by
      obtain ⟨x, h1, h2, h3, h4, Y, oth, near, -, -, h5, h6⟩ := callH hq (old q hq hqν hqg)
      have hY := hlev h1 h2 h5 h6
      refine ⟨x, h1, h2, h3, h4, by rw [near hqν]; linarith, fun q' hq' hne' => ?_⟩
      have h7 := oth q' hq' hne'
      rw [bel (all q' hq'), rm] at h7; push_cast at h7
      rcases h7 with h7 | h7 <;> linarith
    refine S.not_all_wrong (X := X) fun q hq hqν => ?_
    have bq := bel (all q hq)
    rw [rm] at bq; push_cast at bq
    by_cases hqg : q = g
    · subst hqg
      obtain ⟨q', hq', q'ν, hne'⟩ := S.three q hq hqν
      obtain ⟨x, h1, h2, -, -, -, h5⟩ := beside q' hq' q'ν hne'
      have h6 := h5 q hq hne'.symm
      have y2 := (abs_le.1 yg).2
      rw [r2] at y2; push_cast at y2
      obtain ⟨x', k1, k2, k3, k4⟩ := sank F hq h1 h2.le le_rfl (by linarith)
      refine ⟨x', k1, k2, k3, ?_, by rw [bq]; linarith⟩
      have h7 := antiH F.mem k1 k2
      have h8 := ym (Ne.symm hqν) (hin F.mem) (all ν F.mem)
      rw [bel (all ν F.mem)]; linarith
    · obtain ⟨x, h1, h2, h3, h4, h5, -⟩ := beside q hq hqν hqg
      refine ⟨x, h1, h2, h3, h5, ?_⟩
      have := low (hin hq) (old q hq hqν hqg)
      rw [ym hqg (hin hq) (all q hq), rm] at this; push_cast at this
      rw [h4, bq]; linarith
  have foll_side : ∀ {q}, Foll w.1.n (plc r α c t q).1 → q ∈ halfOf (plc r α c s₀) b ∨ q ∈ halfOf (plc r α c s₀) b' := fun h => hside (inn h)
  by_cases hA : ∃ u ∈ halfOf (plc r α c s₀) b', w.1.col u = la
  · -- the other half has a follower of the colour of the leaders
    obtain ⟨u, hu, cu⟩ := hA
    have hone : ∀ k₁ ∈ halfOf (plc r α c s₀) b, ∀ k₂ ∈ halfOf (plc r α c s₀) b, w.1.col k₁ = la → w.1.col k₂ = la → k₁ = k₂ := fun k₁ h1 k₂ h2 c1' c2 => by_contra fun h => oneH h1 h2 c1' c2 h hu cu
    have oldmu : ∀ {q}, q ≠ g → Inner w.1.n (plc r α c t q).1 → w.1.col q = mu → tgt r α c t q ≠ plc r α c t q := fun {q} hqg hi hm h =>
      rest_mu hqg hi hm h (fun h' => ml (by rw [← hm, ← h', cu])) (hin hu) (kk (hin hu) cu).2
    -- the other half has a call beside its nearest follower
    have bes' : ∀ k ∈ halfOf (plc r α c s₀) b, w.1.col k = la → ∃ f x, f ∈ halfOf (plc r α c s₀) b' ∧ f ≠ ν' ∧ s₀ ≤ x ∧ x < t ∧ Rung r α c b' l' s₀ x f := fun k hk ck => by
      by_contra hno
      obtain ⟨q₁, h1, n1⟩ := S'.ex
      obtain ⟨q₂, h2, n2, n12⟩ := S'.three q₁ h1 n1
      have key : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ ν' → w.1.col q = la := fun q hq hqν => (two q).resolve_left fun h => by
        obtain ⟨x, x0, x1, hR, -⟩ := callH' hq (oldmu (ng' hq) (hin hq) h)
        exact hno ⟨q, x, hq, hqν, x0, x1, hR⟩
      exact oneH' h1 h2 (key q₁ h1 n1) (key q₂ h2 n2) n12.symm hk ck
    -- and so has the half of `g`
    have bes : ∃ f x, f ∈ halfOf (plc r α c s₀) b ∧ f ≠ ν ∧ s₀ ≤ x ∧ x < t ∧ Rung r α c b l s₀ x f := by
      by_contra hno
      have calm : ∀ q ∈ halfOf (plc r α c s₀) b, q ≠ ν → ∀ x, s₀ ≤ x → x < t → (plc r α c x q).2 = (plc r α c t q).2 := fun q hq hqν x h1 h2 => by
        have st' : ∀ x, s₀ ≤ x → x ≤ t → (plc r α c x q).2 = (plc r α c s₀ q).2 := fun x h1 h2 =>
          (F.still hq le_rfl h1 (F.root.2 q hq) h2 fun v h3 h4 => (F.foll v h3 (by omega) q hq).resolve_right fun h => hno ⟨q, v, hq, hqν, h3, by omega, h⟩).1
        rw [st' x h1 h2.le, st' t st le_rfl]
      have who : ∀ q ∈ halfOf (plc r α c s₀) b, q ≠ ν → q ≠ g → w.1.col q = la := fun q hq hqν hqg => (two q).resolve_left fun h => by
        obtain ⟨x, x0, x1, hR, -⟩ := callH hq (oldmu hqg (hin hq) h)
        exact hno ⟨q, x, hq, hqν, x0, x1, hR⟩
      have key : ∀ k ∈ halfOf (plc r α c s₀) b, k ≠ ν → k ≠ g → g ≠ ν → False := fun k hk kν kg gν => by
        have ck := who k hk kν kg
        have cν : w.1.col ν = mu := (two ν).resolve_right fun h => kν (hone k hk ν F.mem ck h)
        have cg : w.1.col g = mu := (two g).resolve_right fun h => kg (hone k hk g gH ck h)
        obtain ⟨x, x0, x1, -, -, Y, oth, -, le, -, -, hl'⟩ := callH F.mem (oldmu (Ne.symm gν) (hin F.mem) cν)
        have a1 := oth g gH gν
        have a2 := oth k hk kν
        rw [calm g gH gν x x0 x1, bel cg] at a1
        rw [calm k hk kν x x0 x1, bel ck] at a2
        have b1 := abs_le.1 yg
        have b2 := abs_le.1 (yl kg (hin hk) ck)
        have hY : Y ≤ X - 5 / 4 := by
          rcases hr with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1] at b1 b2 a2 <;> rw [r2] at a1 <;> push_cast at b1 b2 a1 a2 <;> obtain ⟨b1, b1'⟩ := b1 <;> obtain ⟨b2, b2'⟩ := b2 <;>
            rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> linarith
        obtain ⟨f, x', hf, fν, z0, z1, hR⟩ := bes' k hk ck
        have h3 := (low_on F' hf fν z0 hR z1.le le_rfl).1
        have h4 := lev F'.mem (ng' F'.mem)
        rcases hl' with h5 | h5
        · linarith
        · have := pairH' x0 x1 h5 fun k₁ h1 k₂ h2 c1' c2 => by_contra fun h => oneH' h1 h2 c1' c2 h hk ck
          linarith
      obtain ⟨q₁, h1, n1⟩ := S.ex
      obtain ⟨q₂, h2, n2, n12⟩ := S.three q₁ h1 n1
      by_cases g1 : q₁ = g
      · exact key q₂ h2 n2 (fun h => n12 (h.trans g1.symm)) (g1 ▸ n1)
      by_cases g2 : q₂ = g
      · exact key q₁ h1 n1 g1 (g2 ▸ n2)
      exact n12 (hone q₂ h2 q₁ h1 (who q₂ h2 n2 g2) (who q₁ h1 n1 g1))
    -- the leader of the half of `g` is at the level `X`
    have hv := highl bes
    have vl : (plc r α c t l).2 = X := (at3 (D.lead t) hv).resolve_right fun ⟨k, hk⟩ =>
      not_beckoned tm ho home₁ hgf go hT hne V ml lc ⟨i1g, hi₁.foll, rfl⟩ (D.lead t) (D.lead' t) D.ne (by
        rcases hv with h | ⟨h, h', -⟩
        · intro h'; linarith [hrla.1]
        · rw [h]; push_cast; intro h''; linarith) ⟨(hh.1 hu).1, (hh.1 hu).2, cu⟩ hk
    have hlev : ∀ {x Y}, s₀ ≤ x → x < t → ((plc r α c t l).2 ≤ Y ∨ Pair r α c b ν s₀ x Y) → X ≤ Y := fun h1 h2 h => by
      rcases h with h | h
      · rw [← vl]; exact h
      · exact pairH h1 h2 h hone
    have deep : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → X - 5 / 2 ≤ (tgt r α c t i).2 := fun i hi old => by
      rcases hside hi with h | h
      · obtain ⟨x, x0, x1, -, e, Y, -, -, -, h4, h5, -⟩ := callH h old
        have := hlev x0 x1 h5; rw [← e]; linarith
      · obtain ⟨x, x0, x1, -, e, Y, -, -, -, h4, -, h5⟩ := callH' h old
        have := hlev x0 x1 h5; rw [← e]; linarith
    have r2 : rk (palette w.1.col) la = 2 := by
      rcases hr with ⟨-, h⟩ | ⟨h, -⟩
      · exfalso
        have h1 := low hi₁ oi₁
        have h2 := deep i₁ hi₁ oi₁
        rw [ym i1g hi₁ rfl, h] at h1; push_cast at h1; linarith
      · exact h
    obtain ⟨k, hk, ck⟩ : ∃ k ∈ halfOf (plc r α c s₀) b, w.1.col k = la := by
      by_contra h
      have all : ∀ q ∈ halfOf (plc r α c s₀) b, w.1.col q = mu := fun q hq => (two q).resolve_right fun h' => h ⟨q, hq, h'⟩
      exact allmu all r2 (fun q hq _ hqg => oldmu hqg (hin hq) (all q hq)) fun h1 h2 h3 _ => hlev h1 h2 h3
    have flat : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).2 = (plc r α c t p).2 := fun β p hp => by
      have h0 := home β p hp
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨f, x, hf, fν, x0, x1, hR⟩ := bes
        exact home_still F hf fν x0 x1.le hR (by simp only [h0.1, offs_base D.b0, neg_zero]) (by simp only [h0.2, offs_base D.b0, neg_zero])
      · obtain ⟨f, x, hf, fν, x0, x1, hR⟩ := bes' k hk ck
        exact home_still F' hf fν x0 x1.le hR (by simp only [h0.1, offs_base D.b0', neg_zero]) (by simp only [h0.2, offs_base D.b0', neg_zero])
    refine ⟨home, sink, call, view, ⟨i₁, i₂, i21.symm, ⟨hi₁, oi₁⟩, hi₂, oi₂⟩, c1, pend, fun β p hp => ?_, deep, fun β p hp => ⟨(flat β p hp).le, fun h => by rw [flat β p hp]; exact h⟩⟩
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨k, hin hk, (hh.1 hk).2, ck⟩
    · exact ⟨u, hin hu, (hh.1 hu).2, cu.trans (lc _ _ hp).symm⟩
  -- else the other half has only followers of the colour `mu`, and that cannot be
  exfalso
  have all' : ∀ q ∈ halfOf (plc r α c s₀) b', w.1.col q = mu := fun q hq => (two q).resolve_right fun h => hA ⟨q, hq, h⟩
  have top' : ∀ {x}, s₀ ≤ x → x < t → X ≤ (plc r α c x ν').2 + below w.1.col ν' := fun h1 h2 => by
    have h3 := antiH' F'.mem h1 h2
    rw [ym (ng' F'.mem) (hin F'.mem) (all' _ F'.mem)] at h3
    rw [bel (all' _ F'.mem)]; linarith
  obtain ⟨k₀, hk₀, k0ν, rest₀⟩ : ∃ k₀ ∈ halfOf (plc r α c s₀) b', k₀ ≠ ν' ∧ tgt r α c t k₀ = plc r α c t k₀ := by
    by_contra hno
    refine S'.not_all_wrong (X := X) fun q hq hqν => ?_
    have old : tgt r α c t q ≠ plc r α c t q := fun h => hno ⟨q, hq, hqν, h⟩
    obtain ⟨x, x0, x1, hR, e, -⟩ := callH' hq old
    have := low (hin hq) old
    rw [ym (ng' hq) (hin hq) (all' q hq)] at this
    exact ⟨x, x0, x1, hR, top' x0 x1, by rw [e, bel (all' q hq)]; exact this⟩
  have off₀ : ∀ {j}, j ≠ k₀ → Inner w.1.n (plc r α c t j).1 → j ∈ offRows r α c X t := fun h1 h2 => by_contra fun h => rest_mu (ng' hk₀) (hin hk₀) (all' _ hk₀) rest₀ h1 h2 h
  have all : ∀ q ∈ halfOf (plc r α c s₀) b, w.1.col q = mu := fun q hq => (two q).resolve_right fun h => (kk (hin hq) h).2 (off₀ (fun h' => hdis hq (h' ▸ hk₀)) (hin hq))
  have old : ∀ {q}, q ≠ g → q ≠ k₀ → Inner w.1.n (plc r α c t q).1 → w.1.col q = mu → tgt r α c t q ≠ plc r α c t q := fun {q} h1 h2 h3 h4 h => by
    refine absurd (mem_off.1 (off₀ h2 h3)).2 (not_lt.2 ?_)
    rw [h, onrow V h1 h3 h4]; norm_num
  obtain ⟨q', hq', q'ν, q'k⟩ := S'.three k₀ hk₀ k0ν
  obtain ⟨x', z0, z1, hR', e', Y', -, near', -, dp', -⟩ := callH' hq' (old (ng' hq') q'k (hin hq') (all' q' hq'))
  have r2 : rk (palette w.1.col) la = 2 := by
    rcases hr with ⟨-, h⟩ | ⟨h, -⟩
    · exfalso
      have h1 := low (hin hq') (old (ng' hq') q'k (hin hq') (all' q' hq'))
      have h2 := top' z0 z1
      rw [near' q'ν] at h2
      rw [ym (ng' hq') (hin hq') (all' q' hq'), h] at h1; push_cast at h1; linarith
    · exact h
  have oldH : ∀ q ∈ halfOf (plc r α c s₀) b, q ≠ g → tgt r α c t q ≠ plc r α c t q := fun q hq hqg => old hqg (fun h => hdis hq (h ▸ hk₀)) (hin hq) (all q hq)
  have bes : ∃ f x, f ∈ halfOf (plc r α c s₀) b ∧ f ≠ ν ∧ s₀ ≤ x ∧ x < t ∧ Rung r α c b l s₀ x f := by
    obtain ⟨q₁, h1, n1⟩ := S.ex
    obtain ⟨q₂, h2, n2, n12⟩ := S.three q₁ h1 n1
    by_cases g1 : q₁ = g
    · obtain ⟨x, x0, x1, hR, -⟩ := callH h2 (oldH q₂ h2 fun h => n12 (h.trans g1.symm))
      exact ⟨q₂, x, h2, n2, x0, x1, hR⟩
    · obtain ⟨x, x0, x1, hR, -⟩ := callH h1 (oldH q₁ h1 g1)
      exact ⟨q₁, x, h1, n1, x0, x1, hR⟩
  have hv' : X - 3 / 2 < (plc r α c t l').2 := by
    have h3 := (low_on F' hq' q'ν z0 hR' z1.le le_rfl).1
    linarith [lev F'.mem (ng' F'.mem)]
  have only : ∀ {β k}, Beckons (plc r α c t) w.1.col la g X β k → k = g := fun {β k} hk => by_contra fun h => by
    have h1 := hk.2.1 h
    rcases foll_side hk.1 with h2 | h2
    · exact ml ((all k h2).symm.trans h1)
    · exact ml ((all' k h2).symm.trans h1)
  have top : X ≤ (plc r α c t l).2 ∨ X ≤ (plc r α c t l').2 := by
    rcases at3 (D.lead t) (highl bes) with h | ⟨k, hk⟩
    · exact .inl h.ge
    rcases at3 (D.lead' t) (.inl hv') with h | ⟨k', hk'⟩
    · exact .inr h.ge
    exfalso
    obtain rfl := only hk
    obtain rfl := only hk'
    have no : ¬ Own b' (plc r α c t k').1 := fun h => hdis gH (hh.2 ⟨hgf, h⟩)
    rcases hk.2.2.2 with ⟨h1, -⟩ | ⟨-, h1⟩
    · rcases hk'.2.2.2 with ⟨-, h2⟩ | ⟨h2, -⟩
      · exact no h2
      · linarith
    · exact h1 go
  refine allmu all r2 (fun q hq _ hqg => oldH q hq hqg) fun h1 h2 h3 h4 => ?_
  rcases top with h | h
  · rcases h3 with h3 | h3
    · exact h.trans h3
    · exact pairH h1 h2 h3 fun k₁ a1 k₂ _ a3 _ => absurd ((all k₁ a1).symm.trans a3) ml
  · rcases h4 with h4 | h4
    · exact h.trans h4
    · exact pairH' h1 h2 h4 fun k₁ a1 k₂ _ a3 _ => absurd ((all' k₁ a1).symm.trans a3) ml

end state

/-! ## 5. From a rest: case C1 is closed if no pending follower has the colour of a leader -/

section rooted

open SevenSeenService (halfOf mem_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows)
open SevenLastManyPlaces (C1 Last)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- **The state `Last` at the first last step `t` after a rest at `s₀`, in case C1.**  Every hypothesis on `t` is a part of `SevenLastManyTrue.RootLeft` in case C1, but `pend`: no pending follower has the colour of a
leader.  The fields `some`, `deep` and `keep` of `Last` are conclusions. -/
theorem last_of_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (view : ∃ a, Views w.1.col (plc r α c t) g a X)
    (three : ∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) (c1 : C1 r α c X t)
    (pend : ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → ∀ β p, Leads (plc r α c t) β p → w.1.col i ≠ w.1.col p) (hE : r.EpochsBetween (N + 2 + 1) t T) : Last r α c g X t := by
  have D := O.duo
  have tT := epochs_le hE
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  by_cases go : Own b (plc r α c t g).1
  · exact last_of_sides O n8 card tT st S S' (fun v h1 h2 => (JK v h1 h2).1) still home sink call view three c1 pend go
  · have go' : Own b' (plc r α c t g).1 := by
      by_contra h
      exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 go h)
    exact last_of_sides O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).1.symm) still home sink call view three c1 pend go'

/-- **What is left at the first last step `t` after `s`**, two colours: (A) no follower is called at `t` with all leaders on their base columns; (B) some leader has its target off its base column; or all leaders are on
their base columns with their targets, a follower `g` that is called reads `a` and `X`, and it is C1 with a pending follower of the colour of a leader, or C2 with the true colour. -/
def StatesLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ SevenLastManyTrue.Home r α c t) ∨ (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
      ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧
        ((C1 r α c X t ∧ ∃ i, Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i ∧ ∃ β p, Leads (plc r α c t) β p ∧ w.1.col i = w.1.col p) ∨
          (a = w.1.col g ∧ ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧
            ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))))

/-- The number of epochs of `over_or_left_states`. -/
def statesEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := SevenLastPending.leftEpochs n κ ρ H J N S + (SevenLastManyAfter.afterEpochs J N S + (N + 2 + 1))

/-- **From a rest, every even `n ≥ 8`, two colours: the start is over in time, or `StatesLeft`.**  So case C1 ends the start in time, unless a pending follower has the colour of a leader. -/
theorem over_or_left_states (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ StatesLeft r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  have close := fun t g X S => SevenLastManyPlaces.over_of_places (t := t) (T := T) (g := g) (A := X) D n8 hF hH hN hJ card S
  unfold statesEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE close
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  refine .inr ⟨t, st, tT.trans T1, hL, fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6, ?_⟩
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, -, -, -, ⟨c1, three, -⟩ | c2⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨home, g, a, X, call, V, .inl ⟨c1, ?_⟩⟩)
    by_contra hno
    have hE₃ := epochs_earlier tT hE₂
    have S := last_of_rest O n8 hH hN card t0 still (fun v h5 h6 => JK v (s1.trans h5) h6) (fun v h5 h6 => first v (s1.trans h5) h6) home call ⟨a, V⟩ three c1
      (fun i hi old β p hp h => hno ⟨i, hi, old, β, p, hp, h⟩) (epochs_fewer hE₃ (by omega))
    exact hO (close t g X S (epochs_fewer hE₃ (by omega)))
  · exact .inr (.inr ⟨home, g, a, X, call, V, .inr c2⟩)

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 8`, two colours: the start is over in time, or `StatesLeft`. -/
theorem start_left_states (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ StatesLeft r α c 0 T := by
  have left := over_or_left_states D n8 hF hH hN hJ card (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end rooted

/-! ## 6. The hypotheses occur -/

section witness

open SevenLastManyPlaces (C1)
open SevenSpan (plc tgt)

/-- **The hypotheses of `last_of_rest` on the run up to `t` hold together**: the run of `SevenLastManyRoot.root_reached`, eight robots, two colours.  It is `RestRooted` at time `0`, its first last step is at `t`, and at `t`
there is C1 with three pending followers and none of the colour of a leader. -/
theorem rest_reached {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) :
    ∃ (r : SevenLooseRun.Run SevenLastHomeOld.five8 SevenLastManyRoot.twice δ SevenLastManyRoot.first SevenLastManyRoot.first_cells) (t : ℕ),
      SevenMixed.Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ SevenLastOutsideOld.RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 ∧ (∀ s ≤ t, ¬ Over r 1 0 s) ∧ (∀ s < t, ¬ SevenLooseInner.LastStep r 1 0 s) ∧
        SevenLooseInner.LastStep r 1 0 t ∧ (∀ β p, Leads (plc r 1 0 t) β p → (plc r 1 0 t p).1 = β ∧ (tgt r 1 0 t p).1 = β) ∧ SevenLooseCut.Called r 1 0 t 4 ∧
        (∃ a, SevenLastFalls.Views SevenLastManyRoot.hue (plc r 1 0 t) 4 a 0) ∧ (∀ f f' : Fin 8, ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner 8 (plc r 1 0 t i).1 ∧ tgt r 1 0 t i ≠ plc r 1 0 t i) ∧ C1 r 1 0 0 t ∧
        ∀ i : Fin 8, Inner 8 (plc r 1 0 t i).1 → tgt r 1 0 t i ≠ plc r 1 0 t i → ∀ β p, Leads (plc r 1 0 t) β p → SevenLastManyRoot.hue i ≠ SevenLastManyRoot.hue p := by
  obtain ⟨r, t, ⟨-, D, -, -, K⟩, ⟨no, first, hl⟩, ⟨ex, ey, home⟩, ⟨call, -, V, -⟩, ⟨-, old⟩, ⟨-, c1⟩, -⟩ := SevenLastManyRoot.root_reached hδ hδ'
  have inn : ∀ {j : Fin 8}, Inner 8 (plc r 1 0 t j).1 → j ≠ 0 ∧ j ≠ 7 := fun {j} h => by rw [ex] at h; exact SevenLastManyRoot.late_inner.1 h
  have inn' : ∀ {j : Fin 8}, j ≠ 0 ∧ j ≠ 7 → Inner 8 (plc r 1 0 t j).1 := fun {j} h => by rw [ex]; exact SevenLastManyRoot.late_inner.2 h
  refine ⟨r, t, D, K, no, first, hl, home, call, ⟨1, V⟩, fun f f' => ?_, c1, fun i hi hne β p hp => ?_⟩
  · have key : ∀ f f' : Fin 8, ∃ i : Fin 8, i ≠ f ∧ i ≠ f' ∧ (i = 1 ∨ i = 2 ∨ i = 5 ∨ i = 6) ∧ i ≠ 0 ∧ i ≠ 7 := by decide
    obtain ⟨i, h1, h2, h3, h4⟩ := key f f'
    exact ⟨i, h1, h2, inn' h4, (old i h3).1⟩
  · have hi := inn hi
    rw [ex, ey] at hne
    have hi' : ¬ (i = 3 ∨ i = 4) := fun h => hne ((SevenLastManyRoot.late_rest hi).2 h)
    have hp' : p = 0 ∨ p = 7 := by
      by_contra h
      exact inn' (not_or.1 h) β hp.1 hp.2
    have key : ∀ i p : Fin 8, i ≠ 0 ∧ i ≠ 7 → ¬ (i = 3 ∨ i = 4) → p = 0 ∨ p = 7 → SevenLastManyRoot.hue i ≠ SevenLastManyRoot.hue p := by decide
    exact key i p hi hi' hp'

end witness

end SevenLastManyStates

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
