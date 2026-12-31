module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyHues
public import MobilityMatters.Survey.Separation.Async.SevenRecentSignal

/-!
# Even teams, case C1 with any number of colours: it does not occur for `n ≥ 10`, and what is left for `n = 8`

Hub task 7805, after 7803 (`SevenLastManyHues.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler
(ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task, ten robots, is proved in full.  Item (2), eight robots with three or
more colours, is OPEN and only reduced to `EightLeft`; item (3), a three-colour run in Lean, is not done.**

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`, and it reads the level `X`; a follower with an old target is called pending.

1. **The order of the calls** (`no_nearer`, `order_of_calls`), every even `n ≥ 8`, any number of colours: between `s₀` and `t` no follower is called after a farther one of its half.
2. **C1 does not hold at `t` if `n ≥ 10`** (`no_c1_of_ten`), whatever the colours are.  As in `SevenLastManyHues.no_c1_of_rest`, on the run after `t` it is assumed that `N + 3` epochs follow and that the start is not over up to
   `T` (`O : Opn`); the next theorems discharge the latter by a case split.
3. **So the start is over in time or `LeaderLeft`** (`over_or_left_small`, and `start_left_small` from the start of a run), every even `n ≥ 10`, any number of colours.  The state `SevenLastManyHues.TenLeft` is not left.
4. **For every even `n ≥ 8`** (`over_or_left_eight`) there is one alternative more, `EightLeft`: eight robots, C1 at `t` with `RemainsMany`, three pending followers or more, and the order of the calls.

## The proof

* **The order of the calls** (`shut_near`; for the nearest follower this is `SevenLastManyLeader.shut`).  At a call of `f` every nearer follower `j` is on its row, more than `3/4` under the leader and its target, and it stays so.
  Then the leader does not dive, and a new way outwards on a ray is for `f` or a farther follower, since a nearer one is not at the level; such a ray ends before the signal points of `j`.  A way outwards on the ray of a nearer
  `i` that has begun before the call (`shut_start`) was under a lower level (`Signs.cross`).  So `i` is the nearest one, and `j` was at that level and was called on this way; but then the leader was already farther inside
  than at the call of `f`.
* **Nobody waits behind a low one** (`no_wait`).  Let `q` be exactly on its row under `X` with an old target, not called wrongly, and let a nearer `k` be under its row.  Then the level `Y` of the last call of `q` is under `X`.  A
  half has four followers if `n ≥ 10`; the fourth one, `j`, is not under its row (`one_under`), so it was at the level `Y` at that call, it is farther than `q`, and it was called.  Not before `q`, by the order of the calls.
  And not after `q`: `q` on its row would give a level of at least `X`, and `k` on its row one of at most `Y`.
* **The count** (`count_ten`).  Leave out the two leaders, `g`, and in each half the nearest follower beside `g` and the one with a wrong call (`SevenLastManyStates.wrong_one`).  At least `n - 7` followers remain; each is the
  closest one of the colour of a leader, if only the followers beside `g` with a target near the row count.  This is one follower for each base, so `n - 7 ≤ 2`.

## Eight robots, three colours: what is known, not in Lean

A half has only three followers there, so `no_wait` says nothing.  **C1 does occur with three colours, in a simulation.**  The run of `SevenLastManyRoot.root_reached` was repeated by a script for all colourings with three
colours and all wrong ranks, with exact arithmetic and the rules of the revision.  It ends in C1 at the first last step in 308 cases.  In one of them the robots `0` to `7` have the ranks `3 1 1 3 1 2 2 1`; `1`, `2` are
called for rank `2` and `5`, `6` for rank `3`; at the last step `1`, `2` are at `-3/2` with the target `-5/2`, `5`, `6` at `-5/2` with the target `-7/2`, `3` rests at `-7/2`, and `4` is called.  There pending followers have the
colour of a leader, which `SevenLastManyLeader.no_leader_rest` excludes for two colours; whether `RemainsMany` holds in this state was not checked.  With two colours the script gives the state of `root_reached`.  So for item (2)
one has to show that the start is over in time.  In about 429000 random continuations of these cases both leaders were set at the waiting line after at most `8` epochs, but for 24 that stopped earlier because the test
could no longer show that the start is not over.  This is evidence and no proof.

## Status

*Half* is `F : Flow` (one half in numbers from a rest at `s₀` to `t`).  *Call* is `hc : Cal` (a call of `f`, or of `q`, at `x`).  *Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.
*Side* is `S : Side` (one half of the run in numbers).  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.  *Low* is `hH : Low` (`H` bounds the heights of
the leaders over the robots at time `0`); *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *Rest* is `s₀ ≤ t` and `still` (all robots rest at `s₀`).  *Way* is `JK` (`Indoors` and
`LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`start_left_small`** | Duo, `10 ≤ n`, `hF : IsFrame`, Low, Sizes, `W` (no leader outside at time `0`), `hE` (`huesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_left_small`** | Duo, `10 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `hE` (`huesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| `over_or_left_eight` | the same with `8 ≤ n` | PROVED here, over time; `LeaderLeft` and `EightLeft` are OPEN |
| **`no_c1_of_ten`** | Open, `10 ≤ n`, Low, `hN`, Rest, Way, `V : Views` (`g` reads `a` and `X`), `hE` (`N + 3` epochs from `t`) | PROVED here |
| `off_of_pending` | Duo, `10 ≤ n`, Side, `tm₀`, `tm : Team` at `s₀` and `t`, Rest, `sink` (no target above its place), `hβ`, `V : Views` | PROVED here, over time |
| **`order_of_calls`** | Duo, Side, `hf`, `hk` (two followers of the half), `hkf` (`k` is nearer), `s₀ ≤ x ≤ y < t`, `cf` (`f` is called at `x`) | PROVED here, over time |
| `rung_of_call` | Duo, Side, `hq` (a follower of the half), `s₀ ≤ x < t`, `hc` (it is called at `x`) | PROVED here, over time |
| `no_wait` | Half, `hq`, `hk`, `hj`, `kq` (`k` is nearer than `q`), `jq`, `s₀ ≤ x < t`, Call, `right` (not a wrong call), `wait`, `yq`, `yk`, `yj`, `yj'` (the heights at `t`); the conclusion is `False` | PROVED here, numbers over time |
| `no_nearer`, `shut_near` | Half, `hf`, `hg`, `gf` (`g` is nearer than `f`), `s₀ ≤ x ≤ w ≤ t`, Call | PROVED here, numbers over time |
| `shut_start` | Half, `hf`, `hg`, `gν` (`g` is not the nearest one), `gf`, `s₀ ≤ x ≤ t`, Call | PROVED here, numbers over time |
| `inner_point` | `G : Signs`, `hg`, `hf`, `h` (`g` is nearer), ranks in the range | PROVED here, numbers |
| `count_ten` | `tm : Team`, `n` even, `hl`, `hl'`, `ne` (the two leaders), `inn` (all others are followers), `V : Views`, `low` (in each half all `old` followers but two and `g` are off their rows and outside `M`), `rest`, `c1` | PROVED here, one state |
| `one_under`, `nearest_beside`, `only_bases` | `n` even; `tm`, `V`, two followers under their rows; `tm`, `8 ≤ n`; the bases of the two leaders | PROVED here, one state |

`EightLeft` is a definition.  That the hypotheses of `over_or_left_small` hold together for some run with three colours is not checked in Lean.

## Not covered here

* **`n = 8` with three or more colours in case C1** (`EightLeft`): OPEN.  (Two colours are closed by `SevenLastManyLeader`.)  By the simulation C1 is not impossible there; what follows the first last step (`SevenLastManyPlaces`, two
  colours) is not done for three colours.
* **An admitted three-colour run in Lean**, item (3) of the task: none is given.  The run above is only simulated, and no fact named in the task (`level_own`, `level_other`) is refuted for three colours.
* **C2** with the true colour, and the cases A (no follower is called at `t` with all leaders on their base columns) and B (a leader with its target off its base column): left in `LeaderLeft`, nothing new is proved about them here.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves.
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

namespace SevenLastManyHuesSmall

/-! ## 1. The order of the calls in one half -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (sank)
open SevenLastManyLeader (shut)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j k q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {Ξ : ℝ}

/-- A signal point of a nearer follower is farther inside. -/
theorem inner_point (G : Signs H A d ρ κ rnk M C S) (hg : g ∈ H) (hf : f ∈ H) (h : κ g < κ f) {k k' : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ M) (h1' : 1 ≤ k') (h2' : k' ≤ M) : C f k' < C g k :=
  G.wide hg hf h1 h2 h1' h2' (G.far g hg f hf h _ _ h1 h2 h1' h2')

/-- **At a call of `f` the target of the leader is not as far inside as a signal point of a nearer follower `g`**, neither of them the nearest one. -/
theorem shut_start (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (hg : g ∈ H) (gν : g ≠ ν) (gf : κ g < κ f) {z' : ℝ} (h0 : s₀ ≤ x) (h1 : x ≤ t)
    (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M) : P' x < C g k := by
  have fν : f ≠ ν := fun h => by subst h; exact absurd (F.min g hg gν) (not_lt.2 gf.le)
  obtain ⟨X, k', c1, c2, e1, e2, -, near, -⟩ := id hc
  have hP : P x < C g k := by rw [e1]; exact inner_point F.sg hg hf gf k1 k2 c1 c2
  rcases F.leg h0 h1 with ⟨⟨h, -⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · rw [h]; exact hP
  have inward : P' x ≤ P w₀ → P' x < C g k := fun h => by
    obtain ⟨γ, g0, g1, e3, -⟩ := way x w2.le le_rfl
    refine lt_of_le_of_lt ?_ hP
    rw [e3]; nlinarith
  rcases m with ⟨h, -⟩ | ⟨X', i, hi, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, on, dir⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
  · exact inward h.le
  · have A0 := (F.sg.nums hi).1
    rcases dir with ⟨ss, yi⟩ | ⟨ss, -⟩
    swap
    · exact inward (by rw [b1, b3]; nlinarith)
    by_cases hκ : κ g < κ i
    · -- the ray of a farther follower ends before
      have h3 := inner_point F.sg hg hi hκ k1 k2 (F.sg.rk1 i hi) (F.sg.rkM i hi)
      rw [← (F.sg.own i hi).1] at h3
      rw [b3]; nlinarith
    exfalso
    have hif : κ i < κ f := lt_of_le_of_lt (not_lt.1 hκ) gf
    -- the level at the call is over the one of the ray
    obtain ⟨γ, g0, g1, e3, e4, -⟩ := way x w2.le le_rfl
    have hX : X' < X := F.sg.cross hi hf hif c1 c2 (σ := s + γ * (s' - s)) (by rw [e3, b1, b3]; ring) (by rw [e4, b2, b4]; ring) e1 e2
    have rg := (F.sg.nums hg).2.2.2
    have yg := near g hg gf
    have fg := F.anti hg w1 w2.le h1
    -- `g` was at the level of the ray, and it was called on the way
    have yg₀ : y w₀ g = X' := by
      rcases all g hg with h | h
      · exact h
      · linarith
    have iν : i = ν := by
      by_contra iν
      have := on ν F.mem (F.min i hi iν)
      have := F.anti F.mem w1 w2.le h1
      have := near ν F.mem (F.min f hf fν)
      linarith
    subst iν
    obtain ⟨n1, n2⟩ := F.ray_near hi (X := X') a0 a1
    obtain ⟨n3, n4⟩ := F.ray_near hi (X := X') (s := s + γ * (s' - s)) (by nlinarith) (by nlinarith)
    have vx : v x = X' - (s + γ * (s' - s)) * d i := by rw [e4, b2, b4]; ring
    have h3 := F.sg.third hf c1 c2
    obtain ⟨x₁, x1, x2, hc₁, -⟩ := sank F hg w1 w2.le h1 (by rw [yg₀, yg]; linarith)
    rcases Nat.lt_or_ge x₁ w₀ with h4 | h4
    · have := (SevenLastManyStates.low_on F hg gν x1 hc₁ h4.le (by omega)).1
      have := (F.sg.nums hi).2.2.2
      linarith
    · obtain ⟨X₁, k₁, c1', c2', e1', -⟩ := hc₁
      obtain ⟨γ₁, -, -, -, -, mono⟩ := way x₁ h4 x2.le
      have := mono (by rw [b1, b3]; nlinarith)
      rw [e1', e1] at this
      exact absurd (inner_point F.sg hg hf gf c1' c2' c1 c2) (not_lt.2 this)
  · exact inward h
  · exact inward h.le

/-- **The order of the calls**, any number of ranks.  After a call of `f` the leader never goes in as far as a signal point of a nearer follower `g`. -/
theorem shut_near (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (hg : g ∈ H) (gf : κ g < κ f) {z' : ℝ} (h0 : s₀ ≤ x) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') {w : ℕ}
    (h : x ≤ w) : w ≤ t → ∀ k, 1 ≤ k → k ≤ M → P w < C g k ∧ P' w < C g k := by
  have fν : f ≠ ν := fun h => by
    subst h
    by_cases e : g = f
    · rw [e] at gf; exact lt_irrefl _ gf
    · exact absurd (F.min g hg e) (not_lt.2 gf.le)
  by_cases gν : g = ν
  · subst gν; exact shut F hf fν h0 hc h
  intro ht
  -- every nearer follower is far under the leader from the call on
  have down : ∀ i ∈ H, κ i < κ f → ∀ u, x ≤ u → u ≤ t → SevenLastHomeInside.Down y v v' i u := fun i hi hκ u h1 h2 => by
    obtain ⟨X, k', c1, c2, e1, e2, -, near, -⟩ := id hc
    exact F.down_on hi h0 h1 ((F.at_call hf fν h0 (h1.trans h2) c1 c2 e1 e2 near).2.2 i hi (near i hi hκ)) h2
  induction w, h using Nat.le_induction with
  | base =>
    intro k k1 k2
    refine ⟨?_, shut_start F hf hg gν gf h0 ht hc k1 k2⟩
    obtain ⟨X, k', c1, c2, e1, -⟩ := hc
    rw [e1]; exact inner_point F.sg hg hf gf k1 k2 c1 c2
  | succ w h ih =>
    intro k k1 k2
    obtain ⟨h3, h4⟩ := ih (by omega) k k1 k2
    rcases F.lead w (by omega) (by omega) with ⟨⟨e1, -⟩, β, b0, b1, e3, -⟩ | ⟨⟨e1, -⟩, -, m⟩
    · exact ⟨by rw [e3]; exact SevenLooseHalves.mix_lt b0 b1 h3 h4, by rw [e1]; exact h4⟩
    refine ⟨by rw [e1]; exact h3, ?_⟩
    rcases m with ⟨e, -⟩ | ⟨X', i, hi, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, -⟩, -, -, dir⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e]; exact h3
    · have A0 := (F.sg.nums hi).1
      rcases dir with ⟨-, yi⟩ | ⟨ss, -⟩
      · have hκ : κ g < κ i := by
          refine gf.trans_le (not_lt.1 fun hκ => ?_)
          have h5 := (down i hi hκ w h (by omega)).1
          have h6 := (F.ray_near hi (X := X') a0 a1).1
          linarith
        have h5 := inner_point F.sg hg hi hκ k1 k2 (F.sg.rk1 i hi) (F.sg.rkM i hi)
        rw [← (F.sg.own i hi).1] at h5
        rw [b3]; nlinarith
      · rw [b3]; rw [b1] at h3; nlinarith
    · exact e.trans_lt h3
    · rw [e]; exact h3

/-- After a call of `f` no nearer follower is called. -/
theorem no_nearer (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (hg : g ∈ H) (gf : κ g < κ f) {z' z'' : ℝ} (h0 : s₀ ≤ x) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') {w : ℕ}
    (h : x ≤ w) (h1 : w ≤ t) : ¬ Cal H ρ κ M C S g (y w) (P w) (v w) z'' := fun ⟨_, k, k1, k2, e, _⟩ => (shut_near F hf hg gf h0 hc h h1 k k1 k2).1.ne e

/-- **No follower waits behind a low one if the half has a fourth.**  At the last call of `q` (at `x`) its target was not under its row; at `t` it is exactly on its row under `Ξ` with this target still under it, a nearer
follower `k` is at most `1/4` under its row, and another one `j` at most `1/4` over its row and not under it.  This is impossible. -/
theorem no_wait (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hq : q ∈ H) (hk : k ∈ H) (hj : j ∈ H) (kq : κ k < κ q) (jq : j ≠ q) {z' : ℝ} (h0 : s₀ ≤ x) (h1 : x < t)
    (hc : Cal H ρ κ M C S q (y x) (P x) (v x) z') (right : y x ν + ρ ν - ρ q ≤ z') (wait : z' < y t q) (yq : y t q = Ξ - ρ q) (yk : Ξ - ρ k - 1 / 4 ≤ y t k)
    (yj : y t j ≤ Ξ - ρ j + 1 / 4) (yj' : Ξ - ρ j ≤ y t j) : False := by
  have qν : q ≠ ν := fun h => by
    subst h
    by_cases e : k = q
    · rw [e] at kq; exact lt_irrefl _ kq
    · exact absurd (F.min k hk e) (not_lt.2 kq.le)
  obtain ⟨Y, k', c1, c2, e1, e2, oth, near, -⟩ := id hc
  have hY : Y < Ξ := by have := near ν F.mem (F.min q hq qν); linarith
  have hk1 := near k hk kq
  have hk2 := F.anti hk h0 h1.le le_rfl
  have hj2 := F.anti hj h0 h1.le le_rfl
  have rj := (F.sg.nums hj).2.2.2
  have hj1 : y x j = Y := by
    rcases oth j hj jq with h | h
    · exact h
    · linarith
  have qj : κ q < κ j := by
    refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => jq (F.fan.key q hq j hj h).symm
    have := near j hj h; linarith
  obtain ⟨x', a1, a2, hc', -⟩ := sank F hj h0 h1.le le_rfl (by linarith)
  rcases Nat.lt_or_ge x x' with h | h
  · obtain ⟨Y', _, -, -, -, -, -, near', -⟩ := hc'
    have b1 := near' q hq qj
    have b2 := near' k hk (kq.trans qj)
    have b3 := F.anti hq a1 a2.le le_rfl
    have b4 := F.anti hk h0 h.le a2.le
    linarith
  · exact no_nearer F hj hq qj a1 hc' h h1.le hc

end numbers

/-! ## 2. One state: a count of the followers -/

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)
open SevenLastManyHues (hues_off)

section count

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X : ℝ} {g i j k l l' p q : Fin n} {a : Fin m} {M : Finset (Fin n)} {old : Fin n → Prop}

/-- An even team has no other base than the two of its leaders. -/
theorem only_bases (ho : ¬ Odd n) (hb : Base n b) (hb' : Base n b') (ne : b ≠ b') (hβ : Base n β) : β = b ∨ β = b' := by
  rcases (base_even ho).1 hβ with a1 | a1 <;> rcases (base_even ho).1 hb with a2 | a2 <;> rcases (base_even ho).1 hb' with a3 | a3 <;> first
    | exact .inl (a1.trans a2.symm)
    | exact .inr (a1.trans a3.symm)
    | exact absurd (a2.trans a3.symm) ne

/-- Beside `g` only one follower of a half is under its row. -/
theorem one_under (tm : Team x col e) (ho : ¬ Odd n) (V : Views col x g a X) (hβ : Base n β) (hk : k ∈ halfOf x β) (hj : j ∈ halfOf x β) (kg : k ≠ g) (jg : j ≠ g) (gk : gap col x X k < 0)
    (gj : gap col x X j < 0) : k = j := by
  have side : ∀ {i}, i ∈ halfOf x β → i ≠ g → gap col x X i < 0 → SevenLastManyHues.Closest x col (· ≠ g) β i := fun {i} hi ig h => by
    obtain ⟨γ, c, ⟨-, o⟩ | ⟨h', -⟩⟩ := hues_off V ig (mem_half.1 hi).1 h.ne
    swap
    · linarith
    have hγ : Base n γ := by obtain ⟨p, hp, -⟩ := c; exact hp.1
    obtain rfl := own_unique hγ hβ (tm.onCol (mem_half.1 hi).1) o (mem_half.1 hi).2
    exact c
  exact (side hk kg gk).one tm ho (side hj jg gj) (mem_half.1 hk).1 (mem_half.1 hj).1 kg jg

/-- The nearest follower of a half beside `g`. -/
theorem nearest_beside (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hβ : Base n β) (g : Fin n) : ∃ ν ∈ halfOf x β, ν ≠ g ∧ ∀ q ∈ halfOf x β, q ≠ g → q ≠ ν → far x β ν < far x β q := by
  have h3 := SevenLateSignals.half_three tm ho n8 hβ
  have h4 := Finset.pred_card_le_card_erase (s := halfOf x β) (a := g)
  obtain ⟨ν, hν, hm⟩ := Finset.exists_min_image ((halfOf x β).erase g) (far x β) (Finset.card_pos.1 (by omega))
  obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hν
  refine ⟨ν, h6, h5, fun q hq hqg hne => lt_of_le_of_ne (hm q (Finset.mem_erase.2 ⟨hqg, hq⟩)) fun h => hne ?_⟩
  exact (tm.foll_inj (mem_half.1 h6).1 (mem_half.1 hq).1 (dist_one ho hβ (tm.onCol (mem_half.1 h6).1) (tm.onCol (mem_half.1 hq).1) h)).symm

/-- **The count for ten robots.**  Let in each half all `old` followers but two (and `g`) be off their rows and outside `M` (`low`), let those that are not `old` be outside `M` (`rest`), and let C1 hold (`c1`).  Then there are
less than ten robots. -/
theorem count_ten (tm : Team x col e) (ho : ¬ Odd n) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (inn : ∀ j, j ≠ l → j ≠ l' → Foll n (x j).1) (V : Views col x g a X)
    (low : ∀ β, Base n β → ∃ ν q₀, ∀ q ∈ halfOf x β, q ≠ ν → q ≠ q₀ → q ≠ g → old q → gap col x X q ≠ 0 ∧ q ∉ M)
    (rest : ∀ q, q ≠ g → Foll n (x q).1 → ¬ old q → q ∉ M)
    (c1 : ∀ k j, k ∉ M → Foll n (x k).1 → ¬ old k → ¬ SevenLastPending.First M col x k → j ∉ M → Foll n (x j).1 → j ≠ k → False) : n < 10 := by
  by_contra n10
  have bases : ∀ {β}, Base n β → β = b ∨ β = b' := fun h => only_bases ho hl.1 hl'.1 ne h
  obtain ⟨ν, q₀, lo⟩ := low b hl.1
  obtain ⟨ν', q₀', lo'⟩ := low b' hl'.1
  let E : Finset (Fin n) := Finset.univ \ {l, l', g, ν, ν', q₀, q₀'}
  have memE : ∀ {q}, q ∈ E → q ≠ l ∧ q ≠ l' ∧ q ≠ g ∧ q ≠ ν ∧ q ≠ ν' ∧ q ≠ q₀ ∧ q ≠ q₀' := fun {q} h => by
    have h := (Finset.mem_sdiff.1 h).2
    simpa [not_or] using h
  have hE : n ≤ E.card + 7 := by
    have h1 := Finset.le_card_sdiff ({l, l', g, ν, ν', q₀, q₀'} : Finset (Fin n)) Finset.univ
    have h2 : ({l, l', g, ν, ν', q₀, q₀'} : Finset (Fin n)).card ≤ 7 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change n - _ ≤ E.card at h1
    omega
  have fo : ∀ {q}, q ∈ E → Foll n (x q).1 := fun h => inn _ (memE h).1 (memE h).2.1
  have key : ∀ {q}, q ∈ E → old q → gap col x X q ≠ 0 ∧ q ∉ M := fun {q} hq ho' => by
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := memE hq
    by_cases h : Own b (x q).1
    · exact lo q (mem_half.2 ⟨fo hq, h⟩) h2 h4 h1 ho'
    · exact lo' q (mem_half.2 ⟨fo hq, by_contra fun h' => ne (not_own_one hl.1 hl'.1 h h')⟩) h3 h5 h1 ho'
  have out : ∀ {q}, q ∈ E → q ∉ M := fun {q} hq => by
    by_cases h : old q
    · exact (key hq h).2
    · exact rest q (memE hq).2.2.1 (fo hq) h
  -- each of them is the closest one for some base, if only the followers outside `M` and beside `g` count
  have each : ∀ q, ∃ β : ℝ, q ∈ E → Base n β ∧ SevenLastManyHues.Closest x col (fun k => k ≠ g ∧ k ∉ M) β q := fun q => by
    by_cases hq : q ∈ E
    swap
    · exact ⟨0, fun h => absurd h hq⟩
    by_cases ho' : old q
    · obtain ⟨β, ⟨p, hp, hc, h⟩, -⟩ := hues_off V (memE hq).2.2.1 (fo hq) (key hq ho').1
      exact ⟨β, fun _ => ⟨hp.1, p, hp, hc, fun k hk => h k hk.1⟩⟩
    · obtain ⟨j, hj, jq⟩ := Finset.exists_mem_ne (by omega : 1 < E.card) q
      by_contra hno
      refine c1 q j (out hq) (fo hq) ho' (fun ⟨β, p, hp, hpc, h⟩ => hno ⟨β, fun _ => ⟨hp.1, p, hp, hpc, fun k hk => h k hk.2⟩⟩) (out hj) (fo hj) jq
  choose φ hφ using each
  have h2 : ({b, b'} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  obtain ⟨q, hq, q', hq', qq, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := E) (t := ({b, b'} : Finset ℝ)) (f := φ) (by omega) fun q hq => by
    have := bases (hφ q hq).1
    simpa using this
  have h3 := (hφ q hq).2
  rw [e] at h3
  exact qq (h3.one tm ho (hφ q' hq').2 (fo hq) (fo hq') ⟨(memE hq).2.2.1, out hq⟩ ⟨(memE hq').2.2.1, out hq'⟩)

end count

/-! ## 3. Case C1 does not occur for ten robots or more -/

section runs

open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side Rung side_of pending_call wrong_one)
open SevenLastTwoOld (offRows mem_off RemainsMany)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHues (huesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p ν : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- A call before the first last step, in the numbers of the half. -/
theorem rung_of_call (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) {q : Fin w.1.n} {x : ℕ} (hq : q ∈ halfOf (plc r α c s₀) β) (h0 : s₀ ≤ x) (h1 : x < t) (hc : SevenLooseCut.Called r α c x q) :
    Rung r α c β p s₀ x q := by
  obtain ⟨hix, hlk, hz⟩ := hc
  obtain ⟨e0, e1, -⟩ := D.look hlk
  refine (S.flow.foll x h0 h1 q hq).resolve_left fun nz => ?_
  have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) hix) (by rw [e1]; exact hz)
  rw [e1, ← e0] at this
  exact this nz

/-- **The order of the calls in a run**, any number of colours: from a rest at `s₀` to the first last step no follower is called after a farther one of its half. -/
theorem order_of_calls (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) {f k : Fin w.1.n} {x y : ℕ} (hf : f ∈ halfOf (plc r α c s₀) β) (hk : k ∈ halfOf (plc r α c s₀) β)
    (hkf : far (plc r α c s₀) β k < far (plc r α c s₀) β f) (h0 : s₀ ≤ x) (xy : x ≤ y) (yt : y < t) (cf : SevenLooseCut.Called r α c x f) : ¬ SevenLooseCut.Called r α c y k := fun ck =>
  no_nearer S.flow hf hk hkf h0 (rung_of_call D S hf h0 (by omega) cf) xy yt.le (rung_of_call D S hk (h0.trans xy) yt ck)

/-- **What the calls of one half say at the first last step**, ten robots or more, any number of colours: all pending followers of the half but two (and `g`) are off their rows for the level that `g` reads, and their targets are
at most `1/4` off. -/
theorem off_of_pending (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (S : Side r α c β p ν s₀ t) (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (st : s₀ ≤ t)
    (still : tgt r α c s₀ = plc r α c s₀) (sink : SevenLoosePending.AllSink r α c t) (hβ : Base w.1.n β) (V : Views w.1.col (plc r α c t) g a X) :
    ∃ ν₁ q₀, ∀ q ∈ halfOf (plc r α c t) β, q ≠ ν₁ → q ≠ q₀ → q ≠ g → tgt r α c t q ≠ plc r α c t q → gap w.1.col (plc r α c t) X q ≠ 0 ∧ q ∉ offRows r α c X t := by
  have F := S.flow
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) β ↔ q ∈ halfOf (plc r α c s₀) β := fun {q} => by rw [same_half tm₀ tm, mem_half]
  have fr : ∀ {q}, q ∈ halfOf (plc r α c t) β → far (plc r α c t) β q = far (plc r α c s₀) β q := fun {q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 (hh.1 hq)).1]
  have row : ∀ j, rowOf w.1.col X j = X - below w.1.col j := fun j => rfl
  obtain ⟨q₀, W⟩ := wrong_one F S.three S.nn
  obtain ⟨k, hk, kg, km⟩ := nearest_beside tm D.even (by omega) hβ g
  refine ⟨k, q₀, fun q hq qk hq0 qg old => ?_⟩
  have hlt := km q hq qg qk
  rw [fr hk, fr hq] at hlt
  have hq' := hh.1 hq
  have hk' := hh.1 hk
  have hi := SevenLooseHalt.inner_of tm (mem_half.1 hq).1
  have qν : q ≠ ν := fun h => by
    subst h
    exact lt_asymm hlt (F.min k hk' qk.symm)
  obtain ⟨x, h0, h1, call, h4⟩ := pending_call D st still hi old
  have hC := rung_of_call D S hq' h0 h1 call
  unfold Rung at hC
  have hW := W q hq' qν hq0 x h0 h1 hC
  have lo : (tgt r α c t q).2 < (plc r α c t q).2 := lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  simp only [h4] at hW hC
  -- the nearer follower `k` is lower over its row than `q`
  have low : gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q := by
    obtain ⟨Y, i, -, -, -, -, -, near, -⟩ := id hC
    have yν := near ν F.mem (F.min q hq' qν)
    have yk := near k hk' hlt
    have ak := F.anti hk' h0 h1.le le_rfl
    simp only at yν yk ak
    unfold gap
    rw [row, row]; linarith
  have fit : ∀ {i}, i ≠ g → i ∈ halfOf (plc r α c t) β → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 := fun h1 h2 => (V.others _ h1 (mem_half.1 h2).1).1
  have fk := abs_le.1 (fit kg hk)
  have fq := abs_le.1 (fit qg hq)
  have gq : gap w.1.col (plc r α c t) X q = (plc r α c t q).2 - rowOf w.1.col X q := rfl
  constructor
  · intro zero
    have gk : gap w.1.col (plc r α c t) X k < 0 := by linarith
    -- a fourth follower of the half
    have h5 := SevenRecentSignal.half_four tm D.even n10 hβ
    have h6 : (({k, q, g} : Finset (Fin w.1.n))).card ≤ 3 := Finset.card_le_three
    obtain ⟨j, hj, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : (({k, q, g} : Finset (Fin w.1.n))).card < (halfOf (plc r α c t) β).card)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    obtain ⟨jk, jq, jg⟩ := hn
    have gj : 0 ≤ gap w.1.col (plc r α c t) X j := not_lt.1 fun h => jk (one_under tm D.even V hβ hj hk jg kg h gk)
    have fj := abs_le.1 (fit jg hj)
    unfold gap at gj fj fk zero
    rw [row] at gj fj fk zero
    exact no_wait F hq' hk' (hh.1 hj) hlt jq h0 h1 hC hW lo (Ξ := X) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact fun h => absurd (mem_off.1 h).2 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))

/-- **Case C1 does not occur for ten robots or more**, any number of colours.  (`SevenLastManyHues.no_c1_of_rest` has this for twelve or more.) -/
theorem no_c1_of_ten (O : Opn r α c e b b' l l' T) (n10 : 10 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (V : Views w.1.col (plc r α c t) g a X) (hE : r.EpochsBetween (N + 2 + 1) t T) : ¬ C1 r α c X t := fun c1 => by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O (by omega) hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm (by omega) hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  have inn : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t j).1 := fun h => SevenLooseHalt.inner_of tm h
  refine absurd (count_ten (b := b) (b' := b') (l := l) (l' := l') (M := offRows r α c X t) (old := fun i => tgt r α c t i ≠ plc r α c t i) tm D.even (D.lead t) (D.lead' t) D.ne (fun j h1 h2 => ?_) V (fun β hβ => ?_)
    (fun q hqg hq hold h => ?_) fun k j h1 h2 h3 h4 h5 h6 h7 => c1 ⟨k, j, h1, inn h2, not_not.1 h3, h4, h5, inn h6, h7⟩) (by omega)
  · refine Inner.foll fun β hβ hw => ?_
    rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 h
    · exact h2 h
  · by_cases h : β = b
    · subst h; exact off_of_pending D n10 S tm₀ tm st still sink hβ V
    · have h' := (only_bases D.even (D.lead t).1 (D.lead' t).1 D.ne hβ).resolve_left h
      subst h'; exact off_of_pending D n10 S' tm₀ tm st still sink hβ V
  · refine absurd (mem_off.1 h).2 (not_lt.2 ?_)
    rw [not_not.1 hold]
    exact (V.others _ hqg hq).1

/-- **What is left of C1**: eight robots, and at the first last step `t` after `s` C1 holds, with all that `SevenLastManyTrue.RootLeft` says of what `g` reads (`RemainsMany`) and of the number of pending followers; and since
some rest at `s₀ ≤ s` no follower was called after a farther one of its half. -/
def EightLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (s T : ℕ) : Prop :=
  w.1.n = 8 ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ (∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧
    ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ RemainsMany r α c l l' g a X t ∧ C1 r α c X t ∧
      (∀ f f', ∃ i, i ≠ f ∧ i ≠ f' ∧ Inner w.1.n (plc r α c t i).1 ∧ tgt r α c t i ≠ plc r α c t i) ∧
      ∃ s₀ ≤ s, tgt r α c s₀ = plc r α c s₀ ∧ ∀ β, Base w.1.n β → ∀ f ∈ halfOf (plc r α c s₀) β, ∀ k ∈ halfOf (plc r α c s₀) β, far (plc r α c s₀) β k < far (plc r α c s₀) β f →
        ∀ x y, s₀ ≤ x → x ≤ y → y < t → SevenLooseCut.Called r α c x f → ¬ SevenLooseCut.Called r α c y k

/-- **From a rest, every even `n ≥ 8`, any number of colours: the start is over in time, or `LeaderLeft`, or `EightLeft`.** -/
theorem over_or_left_eight (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ EightLeft r α c l l' s T := by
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
  · have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
    have first₀ := fun v h5 h6 => first v (s1.trans h5) h6
    have hE₃ := epochs_earlier tT hE₂
    have n9 : w.1.n < 10 := not_le.1 fun n10 => no_c1_of_ten O n10 hH hN t0 still JK' first₀ V hE₃ c1
    have := D.even
    obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE₃ t0 still JK' first₀
    obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE₃ t0 still (fun v h1 h2 => ⟨(JK' v h1 h2).1.symm, (JK' v h1 h2).2.symm⟩) first₀
    refine .inr (.inr ⟨by rw [Nat.odd_iff] at this; omega, t, st, tT.trans T1, hL, first', home, g, a, X, call, V, Q, c1, three, s₀, h1, still, fun β hβ f hf k hk hkf x y h5 h6 h7 cf => ?_⟩)
    rcases only_bases D.even (D.lead t).1 (D.lead' t).1 D.ne hβ with rfl | rfl
    · exact order_of_calls D S hf hk hkf h5 h6 h7 cf
    · exact order_of_calls D S' hf hk hkf h5 h6 h7 cf
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

/-- **From a rest, every even `n ≥ 10`, any number of colours: the start is over in time, or `LeaderLeft`.**  So `SevenLastManyHues.TenLeft` is not left. -/
theorem over_or_left_small (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T :=
  (over_or_left_eight D (by omega) hF hH hN hJ K hE).imp_right fun h => h.resolve_right fun h => absurd h.1 (by omega)

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 10`, any number of colours: the start is over in time, or `LeaderLeft`. -/
theorem start_left_small (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c 0 T := by
  have left := over_or_left_small D n10 hF hH hN hJ (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end runs

end SevenLastManyHuesSmall

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
