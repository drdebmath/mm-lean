module

public import MobilityMatters.Survey.Separation.Async.SevenLossBound
public import MobilityMatters.Survey.Separation.Async.SevenOddWrongCalls

/-!
# Seventh revision, odd teams of seven or more, any number of colours: no run loses its level before the final phase

Hub task 7619, continues task 7618.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The question.**  With many colours the prices of the calls are too small: with eight colours or more all followers together can have paid their tolls within `1/10` (`SevenOddManyColours.not_pins`).  Can an admitted run then lose its level, that is, leave no unpaid
follower that fixes it?

**The answer: no, until the run is over or in the first `LastPhase`**, for *every* odd `n ≥ 7` and *every* number of colours from two on (`level`, `signal`, `view`, `held`; `seventeen` is the team with `n = 17` and eight colours).  Nothing is proved about the level after the first event
in the final phase, and nothing for `n = 5`.

## Why the prices do not matter

The prices count sets of calls that no run makes.  The order of the calls is what counts, and this was proved before for all colours: `SevenColumnHeight`, `SevenHeightFinal` and `SevenLossBound` give one common height `Z ≥ ρ - 1/10`, as long as the run is `SevenHeightFinal.Quiet` (no complete break, no
new target by a last view).
* A follower obeys a call only if all nearer followers are on their rows.  As soon as one follower is `3/4` below the leader, every break from less than `2/5` goes out sideways and not down, and a leader on its way out passes no signal point for a farther follower and a later rank.
* So only the two followers next to the middle column can get a target below their right row (`losers`).
* Before a follower at distance `3` or more is called, those followers have old targets and fix the level; from then on the two followers at distance `2` rest on their rows and fix it.  In both cases there are two of them, so one is left besides any follower that is called.

**New here** is the bridge: before the end a run *is* `Quiet` (`quiet`).  A complete break in such a run is a settled one, so the run is over (`Way`, `Way.settled`); and a robot that gets a new target by a last view sees a `LastPhase` (`last_lead`, and `SevenOddShort.goal` for a follower).  With it the
statements of `SevenOddManyColours` on the level hold without the pin property, without three colours and without a bound on the number of colours.

## Status

Definitions: `Way` (the way of the leader), `Early`.

`Fix`: as in `SevenOddHeld` (the facts on columns, colours and the leader).  `Run`: `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, the robots in a frame at `t₀`, `Dropped` at `t₀` for the row `ρ`, `l` leads at `t₀`, `t ≥ t₀`.  `Early`: at no time from `t₀` on and before `t` the run is over (`Over`) or in
`LastPhase`; `t` itself may be the first such time.  All theorems in the table are about states or runs; none is about prices.

| statement | status | hypotheses |
|---|---|---|
| `Way.move` | PROVED | `Way`, every robot at its place or on its way, no target of a follower above its place |
| `Way.lead` | PROVED | `Fix`, a *Look* of the leader, no complete break, not `LastPhase`, no follower above `ρ` |
| `Way.settled` | PROVED | `Way`, `Fix`, a complete break, no target of a follower lower than `ρ - 1/10 - κ - 1/2` |
| `last_lead` | PROVED | `Fix`, a last view of the leader |
| `rests` | PROVED | `Fix`, a follower with place and target at the height of its row |
| `early_of` | PROVED | not `SevenOddWrongCalls.Ended` between `t₀` and `t` |
| `fixed` | PROVED | an admitted run, odd `n ≥ 5`, two colours, a frame and the leader at `t₀` |
| `quiet` | PROVED | `Run`, `Early` |
| `level` (item (1)) | PROVED | `Run`, `Early`; in part (2) the place of the leader and of the followers that the statement names |
| `signal`, `view` (item (1)) | PROVED | `Run`, `Early`, and the state of `SevenOddManyColours.signal_level` or `view_level` |
| `losers`: at most two followers are ever called too low, both next to the middle | PROVED | `Run`, `Early` |
| `after`: after the first event in the final phase the common height holds with a loss of at most `1/4` | PROVED | `Run`, `Early`, no complete break at `t` |
| `held` (item (1), from an `Entry`) | PROVED | `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, an `Entry` at `s`, `Held` from `s` to `t₁`; the conclusion at `t` is for `Early` |
| `seventeen` (item (1), one team) | PROVED | as `held`, with `n = 17` and eight colours; keeps only part (1) of `held`, and drops the clause on the level of a call or good view (part (2) of `held`); for that team use `held`, `signal` or `view` |
| items (2) and (3): what follows a lost level, and a repair of the program | NOT NEEDED before the first `LastPhase`, since no level is lost there; not attempted for later times | |
| the level at later times in the final phase | OPEN | |
| that a run comes to its end, and the number of epochs until then | OPEN | |
| `n = 5` | not treated here | there is no follower at distance `3` |

## The search that came first (evidence, not a proof)

An old program for the least drop of the height (task 7232), without its cut at `1/10`; stops at the special points only, equality by images modulo a 61-bit prime with long doubles for the order; planted starts; about 11 CPU-minutes.  The greatest loss of the level at a call or a good view was `.09998` for `n = 7` with
two colours and `.09819` for `n = 5` with two colours (both graphs complete).  All larger teams were **cut off**: `.09881` for `n = 7` with three colours, `.00777` for `n = 9` with four, `.04297` for `n = 13` with six, `0` for `n = 17` with eight; the last three say little.  It never passed `1/10`.  Without the clause for
`3/4` in the break the same search finds four targets that are too low for `n = 9`, also of far followers.  The theorems do not use the search.

## Limits

`Early` is a hypothesis on the run: nothing here says that a run ends.  No example run with seventeen robots is given.  `Over` and `LastPhase` may come early.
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

namespace SevenOddLevelLost

open SevenSpan (plc tgt)
open SevenSpanOdd (Srv offs_mid foll_iff mix_abs)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Snd Turn)
open SevenOddHeld (Fix Dn lead_see event)
open SevenOddShort (goal)
open SevenOddSink (serve)
open SevenOddEnter (Entry Held)
open SevenOddWrongCalls (home_turn Bk LastPhase Ended)
open SevenRowRest (Dropped)
open SevenColumnHeight (Geo Team' geo hts Under FixedAt under_of fixed_of col_dist)
open SevenHeightFinal (LastView)

/-! ## The way of the leader, and complete breaks -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {j l : Fin n} {ρ h δ : ℝ}

/-- **The way of the leader**: it does not cross the middle column, from `2/5` or more it does not come back below `2/5`, and it comes to `2/5` only as `SevenOddWrongCalls.Bk` says. -/
structure Way (x y : Fin n → ℝ × ℝ) (l : Fin n) (h : ℝ) : Prop where
  side : 0 ≤ (x l).1 * (y l).1
  far : 2 / 5 ≤ |(x l).1| → 2 / 5 ≤ |(y l).1|
  bk : Bk x y l h

/-- A move keeps the way. -/
theorem Way.move (W : Way x y l h) (hM : Mv x y x') (hy : ∀ j, j ≠ l → (y j).2 ≤ (x j).2) : Way x' y l h := by
  obtain ⟨β, b0, b1, hβ⟩ := hM l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
  · rw [e1, show ((x l).1 + β * ((y l).1 - (x l).1)) * (y l).1 = (1 - β) * ((x l).1 * (y l).1) + β * (y l).1 ^ 2 by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 b1) W.side) (mul_nonneg b0 (sq_nonneg _))
  · by_cases hc : 2 / 5 ≤ |(x l).1|
    · exact W.far hc
    by_contra hn
    have h1 : |(x' l).1| ≤ (1 - β) * |(x l).1| + β * |(y l).1| := by
      rw [e1, show (x l).1 + β * ((y l).1 - (x l).1) = (1 - β) * (x l).1 + β * (y l).1 by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 b1), abs_of_nonneg b0]
    have h2 := mul_le_mul_of_nonneg_left (le_max_left |(x l).1| |(y l).1|) (sub_nonneg.2 b1)
    have h3 := mul_le_mul_of_nonneg_left (le_max_right |(x l).1| |(y l).1|) b0
    have h4 : max |(x l).1| |(y l).1| < 2 / 5 := max_lt (not_le.1 hc) (not_le.1 hn)
    linarith
  · have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      have p1 : (x l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n1; linarith
      have p2 : (y l).1 ≠ 0 := fun h' => by rw [h', abs_zero] at n2; linarith
      rw [e1, (mix_abs (lt_of_le_of_ne W.side (mul_ne_zero p1 p2).symm) b0 b1).1] at hx
      rcases b0.eq_or_lt with h' | h'
      · rw [← h'] at hx; linarith
      · nlinarith
    have heq : (y l).2 = (x l).2 → (y l).2 = (x' l).2 := fun h' => by rw [e2, h']; ring
    rcases W.bk hx' with h1 | ⟨h1, j, hj, h3⟩ | ⟨h1, h3, h4⟩
    · exact .inl h1
    · refine .inr (.inl ⟨heq h1, j, hj, ?_⟩)
      rw [← heq h1, h1]
      exact lt_of_le_of_lt (hM.le le_rfl (hy j hj)) h3
    · exact .inr (.inr ⟨h1, heq h3, by rw [← heq h3, h3]; exact h4⟩)

/-- **A *Look* of the leader before the final phase** gives a target with this property, whatever rule acts. -/
theorem Way.lead (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l δ (y' l)) (hP : ¬ LastPhase col x l)
    (hX : ∀ j, j ≠ l → (x j).2 ≤ ρ) : Way x y' l (ρ + 5 - 2 * (palette col).card) := by
  have small : |(x l).1| < 2 / 5 → 0 ≤ (x l).1 * (y' l).1 → |(y' l).1| < 2 / 5 → Way x y' l (ρ + 5 - 2 * (palette col).card) :=
    fun a b c => ⟨b, fun h => absurd h (not_le.2 a), fun _ => .inl c⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H₀, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · -- a homecoming
    have hlt : |(x l).1| < 2 / 5 := by
      refine lt_of_le_of_ne h2 fun h => hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b l' hb => ?_, fun f hf => ?_⟩)
      · obtain ⟨rfl, rfl⟩ := C.ld hb
        exact ⟨by rw [offs_mid]; exact h, rfl⟩
      · rw [h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), h3, h]; linarith
    obtain ⟨β, b0, b1, hβ⟩ := home_turn C hT h0 h1 h2 h3
    have e1 : (y' l).1 = (1 - β) * (x l).1 := by rw [hβ]; unfold partWay; simp only; ring
    refine small hlt ?_ ?_
    · rw [e1, show (x l).1 * ((1 - β) * (x l).1) = (1 - β) * (x l).1 ^ 2 by ring]; exact mul_nonneg (sub_nonneg.2 b1) (sq_nonneg _)
    · rw [e1, abs_mul, abs_of_nonneg (sub_nonneg.2 b1)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans_lt hlt
  · -- a break
    refine ⟨?_, fun h => ?_, fun hx => ?_⟩
    · by_cases h0 : (x l).1 = 0
      · rw [h0, zero_mul]
      · exact (K.out h0).side.le
    · exact (K.out fun h' => by rw [h', abs_zero] at h; norm_num at h).far h
    · rcases K.bk hx with h | h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨j, -, j1, -⟩ := SevenSpanMid.two_ranks C.h2 C.tw l
        exact .inr (.inr ⟨h1, h2, by linarith [h3 j j1, hX j j1]⟩)
  -- a good view
  by_cases h0 : (x l).1 = 0
  · have z0 : |(x l).1| < 2 / 5 := by rw [h0, abs_zero]; norm_num
    have s0 : 0 ≤ (x l).1 * (y' l).1 := by rw [h0, zero_mul]
    by_cases hz : y' l = x l
    · exact small z0 s0 (by rw [hz]; exact z0)
    obtain ⟨-, hSd'⟩ := hSd.resolve_left hz
    rcases hSd' with ⟨M, hM, -⟩ | ⟨Ξ, -, β, b0, b1, h⟩
    · exact absurd ⟨h0, l, M, hM.mono fun j hj => hj.1⟩ hP
    rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
    · exact small z0 s0 (by linarith [(C.ray hf b0 b1 h3).2.2.2])
    · exact absurd h0 h1
    · refine small z0 s0 ?_
      have : (y' l).1 = 0 := by rw [h1]; unfold partWay; simp only; rw [h0]; ring
      rw [this, abs_zero]; norm_num
  · by_cases hz : y' l = x l
    · have hN := (SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS).1
      unfold Near at hN
      rw [sub_zero] at hN
      exact small (by linarith) (by rw [hz]; exact mul_self_nonneg _) (by rw [hz]; linarith)
    · obtain ⟨Ξ, g, hg, -, t, t', t0, t1, t0', t1', h1, h2, -⟩ := serve C h0 hS hSd hz
      refine small (by linarith [(C.ray hg t0 t1 h1).2.2.2]) ?_ (by linarith [(C.ray hg t0' t1' h2).2.2.2])
      have e1 : (x l).1 = t * (signalFor col x 0 Ξ g).1 := by rw [h1]; unfold onWay; simp only; ring
      have e2 : (y' l).1 = t' * (signalFor col x 0 Ξ g).1 := by rw [h2]; unfold onWay; simp only; ring
      rw [e1, e2, show t * (signalFor col x 0 Ξ g).1 * (t' * (signalFor col x 0 Ξ g).1) = t * t' * (signalFor col x 0 Ξ g).1 ^ 2 by ring]
      exact mul_nonneg (mul_nonneg t0 t0') (sq_nonneg _)

/-- **A complete break is settled**, if no target of a follower is lower than the row of the last rank under a level at most `1/10` below `ρ`. -/
theorem Way.settled (W : Way x y l (ρ + 5 - 2 * (palette col).card)) (C : Fix col x y e l) (hY : ∀ j, j ≠ l → ρ - 1 / 10 - (palette col).card - 1 / 2 ≤ (y j).2)
    (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  have hy := W.far h1.ge
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ ρ + 5 - 2 * (palette col).card - 7 := by
    rcases W.bk (.inl h1.le) with h' | ⟨-, j, hj, h'⟩ | ⟨h', -, h''⟩
    · exact absurd hy (not_le.2 h')
    · have := h3 j (C.inn hj); linarith
    · exact ⟨h', h''⟩
  intro b l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  have κ0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  linarith [key.2, hY f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)]

/-- **A last view of the leader is one in the final phase** (`SevenOddWrongCalls.LastPhase`). -/
theorem last_lead (C : Fix col x y e l) (h : LastView col x l) : LastPhase col x l := by
  obtain ⟨h0, ⟨-, v, S, Ξ, hV, hf, -⟩ | ⟨hi, -⟩⟩ := h
  swap
  · exact absurd rfl ((foll_iff C.ho C.hn C.hc C.hl).1 hi)
  have hin : ∀ {j}, j ≠ l → (((x j).1, (x j).2 - v), col j) ∈ S := fun {j} hj => by
    obtain ⟨c, h1, h2⟩ := hV.all j
    rw [← h2 (C.inn hj) hj]; exact h1
  have eo : ∀ j, off (palette col) Ξ (((x j).1, (x j).2 - v), col j) = (x j).2 - (Ξ + v - 1 / 2 - rr col j) := fun j => by
    unfold off row; simp only; ring
  have base : ∀ j, j ≠ l → |off (palette col) Ξ (((x j).1, (x j).2 - v), col j)| ≤ 1 / 4 ∧ (off (palette col) Ξ (((x j).1, (x j).2 - v), col j) ≠ 0 →
      (∀ g, g ≠ l → off (palette col) Ξ (((x g).1, (x g).2 - v), col g) ≠ 0 → col g = col j) ∧ off (palette col) Ξ (((x j).1, (x j).2 - v), col j) < 0 ∧
        ∀ g, g ≠ l → col g = col j → |(x j).1| ≤ |(x g).1|) := fun j hj => by
    obtain ⟨h1, h2⟩ := hf _ (hin hj) (C.inn hj).foll
    refine ⟨h1, fun h0 => ?_⟩
    obtain ⟨g1, ⟨b, -, -, -, -, hb, hC, h3⟩, -⟩ := h2 h0
    obtain rfl := (base_odd C.ho).1 hb
    refine ⟨fun g hg => g1 _ (hin hg) (C.inn hg).foll, (h3.resolve_right fun h => h.2 (by unfold Own; rw [mul_zero])).1, fun g hg e => ?_⟩
    have := hC _ (hin hg) (C.inn hg).foll e
    rwa [sub_zero, sub_zero] at this
  refine ⟨h0 0 l C.hl, l, Ξ + v - 1 / 2, fun j hj => ?_, fun j g hj hg h1 h2 => ?_⟩
  · obtain ⟨h1, h2⟩ := base j hj.1
    rw [eo] at h1 h2
    refine ⟨by linarith [(abs_le.1 h1).1], ?_⟩
    by_cases h0 : (x j).2 - (Ξ + v - 1 / 2 - rr col j) = 0
    · linarith
    · linarith [(h2 h0).2.1]
  · have j0 : off (palette col) Ξ (((x j).1, (x j).2 - v), col j) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h1
    have g0 : off (palette col) Ξ (((x g).1, (x g).2 - v), col g) ≠ 0 := by rw [eo]; exact sub_ne_zero.2 h2
    have ec := ((base j hj.1).2 j0).1 g hg.1 g0
    exact le_antisymm (((base j hj.1).2 j0).2.2 g hg.1 ec) (((base g hg.1).2 g0).2.2 j hj.1 ec.symm)

/-- A follower whose place and target are both on its row for `v` rests there. -/
theorem rests (C : Fix col x y e l) (hj : j ≠ l) {v : ℝ} (h1 : (x j).2 = rowOf col v j) (h2 : (y j).2 = rowOf col v j) : Dn col x y v j := by
  refine ⟨Prod.ext ?_ (h2.trans h1.symm), h1⟩
  rcases C.hc j with ⟨hb, hw⟩ | ⟨hb, ex⟩
  · exact absurd hw (C.inn hj _ hb)
  · rcases C.hy j with ⟨hb', -⟩ | ⟨-, ey⟩
    · exact absurd hb' hb
    · rw [ex, ey]

end state

/-! ## Runs -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l : Fin w.1.n} {s t₀ t t₁ : ℕ}

/-- **Before the end**: at no time from `t₀` on and *before* `t` the run is over or in the final phase.  The time `t` itself may be the first such time. -/
def Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t₀ t : ℕ) : Prop :=
  ∀ u, t₀ ≤ u → u < t → ¬ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)

theorem early_of (h : ¬ Ended r α c l t₀ t) : Early r α c l t₀ t := fun u h1 h2 h3 => h ⟨u, h1, h2.le, h3⟩

/-- The facts on columns, colours and the leader at all times. -/
theorem fixed (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hFr : Framed α c (r.posAt t₀) (aimAt r t₀))
    (hl : Leads (plc r α c t₀) 0 l) : ∃ e : Fin w.1.n ≃ Fin w.1.n, ∀ t ≥ t₀, SevenReturns.Stay r α c e t ∧ Fix w.1.col (plc r α c t) (tgt r α c t) e l := by
  obtain ⟨hα, e, he⟩ := id hFr
  have sy : ∀ t ≥ t₀, SevenReturns.Stay r α c e t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  exact ⟨e, fun t t1 => ⟨sy t t1, ho, hn, h2, w.2.2.2, fun j => ((sy t t1).2 j).1, fun j => ((sy t t1).2 j).2, SevenReturns.lead_same hn ⟨hα, he⟩ (sy t t1) hl⟩⟩

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀)
include hδ hr ho hn h2 hFr hD

/-- **Before the end a run is quiet**: no break is complete, and no robot gets a new target by a last view.  So the theorems of `SevenHeightFinal` and `SevenLossBound` hold, for every number of colours. -/
theorem quiet (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) : SevenHeightFinal.Quiet r α c t₀ t := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨e, l', hle, h1, h3⟩ := SevenLossBound.run_floor hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2.1 hl
  suffices H : SevenHeightFinal.Quiet r α c t₀ t ∧ Way (plc r α c t) (tgt r α c t) l' (ρ + 5 - 2 * (palette w.1.col).card) from H.1
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨d1, d2⟩ := hD.2 l' hl
    have d1 : tgt r α c t₀ l' = plc r α c t₀ l' := d1
    exact ⟨fun u a b => absurd b (not_lt.2 a), by rw [d1]; exact mul_self_nonneg _, fun h => by rw [d1]; exact h, fun _ => .inl (by rw [d1]; exact d2)⟩
  | succ t ht ih =>
    obtain ⟨hQ, W⟩ := ih fun u a b => hE u a (by omega)
    have hno := not_or.1 (hE t ht (Nat.lt_succ_self t))
    obtain ⟨ζ, hζ, -⟩ := h3 t ht hQ
    obtain ⟨hI, hfl⟩ := hζ t ht le_rfl
    obtain ⟨sy, C⟩ := fx t ht
    have hy : ∀ j, j ≠ l' → (tgt r α c t j).2 ≤ (plc r α c t j).2 := fun j hj => hI.1.yx ⟨j, hj⟩
    have hx : ∀ j, j ≠ l' → (plc r α c t j).2 ≤ ρ := fun j hj => (hI.1.xZ ⟨j, hj⟩).trans hI.1.high
    have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun h => hno.1 (.inr (.inl (W.settled C (fun j hj => by
      have a : row (ζ t) (palette w.1.col).card ≤ (tgt r α c t j).2 := hfl ⟨j, hj⟩
      unfold row at a; linarith [hI.1.low]) h)))
    have ev := event hδ hr h5 h2 sy
    refine ⟨fun u a b => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
      · exact hQ u a b
      refine ⟨fun h => hW (SevenMixed.wait_x.2 h), fun i hi hL => hno.2 ?_⟩
      rcases ev with ⟨h1', -⟩ | ⟨i₀, k1, -, k4, hT⟩
      · exact absurd (congrFun h1' i) hi
      obtain rfl : i = i₀ := by
        by_contra h'
        exact hi (k4 i h')
      by_cases hil : i = l'
      · subst hil; exact last_lead C hL
      · rcases goal C hil hW hT (fun h => hi (h.trans k1.symm)) with ⟨h0, M, _, -, -, h, -⟩ | ⟨h0, -⟩
        · exact ⟨h0, i, M, h⟩
        · exact absurd (hL.1 0 l' C.hl) h0
    · rcases ev with ⟨h1', hM⟩ | ⟨i, -, k3, k4, hT⟩
      · rw [h1']; exact W.move hM hy
      rw [k3]
      by_cases hil : i = l'
      · subst hil; exact Way.lead C hW hT hno.2 hx
      · have e1 := k4 l' (Ne.symm hil)
        exact ⟨by rw [e1]; exact W.side, by rw [e1]; exact W.far, by unfold Bk; rw [e1]; exact W.bk⟩

/-- **The level is never lost**, every odd `n ≥ 7`, any number of colours.  Up to the first time at which the run is over or in the final phase (this time included) there is a height `Z`, at most `1/10` below the row, and
(1) besides any follower `i` there is another one with an old target, at `ρ - 1/10` or higher, or at rest on its row for `Z`;
(2) if the leader is at a height that fits to a call or a good view under `Ξ`, and all followers but `i` are on `Ξ` or on their rows for it, then `ρ - 1/10 ≤ Ξ ≤ Z`, and such a follower besides `i` fixes `Ξ`. -/
theorem level (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) : ∃ Z, Under r α c ρ Z t ∧
    (∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Z j)) ∧
    ∀ i Ξ, (∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) → Ξ - 1 / 3 ≤ (plc r α c t l).2 → (plc r α c t l).2 ≤ Ξ → |(plc r α c t l).1| < 2 / 5 →
      (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ Z) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hQ := quiet hδ hr ho hn h2 hFr hD hl ht hE
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨-, C⟩ := fx t ht
  obtain ⟨e, l', hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2.1 hl
  obtain ⟨hc, hl', -⟩ := h1 t ht
  obtain ⟨Z, hI⟩ := h3 t ht hQ
  have hU := under_of ho hn hle hc hl' hI
  -- two followers at the distance `d`
  have two : ∀ d : ℝ, d = 2 ∨ d = 3 → ∀ i, ∃ j, ∃ hj : j ≠ l', j ≠ i ∧ |(geo ho hn w.1.col hle).u ⟨j, hj⟩| = d := fun d hd i => by
    obtain ⟨f, f1, f2⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) d (.inr hd)
    obtain ⟨g, g1, g2⟩ := (geo ho hn w.1.col hle).ex (-1) (.inr rfl) d (.inr hd)
    by_cases hf : f.1 = i
    · refine ⟨g.1, g.2, fun hg => ?_, g2⟩
      have : f = g := Subtype.ext (hf.trans hg.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, f.2, hf, f2⟩
  refine ⟨Z, hU, ?_⟩
  rcases hI.2 with hO | hT
  · -- no follower at distance 3 or more was called
    have old : ∀ i, ∃ j, j ≠ l' ∧ j ≠ i ∧ ρ - 1 / 10 ≤ (tgt r α c t j).2 := fun i => by
      obtain ⟨j, hj, hji, hd⟩ := two 3 (.inr rfl) i
      exact ⟨j, hj, hji, hO.1 ⟨j, hj⟩ hd.ge⟩
    refine ⟨fun i => ?_, fun i Ξ hG a1 a2 a3 => ?_⟩
    · obtain ⟨j, j1, j2, j3⟩ := old i
      exact ⟨j, j1, j2, .inl j3⟩
    · obtain ⟨j, j1, j2, j3⟩ := old i
      obtain ⟨b1, b2⟩ := hU.foll j (C.inn j1)
      have b1 : (tgt r α c t j).2 ≤ (plc r α c t j).2 := b1
      have b2 : (plc r α c t j).2 ≤ Z := b2
      have hp : (plc r α c t l').2 ≤ ρ + 1 / 2 := hI.1.hp
      rcases hG j j1 j2 with g | g
      · exact ⟨⟨by linarith, by linarith⟩, j, j1, j2, .inl j3⟩
      · rw [row_eq] at g; linarith [rr_one w.1.col j]
  · -- the followers at distance 2 rest on their rows
    have hF := fixed_of ho hn hle hc hl' hI hT
    have dn : ∀ i, ∃ j, j ≠ l' ∧ j ≠ i ∧ Dn w.1.col (plc r α c t) (tgt r α c t) Z j := fun i => by
      obtain ⟨j, hj, hji, hd⟩ := two 2 (.inl rfl) i
      have hi := C.inn hj
      obtain ⟨g1, g2⟩ := hF.two j hi ((col_dist ho hn w.1.col hle hc hi hj).trans hd)
      exact ⟨j, hj, hji, rests C hj g1 g2⟩
    refine ⟨fun i => ?_, fun i Ξ hG a1 a2 a3 => ?_⟩
    · obtain ⟨j, j1, j2, j3⟩ := dn i
      exact ⟨j, j1, j2, .inr j3⟩
    · obtain ⟨j, j1, j2, j3⟩ := dn i
      have hp : ρ - 9 / 20 ≤ (plc r α c t l').2 := by
        rcases hT.2.2 with h | ⟨a, -, τ, hτ, ⟨h, -⟩ | ⟨-, -, h, -⟩⟩
        · exact (h.high hI.1).1
        · have h : 2 / 5 ≤ τ * (plc r α c t l').1 := h
          have := abs_lt.1 a3
          rcases hτ with rfl | rfl <;> linarith
        · exact h
      have hr := rr_one w.1.col j
      have e := j3.2
      rcases hG j j1 j2 with g | g
      · rw [e, row_eq] at g; linarith [hU.high]
      · rw [e, row_eq, row_eq] at g
        obtain rfl : Z = Ξ := by linarith
        exact ⟨⟨hU.low, le_rfl⟩, j, j1, j2, .inr j3⟩

/-- **The level of a call**, as `SevenOddManyColours.signal_level`, but for all odd `n ≥ 7` and any number of colours, and without the pin property. -/
theorem signal (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) {i : Fin w.1.n} {k : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (hsg : plc r α c t l = sig w.1.n (palette w.1.col).card 0 Ξ (plc r α c t i).1 k) (hG : ∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  obtain ⟨-, f2, f3, -, f5⟩ := (fx t ht).2.facts hi k1 k2 hsg
  obtain ⟨Z, hU, -, h⟩ := level hδ hr ho hn h2 hFr hD hl ht hE
  obtain ⟨⟨a, b⟩, h⟩ := h i Ξ hG f3.le f2.le (by linarith)
  exact ⟨⟨a, b.trans hU.high⟩, h⟩

/-- **The level of a good view**, as `SevenOddManyColours.view_level`, but for all odd `n ≥ 7` and any number of colours, and without the pin property. -/
theorem view (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) (hSr : Srv w.1.col (plc r α c t) l Ξ) (hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) :
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  obtain ⟨g, hg, ⟨u, u0, u1, hu⟩, -, -⟩ := hSr
  obtain ⟨-, b1, b2, b3⟩ := (fx t ht).2.ray hg u0 u1 hu
  obtain ⟨Z, hU, -, h⟩ := level hδ hr ho hn h2 hFr hD hl ht hE
  have key := fun i => h i Ξ (fun j h _ => hG j h) b1 b2 (by linarith)
  exact ⟨⟨(key l).1.1, (key l).1.2.trans hU.high⟩, fun i => (key i).2⟩

/-- **At most two followers are ever called too low**, both next to the middle column: heights `ζ` that never rise, at most `1/10` below the row, such that all followers that have a target below their right row at
any time up to `t` are at distance `1`. -/
theorem losers (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) : ∃ ζ : ℕ → ℝ, (∀ u, t₀ ≤ u → u < t → ζ (u + 1) ≤ ζ u) ∧
    (∀ u, t₀ ≤ u → u ≤ t → Under r α c ρ (ζ u) u) ∧
    (∀ f, f ≠ l → (∃ u, t₀ ≤ u ∧ u ≤ t ∧ (tgt r α c u f).2 < rowOf w.1.col (ζ u) f) → |(plc r α c t₀ f).1| = 1) ∧
    (Finset.univ.filter fun f => f ≠ l ∧ ∃ u, t₀ ≤ u ∧ u ≤ t ∧ (tgt r α c u f).2 < rowOf w.1.col (ζ u) f).card ≤ 2 := by
  obtain ⟨l', ζ, h1, h3, h4, h6, h7⟩ := SevenLossBound.bound hδ hr ho hn h2 hFr hD ht (quiet hδ hr ho hn h2 hFr hD hl ht hE)
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  obtain rfl : l' = l := ((fx t₀ le_rfl).2.ld (h1 t₀ le_rfl)).2
  exact ⟨ζ, h3, fun u a b => (h4 u a b).1, h6, h7⟩

/-- **One event into the final phase**: after the event at the first time in the final phase the common height still holds, with a loss of at most `1/4`.  Nothing is said about later times. -/
theorem after (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) (hW : ¬ ∃ h, SevenOver.WaitX (plc r α c t) h) :
    ∃ Z, SevenHeightFinal.Loss r α c ρ Z (1 / 4) (t + 1) :=
  SevenHeightFinal.first_last_view hδ hr ho hn h2 hFr hD ht (quiet hδ hr ho hn h2 hFr hD hl ht hE) hW

end run

/-! ## From an entry -/

section entry

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₁ : ℕ}

/-- **From an `Entry` and `Held`**, every odd `n ≥ 7`, any number of colours: from a time `t₀ ≤ t₁` on the level is not lost as long as the run was not over or in the final phase before.  Each call and each good view has a level at most `1/10`
below the row of the entry. -/
theorem held (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ t ≥ t₀, Early r α c l t₀ t → ∃ Z, Under r α c ρ Z t ∧
      (∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Z j)) ∧
      ∀ i Ξ, (∀ j, j ≠ l → j ≠ i → Gd w.1.col (plc r α c t) Ξ j) → Ξ - 1 / 3 ≤ (plc r α c t l).2 → (plc r α c t l).2 ≤ Ξ → |(plc r α c t l).1| < 2 / 5 →
        (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ Z) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Ξ j) := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hFr := p2_frame δ hδ w r hr (by omega) h2 α c s hEn.framed t₀ h1
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hEn.framed hH.lead
  exact ⟨t₀, h1, h3, fun t ht hE => level hδ hr ho hn h2 hFr hD (fx t₀ h1).2.hl ht hE⟩

/-- **The team of the task**: seventeen robots, eight colours.  All tolls together are at most `1/10` here (`SevenOddManyColours.not_pins`, a statement about prices), and yet no run loses its level before it is over or in the final phase.  It keeps only part (1) of `held`: besides any follower there is another one with an old target, at `ρ - 1/10` or higher, or at rest on its row for `Z`.  It drops the clause on the level of a call or good view (part (2) of `held`); for that team use `held`, `signal` or `view`. -/
theorem seventeen (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h17 : w.1.n = 17) (c8 : (palette w.1.col).card = 8) (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l) :
    ∃ t₀, s ≤ t₀ ∧ t₀ ≤ t₁ ∧ ∀ t ≥ t₀, Early r α c l t₀ t → ∃ Z, Under r α c ρ Z t ∧
      ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (tgt r α c t j).2 ∨ Dn w.1.col (plc r α c t) (tgt r α c t) Z j) := by
  obtain ⟨t₀, h1, h3, h⟩ := held hδ hr (by rw [h17]; decide) (by omega) (SevenOddSink.two_of_three (by omega)) hEn hH
  refine ⟨t₀, h1, h3, fun t ht hE => ?_⟩
  obtain ⟨Z, hU, hp, -⟩ := h t ht hE
  exact ⟨Z, hU, hp⟩

end entry

end SevenOddLevelLost

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
