module

public import MobilityMatters.Survey.Separation.Async.SevenOddLevelLost
public import MobilityMatters.Survey.Separation.Async.SevenOddReach

/-!
# Seventh revision, odd teams of seven or more, any number of colours: the time until the run is over or in the first final phase

Hub task 7623, continues task 7619 (`SevenOddLevelLost.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last signals p. 188).
**The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Result.**  For every odd `n ≥ 7` and every number `κ` of colours from two on: after an `Entry` and `Held`, within `cst n κ * epochs` epochs the run is over or all robots rest near the row (`Soon`), or it is for the first time in the final phase
(`held_in_time`).  A run in which all robots rest goes on like one that starts there, and those separate (`SevenOddEnter.goal_of_soon`); so within `K * epochs` epochs **the robots are separated or the first `LastPhase` has come** (`goal_or_last`).
There are no prices, no pin property and no condition on the team.

## Why

`SevenOddReach.run_last` counts calls over an abstract account `Sys`.  Of its fields only `anew` (after a complete call the account begins again at the level of this call) needs an account of prices; the others are heights or the level of task 7619.  Here `anew` is replaced by a finite set of levels.

* *Short calls.*  A short call lowers a target by the least step `d = δ / α`.  This is a property of moves, not of prices.  All targets of followers stay in `[ρ - κ - 3/5, ρ]` and never rise, so there are at most `(n - 1) (κ + 1) / d` short calls (`Trk.shorts`).
* *A stretch without short calls.*  After one epoch all old targets rest.  The level `Ξ` of a call is fixed by a second follower (`SevenOddLevelLost.signal`): it has an old target and stands on `Ξ`, or it rests on its row for `Ξ`.  Its target is the one at the start of the stretch, or comes from an earlier call of
  the stretch; two levels differ by at most `1/10` and rows by `1`, so in the last case the level is the earlier one.  So only `n (κ + 1)` levels are possible (`lvls`, `Trk.mem`), with `n (κ + 1) κ` rows (`rows`).  Each complete call brings a target onto one of these rows from above, so there are at most
  `turns n κ = (n - 1) n (κ + 1) κ` of them (`Trk.complete`).
* *Two epochs without a new target* of a follower end in a moment at which all robots rest (`Trk.two`).

## Status

Definitions: `lvls`, `rows`, `below`, `turns`, `Trk`, `Trk.Str`, `steps`, `LevelAt`, `FirstLast`, `cst`.

`Fix`: as in `SevenOddHeld` (the facts on columns, colours and the leader).  `Run`: `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, the robots in a frame at `t₀`, `Dropped` at `t₀` for the row `ρ`, `l` leads at `t₀`, `t ≥ t₀`.  `Early`: at no time from `t₀` on and before `t` the run is over or in `LastPhase`.
`Start`: `0 < δ`, an admitted run, odd `n ≥ 7`, two colours, an `Entry` at `s`, `Held` from `s` to `t₁`.

| statement | status | hypotheses |
|---|---|---|
| `deep` | PROVED | `Fix`, a *Look* of the leader, no complete break, not `LastPhase`, a lower bound of the followers, the leader at most `2 κ + 2` below it |
| `rows_card`, `below_le`, `below_sub`, `below_turns` | PROVED | none |
| `below_mono`, `below_lt` | PROVED | targets of followers that do not rise; for `below_lt` one that falls onto a number of the set |
| `Trk.news`, `Trk.fall`, `Trk.falls`, `Trk.keep`, `Trk.high`, `Trk.two`, `Trk.mem`, `Trk.str`, `Trk.once`, `Trk.complete`, `Trk.short`, `Trk.left_bounds`, `Trk.shorts`, `Trk.ends` | PROVED | `Trk`, and the times, calls and stretches that the statement names.  `Trk` only negates the conclusion of `in_time`, where all its fields are proved |
| `LevelAt.near` | PROVED | `LevelAt`, `Fix`, a follower with a target below its right row |
| `LevelAt.pattern` | PROVED | `LevelAt`, `Fix`, a pattern of last signals of all followers but one |
| `level_at` | PROVED | `Run`, `Early` |
| `in_time` (item (1)) | PROVED | `Run`, `Early`, `steps n κ (δ / α)` epochs from `t` on.  The conclusion is `Soon` or the first `LastPhase` |
| `steps_le` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, the size of the start |
| `held_in_time` (items (1), (3)) | PROVED | `Start`, `cst n κ * epochs` epochs from `t₁` on.  The conclusion is `Soon` from `s` on, or `FirstLast` |
| `first_pattern` (item (3)) | PROVED | an admitted run, odd `n ≥ 7`, two colours, `FirstLast` |
| `goal_or_last` (item (1)) | PROVED | `Start`, `K * epochs` epochs from `t₁` on, `K` for `n` and `κ` |
| item (2): `Pins`, tolls and `Teams` in statements on epochs | nothing to change, see below | |
| what follows the first `LastPhase` | not part of this file | |
| that the old-target case of `LevelAt.pattern` (its second disjunct, the first of `LevelAt.ph`) does not occur | OPEN | |

## Item (2): which statements used `Pins`, tolls or `Teams`

Only statements of `SevenOddManyColours` do, and none of them speaks of epochs.  About runs these are `ledger_run`, `signal_level`, `view_level` (with `Pins`), and `teams_run`, `teams_held`, `teams_signal`, `teams_view` (with `Teams`).  What they say on the level of a call or a good view holds without these hypotheses for odd `n ≥ 7` by
`SevenOddLevelLost.signal`, `view` and `held`.  What they say on the ledger itself (who has paid) is not replaced.  The statements on epochs before the first `LastPhase`, `SevenOddReach.run_last` and `run_last_at`, have three colours and an account `Sys` instead; `in_time` needs neither.

## Item (3): the state at the first `LastPhase`

`FirstLast` holds the time `t₀`, the frame, `Dropped`, the leader and `Early` up to `u`.  These are the hypotheses of the theorems of `SevenOddLevelLost`, so `level` and `losers` can be used at `u`.  `LevelAt` adds in one place the common height `Z`, the bounds of all places and targets, and the two cases: no
follower at distance `3` or more was called so far (its target is old), or the followers at distance `2` rest on their rows and fix `Z`.  The two cases stand in opposite order in `LevelAt.ph` and `LevelAt.pattern`: `LevelAt.ph` has the old-target case first and `FixedAt` second, while `LevelAt.pattern` has `FixedAt` first and the old-target case second.  `first_pattern` gives the pattern of the final phase: in the `FixedAt` case it is that of `Z`, at most `1/4` too high; in the old-target case it would be for a level more than `1` too high.

## The search that came first (evidence, not a proof)

The abstract rule of the calls only (levels as in `signal`, no geometry), random orders, `n` from `7` to `17` and `κ = 2, 4, 5, 8`, about 6 CPU-minutes.  No level outside `lvls` occurred, and no chain of complete calls was longer than `(n - 1) κ`; `turns` is far larger.  Large teams were sampled thinly.  The theorems do not use the search.

## Limits

* `Soon` has two cases, `Over` and one moment at which all robots rest near the row.  The second one is not excluded; `goal_or_last` leads it to the goal.
* The constants are not sharp.  They depend on `n` and `κ`.  Nothing is said for `n = 5`.
* `Trk` and its first lemmas (`news`, `fall`, `keep`, `high`, `two`) follow `SevenOddReach.Tr`, which asks for `Sys` and at most three colours in its fields.  They could be joined when `SevenOddReach` is free.
* No example of a run that reaches `FirstLast` is given here.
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

namespace SevenOddLevelTime

open SevenSpan (plc tgt)
open SevenSpanMid (rr row_eq rr_one Mv Pat Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Dn event lead_see)
open SevenOddEnter (Entry Held Soon NearRow)
open SevenOddWrongCalls (LastPhase)
open SevenOddLeftLast (Ev persist)
open SevenOddReach (Call call_of Short left left_mono left_drop)
open SevenOddLevelLost (Early fixed quiet)
open SevenRowRest (Dropped)
open SevenColumnHeight (Under FixedAt geo under_of fixed_of col_dist)

/-! ## The leader does not go too deep -/

/-- **How deep the leader can be**, any number of colours: a *Look* does not bring it lower than `2 κ + 2` below all followers. -/
theorem deep {n m : ℕ} {x y y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {L d : ℝ} (low : ∀ j, j ≠ l → L ≤ (x j).2) (C : Fix col x y e l)
    (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l d (y' l)) (hx : L - 2 * (palette col).card - 2 ≤ (x l).2) :
    L - 2 * (palette col).card - 2 ≤ (y' l).2 := by
  have κ0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨p, hp, -⟩ := SevenSpanOdd.fourth C.hn l l l
  have lev : ∀ {Ξ}, (∀ j, j ≠ l → Gd col x Ξ j) → L ≤ Ξ := fun {Ξ} hG => by
    have h1 := low p hp
    rcases hG p hp with h | h
    · linarith
    · rw [row_eq] at h; linarith [rr_one col p]
  have mix : ∀ {H β : ℝ}, 0 ≤ β → β ≤ 1 → L ≤ H → y' l = partWay (x l) (0, H) β → L - 2 * (palette col).card - 2 ≤ (y' l).2 := fun {H β} b0 b1 h h' => by
    have : (y' l).2 = (x l).2 + β * (H - (x l).2) := by rw [h']; rfl
    rw [this]
    nlinarith [mul_nonneg b0 (by linarith : 0 ≤ H - (L - 2 * (palette col).card - 2)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx)]
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · obtain ⟨β, b0, b1, hβ⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 h2 h3
    exact mix b0 b1 (by rw [← h1 p hp]; exact low p hp) hβ
  · exact K.ge L low hx
  by_cases hz : y' l = x l
  · rw [hz]; exact hx
  by_cases h0 : (x l).1 = 0
  swap
  · obtain ⟨Ξ, g, hg, hG, t, t', -, -, t0', t1', -, b2, -⟩ := SevenOddSink.serve C h0 hS hSd hz
    linarith [(C.ray hg t0' t1' b2).2.1, lev hG]
  obtain ⟨-, hSd⟩ := hSd.resolve_left hz
  rcases hSd with ⟨M, hP, -⟩ | ⟨Ξ, hG, β, b0, b1, h⟩
  · exact absurd ⟨h0, l, M, hP.mono fun j hj => hj.1⟩ hL
  rcases h with ⟨-, -, f, hf, h3⟩ | ⟨h1, -⟩ | ⟨-, h1⟩
  · linarith [(C.ray hf b0 b1 h3).2.1, lev hG]
  · exact absurd h0 h1
  · exact mix b0 b1 (lev hG) h1

/-! ## The levels and rows that a stretch without short calls can use -/

section counts

variable {n : ℕ} {y y' : Fin n → ℝ × ℝ} {i l : Fin n} {V : Finset ℝ}

/-- **The possible levels**: the heights of the targets `y`, and the levels for which such a height is the row of a rank up to `κ`. -/
def lvls (y : Fin n → ℝ × ℝ) (κ : ℕ) : Finset ℝ := ((Finset.univ : Finset (Fin n)) ×ˢ Finset.range (κ + 1)).image fun p => if p.2 = 0 then (y p.1).2 else (y p.1).2 + p.2 + 1 / 2

/-- **The possible rows** of complete calls: the rows of the ranks up to `κ` under these levels. -/
def rows (y : Fin n → ℝ × ℝ) (κ : ℕ) : Finset ℝ := (lvls y κ ×ˢ Finset.Icc 1 κ).image fun p => row p.1 p.2

theorem rows_card (y : Fin n → ℝ × ℝ) (κ : ℕ) : (rows y κ).card ≤ n * (κ + 1) * κ := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel]
  refine Nat.mul_le_mul_right _ (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range]

/-- **What can still come**: the numbers of `V` below the target, summed over the followers. -/
def below (V : Finset ℝ) (y : Fin n → ℝ × ℝ) (l : Fin n) : ℕ := ∑ j ∈ Finset.univ.erase l, (V.filter fun v => v < (y j).2).card

theorem below_le : below V y l ≤ (n - 1) * V.card := by
  refine (Finset.sum_le_card_nsmul _ _ V.card fun j _ => Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem below_sub {a b : ℝ} (h : a ≤ b) : (V.filter fun v => v < a) ⊆ V.filter fun v => v < b := fun v hv => by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
  exact Finset.mem_filter.2 ⟨h1, h2.trans_le h⟩

theorem below_mono (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) : below V y' l ≤ below V y l :=
  Finset.sum_le_sum fun j hj => Finset.card_le_card (below_sub (h j (Finset.ne_of_mem_erase hj)))

/-- **A new target on a number of `V` uses it up.** -/
theorem below_lt (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) (hi : i ≠ l) (h1 : (y' i).2 ∈ V) (h2 : (y' i).2 < (y i).2) : below V y' l < below V y l := by
  refine Finset.sum_lt_sum (fun j hj => Finset.card_le_card (below_sub (h j (Finset.ne_of_mem_erase hj)))) ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, Finset.card_lt_card ?_⟩
  exact (Finset.ssubset_iff_of_subset (below_sub h2.le)).2 ⟨_, Finset.mem_filter.2 ⟨h1, h2⟩, fun hk => lt_irrefl _ (Finset.mem_filter.1 hk).2⟩

/-- The complete calls that one stretch without short calls can have, for `n` robots and `κ` colours. -/
def turns (n κ : ℕ) : ℕ := (n - 1) * (n * (κ + 1) * κ)

theorem below_turns (κ : ℕ) (y₀ : Fin n → ℝ × ℝ) : below (rows y₀ κ) y l ≤ turns n κ := below_le.trans (Nat.mul_le_mul_left _ (rows_card y₀ κ))

end counts

/-! ## A run that goes on -/

/-- **A run from `a` to `T` without an end**: no final phase, no complete break, and at no time all robots rest.  In place of an account it has only the level of each call (`lv`, from `SevenOddLevelLost.signal`) and the heights of the followers
(`fl`).  `E k s t` stands for `k` epochs between `s` and `t`.  Any number of colours. -/
structure Trk {n m : ℕ} (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (ρ d : ℝ) (a T : ℕ) (E : ℕ → ℕ → ℕ → Prop) : Prop where
  pos : 0 < d
  fx : ∀ t, a ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, a ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  lv : ∀ t, a ≤ t → t ≤ T → ∀ {i : Fin n} {Ξ : ℝ} {k : ℕ} {z : ℝ × ℝ}, i ≠ l → Call col (x t) l i d z Ξ k →
    (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ ∃ j, j ≠ l ∧ j ≠ i ∧ (ρ - 1 / 10 ≤ (y t j).2 ∨ Dn col (x t) (y t) Ξ j)
  fl : ∀ t, a ≤ t → t ≤ T → ∀ j, j ≠ l → ρ - (palette col).card - 3 / 5 ≤ (y t j).2 ∧ (y t j).2 ≤ ρ
  nl : ∀ t, a ≤ t → t ≤ T → ¬ LastPhase col (x t) l
  nw : ∀ t, a ≤ t → t ≤ T → ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  nr : ∀ t, a ≤ t → t ≤ T → y t ≠ x t
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  lk : ∀ {s t}, a ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i

namespace Trk

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i j : Fin n} {ρ d : ℝ} {a T u v w t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **A stretch without short calls**, from `w` on, at the time `t`: each target is the one at `w`, or on a row under a possible level (`org`), and each old target is at rest (`old`). -/
structure Str (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) (w t : ℕ) : Prop where
  org : ∀ j, j ≠ l → (y t j).2 = (y w j).2 ∨ ∃ Ξ ∈ lvls (y w) (palette col).card, ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ (ρ - 1 / 10 ≤ Ξ ∧ Ξ ≤ ρ) ∧ (y t j).2 = row Ξ k
  old : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j

variable (H : Trk col x y e l ρ d a T E)
include H

/-- **The new targets of one event**: none of a follower, or exactly one, by a call. -/
theorem news (h1 : a ≤ t) (h2 : t < T) : (∀ j, j ≠ l → y (t + 1) j = y t j) ∨
    ∃ i, i ≠ l ∧ y t i = x t i ∧ x (t + 1) = x t ∧ (∀ j, j ≠ i → y (t + 1) j = y t j) ∧ ∃ Ξ k, Call col (x t) l i d (y (t + 1) i) Ξ k := by
  rcases H.ev t h1 with ⟨h, -⟩ | ⟨i, hyi, hx, hy, hT⟩
  · exact .inl fun j _ => by rw [h]
  by_cases hi : i = l
  · exact .inl fun j hj => hy j (by rw [hi]; exact hj)
  by_cases hz : y (t + 1) i = x t i
  · refine .inl fun j _ => ?_
    by_cases hj : j = i
    · rw [hj, hz, hyi]
    · exact hy j hj
  · exact .inr ⟨i, hi, hyi, hx, hy, call_of (H.fx t h1) H.pos (H.nl t h1 h2.le) (H.nw t h1 h2.le) hi hT hz⟩

theorem fall (h1 : a ≤ t) (h2 : t < T) (j : Fin n) (hj : j ≠ l) : (y (t + 1) j).2 ≤ (y t j).2 :=
  SevenOddReach.fall_of_news (fun t => H.news (t := t)) h1 h2 j hj

theorem falls (h1 : a ≤ u) (hv : v ≤ T) : ∀ t, u ≤ t → t ≤ v → ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2 :=
  persist (T := v) (P := fun t => ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2) (fun _ _ => le_rfl) fun _ t1 t2 h j hj => (H.fall (h1.trans t1) (t2.trans_le hv) j hj).trans (h j hj)

/-- A robot at rest that gets no new target stays at rest. -/
theorem keep (h1 : a ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j :=
  SevenOddReach.keep_of_ev H.ev h1 h h'

/-- **Without short calls a follower that rests, or has a low target, stays so.** -/
theorem high (h1 : a ≤ t) (h2 : t < T) (hS : ¬ Short y l d t) (hj : j ≠ l) (h : ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) : ρ - 1 / 10 ≤ (y (t + 1) j).2 → y (t + 1) j = x (t + 1) j := fun h' => by
  have h3 := h (h'.trans (H.fall h1 h2 j hj))
  rcases H.news h1 h2 with g | ⟨i, hi, hyi, -, hy, Ξ, k, K⟩
  · exact H.keep h1 h3 (g j hj)
  by_cases hji : j = i
  · exfalso
    subst hji
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast K.k1
    rcases K.how with g | g
    · have := (H.lv t h1 h2.le hj K).1.2
      unfold row at g; linarith
    · exact hS ⟨j, hj, by rw [hyi]; exact g⟩
  · exact H.keep h1 h3 (hy j hji)

/-- **Two epochs without a new target of a follower do not occur**: first all followers would rest, and then also the leader. -/
theorem two (h1 : a ≤ u) (hv : v ≤ T) (hE : E 2 u v) : ∃ t, u ≤ t ∧ t < v ∧ ∃ i, i ≠ l ∧ y (t + 1) i ≠ y t i :=
  SevenOddReach.two_of H.ad H.le H.lk H.nr (fun t => H.keep (t := t)) h1 hv hE

/-- **The level of a call in a stretch is a possible one**: it is fixed by a second follower, whose target is the one at `w` or comes from an earlier call of the stretch. -/
theorem mem (h1 : a ≤ t) (h2 : t ≤ T) (S : Str col x y l ρ w t) (hi : i ≠ l) {Ξ : ℝ} {k : ℕ} {z : ℝ × ℝ} (K : Call col (x t) l i d z Ξ k) : Ξ ∈ lvls (y w) (palette col).card := by
  obtain ⟨⟨a1, a2⟩, j, j1, j2, h⟩ := H.lv t h1 h2 hi K
  have hr := rr_one col j
  have low : ∀ {Ξ' : ℝ} {k' : ℕ}, 1 ≤ k' → Ξ' ≤ ρ → row Ξ' k' < ρ - 1 / 10 := fun {Ξ' k'} g g' => by
    have : (1 : ℝ) ≤ k' := by exact_mod_cast g
    unfold row; linarith
  rcases h with h | ⟨g1, g2⟩
  · have g := S.old j j1 h
    rcases K.good j j1 j2 with g' | g'
    · rcases S.org j j1 with o | ⟨Ξ', -, k', b1, -, ⟨-, b3⟩, o⟩
      · refine Finset.mem_image.2 ⟨(j, 0), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.succ_pos _)⟩, ?_⟩
        rw [ite_eq_left rfl, ← o, g, g']
      · have := low b1 b3
        rw [← o] at this; linarith
    · rw [g, g', row_eq] at h; linarith
  · have e1 : (y t j).2 = Ξ - rr col j - 1 / 2 := by rw [g1, g2, row_eq]
    have r1 : 1 ≤ rk (palette col) (col j) := rk_pos (mem_palette col j)
    have e2 : rr col j = (rk (palette col) (col j) : ℝ) := rfl
    rcases S.org j j1 with o | ⟨Ξ', hΞ, k', b1, -, ⟨b2, b3⟩, o⟩
    · refine Finset.mem_image.2 ⟨(j, rk (palette col) (col j)), Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 (Nat.lt_succ_of_le (show rk (palette col) (col j) ≤ _ from rk_le _ _))⟩, ?_⟩
      rw [ite_eq_right (by dsimp only; omega)]
      dsimp only
      linarith
    · unfold row at o
      have c1 : (k' : ℝ) < (rk (palette col) (col j) + 1 : ℕ) := by push_cast; linarith
      have c2 : (rk (palette col) (col j) : ℝ) < (k' + 1 : ℕ) := by push_cast; linarith
      have c3 : k' = rk (palette col) (col j) := by
        have := Nat.cast_lt.1 c1
        have := Nat.cast_lt.1 c2
        omega
      have : Ξ = Ξ' := by rw [c3] at o; linarith
      rw [this]; exact hΞ

/-- **The stretch goes on**, as long as no call is short. -/
theorem str (h1 : a ≤ t) (h2 : t < T) (hS : ¬ Short y l d t) (S : Str col x y l ρ w t) : Str col x y l ρ w (t + 1) := by
  refine ⟨fun j hj => ?_, fun j hj => H.high h1 h2 hS hj (S.old j hj)⟩
  rcases H.news h1 h2 with g | ⟨i, hi, hyi, -, hy, Ξ, k, K⟩
  · rw [g j hj]; exact S.org j hj
  by_cases hji : j = i
  · subst hji
    exact .inr ⟨Ξ, H.mem h1 h2.le S hj K, k, K.k1, K.k2, (H.lv t h1 h2.le hj K).1, K.how.resolve_right fun h => hS ⟨j, hj, by rw [hyi]; exact h⟩⟩
  · rw [hy j hji]; exact S.org j hj

/-- **One complete call**: in a stretch without short calls there is one within two epochs, and it uses up a possible row. -/
theorem once (h1 : a ≤ u) (S : Str col x y l ρ w u) (hv : v ≤ T) (hS : ∀ t, u ≤ t → t < v → ¬ Short y l d t) (hE : E 2 u v) :
    ∃ t, u ≤ t ∧ t < v ∧ Str col x y l ρ w (t + 1) ∧ below (rows (y w) (palette col).card) (y (t + 1)) l < below (rows (y w) (palette col).card) (y u) l := by
  obtain ⟨t, t1, t2, i₀, hi₀, hne⟩ := H.two h1 hv hE
  have ta : a ≤ t := h1.trans t1
  have tT : t < T := t2.trans_le hv
  have S' := persist (T := v) (P := fun t => Str col x y l ρ w t) S (fun t t1 t2 h => H.str (h1.trans t1) (t2.trans_le hv) (hS t t1 t2) h) t t1 t2.le
  obtain ⟨i, hi, hyi, -, -, Ξ, k, K⟩ := (H.news ta tT).resolve_left fun h => hne (h i₀ hi₀)
  have hz : (y (t + 1) i).2 = row Ξ k := K.how.resolve_right fun h => hS t t1 t2 ⟨i, hi, by rw [hyi]; exact h⟩
  refine ⟨t, t1, t2, H.str ta tT (hS t t1 t2) S', (below_lt (fun j hj => H.fall ta tT j hj) hi ?_ (by rw [hyi]; exact K.lt)).trans_le (below_mono (H.falls h1 hv t t1 t2.le))⟩
  rw [hz]
  exact Finset.mem_image.2 ⟨(Ξ, k), Finset.mem_product.2 ⟨H.mem ta tT.le S' hi K, Finset.mem_Icc.2 ⟨K.k1, K.k2⟩⟩, rfl⟩

/-- A stretch without short calls in which at most `c` possible rows are left has fewer than `2 (c + 1)` epochs. -/
theorem complete (hv : v ≤ T) : ∀ (c u : ℕ), a ≤ u → Str col x y l ρ w u → below (rows (y w) (palette col).card) (y u) l ≤ c →
    (∀ t, u ≤ t → t < v → ¬ Short y l d t) → E (2 + 2 * c) u v → False := by
  intro c
  induction c with
  | zero =>
    intro u h1 S hc hS hE
    obtain ⟨t, -, -, -, h⟩ := H.once h1 S hv hS hE
    omega
  | succ c ih =>
    intro u h1 S hc hS hE
    obtain ⟨w', e1, e2⟩ := H.ad 2 (q := 2 + 2 * c) (by rw [show 2 + (2 + 2 * c) = 2 + 2 * (c + 1) by ring]; exact hE)
    have l2 := H.le e2
    obtain ⟨t, t1, t2, S', h⟩ := H.once h1 S (l2.trans hv) (fun t t1 t2 => hS t t1 (t2.trans_le l2)) e1
    exact ih (t + 1) (by omega) S' (by omega) (fun t' t1' t2' => hS t' (by omega) t2') (H.er t2 e2)

/-- **Within `2 turns + 3` epochs there is a short call.** -/
theorem short (h1 : a ≤ u) (hv : v ≤ T) (hE : E (2 * turns n (palette col).card + 3) u v) : ∃ t, u ≤ t ∧ t < v ∧ Short y l d t := by
  by_contra hno
  push Not at hno
  obtain ⟨w, e1, e2⟩ := H.ad 1 (q := 2 + 2 * turns n (palette col).card) (by rw [show 1 + (2 + 2 * turns n (palette col).card) = 2 * turns n (palette col).card + 3 by ring]; exact hE)
  have l1 := H.le e1
  have l2 := H.le e2
  refine H.complete (w := w) hv _ w (by omega) ⟨fun j _ => .inl rfl, fun j hj => ?_⟩ (below_turns _ _) (fun t t1 t2 => hno t (by omega) t2) e2
  obtain ⟨p, p1, p2, p3⟩ := H.lk (by omega) e1 j
  exact persist (T := w) (P := fun t => ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) (fun _ => p3) (fun t t1 t2 h => H.high (by omega) (by omega) (hno t (by omega) (by omega)) hj h) w p2.le le_rfl

/-- What the followers can still fall: at most `κ + 1` each. -/
theorem left_bounds (h1 : a ≤ t) (h2 : t ≤ T) : 0 ≤ left (y t) l (ρ - (palette col).card - 3 / 5 + 4) ∧
    left (y t) l (ρ - (palette col).card - 3 / 5 + 4) ≤ ((n - 1 : ℕ) : ℝ) * ((palette col).card + 1) := by
  have I := H.fl t h1 h2
  constructor
  · exact Finset.sum_nonneg fun j hj => by linarith [(I j (Finset.ne_of_mem_erase hj)).1]
  · refine (Finset.sum_le_card_nsmul _ _ ((palette col).card + 1 : ℝ) fun j hj => ?_).trans ?_
    · linarith [(I j (Finset.ne_of_mem_erase hj)).2]
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Every short call uses up `d`.** -/
theorem shorts : ∀ (M u : ℕ), a ≤ u → u ≤ T → left (y u) l (ρ - (palette col).card - 3 / 5 + 4) < d * M → E ((2 * turns n (palette col).card + 3) * M) u T → False := by
  intro M
  induction M with
  | zero => intro u h1 h2 h _; have := (H.left_bounds h1 h2).1; simp only [Nat.cast_zero, mul_zero] at h; linarith
  | succ M ih =>
    intro u h1 h2 h hE
    obtain ⟨v, e1, e2⟩ := H.ad (2 * turns n (palette col).card + 3) (q := (2 * turns n (palette col).card + 3) * M) (by rw [Nat.mul_succ, add_comm] at hE; exact hE)
    have l2 := H.le e2
    obtain ⟨t, t1, t2, i, hi, hS⟩ := H.short h1 l2 e1
    have a1 := left_drop (ρ := ρ - (palette col).card - 3 / 5 + 4) (fun j hj => H.fall (by omega) (by omega) j hj) hi hS
    have a2 := left_mono (ρ := ρ - (palette col).card - 3 / 5 + 4) (H.falls h1 l2 t t1 t2.le)
    refine ih (t + 1) (by omega) (by omega) ?_ (H.er (by omega) e2)
    push_cast at h; linarith

/-- **Such a run is short.** -/
theorem ends (haT : a ≤ T) (hE : E ((2 * turns n (palette col).card + 3) * (⌊((n - 1 : ℕ) : ℝ) * ((palette col).card + 1) / d⌋₊ + 1)) a T) : False := by
  refine H.shorts _ a le_rfl haT ((H.left_bounds le_rfl haT).2.trans_lt ?_) hE
  have h := Nat.lt_floor_add_one (((n - 1 : ℕ) : ℝ) * ((palette col).card + 1) / d)
  rw [div_lt_iff₀ H.pos] at h
  push_cast at h ⊢; linarith

end Trk

/-! ## Runs: the state, and the time until the first final phase -/

/-- **The number of epochs** until the end or the first final phase, for `n` robots, `κ` colours and the least step `d` in grid units. -/
def steps (n κ : ℕ) (d : ℝ) : ℕ := (2 * turns n κ + 3) * (⌊((n - 1 : ℕ) : ℝ) * (κ + 1) / d⌋₊ + 1)

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Z M : ℝ} {l i : Fin w.1.n} {s t₀ t t₁ T : ℕ}

/-- **The state with the level `Z`** at the time `t`, any number of colours: the common height (`un`), the heights of the followers (`fl`) and of the leader (`ld`); no follower at distance `3` or more was called, or the followers at distance `2` rest on their
rows and fix `Z` (`ph`); and besides any robot there are followers at distances `2` and `3` (`ex`). -/
structure LevelAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (l : Fin w.1.n) (t : ℕ) (Z : ℝ) : Prop where
  un : Under r α c ρ Z t
  fl : ∀ j, j ≠ l → row Z (palette w.1.col).card ≤ (tgt r α c t j).2 ∧ (tgt r α c t j).2 ≤ (plc r α c t j).2 ∧ (plc r α c t j).2 ≤ Z
  ld : (plc r α c t l).2 ≤ ρ + 1 / 2 ∧ (tgt r α c t l).2 ≤ ρ + 1 / 2
  ph : (∀ j, j ≠ l → 3 ≤ |(plc r α c t j).1| → ρ - 1 / 10 ≤ (tgt r α c t j).2) ∨ FixedAt r α c ρ Z t
  ex : ∀ d : ℝ, d = 2 ∨ d = 3 → ∀ i, ∃ j, j ≠ l ∧ j ≠ i ∧ |(plc r α c t j).1| = d

/-- **Only followers next to the middle column have a target below their right row.** -/
theorem LevelAt.near (S : LevelAt r α c ρ l t Z) {e : Fin w.1.n ≃ Fin w.1.n} (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) {j : Fin w.1.n} (hj : j ≠ l) (h : (tgt r α c t j).2 < rowOf w.1.col Z j) :
    |(plc r α c t j).1| ≤ 1 := by
  by_contra h1
  exact absurd (S.un.row j (C.inn hj) (not_le.1 h1)) (not_le.2 h)

/-- **What a pattern of last signals can show**, for all followers but `i`: either (`FixedAt`, the first disjunct of `LevelAt.pattern` and second of `LevelAt.ph`) the followers at distance `2` rest on their rows and the pattern is that of `Z`, at most `1/4` too high; or (no follower at distance `3` or more was called, the second disjunct of `LevelAt.pattern` and first of `LevelAt.ph`) the pattern is for a level more than `1` too high. -/
theorem LevelAt.pattern (S : LevelAt r α c ρ l t Z) {e : Fin w.1.n ≃ Fin w.1.n} (C : Fix w.1.col (plc r α c t) (tgt r α c t) e l) (hP : Pat w.1.col (plc r α c t) (fun j => j ≠ l ∧ j ≠ i) M) :
    Z - 1 / 2 ≤ M ∧ (FixedAt r α c ρ Z t ∧ M ≤ Z - 1 / 4 ∨ (∀ j, j ≠ l → 3 ≤ |(plc r α c t j).1| → ρ - 1 / 10 ≤ (tgt r α c t j).2) ∧ ρ + 9 / 10 ≤ M) := by
  obtain ⟨j, j1, j2, j3⟩ := S.ex 3 (.inr rfl) i
  obtain ⟨-, p2⟩ := hP.1 j ⟨j1, j2⟩
  obtain ⟨-, f2, -⟩ := S.fl j j1
  have hr := S.un.row j (C.inn j1) (by change 1 < |(plc r α c t j).1|; rw [j3]; norm_num)
  have hr : rowOf w.1.col Z j ≤ (tgt r α c t j).2 := hr
  rw [row_eq] at hr
  refine ⟨by linarith, ?_⟩
  rcases S.ph with h | h
  · exact .inr ⟨h, by linarith [h j j1 j3.ge, rr_one w.1.col j]⟩
  · obtain ⟨g, g1, g2, g3⟩ := S.ex 2 (.inl rfl) i
    have a1 : (plc r α c t g).2 = rowOf w.1.col Z g := (h.two g (C.inn g1) g3).1
    rw [row_eq] at a1
    exact .inl ⟨h, by linarith [(hP.1 g ⟨g1, g2⟩).1]⟩

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  (hFr : Framed α c (r.posAt t₀) (aimAt r t₀)) (hD : Dropped r α c ρ t₀)
include hδ hr ho hn h2 hFr hD

/-- **The state at every time up to the end or the first final phase**, this time included: levels `ζ` that never rise. -/
theorem level_at (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) :
    ∃ ζ : ℕ → ℝ, (∀ u, t₀ ≤ u → u < t → ζ (u + 1) ≤ ζ u) ∧ ∀ u, t₀ ≤ u → u ≤ t → LevelAt r α c ρ l u (ζ u) := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨e₁, fx⟩ := fixed hr ho h5 h2 hFr hl
  obtain ⟨e, l', hle, h1, h3⟩ := SevenLossBound.run_floor hδ hr ho hn h2 hFr hD
  obtain rfl : l' = l := Settle.lead_one h5 (h1 t₀ le_rfl).1 (h1 t₀ le_rfl).2.1 hl
  obtain ⟨ζ, hζ, hm⟩ := h3 t ht (quiet hδ hr ho hn h2 hFr hD hl ht hE)
  refine ⟨ζ, hm, fun u a b => ?_⟩
  obtain ⟨hI, hf⟩ := hζ u a b
  obtain ⟨hc, hl', -⟩ := h1 u a
  have C := (fx u a).2
  have cd : ∀ j (hj : j ≠ l'), |(plc r α c u j).1| = |(geo ho hn w.1.col hle).u ⟨j, hj⟩| := fun j hj => col_dist ho hn w.1.col hle hc (C.inn hj) hj
  refine ⟨under_of ho hn hle hc hl' hI, fun j hj => ⟨hf ⟨j, hj⟩, hI.1.yx ⟨j, hj⟩, hI.1.xZ ⟨j, hj⟩⟩, ⟨hI.1.hp, hI.1.hq⟩, ?_, fun d hd i => ?_⟩
  · exact hI.2.imp (fun hO j hj h => hO.1 ⟨j, hj⟩ (h.trans_eq (cd j hj))) fun hT => fixed_of ho hn hle hc hl' hI hT
  · obtain ⟨f, f1, f2⟩ := (geo ho hn w.1.col hle).ex 1 (.inl rfl) d (.inr hd)
    obtain ⟨g, g1, g2⟩ := (geo ho hn w.1.col hle).ex (-1) (.inr rfl) d (.inr hd)
    by_cases hf : f.1 = i
    · refine ⟨g.1, g.2, fun hg => ?_, (cd g.1 g.2).trans g2⟩
      have : f = g := Subtype.ext (hf.trans hg.symm)
      rw [this, g1] at f1; norm_num at f1
    · exact ⟨f.1, f.2, hf, (cd f.1 f.2).trans f2⟩

/-- **Item (1): the time until the end or the first final phase**, every odd `n ≥ 7`, any number of colours from two on, no account of prices.  If the run was not over and not in the final phase from `t₀` on and before `t`, then within `steps n κ (δ / α)` epochs
after `t` it is over or all robots rest, near the row (`Soon`), or it is for the first time in the final phase. -/
theorem in_time (hl : Leads (plc r α c t₀) 0 l) (ht : t₀ ≤ t) (hE : Early r α c l t₀ t) (hT : r.EpochsBetween (steps w.1.n (palette w.1.col).card (δ / α)) t T) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ Early r α c l t₀ u ∧ LastPhase w.1.col (plc r α c u) l := by
  have h5 : 5 ≤ w.1.n := by omega
  have l1 := epochs_le hT
  have hα : 0 < α := hFr.1
  have κ0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨e, fx⟩ := fixed hr ho h5 h2 hFr hl
  have ev : ∀ u, t₀ ≤ u → Ev w.1.col (plc r α c u) (tgt r α c u) (plc r α c (u + 1)) (tgt r α c (u + 1)) (δ / α) := fun u h => event hδ hr h5 h2 (fx u h).1
  have next : ∀ u, Early r α c l t₀ u → ¬ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l) → Early r α c l t₀ (u + 1) := fun u h h' v a b => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
    · exact h v a b
    · exact h'
  have wait : ∀ u, t₀ ≤ u → Early r α c l t₀ u → ¬ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l) → ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c u)) h := fun u hu h h' hW =>
    (quiet hδ hr ho hn h2 hFr hD hl (hu.trans (Nat.le_succ u)) (next u h h') u hu (Nat.lt_succ_self u)).1 (SevenMixed.wait_x.1 hW)
  have fl : ∀ u, t₀ ≤ u → Early r α c l t₀ u → (∀ j, j ≠ l → ρ - (palette w.1.col).card - 3 / 5 ≤ (tgt r α c u j).2 ∧ (tgt r α c u j).2 ≤ (plc r α c u j).2 ∧ (plc r α c u j).2 ≤ ρ) ∧
      (plc r α c u l).2 ≤ ρ + 1 / 2 ∧ (tgt r α c u l).2 ≤ ρ + 1 / 2 := fun u hu h => by
    obtain ⟨ζ, -, S⟩ := level_at hδ hr ho hn h2 hFr hD hl hu h
    have S := S u hu le_rfl
    refine ⟨fun j hj => ?_, S.ld⟩
    obtain ⟨f1, f2, f3⟩ := S.fl j hj
    unfold row at f1
    exact ⟨by linarith [S.un.low], f2, f3.trans S.un.high⟩
  have dp : ∀ u, t₀ ≤ u → Early r α c l t₀ u → ρ - (palette w.1.col).card - 3 / 5 - 2 * (palette w.1.col).card - 2 ≤ (plc r α c u l).2 ∧
      ρ - (palette w.1.col).card - 3 / 5 - 2 * (palette w.1.col).card - 2 ≤ (tgt r α c u l).2 := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base =>
      obtain ⟨d1, d2⟩ := hD.1.lead l hl
      have d1 : (plc r α c t₀ l).2 = ρ := d1
      have d2 : (tgt r α c t₀ l).2 = ρ := d2
      exact fun _ => by rw [d1, d2]; constructor <;> linarith
    | succ u hu ih =>
      intro h
      have hu' : Early r α c l t₀ u := fun v a b => h v a (by omega)
      have hno := h u hu (Nat.lt_succ_self u)
      obtain ⟨b1, b2⟩ := ih hu'
      rcases ev u hu with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩
      · rw [g1]; exact ⟨g2.ge b1 b2, b2⟩
      · rw [g2]
        refine ⟨b1, ?_⟩
        by_cases hi : i = l
        · subst hi
          exact deep (fun j hj => by obtain ⟨f1, f2, -⟩ := (fl u hu hu').1 j hj; linarith) (fx u hu).2 (not_or.1 hno).2 (wait u hu hu' hno) g4 b1
        · rw [g3 l (Ne.symm hi)]; exact b2
  have near : ∀ u, t₀ ≤ u → Early r α c l t₀ u → NearRow r α (ρ * α) u := fun u hu h => by
    obtain ⟨f, a1, a2⟩ := fl u hu h
    obtain ⟨b1, b2⟩ := dp u hu h
    refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
    change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
    by_cases hi : i = l
    · rw [hi]; exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · obtain ⟨f1, f2, f3⟩ := f i hi
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  by_cases hex : ∃ u, t ≤ u ∧ u ≤ T ∧ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l)
  · obtain ⟨u1, u2, h⟩ := Nat.find_spec hex
    have hmin : Early r α c l t₀ (Nat.find hex) := fun u' g1 g2 => by
      by_cases h' : u' < t
      · exact hE u' g1 h'
      · exact fun h'' => Nat.find_min hex g2 ⟨not_lt.1 h', by omega, h''⟩
    generalize Nat.find hex = u at u1 u2 h hmin
    rcases h with h | h
    · exact .inl ⟨u, u1, u2, .inl h, near u (ht.trans u1) hmin⟩
    · exact .inr ⟨u, u1, u2, hmin, h⟩
  have hex : ∀ u, t ≤ u → u ≤ T → ¬ (Over r α c u ∨ LastPhase w.1.col (plc r α c u) l) := fun u a b h => hex ⟨u, a, b, h⟩
  have no : ∀ u, u ≤ T → Early r α c l t₀ u := fun u hu u' g1 g2 => by
    by_cases h' : u' < t
    · exact hE u' g1 h'
    · exact hex u' (not_lt.1 h') (by omega)
  left
  by_contra hS
  refine Trk.ends (col := w.1.col) (x := plc r α c) (y := tgt r α c) (e := e) (l := l) (ρ := ρ) (d := δ / α) (E := fun k s t => r.EpochsBetween k s t) (a := t) (T := T)
    ⟨div_pos hδ hα, fun u hu => (fx u (ht.trans hu)).2, fun u hu => ev u (ht.trans hu), fun u u1 u2 _ _ _ _ hi K =>
        SevenOddLevelLost.signal hδ hr ho hn h2 hFr hD hl (ht.trans u1) (no u u2) hi K.k1 K.k2 K.at_ K.good,
      fun u u1 u2 j hj => by obtain ⟨f1, f2, f3⟩ := (fl u (ht.trans u1) (no u u2)).1 j hj; exact ⟨f1, f2.trans f3⟩,
      fun u u1 u2 => (not_or.1 (hex u u1 u2)).2, fun u u1 u2 => wait u (ht.trans u1) (no u u2) (hex u u1 u2),
      fun u u1 u2 h => hS ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near u (ht.trans u1) (no u u2)⟩,
      fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun {u v} hu h i => ?_⟩ l1 hT
  obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
  exact ⟨p, p1, p2, (SevenOddHeld.look_turn hδ hr h5 h2 (fx p (by omega)).1 p3).1⟩

end run

/-! ## From an entry, in the size of the start -/

/-- **The first final phase after `Held`** (item (3)), at the time `u`: a time `t₀` between the entry and `Held` with the frame, the dropped row and the leader `l`; from `t₀` on and before `u` the run was not over and not in the final phase (`Early`, so all theorems of
`SevenOddLevelLost` hold at `u`); at `u` it is in the final phase; and the state with a level `Z`. -/
def FirstLast {δ : ℝ} {w : SepWorld} (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ : ℝ) (l : Fin w.1.n) (s t₁ u : ℕ) (Z : ℝ) : Prop :=
  ∃ t₀, (s ≤ t₀ ∧ t₀ ≤ t₁ ∧ t₀ ≤ u) ∧ Framed α c (r.posAt t₀) (aimAt r t₀) ∧ Dropped r α c ρ t₀ ∧ Leads (plc r α c t₀) 0 l ∧ Early r α c l t₀ u ∧ LastPhase w.1.col (plc r α c u) l ∧ LevelAt r α c ρ l u Z

/-- The constant for `n` robots and `κ` colours. -/
def cst (n κ : ℕ) : ℕ := (2 * turns n κ + 3) * (252 * ((n - 1) * (κ + 1) + 1))

section entry

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {l : Fin w.1.n} {s t₁ T : ℕ}

/-- The number of epochs in the size of the start. -/
theorem steps_le (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) (κ : ℕ) : steps w.1.n κ (δ / α) ≤ cst w.1.n κ * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα hn hsp
  unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top at h
  unfold steps cst
  generalize δ / α = d at hd h ⊢
  have hF := Nat.lt_floor_add_one (3 / 2 / d)
  generalize ⌊3 / 2 / d⌋₊ = F at h hF
  generalize epochs δ w.1 = N at h ⊢
  have h1 : F + 4 ≤ w.1.n * (F + 4) := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : F + 1 ≤ 252 * N := by omega
  have h4 : ⌊((w.1.n - 1 : ℕ) : ℝ) * (κ + 1) / d⌋₊ ≤ (w.1.n - 1) * (κ + 1) * (F + 1) := by
    refine Nat.floor_le_of_le ?_
    push_cast
    rw [mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : d⁻¹ ≤ 3 / 2 / d := by rw [div_eq_mul_inv]; linarith [inv_pos.2 hd]
    linarith
  rw [mul_assoc]
  refine Nat.mul_le_mul_left _ ?_
  have h6 := Nat.mul_le_mul_left ((w.1.n - 1) * (κ + 1)) h3
  calc _ ≤ (w.1.n - 1) * (κ + 1) * (252 * N) + 252 * N := by omega
    _ = _ := by ring

/-- **Items (1) and (3), from an `Entry` and `Held`**, every odd `n ≥ 7`, two colours or more: within `cst n κ * epochs` epochs after `Held` the run is over or all robots rest, near the row, or it is for the first time in the final phase, in the state `FirstLast`. -/
theorem held_in_time (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l)
    (hT : r.EpochsBetween (cst w.1.n (palette w.1.col).card * epochs δ w.1) t₁ T) : Soon r α c (ρ * α) s T ∨ ∃ u Z, u ≤ T ∧ FirstLast r α c ρ l s t₁ u Z := by
  obtain ⟨t₀, h1, h3, hD, -⟩ := hH.drop
  have hFr := p2_frame δ hδ w r hr (by omega) h2 α c s hEn.framed t₀ h1
  obtain ⟨e₁, fx⟩ := fixed hr ho (by omega) h2 hEn.framed hH.lead
  have hl := (fx t₀ h1).2.hl
  have hE := epochs_earlier h3 (epochs_fewer hT (steps_le hδ hEn.framed.1 (by omega) hEn.size _))
  rcases in_time hδ hr ho hn h2 hFr hD hl le_rfl (fun u a b => absurd a (not_le.2 b)) hE with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, hu, h⟩
  · exact .inl ⟨u, h1.trans u1, u2, h⟩
  · obtain ⟨ζ, -, S⟩ := level_at hδ hr ho hn h2 hFr hD hl u1 hu
    exact .inr ⟨u, ζ u, u2, t₀, ⟨h1, h3, u1⟩, hFr, hD, hl, hu, h, S u u1 le_rfl⟩

/-- **What the final phase starts with**: the state, the pattern besides one robot `i`, and what its height `M` can be. -/
theorem first_pattern (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {u : ℕ} {Z : ℝ} (h : FirstLast r α c ρ l s t₁ u Z) :
    (plc r α c u l).1 = 0 ∧ ∃ i M, Pat w.1.col (plc r α c u) (fun j => j ≠ l ∧ j ≠ i) M ∧ Z - 1 / 2 ≤ M ∧
      (FixedAt r α c ρ Z u ∧ M ≤ Z - 1 / 4 ∨ (∀ j, j ≠ l → 3 ≤ |(plc r α c u j).1| → ρ - 1 / 10 ≤ (tgt r α c u j).2) ∧ ρ + 9 / 10 ≤ M) := by
  obtain ⟨t₀, ⟨-, -, a⟩, hFr, -, hl, -, ⟨h0, i, M, hP⟩, S⟩ := h
  obtain ⟨e, fx⟩ := fixed hr ho (by omega) h2 hFr hl
  exact ⟨h0, i, M, hP, S.pattern (fx u a).2 hP⟩

end entry

/-- **Item (1) in one line, without the case that all robots rest**: for every odd `n ≥ 7` and every number `κ` of colours there is a constant `K` such that every admitted run has separated the robots within `K * epochs` epochs after `Held`, or has come to its first final phase. -/
theorem goal_or_last (n κ : ℕ) (ho : Odd n) (hn : 7 ≤ n) : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ w : SepWorld, w.1.n = n → (∃ i j, w.1.col i ≠ w.1.col j) → (palette w.1.col).card = κ →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → asyncGoal.holdsFrom w.1.col r.posAt T ∨ ∃ u Z, u ≤ T ∧ FirstLast r α c ρ l s t₁ u Z := by
  obtain ⟨C, h⟩ := SevenOddEnter.goal_of_soon
  refine ⟨cst n κ + C, fun δ hδ w hw h2 hκ r hr α c ρ s t₁ l hEn hH T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨T₀, e1, e2⟩ := epochs_add _ hT
  have ho' : Odd w.1.n := hw ▸ ho
  have hn' : 7 ≤ w.1.n := hw ▸ hn
  rcases held_in_time hδ hr ho' hn' h2 hEn hH (epochs_fewer e1 (le_of_eq (by rw [hκ, hw]))) with h' | ⟨u, Z, u1, h'⟩
  · exact .inl (h δ hδ w (by omega) ho' h2 r hr α c _ s T₀ hEn.framed h' hEn.size T e2)
  · exact .inr ⟨u, Z, u1.trans (epochs_le e2), h'⟩

end SevenOddLevelTime

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
