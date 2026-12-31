module

public import MobilityMatters.Survey.Separation.Async.SevenOddLeftLast

/-!
# Seventh revision, seven robots, three colours: every run after an `Entry` ends in time

Hub task 7591, after task 7585 (`SevenOddLeftLast.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (the signals p. 187, the last
signals p. 188).  **The program is our own seventh revision** (`RevisedSeven.lean`), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**Since task 7614 the count is for `M ≥ 3` colours.**  `Sys`, `ranks`, `Tr` and `Tr.endsM` have the number `M` as a last argument, with `3` if it is not said; `lead_deep`, `run_lastM_at` and `run_lastM` hold for every `M ≥ 3`, within `stepsM n (δ / α) M` epochs.  `steps`, `Tr.ends`,
`run_last_at` and `run_last` have their old three-colour statements and follow from these.  The theorems on seven robots are unchanged.

**Results.**  Seven robots, three colours, a leader of any rank, every admitted run.  "The run ends" means `SevenOddEnter.Soon`: at some moment the start is over (`Over`) or all robots rest, near the row.

* `run_ends`: **from any time after `Dropped` the run ends** within `time (δ / α)` epochs, if it was not over or in the final phase before.  Nothing is asked of the places, of the targets or of the view.
* **Item (1), the view in full** (`view_full`): `SevenOddPastPhase.far_view` without the hypothesis that `a` is not above its row, and with no condition on the others.  It is a special case of `run_ends`.
* **Item (2), arrival** (`held_ends`): from the state `Held` the run ends within `time (δ / α)` epochs.  That a good view or the final phase is reached need not be shown first.
* **Item (3)** (`drain_seven`): the statement of `SevenOddDrain.LooseDrain` for `n = 7` and three colours or more, without its last two hypotheses.  With `SevenOddEnter.soon_or_held` also from the entry on (`entry_ends`).

**For any number of robots** (task 7593).  The count (`Tr`, `ranks`, `left`) and the way to the final phase (`run_last`) are stated for every `n` over an abstract account `Sys`.  `sys_seven` gives `Sys` for `n = 7`, from `SevenOddWrongCalls.Acc`;
`SevenOddCount.sys_nine` gives it for every odd `n ≥ 9`.  The theorems on seven robots have their old statements.  The numbers `18`, `24`, `39` below are `3 (n - 1)`, `4 (n - 1)`, `6 (n - 1) + 3` for `n = 7`.

## Why

The proof counts calls and does not follow the states of a service.

*Two epochs without a new target* (`Tr.two`).  Under the account `SevenOddWrongCalls.Acc` and outside the final phase a follower gets a new target only by a call (`call_of`).  If no follower gets one, all followers rest after one epoch, and
at the next *Look* of the leader all robots rest: the run has ended.  So there is a call in every two epochs.

*Short calls* (`Tr.shorts`).  A call is **short** if the target falls by the least step `d = δ / α` or more, and **complete** if the new target is on the row of the call.  Targets of followers never rise before the final phase, and all six together can fall by
at most `24` (`left`).  So there are at most `24 / d` short calls.

*Complete calls* (`Tr.complete`).  In a stretch without short calls every follower has looked after one epoch, and from then on each follower with a target at `ρ - 1/10` or higher rests: the old targets of rule W are gone.  At a complete call under `Ξ` such
followers are on `Ξ`, since the call needs all others on `Ξ` or on their rows.  So the account holds again with **the row `Ξ + 1/10` in place of `ρ`** (`anew`), and all later calls have a level `≥ Ξ`.  So each follower gets
complete calls for different ranks only, at most three; six followers, at most `18` calls (`ranks`).  So a stretch without short calls has fewer than `39` epochs.

*The first step of the brief* (which patterns can be read with two followers above their rows) is not needed: a pattern of last signals with the leader on the middle column **is** the final phase, and there `SevenOddLeftLast.last_ends` applies.

*The end* (`run_ends`).  Within `39 (⌊24 / d⌋ + 1)` epochs the run is over, at rest or for the first time in the final phase; from there `last_ends` needs `7 + SevenOddRank.time 7 d` more.

## Status

`World`: `0 < δ`, an admitted run, `n = 7`, three colours.  `Run`: `World`, an `Entry` at `s`, `l` leads at `s`, a time `t₀ ≥ s` with `Dropped` for the row `ρ`, `t ≥ t₀`.  `Fix`: as in `SevenOddHeld`.  `Quiet`: not in the final phase and no complete break.

| statement | status | hypotheses |
|---|---|---|
| `sig_level`, `lower` | PROVED | one signal point under two levels; `0 < d`, `a < b`, `d² ≤ (a - b)²` |
| `call_of` | PROVED | any `n`; `Fix`, `0 < d`, `Quiet`, a follower that looks and gets a new target |
| `anew` | PROVED | `Acc` for the row `R`, `Fix`, three colours, the leader at a signal point of `i` under `Ξ`, all others on `Ξ` or on their rows, those with targets at `R - 1/10` or higher at rest, the target of `i` at most `Ξ - 1` |
| `acc_step` | PROVED | `Fix` before and after, three colours, `Quiet`, one event, `Acc` |
| `lead_deep` | PROVED | any `n`; `Fix`, `κ ≥ 3` colours, `Quiet`, a *Look* of the leader, its place at `ρ - 3 κ - 13/5` or higher, all followers at `ρ - κ - 3/5` or higher |
| `sys_seven` | PROVED | `n = 7`, three colours |
| `ranks_le`, `ranks_mono`, `ranks_lt`, `left_mono`, `left_drop` | PROVED | targets of followers that do not rise; for `ranks_lt` a complete call, for `left_drop` a short one |
| `Tr.news`, `Tr.fall`, `Tr.keep`, `Tr.level`, `Tr.high`, `Tr.two`, `Tr.along`, `Tr.once`, `Tr.complete`, `Tr.short`, `Tr.left_bounds`, `Tr.shorts`, `Tr.endsM`, `Tr.ends` (`M = 3`) | PROVED | `Tr`: a run under an account with `Sys` that is `Quiet` and never at rest.  `Tr` only negates the conclusion of `run_ends`, where all its fields are proved |
| `run_lastM`; `run_last` for `M = 3` | PROVED | `0 < δ`, an admitted run, odd `n ≥ 5`, exactly `M ≥ 3` colours, an `Entry` at `s ≤ t₀`, `Dropped` at `t₀`, **an account with `Sys` that holds at `t₀`**, `Fix` from `t₀` on; before `t` and since `t₀` the run was not over and not in the final phase; `stepsM n (δ / α) M` epochs (`stepsM_three`: `steps n (δ / α)` for `M = 3`).  The conclusion is the end or the first `LastPhase` |
| `run_lastM_at`; `run_last_at` for `M = 3` (task 7609) | PROVED | the same without `Dropped`: the leader is at `t₀` at most `3 M + 13/5` below the row, place and target |
| `run_ends` | PROVED | `Run`; before `t` and since `t₀` the run was not over and not in the final phase |
| `view_full` (item (1)) | PROVED | `Run`, not `Ended` until `t`, the view with a far target of `a`; the hypotheses on the view are not used |
| `held_ends` (item (2)) | PROVED | `World`, an `Entry` at `s`, `Held` at `t₁` |
| `time_le`, `three` | PROVED | `0 < δ`, `0 < α`, `n = 7`, the size of the start; `n = 7`, three colours or more |
| `drain_seven` (item (3)) | PROVED | `World`, an `Entry`, `Held`; the constant is `1008` |
| `entry_ends` | PROVED | `World`, an `Entry`; the constant is `1101` |
| `no_end` | PROVED | `¬ Ended` from `t₀` to `t` (the run was not over and not in `LastPhase` in between) |
| `SevenOddDrain.LooseDrain` for one fixed odd `n ≥ 9`, exactly three colours | not here: `SevenOddFifteen.drain_all` | see there |
| the same for exactly four colours | not here: `SevenOddFourColours.fourColours_ends` | see there |
| the same for five colours or more, `n ≥ 11` (hub task 7620) | OPEN | |

## Limits

* "All robots rest" is said of one moment, as in `Soon` and `LooseDrain`.  What follows such a moment is not treated here.
* The end can come before `Held`: then `held_ends` gives a moment between `s` and `t₁`, as `LooseDrain` allows (`Soon` from `s`).
* `n = 7` and three colours enter through `Acc` (its prices and `Acc.pin`) and through `last_ends`.  The count itself uses only `Sys`; for odd `n ≥ 9` the account is in `SevenOddCount` (three or four colours), and the end from the final phase is in `SevenOddFifteen.drain_all` (and `odd_ends` and the files it uses) for exactly three colours and in `SevenOddFourColours.fourColours_ends` (`fourColours_nine` for `n = 9`, `fourColours_odd` for odd `n ≥ 11`) for exactly four colours; five colours or more stay OPEN (#7626).
* No search was run for this file: the statement is proved in full, and no step was left to be tested.
* Import closure: 159 modules of this library with this file (limit 175).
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

namespace SevenOddReach

open SevenSpan (plc tgt)
open SevenSpanOdd (Srv)
open SevenSpanMid (rr row_eq rr_one Mv Gd)
open SevenMixed (Turn)
open SevenOddHeld (Fix Dn event lead_see)
open SevenOddEnter (Entry Soon Held NearRow)
open SevenOddWrongCalls (Acc LastPhase Ended)
open SevenOddLeftLast (Ev look_of persist)
open SevenRowRest (Dropped)

/-! ## One event under the account -/

section state

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l q : Fin n} {ρ R V Ξ d : ℝ} {k : ℕ} {P : Finset (Fin n)} {B : Fin n → Prop}

/-- **A call that is obeyed**: the leader is at the signal point of `i` for the rank `k` under `Ξ`, all other followers are on `Ξ` or on their rows, and the new target is on the row of the call, or at least `d` lower. -/
structure Call (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l i : Fin n) (d : ℝ) (z : ℝ × ℝ) (Ξ : ℝ) (k : ℕ) : Prop where
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  at_ : x l = sig n (palette col).card 0 Ξ (x i).1 k
  good : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j
  lt : z.2 < (x i).2
  how : z.2 = row Ξ k ∨ z.2 ≤ (x i).2 - d

/-- A signal point determines its level. -/
theorem sig_level {n κ k : ℕ} {b u Ξ Ξ' : ℝ} (h : sig n κ b Ξ u k = sig n κ b Ξ' u k) : Ξ = Ξ' := by
  have h' : Ξ - Real.sin (ang n κ b u k) / 3 = Ξ' - Real.sin (ang n κ b u k) / 3 := congrArg Prod.snd h
  linarith

/-- A target that is not above the place and at least `d` away is at least `d` lower. -/
theorem lower {a b d : ℝ} (hd : 0 < d) (h : a < b) (h' : d ^ 2 ≤ (a - b) ^ 2) : a ≤ b - d := by
  by_contra hc
  push Not at hc
  nlinarith

/-- **A follower that gets a new target has obeyed a call**, if the run is not in the final phase. -/
theorem call_of (C : Fix col x y e l) (hd : 0 < d) (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hT : Turn col x i d (y' i)) (hz : y' i ≠ x i) :
    ∃ Ξ k, Call col x l i d (y' i) Ξ k := by
  rcases SevenOddShort.goal C hi hW hT hz with ⟨h0, M, _, -, -, h, -⟩ | ⟨h0, Ξ', k', k1', k2', hs', h⟩
  · exact absurd ⟨h0, i, M, h⟩ hL
  rcases SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW (look_of hT) with h' | ⟨Ξ, k, k1, k2, hs, hG, r1, r2, z1, z2, z3⟩
  · exact absurd h' hz
  obtain ⟨-, rfl⟩ := C.dec hi hi k1 k2 k1' k2' hs hs'
  have e1 : Ξ' = Ξ := sig_level (hs'.symm.trans hs)
  rw [e1] at h
  have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  refine ⟨Ξ, k, k1, k2, hs, hG, hlt, h.imp_right fun h => lower hd hlt h⟩

/-- **How deep the leader can be**: a *Look* does not bring it lower than `8` below all followers. -/
theorem lead_deep (low : ∀ j, j ≠ l → ρ - (palette col).card - 3 / 5 ≤ (x j).2) (C : Fix col x y e l) (h3 : 3 ≤ (palette col).card) (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hT : Turn col x l d (y' l)) (hx : ρ - 3 * (palette col).card - 13 / 5 ≤ (x l).2) : ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2 := by
  have kk : (3 : ℝ) ≤ (palette col).card := by exact_mod_cast h3
  obtain ⟨p, hp, -⟩ := SevenSpanOdd.fourth C.hn l l l
  have lev : ∀ {Ξ}, (∀ j, j ≠ l → Gd col x Ξ j) → ρ - (palette col).card - 3 / 5 ≤ Ξ := fun {Ξ} hG => by
    have h1 := low p hp
    rcases hG p hp with h | h
    · linarith
    · rw [row_eq] at h; linarith [rr_one col p]
  have mix : ∀ {H β : ℝ}, 0 ≤ β → β ≤ 1 → ρ - (palette col).card - 3 / 5 ≤ H → y' l = partWay (x l) (0, H) β → ρ - 3 * (palette col).card - 13 / 5 ≤ (y' l).2 := fun {H β} b0 b1 h h' => by
    have : (y' l).2 = (x l).2 + β * (H - (x l).2) := by rw [h']; rfl
    rw [this]
    nlinarith [mul_nonneg b0 (by linarith : 0 ≤ H - (ρ - 3 * (palette col).card - 13 / 5)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hx)]
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨h0, H, h1, h2, h3⟩ | K | ⟨hS, hSd⟩
  · obtain ⟨β, b0, b1, hβ⟩ := SevenOddWrongCalls.home_turn C hT h0 h1 h2 h3
    exact mix b0 b1 (by rw [← h1 p hp]; exact low p hp) hβ
  · have := K.ge (ρ - (palette col).card - 3 / 5) low (by linarith)
    linarith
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

/-- **An account that the count can use**, for any number of robots: a predicate `A` of a row `R` and of the places and targets.  Every event before the final phase and before a complete break keeps it (`step`); the level of a call is at most
the row (`call`); after a complete call under `Ξ`, with the followers with high targets at rest, it holds for the row `Ξ + 1/10` (`anew`); and it bounds the heights (`foll`, `lead`) and settles a complete break (`settled`).
`sys_seven` gives it for seven robots. -/
structure Sys (col : Fin n → Fin m) (e : Fin n ≃ Fin n) (l : Fin n) (d : ℝ) (A : ℝ → (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → Prop) (M : ℕ := 3) : Prop where
  step : ∀ {R : ℝ} {x y x' y' : Fin n → ℝ × ℝ}, Fix col x y e l → Fix col x' y' e l → ¬ LastPhase col x l → (¬ ∃ h, WaitAt n (Finset.univ.image x) h) → Ev col x y x' y' d → A R x y → A R x' y'
  call : ∀ {R Ξ : ℝ} {x y : Fin n → ℝ × ℝ} {i : Fin n} {k : ℕ}, Fix col x y e l → i ≠ l → 1 ≤ k → k ≤ (palette col).card → x l = sig n (palette col).card 0 Ξ (x i).1 k →
    (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) → A R x y → Ξ ≤ R
  anew : ∀ {R Ξ : ℝ} {x y : Fin n → ℝ × ℝ} {i : Fin n} {k : ℕ}, Fix col x y e l → i ≠ l → 1 ≤ k → k ≤ (palette col).card → x l = sig n (palette col).card 0 Ξ (x i).1 k →
    (∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) → (∀ j, j ≠ l → j ≠ i → R - 1 / 10 ≤ (y j).2 → y j = x j) → (y i).2 ≤ Ξ - 1 → A R x y → R ≤ Ξ + 1 / 10 ∧ A (Ξ + 1 / 10) x y
  foll : ∀ {R : ℝ} {x y : Fin n → ℝ × ℝ}, Fix col x y e l → A R x y → ∀ j, j ≠ l → R - M - 3 / 5 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ R
  lead : ∀ {R : ℝ} {x y : Fin n → ℝ × ℝ}, A R x y → (x l).2 ≤ R ∧ (y l).2 ≤ R
  settled : ∀ {R : ℝ} {x y : Fin n → ℝ × ℝ}, Fix col x y e l → A R x y → (∃ h, WaitAt n (Finset.univ.image x) h) → Settled x y

end state

section seven

variable {m : ℕ} {x y x' y' : Fin 7 → ℝ × ℝ} {col : Fin 7 → Fin m} {e : Fin 7 ≃ Fin 7} {i j l q : Fin 7} {ρ R V Ξ d : ℝ} {k : ℕ} {P : Finset (Fin 7)} {B : Fin 7 → Prop}

/-- **The account begins anew after a complete call.**  All followers with targets at `ρ - 1/10` or higher rest, so they are on the level `Ξ` of the call: the account holds for the row `Ξ + 1/10`, and all later levels are at least `Ξ`. -/
theorem anew (I : Acc col x y e l R V P q k B) (C : Fix col x y e l) (c3 : (palette col).card = 3) {k' : ℕ} (hi : i ≠ l) (k1 : 1 ≤ k') (k2 : k' ≤ (palette col).card)
    (hs : x l = sig 7 (palette col).card 0 Ξ (x i).1 k') (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) (hr : ∀ j, j ≠ l → j ≠ i → R - 1 / 10 ≤ (y j).2 → y j = x j) (hy : (y i).2 ≤ Ξ - 1) :
    R ≤ Ξ + 1 / 10 ∧ Acc col x y e l (Ξ + 1 / 10) V P q k B := by
  obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
  obtain ⟨v1, v2, -⟩ := I.level C c3 hG f3.le f2.le (by linarith)
  have hV := I.top C
  have up : ∀ j, j ≠ l → R - 1 / 10 ≤ (y j).2 → Ξ + 1 / 10 - 1 / 10 ≤ (y j).2 := fun j j1 h => by
    by_cases hj : j = i
    · rw [hj] at h; linarith
    have h1 := hr j j1 hj h
    rw [h1] at h ⊢
    rcases hG j j1 hj with g | g
    · linarith
    · rw [row_eq] at g; linarith [rr_one col j]
  have hR : R ≤ Ξ + 1 / 10 := by linarith
  refine ⟨hR, by linarith, I.pay.trans hR, I.nl, I.no, I.nr, I.fo, fun j j1 j2 j3 => (I.gd j j1 j2 j3).imp_left (up j j1), I.ba, ⟨I.xl.1.trans hR, I.xl.2.trans hR⟩,
    fun h => (I.hh h).imp_right fun h' j j1 j2 j3 => up j j1 (h' j j1 j2 j3), fun h => (I.bk h).imp_right fun h => h.imp_right fun h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩, ?_,
    fun j j1 j2 j3 => (I.lw j j1 j2 j3).imp_right fun h => ⟨h.1, h.2.trans hR⟩⟩
  refine I.ld.imp_left fun ⟨h, h'⟩ => ⟨h, ?_⟩
  rcases h' with h' | h' | h' | ⟨a1, a2, a3, a4, a5⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr ⟨a1, a2, a3, a4, fun j j1 j2 => up j j1 (a5 j j1 j2)⟩))

/-- **Every event keeps the account**, for any row `R`. -/
theorem acc_step (C : Fix col x y e l) (C' : Fix col x' y' e l) (c3 : (palette col).card = 3) (hL : ¬ LastPhase col x l) (hW : ¬ ∃ h, WaitAt 7 (Finset.univ.image x) h) (H : Ev col x y x' y' d)
    (I : ∃ V P q k, Acc col x y e l R V P q k (fun _ => False)) : ∃ V P q k, Acc col x' y' e l R V P q k (fun _ => False) := by
  obtain ⟨V, P, q, k, I⟩ := I
  rcases H with ⟨rfl, H⟩ | ⟨i, hyi, rfl, hy, hT⟩
  · exact ⟨V, P, q, k, I.move C H C'⟩
  by_cases hi : i = l
  · subst hi
    exact (I.lead_look C c3 hW hyi hy hT fun _ h => h.elim).resolve_left hL
  · exact (I.foll_look C c3 hW hi hyi hy hT fun _ h => h.elim).resolve_left hL

/-- **Seven robots, three colours: the account `SevenOddWrongCalls.Acc` can be used by the count.** -/
theorem sys_seven (c3 : (palette col).card = 3) : Sys col e l d fun R x y => ∃ V P q k, Acc col x y e l R V P q k (fun _ => False) where
  step C C' hL hW H I := acc_step C C' c3 hL hW H I
  call := fun C hi k1 k2 hs hG ⟨V, P, q, k', I⟩ => by
    obtain ⟨-, f2, f3, -, f5⟩ := C.facts hi k1 k2 hs
    linarith [(I.level C c3 hG f3.le f2.le (by linarith)).2.1, I.top C]
  anew := fun C hi k1 k2 hs hG hr hy ⟨V, P, q, k', I⟩ => by
    obtain ⟨h1, h2⟩ := anew I C c3 hi k1 k2 hs hG hr hy
    exact ⟨h1, V, P, q, k', h2⟩
  foll := fun C ⟨V, P, q, k', I⟩ j hj => by
    obtain ⟨f1, f2, f3⟩ := I.fo j hj
    exact ⟨by linarith [I.lv], f2, f3.trans (I.top C)⟩
  lead := fun ⟨_, _, _, _, I⟩ => I.xl
  settled := fun C ⟨_, _, _, _, I⟩ h => I.settled C h

end seven

/-! ## The two counts -/

section counts

variable {n : ℕ} {y y' : Fin n → ℝ × ℝ} {i l : Fin n} {ρ R R' d Ξ : ℝ} {k M : ℕ}

/-- **What the followers can still fall**: the sum of the heights of their targets over `ρ - 4`. -/
def left (y : Fin n → ℝ × ℝ) (l : Fin n) (ρ : ℝ) : ℝ := ∑ j ∈ Finset.univ.erase l, ((y j).2 - (ρ - 4))

/-- **The complete calls that can still come** at levels `R - 1/10` or higher: the ranks whose rows are below the target, summed over the followers. -/
def ranks (y : Fin n → ℝ × ℝ) (l : Fin n) (R : ℝ) (M : ℕ := 3) : ℕ := ∑ j ∈ Finset.univ.erase l, ((Finset.Icc 1 M).filter fun k : ℕ => row (R - 1 / 10) k < (y j).2).card

theorem ranks_le : ranks y l R M ≤ M * (n - 1) := by
  refine (Finset.sum_le_card_nsmul _ _ M fun j _ => (Finset.card_filter_le _ _).trans (by simp)).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

theorem ranks_mono (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) : ranks y' l R M ≤ ranks y l R M :=
  Finset.sum_le_sum fun j hj => Finset.card_le_card fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨h1, h2.trans_le (h j (Finset.ne_of_mem_erase hj))⟩

/-- **A complete call uses up a rank.** -/
theorem ranks_lt (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) (hR : R ≤ Ξ + 1 / 10) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ M) (h1 : (y' i).2 = row Ξ k) (h2 : (y' i).2 < (y i).2) :
    ranks y' l (Ξ + 1 / 10) M < ranks y l R M := by
  have sub : ∀ j, j ≠ l → ((Finset.Icc 1 M).filter fun k : ℕ => row (Ξ + 1 / 10 - 1 / 10) k < (y' j).2) ⊆ (Finset.Icc 1 M).filter fun k : ℕ => row (R - 1 / 10) k < (y j).2 := fun j hj k hk => by
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hk
    refine Finset.mem_filter.2 ⟨g1, ?_⟩
    have := h j hj
    unfold row at g2 ⊢; linarith
  refine Finset.sum_lt_sum (fun j hj => Finset.card_le_card (sub j (Finset.ne_of_mem_erase hj))) ⟨i, Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩, Finset.card_lt_card ?_⟩
  refine (Finset.ssubset_iff_of_subset (sub i hi)).2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨k1, k2⟩, ?_⟩, fun hk => ?_⟩
  · rw [h1] at h2
    unfold row at h2 ⊢; linarith
  · have := (Finset.mem_filter.1 hk).2
    rw [h1] at this
    unfold row at this; linarith

theorem left_mono (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) : left y' l ρ ≤ left y l ρ :=
  Finset.sum_le_sum fun j hj => by linarith [h j (Finset.ne_of_mem_erase hj)]

theorem left_drop (h : ∀ j, j ≠ l → (y' j).2 ≤ (y j).2) (hi : i ≠ l) (h1 : (y' i).2 ≤ (y i).2 - d) : left y' l ρ ≤ left y l ρ - d := by
  have hm : i ∈ (Finset.univ : Finset (Fin n)).erase l := Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩
  have a1 := Finset.add_sum_erase _ (fun j => (y j).2 - (ρ - 4)) hm
  have a2 := Finset.add_sum_erase _ (fun j => (y' j).2 - (ρ - 4)) hm
  have a3 : ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase l).erase i, ((y' j).2 - (ρ - 4)) ≤ ∑ j ∈ ((Finset.univ : Finset (Fin n)).erase l).erase i, ((y j).2 - (ρ - 4)) :=
    Finset.sum_le_sum fun j hj => by linarith [h j (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj))]
  unfold left
  linarith

end counts

/-! ## The three facts common to the run structures -/

section common

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i j : Fin n} {d : ℝ} {a T u v t : ℕ} {E : ℕ → ℕ → ℕ → Prop}

/-- **Targets of followers do not rise**, from the shape of one event (`news`): no new target, or one by a call, whose new target is lower (`Call.lt`).  This is the single proof of `Tr.fall`, `Trk.fall` and `HomeOneTr.fall`, whose `news` fields have this shape. -/
theorem fall_of_news (news : ∀ t, a ≤ t → t < T → (∀ j, j ≠ l → y (t + 1) j = y t j) ∨
    ∃ i, i ≠ l ∧ y t i = x t i ∧ x (t + 1) = x t ∧ (∀ j, j ≠ i → y (t + 1) j = y t j) ∧ ∃ Ξ k, Call col (x t) l i d (y (t + 1) i) Ξ k) (h1 : a ≤ t) (h2 : t < T) (j : Fin n) (hj : j ≠ l) : (y (t + 1) j).2 ≤ (y t j).2 := by
  rcases news t h1 h2 with h | ⟨i, -, hyi, -, hy, Ξ, k, K⟩
  · rw [h j hj]
  · by_cases hji : j = i
    · rw [hji, hyi]; exact K.lt.le
    · rw [hy j hji]

/-- **A robot at rest that gets no new target stays at rest**, from one event.  This is the single proof of `Tr.keep`, `Trk.keep` and `HomeOneTr.keep`. -/
theorem keep_of_ev (ev : ∀ t, a ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d) (h1 : a ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j := by
  rw [h', h]
  rcases ev t h1 with ⟨-, h2⟩ | ⟨i, -, hx, -⟩
  · exact (h2.fix h).symm
  · rw [hx]

/-- **Two epochs without a new target of a follower do not occur**, from splitting two epochs, a resting time in each half, and `keep`.  This is the single proof of `Tr.two`, `Trk.two` and `HomeOneTr.two`. -/
theorem two_of (ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t) (le : ∀ {p s t}, E p s t → s ≤ t)
    (lk : ∀ {s t}, a ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i) (nr : ∀ t, a ≤ t → t ≤ T → y t ≠ x t)
    (keep : ∀ {j : Fin n} (t : ℕ), a ≤ t → y t j = x t j → y (t + 1) j = y t j → y (t + 1) j = x (t + 1) j) (h1 : a ≤ u) (hv : v ≤ T) (hE : E 2 u v) : ∃ t, u ≤ t ∧ t < v ∧ ∃ i, i ≠ l ∧ y (t + 1) i ≠ y t i := by
  by_contra hno
  push Not at hno
  obtain ⟨w, e1, e2⟩ := ad 1 (q := 1) hE
  have l1 := le e1
  have l2 := le e2
  obtain ⟨p, p1, p2, p3⟩ := lk (by omega) e2 l
  refine nr p (by omega) (by omega) (funext fun j => ?_)
  by_cases hj : j = l
  · rw [hj]; exact p3
  obtain ⟨p', q1, q2, q3⟩ := lk (by omega) e1 j
  exact persist (T := v) (P := fun t => y t j = x t j) q3 (fun t t1 t2 h => keep t (by omega) h (hno t (by omega) t2 j hj)) p (by omega) p2.le

end common

/-! ## A run that goes on under the account -/

/-- **A run under the account from `a` to `T`** in which not all robots rest at any time, no final phase and no complete break occurs: places `x`, targets `y`.  `E k s t` stands for `k` epochs between `s` and `t`.  At most `M` colours, `M = 3` if it is not said: `SevenOddStopped` uses it for two, `SevenOddCount` for three and four. -/
structure Tr {n m : ℕ} (col : Fin n → Fin m) (x y : ℕ → Fin n → ℝ × ℝ) (e : Fin n ≃ Fin n) (l : Fin n) (A : ℝ → (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → Prop) (ρ d : ℝ) (a T : ℕ) (E : ℕ → ℕ → ℕ → Prop) (M : ℕ := 3) : Prop where
  pos : 0 < d
  sy : Sys col e l d A M
  c3 : (palette col).card ≤ M
  fx : ∀ t, a ≤ t → Fix col (x t) (y t) e l
  ev : ∀ t, a ≤ t → Ev col (x t) (y t) (x (t + 1)) (y (t + 1)) d
  ac : ∀ t, a ≤ t → t ≤ T → A ρ (x t) (y t)
  nl : ∀ t, a ≤ t → t ≤ T → ¬ LastPhase col (x t) l
  nw : ∀ t, a ≤ t → t ≤ T → ¬ ∃ h, WaitAt n (Finset.univ.image (x t)) h
  nr : ∀ t, a ≤ t → t ≤ T → y t ≠ x t
  ad : ∀ p {q s t}, E (p + q) s t → ∃ u, E p s u ∧ E q u t
  le : ∀ {p s t}, E p s t → s ≤ t
  er : ∀ {p s s' t}, s' ≤ s → E p s t → E p s' t
  lk : ∀ {s t}, a ≤ s → E 1 s t → ∀ i, ∃ p, s ≤ p ∧ p < t ∧ y p i = x p i

/-- **A short call** at the time `t`: a target of a follower falls by `d` or more. -/
def Short {n : ℕ} (y : ℕ → Fin n → ℝ × ℝ) (l : Fin n) (d : ℝ) (t : ℕ) : Prop := ∃ i, i ≠ l ∧ (y (t + 1) i).2 ≤ (y t i).2 - d

namespace Tr

variable {n m : ℕ} {col : Fin n → Fin m} {x y : ℕ → Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i j : Fin n} {A : ℝ → (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ) → Prop} {ρ d R : ℝ} {a T u v t M : ℕ} {E : ℕ → ℕ → ℕ → Prop}
variable (H : Tr col x y e l A ρ d a T E M)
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
  fall_of_news (fun t => H.news (t := t)) h1 h2 j hj

/-- A robot at rest that gets no new target stays at rest. -/
theorem keep (h1 : a ≤ t) (h : y t j = x t j) (h' : y (t + 1) j = y t j) : y (t + 1) j = x (t + 1) j :=
  keep_of_ev H.ev h1 h h'

/-- The level of a call. -/
theorem level (h1 : a ≤ t) (h2 : t ≤ T) {Ξ : ℝ} {k : ℕ} {z : ℝ × ℝ} (hi : i ≠ l) (K : Call col (x t) l i d z Ξ k) : Ξ ≤ ρ :=
  H.sy.call (H.fx t h1) hi K.k1 K.k2 K.at_ K.good (H.ac t h1 h2)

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
    · have := H.level h1 h2.le hj K
      unfold row at g; linarith
    · exact hS ⟨j, hj, by rw [hyi]; exact g⟩
  · exact H.keep h1 h3 (hy j hji)

/-- **Two epochs without a new target of a follower do not occur**: first all followers would rest, and then also the leader. -/
theorem two (h1 : a ≤ u) (hv : v ≤ T) (hE : E 2 u v) : ∃ t, u ≤ t ∧ t < v ∧ ∃ i, i ≠ l ∧ y (t + 1) i ≠ y t i :=
  two_of H.ad H.le H.lk H.nr (fun t => H.keep (t := t)) h1 hv hE

/-- The account for the row `R` and the counts along the run. -/
theorem along (h1 : a ≤ u) (hv : v ≤ T) (I : A R (x u) (y u)) :
    ∀ t, u ≤ t → t ≤ v → A R (x t) (y t) ∧ ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2 :=
  persist (T := v) (P := fun t => A R (x t) (y t) ∧ ∀ j, j ≠ l → (y t j).2 ≤ (y u j).2) ⟨I, fun _ _ => le_rfl⟩ fun t t1 t2 h =>
    ⟨H.sy.step (H.fx t (by omega)) (H.fx (t + 1) (by omega)) (H.nl t (by omega) (by omega)) (H.nw t (by omega) (by omega)) (H.ev t (by omega)) h.1,
      fun j hj => (H.fall (by omega) (by omega) j hj).trans (h.2 j hj)⟩

/-- **One complete call.**  If all followers with high targets rest and no call is short, then within two epochs there is a complete call; after it the account holds for a row that is not lower, and a rank is used up. -/
theorem once (h1 : a ≤ u) (hR : ρ ≤ R) (I : A R (x u) (y u)) (hr : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y u j).2 → y u j = x u j)
    (hv : v ≤ T) (hS : ∀ t, u ≤ t → t < v → ¬ Short y l d t) (hE : E 2 u v) :
    ∃ t R', u ≤ t ∧ t < v ∧ ρ ≤ R' ∧ A R' (x (t + 1)) (y (t + 1)) ∧ (∀ j, j ≠ l → ρ - 1 / 10 ≤ (y (t + 1) j).2 → y (t + 1) j = x (t + 1) j) ∧
      ranks (y (t + 1)) l R' M < ranks (y u) l R M := by
  obtain ⟨t, t1, t2, i₀, hi₀, hne⟩ := H.two h1 hv hE
  have ta : a ≤ t := h1.trans t1
  have tT : t < T := t2.trans_le hv
  obtain ⟨I', mono⟩ := H.along h1 hv I t t1 t2.le
  have hr' : ∀ j, j ≠ l → ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j := fun j hj =>
    persist (T := v) (P := fun t => ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) (hr j hj) (fun t t1 t2 h => H.high (h1.trans t1) (t2.trans_le hv) (hS t t1 t2) hj h) t t1 t2.le
  obtain ⟨i, hi, hyi, hx, hy, Ξ, k, K⟩ := (H.news ta tT).resolve_left fun h => hne (h i₀ hi₀)
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast K.k1
  have hz : (y (t + 1) i).2 = row Ξ k := K.how.resolve_right fun h => hS t t1 t2 ⟨i, hi, by rw [hyi]; exact h⟩
  have C' := H.fx (t + 1) (ta.trans (Nat.le_succ t))
  have J := H.sy.step (H.fx t ta) C' (H.nl t ta tT.le) (H.nw t ta tT.le) (H.ev t ta) I'
  obtain ⟨hR', J'⟩ := H.sy.anew (i := i) (Ξ := Ξ) C' hi K.k1 K.k2 (by rw [hx]; exact K.at_) (fun j j1 j2 => by have := K.good j j1 j2; unfold Gd at this ⊢; rw [hx]; exact this)
    (fun j j1 j2 h => by rw [hy j j2, hx]; exact hr' j j1 (by rw [← hy j j2]; linarith)) (by rw [hz]; unfold row; linarith) J
  exact ⟨t, Ξ + 1 / 10, t1, t2, hR.trans hR', J', fun j hj => H.high ta tT (hS t t1 t2) hj (hr' j hj),
    (ranks_lt (fun j hj => H.fall ta tT j hj) hR' hi K.k1 (K.k2.trans H.c3) hz (by rw [hyi]; exact K.lt)).trans_le (ranks_mono mono)⟩

/-- **At most `c` complete calls without a short one**, `c` the count of the ranks: from a time at which all followers with high targets rest there are fewer than `2 (c + 1)` epochs. -/
theorem complete (hv : v ≤ T) : ∀ (c u : ℕ) (R : ℝ), a ≤ u → ρ ≤ R → A R (x u) (y u) → (∀ j, j ≠ l → ρ - 1 / 10 ≤ (y u j).2 → y u j = x u j) →
    ranks (y u) l R M ≤ c → (∀ t, u ≤ t → t < v → ¬ Short y l d t) → E (2 + 2 * c) u v → False := by
  intro c
  induction c with
  | zero =>
    intro u R h1 hR I hr hc hS hE
    obtain ⟨t, R', -, -, -, -, -, h⟩ := H.once h1 hR I hr hv hS hE
    omega
  | succ c ih =>
    intro u R h1 hR I hr hc hS hE
    obtain ⟨w, e1, e2⟩ := H.ad 2 hE
    have l2 := H.le e2
    obtain ⟨t, R', t1, t2, g1, g2, g3, h⟩ := H.once h1 hR I hr (l2.trans hv) (fun t t1 t2 => hS t t1 (t2.trans_le l2)) e1
    refine ih (t + 1) R' (by omega) g1 g2 g3 (by omega) (fun t' t1' t2' => hS t' (by omega) t2') (H.er t2 ?_)
    rw [show 2 + 2 * c = 2 * (c + 1) by ring]; exact e2

/-- **Within `2 M (n - 1) + 3` epochs there is a short call**; for `n = 7` and `M = 3` this is `39`. -/
theorem short (h1 : a ≤ u) (hv : v ≤ T) (hE : E (2 * M * (n - 1) + 3) u v) : ∃ t, u ≤ t ∧ t < v ∧ Short y l d t := by
  by_contra hno
  push Not at hno
  obtain ⟨w, e1, e2⟩ := H.ad 1 (q := 2 + 2 * (M * (n - 1))) (by rw [show 1 + (2 + 2 * (M * (n - 1))) = 2 * M * (n - 1) + 3 by ring]; exact hE)
  have l1 := H.le e1
  have l2 := H.le e2
  refine H.complete hv (M * (n - 1)) w ρ (by omega) le_rfl (H.ac w (by omega) (by omega)) (fun j hj => ?_) ranks_le (fun t t1 t2 => hno t (by omega) t2) e2
  obtain ⟨p, p1, p2, p3⟩ := H.lk (by omega) e1 j
  exact persist (T := w) (P := fun t => ρ - 1 / 10 ≤ (y t j).2 → y t j = x t j) (fun _ => p3) (fun t t1 t2 h => H.high (by omega) (by omega) (hno t (by omega) (by omega)) hj h) w p2.le le_rfl

/-- What the followers can still fall, counted from `ρ - M - 1`, is between `0` and `(M + 1) (n - 1)`; for `n = 7` and `M = 3` this is `24`. -/
theorem left_bounds (h1 : a ≤ t) (h2 : t ≤ T) : 0 ≤ left (y t) l (ρ - M + 3) ∧ left (y t) l (ρ - M + 3) ≤ ((M : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) := by
  have I := H.sy.foll (H.fx t h1) (H.ac t h1 h2)
  constructor
  · exact Finset.sum_nonneg fun j hj => by linarith [(I j (Finset.ne_of_mem_erase hj)).1]
  · refine (Finset.sum_le_card_nsmul _ _ ((M : ℝ) + 1) fun j hj => ?_).trans ?_
    · obtain ⟨-, f2, f3⟩ := I j (Finset.ne_of_mem_erase hj); linarith
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Every short call uses up `d`.** -/
theorem shorts : ∀ (K u : ℕ), a ≤ u → u ≤ T → left (y u) l (ρ - M + 3) < d * K → E ((2 * M * (n - 1) + 3) * K) u T → False := by
  intro K
  induction K with
  | zero => intro u h1 h2 h _; have := (H.left_bounds h1 h2).1; simp only [Nat.cast_zero, mul_zero] at h; linarith
  | succ K ih =>
    intro u h1 h2 h hE
    obtain ⟨v, e1, e2⟩ := H.ad (2 * M * (n - 1) + 3) (q := (2 * M * (n - 1) + 3) * K) (by rw [Nat.mul_succ, add_comm] at hE; exact hE)
    have l2 := H.le e2
    obtain ⟨t, t1, t2, i, hi, hS⟩ := H.short h1 l2 e1
    obtain ⟨-, mono⟩ := H.along h1 l2 (H.ac u h1 h2) t t1 t2.le
    have a1 := left_drop (ρ := ρ - M + 3) (fun j hj => H.fall (by omega) (by omega) j hj) hi hS
    have a2 := left_mono (ρ := ρ - M + 3) mono
    refine ih (t + 1) (by omega) (by omega) ?_ (H.er (by omega) e2)
    push_cast at h; linarith

/-- **Such a run has fewer than `(2 M (n - 1) + 3) (⌊(M + 1) (n - 1) / d⌋ + 1)` epochs.** -/
theorem endsM (haT : a ≤ T) (hE : E ((2 * M * (n - 1) + 3) * (⌊((M : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) / d⌋₊ + 1)) a T) : False := by
  refine H.shorts _ a le_rfl haT ((H.left_bounds le_rfl haT).2.trans_lt ?_) hE
  have h := Nat.lt_floor_add_one (((M : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) / d)
  rw [div_lt_iff₀ H.pos] at h
  push_cast at h ⊢; linarith

omit H in
/-- `Tr.endsM` for exactly three colours, in the form that the files on three colours use. -/
theorem ends (H : Tr col x y e l A ρ d a T E 3) (haT : a ≤ T) (hE : E ((6 * (n - 1) + 3) * (⌊4 * ((n - 1 : ℕ) : ℝ) / d⌋₊ + 1)) a T) : False := by
  refine H.endsM haT ?_
  have h : (((3 : ℕ) : ℝ) + 1) = 4 := by norm_num
  rw [h]; exact hE

end Tr

/-! ## The end of every run after an `Entry` -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ Ξ : ℝ} {l a : Fin w.1.n} {s t₀ t₁ t T M : ℕ}

/-- The number of epochs until the final phase, for `n` robots and the least step `d` in grid units, three colours. -/
def steps (n : ℕ) (d : ℝ) : ℕ := (6 * (n - 1) + 3) * (⌊4 * ((n - 1 : ℕ) : ℝ) / d⌋₊ + 1)

/-- The same for `M` colours. -/
def stepsM (n : ℕ) (d : ℝ) (M : ℕ) : ℕ := (2 * M * (n - 1) + 3) * (⌊((M : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) / d⌋₊ + 1)

theorem stepsM_three (n : ℕ) (d : ℝ) : stepsM n d 3 = steps n d := by
  unfold stepsM steps; norm_num

/-- The number of epochs for seven robots, for the least step `d` in grid units: until the final phase, and from there to the end. -/
def time (d : ℝ) : ℕ := 39 * (⌊24 / d⌋₊ + 1) + (7 + SevenOddRank.time 7 d)

/-- **From any time `t₀` to the final phase** (task 7609), for every odd `n ≥ 5`, `M ≥ 3` colours, an account `A` that the count can use and that holds at `t₀`, and a leader that is at `t₀` at most `3 M + 13/5` below the row, place and target: within `stepsM n (δ / α) M` epochs the run ends, or it is for the first time in the
final phase.  Before `t` it was not over and not in the final phase. -/
theorem run_lastM_at (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (c3 : (palette w.1.col).card = M) (hEn : Entry r α c s) (hs : s ≤ t₀) (hD : ρ - 3 * M - 13 / 5 ≤ (plc r α c t₀ l).2 ∧ ρ - 3 * M - 13 / 5 ≤ (tgt r α c t₀ l).2)
    {e : Fin w.1.n ≃ Fin w.1.n} {A : ℝ → (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → Prop} (S : Sys w.1.col e l (δ / α) A M) (H : ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (hA : A ρ (plc r α c t₀) (tgt r α c t₀)) (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (stepsM w.1.n (δ / α) M) t T) (h3 : 3 ≤ M := by omega) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l := by
  have l1 := epochs_le hE
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  have h2 : ∃ i j, col i ≠ col j := SevenOddSink.two_of_three (h3.trans c3.ge)
  obtain ⟨hα, e', he⟩ := id hEn.framed
  have sy : ∀ t ≥ s, SevenReturns.Stay r α c e' t := SevenReturns.stay_run hr hn h2 ⟨hα, he⟩
  have ev : ∀ t, t₀ ≤ t → Ev col (plc r α c t) (tgt r α c t) (plc r α c (t + 1)) (tgt r α c (t + 1)) (δ / α) := fun t h => event hδ hr hn h2 (sy t (hs.trans h))
  have kk : ((palette col).card : ℝ) = M := by exact_mod_cast c3
  have k3 : (3 : ℝ) ≤ M := by exact_mod_cast h3
  -- the account up to the first end
  let No := fun u => ∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase col (plc r α c u') l
  have ovr : ∀ u, t₀ ≤ u → A ρ (plc r α c u) (tgt r α c u) → ¬ Over r α c u → ¬ ∃ h, WaitAt n (Finset.univ.image (plc r α c u)) h := fun u hu I hO hW =>
    hO (.inr (.inl (S.settled (H u hu) I hW)))
  have ac : ∀ u, t₀ ≤ u → No u → A ρ (plc r α c u) (tgt r α c u) := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hA
    | succ u hu ih =>
      intro h
      have I := ih fun u' g1 g2 => h u' g1 (by omega)
      obtain ⟨n1, n2⟩ := h u hu (Nat.lt_succ_self u)
      exact S.step (H u hu) (H (u + 1) (by omega)) n2 (ovr u hu I n1) (ev u hu) I
  have deep : ∀ u, t₀ ≤ u → No u → ρ - 3 * M - 13 / 5 ≤ (plc r α c u l).2 ∧ ρ - 3 * M - 13 / 5 ≤ (tgt r α c u l).2 := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base =>
      exact fun _ => hD
    | succ u hu ih =>
      intro h
      have hu' : No u := fun u' g1 g2 => h u' g1 (by omega)
      obtain ⟨b1, b2⟩ := ih hu'
      obtain ⟨n1, n2⟩ := h u hu (Nat.lt_succ_self u)
      have I := ac u hu hu'
      rcases ev u hu with ⟨g1, g2⟩ | ⟨i, g1, g2, g3, g4⟩
      · rw [g1]; exact ⟨g2.ge b1 b2, b2⟩
      · rw [g2]
        refine ⟨b1, ?_⟩
        by_cases hi : i = l
        · subst hi
          exact kk ▸ lead_deep (ρ := ρ) (fun j hj => by obtain ⟨f1, f2, -⟩ := S.foll (H u hu) I j hj; rw [kk]; linarith) (H u hu) (h3.trans c3.ge) n2 (ovr u hu I n1) g4 (by rw [kk]; exact b1)
        · rw [g3 l (Ne.symm hi)]; exact b2
  have near : ∀ u, t₀ ≤ u → No u → NearRow r α (ρ * α) u := fun u hu h => by
    have I := ac u hu h
    obtain ⟨b1, b2⟩ := deep u hu h
    refine SevenOddEnter.near_of_close (c := c) hα fun i => ?_
    change |(plc r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3 ∧ |(tgt r α c u i).2 - ρ| ≤ 3 * ((palette col).card : ℝ) + 3
    rw [kk]
    have key : ∀ {z : ℝ}, ρ - 3 * M - 13 / 5 ≤ z → z ≤ ρ → |z - ρ| ≤ 3 * M + 3 := fun h h' => abs_le.2 ⟨by linarith, by linarith⟩
    by_cases hi : i = l
    · rw [hi]; exact ⟨key b1 (S.lead I).1, key b2 (S.lead I).2⟩
    · obtain ⟨f1, f2, f3⟩ := S.foll (H u hu) I i hi
      exact ⟨key (by linarith) (by linarith), key (by linarith) (by linarith)⟩
  by_cases hex : ∃ u, t ≤ u ∧ u ≤ T ∧ (Over r α c u ∨ LastPhase col (plc r α c u) l)
  · obtain ⟨u1, u2, h⟩ := Nat.find_spec hex
    have hmin : No (Nat.find hex) := fun u' g1 g2 => by
      by_cases h' : u' < t
      · exact hno u' g1 h'
      · exact not_or.1 fun h'' => Nat.find_min hex g2 ⟨not_lt.1 h', by omega, h''⟩
    generalize Nat.find hex = u at u1 u2 h hmin
    by_cases hO : Over r α c u
    · exact .inl ⟨u, u1, u2, .inl hO, near u (ht.trans u1) hmin⟩
    · exact .inr ⟨u, u1, u2, hmin, h.resolve_left hO⟩
  push Not at hex
  have no : ∀ u, u ≤ T → No u := fun u hu u' g1 g2 => by
    by_cases h' : u' < t
    · exact hno u' g1 h'
    · exact hex u' (not_lt.1 h') (by omega)
  left
  by_contra hS
  refine Tr.endsM (col := col) (x := plc r α c) (y := tgt r α c) (e := e) (l := l) (ρ := ρ) (E := fun k s t => r.EpochsBetween k s t) (a := t) (T := T) (M := M)
    ⟨div_pos hδ hα, S, c3.le, fun u hu => H u (ht.trans hu), fun u hu => ev u (ht.trans hu), fun u u1 u2 => ac u (ht.trans u1) (no u u2), fun u u1 u2 => (hex u u1 u2).2,
      fun u u1 u2 => ovr u (ht.trans u1) (ac u (ht.trans u1) (no u u2)) (hex u u1 u2).1, fun u u1 u2 h => hS ⟨u, u1, u2, .inr (SevenOddEnter.rests_of_units (c := c) ho hα h), near u (ht.trans u1) (no u u2)⟩,
      fun p => epochs_add p, epochs_le, fun h h' => epochs_earlier h h', fun {u v} hu h i => ?_⟩ l1 hE
  obtain ⟨p, p1, p2, p3⟩ := SevenQuiet.looks_in h i
  exact ⟨p, p1, p2, (SevenOddHeld.look_turn hδ hr hn h2 (sy p (by omega)) p3).1⟩

/-- **From any time after `Dropped` to the final phase**, for every odd `n ≥ 5`, `M ≥ 3` colours and an account `A` that the count can use and that holds at `t₀`: within `stepsM n (δ / α) M` epochs the run ends, or it is for the first time in the
final phase.  Before `t` it was not over and not in the final phase. -/
theorem run_lastM (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (c3 : (palette w.1.col).card = M) (hEn : Entry r α c s) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀)
    {e : Fin w.1.n ≃ Fin w.1.n} {A : ℝ → (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → Prop} (S : Sys w.1.col e l (δ / α) A M) (H : ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (hA : A ρ (plc r α c t₀) (tgt r α c t₀)) (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (stepsM w.1.n (δ / α) M) t T) (h3 : 3 ≤ M := by omega) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l := by
  have C := H t₀ le_rfl
  obtain ⟨d1, d2⟩ := hD.1.lead l C.hl
  have d1 : (plc r α c t₀ l).2 = ρ := d1
  have d2 : (tgt r α c t₀ l).2 = ρ := d2
  exact run_lastM_at hδ hr hn ho c3 hEn hs (by rw [d1, d2]; constructor <;> linarith) S H hA ht hno hE h3

/-- `run_lastM_at` for exactly three colours, in the form that the files on three colours use. -/
theorem run_last_at (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hs : s ≤ t₀) (hD : ρ - 58 / 5 ≤ (plc r α c t₀ l).2 ∧ ρ - 58 / 5 ≤ (tgt r α c t₀ l).2)
    {e : Fin w.1.n ≃ Fin w.1.n} {A : ℝ → (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → Prop} (S : Sys w.1.col e l (δ / α) A) (H : ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (hA : A ρ (plc r α c t₀) (tgt r α c t₀)) (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (steps w.1.n (δ / α)) t T) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l := by
  refine run_lastM_at hδ hr hn ho c3 hEn hs ?_ S H hA ht hno (by rw [stepsM_three]; exact hE)
  push_cast; constructor <;> linarith [hD.1, hD.2]

/-- `run_lastM` for exactly three colours, in the form that the files on three colours use. -/
theorem run_last (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hs : s ≤ t₀) (hD : Dropped r α c ρ t₀)
    {e : Fin w.1.n ≃ Fin w.1.n} {A : ℝ → (Fin w.1.n → ℝ × ℝ) → (Fin w.1.n → ℝ × ℝ) → Prop} (S : Sys w.1.col e l (δ / α) A) (H : ∀ t, t₀ ≤ t → Fix w.1.col (plc r α c t) (tgt r α c t) e l)
    (hA : A ρ (plc r α c t₀) (tgt r α c t₀)) (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (steps w.1.n (δ / α)) t T) :
    Soon r α c (ρ * α) t T ∨ ∃ u, t ≤ u ∧ u ≤ T ∧ (∀ u', t₀ ≤ u' → u' < u → ¬ Over r α c u' ∧ ¬ LastPhase w.1.col (plc r α c u') l) ∧ LastPhase w.1.col (plc r α c u) l :=
  run_lastM hδ hr hn ho c3 hEn hs hD S H hA ht hno (by rw [stepsM_three]; exact hE)

/-- **From any time after `Dropped` the run ends**: seven robots, three colours, a leader of any rank.  Before `t` the run was not over and not in the final phase. -/
theorem run_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hno : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l) (hE : r.EpochsBetween (time (δ / α)) t T) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ Soon r α c (v * α) t T := by
  obtain ⟨e, A⟩ := SevenOddAfterLast.account_more hδ hr h7 c3 hEn hl hs hD
  obtain ⟨T₁, e1, e2⟩ := epochs_add _ hE
  have l2 := epochs_le e2
  have last := fun u (hu : t₀ ≤ u) => SevenOddLeftLast.last_ends hδ hr h7 c3 hEn hl hs hD (t := u) hu
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  have hA : ∃ V P q k, Acc col (plc r α c t₀) (tgt r α c t₀) e l ρ V P q k (fun _ => False) := by
    rcases (A t₀ le_rfl).2 with ⟨u', h1, h3, -⟩ | ⟨-, V, P, q, k, I, -⟩
    · omega
    · exact ⟨V, P, q, k, I⟩
  have e1 : r.EpochsBetween (steps 7 (δ / α)) t T₁ := by
    have h : steps 7 (δ / α) = 39 * (⌊24 / (δ / α)⌋₊ + 1) := by unfold steps; norm_num
    rw [h]; exact e1
  rcases run_last hδ hr (show 5 ≤ 7 by decide) (show Odd 7 by decide) c3 hEn hs hD (sys_seven c3) (fun t ht => (A t ht).1) hA ht hno e1 with ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, hmin, h⟩
  · exact ⟨ρ, ⟨by linarith, le_rfl⟩, u, u1, u2.trans l2, h⟩
  · obtain ⟨v, v1, h'⟩ := last u (ht.trans u1) hmin h
    obtain ⟨u', g1, g2, g3⟩ := h' T (epochs_earlier u2 e2)
    exact ⟨v, v1, u', u1.trans g1, g2, g3⟩

/-! ## Items (1), (2) and (3) -/

theorem no_end (hE : ¬ Ended r α c l t₀ t) : ∀ u, t₀ ≤ u → u < t → ¬ Over r α c u ∧ ¬ LastPhase w.1.col (plc r α c u) l := fun u h1 h2 => not_or.1 fun h => hE ⟨u, h1, h2.le, h⟩

/-- **Item (1), the view in full**: `SevenOddPastPhase.far_view` without the hypothesis that `a` is not above its row.  Nothing is asked of the other followers: they may have old targets, be paid for, or be above their rows.  The view and the far
target are named only to compare; the proof does not use them, see `run_ends`. -/
theorem view_full (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hl : Leads (plc r α c s) 0 l) (hs : s ≤ t₀)
    (hD : Dropped r α c ρ t₀) (ht : t₀ ≤ t) (hE : ¬ Ended r α c l t₀ t)
    (_hSr : Srv w.1.col (plc r α c t) l Ξ) (_hG : ∀ j, j ≠ l → Gd w.1.col (plc r α c t) Ξ j) (_hyl : tgt r α c t l = plc r α c t l) (_ha : a ≠ l)
    (_hy : (tgt r α c t a).2 < rowOf w.1.col Ξ a - 3 / 50) (hT : r.EpochsBetween (time (δ / α)) t T) :
    ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ Soon r α c (v * α) t T :=
  run_ends hδ hr h7 c3 hEn hl hs hD ht (no_end hE) hT

/-- **Item (2), from `Held`**: the run is over, or all robots rest, within `time (δ / α)` epochs after the time of `Held`.  The end can lie between the entry and `Held`. -/
theorem held_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (c3 : (palette w.1.col).card = 3) (hEn : Entry r α c s) (hH : Held r α c ρ s t₁ l)
    (hE : r.EpochsBetween (time (δ / α)) t₁ T) : ∃ v, (ρ - 1 / 10 ≤ v ∧ v ≤ ρ) ∧ Soon r α c (v * α) s T := by
  obtain ⟨t₀, h1, h2, hD, -⟩ := hH.drop
  obtain ⟨v, hv, u, u1, u2, h⟩ := run_ends hδ hr h7 c3 hEn hH.lead h1 hD le_rfl (fun u g1 g2 => absurd g1 (not_le.2 g2)) (epochs_earlier h2 hE)
  exact ⟨v, hv, u, h1.trans u1, u2, h⟩

/-- The number of epochs in the size of the start. -/
theorem time_le (hδ : 0 < δ) (hα : 0 < α) (h7 : w.1.n = 7) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) : time (δ / α) ≤ 1008 * epochs δ w.1 := by
  have hd : 0 < δ / α := div_pos hδ hα
  have h := SevenOddEqual.time_le (w := w) hδ hα (by omega) hsp
  rw [h7] at h
  generalize δ / α = d at hd h ⊢
  have h1 : ⌊24 / d⌋₊ ≤ 16 * ⌊3 / 2 / d⌋₊ + 15 := by
    refine Nat.lt_succ_iff.1 ((Nat.floor_lt (div_nonneg (by norm_num) hd.le)).2 ?_)
    have := Nat.lt_floor_add_one (3 / 2 / d)
    push_cast
    rw [show 24 / d = 16 * (3 / 2 / d) by ring]; linarith
  have h2 : ⌊5 / 4 / d⌋₊ ≤ ⌊3 / 2 / d⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hd.le)
  unfold SevenOddEqual.time SevenOddEqual.Nn SevenOddEqual.top at h
  unfold time SevenOddRank.time SevenOddRank.top SevenOddShort.cap
  generalize ⌊24 / d⌋₊ = A at h1 ⊢
  generalize ⌊5 / 4 / d⌋₊ = B at h2 ⊢
  generalize ⌊3 / 2 / d⌋₊ = F at h h1 h2
  generalize epochs δ w.1 = N at h ⊢
  have h3 : 6 + 2 * (24 * (7 * (F + 4) + 1) + 1) ≤ 252 * N := h
  linarith

/-- Seven robots, each colour used twice: at most three colours. -/
theorem three (h7 : w.1.n = 7) (h3 : 3 ≤ (palette w.1.col).card) : (palette w.1.col).card = 3 := by
  obtain ⟨⟨n, m, col, st⟩, hw⟩ := w
  obtain rfl : n = 7 := h7
  refine le_antisymm ?_ h3
  have h1 := Finset.card_eq_sum_card_image col (Finset.univ : Finset (Fin 7))
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.image col) (fun b => (Finset.univ.filter fun i => col i = b).card) 2 fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨j, hj, hc⟩ := hw.2.2 i
    exact Finset.one_lt_card.2 ⟨i, by simp, j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩, hj.symm⟩
  rw [← h1, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  change (Finset.univ.image col).card ≤ 3
  omega

/-- **Item (3): `SevenOddDrain.LooseDrain` for seven robots**, with its hypotheses but `n = 7` for odd `n ≥ 5`, and without the last two (no crowd, and the run stays in the states `LeftDrain`), which are not needed. -/
theorem drain_seven : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 7 → 3 ≤ (palette w.1.col).card →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s t₁ l, Entry r α c s → Held r α c ρ s t₁ l →
    ∀ T, r.EpochsBetween (K * epochs δ w.1) t₁ T → ∃ Y, Soon r α c Y s T :=
  ⟨1008, fun δ hδ w h7 h3 r hr α c ρ s t₁ l hEn hH T hT => by
    obtain ⟨v, -, h⟩ := held_ends hδ hr h7 (three h7 h3) hEn hH (epochs_fewer hT (time_le hδ hEn.framed.1 h7 hEn.size))
    exact ⟨_, h⟩⟩

/-- **From the entry on**: every admitted run of seven robots with three colours is over, or all its robots rest, within a constant times `epochs` after its entry. -/
theorem entry_ends : ∃ K : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), w.1.n = 7 → 3 ≤ (palette w.1.col).card →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s, Entry r α c s → ∀ T, r.EpochsBetween (K * epochs δ w.1) s T → ∃ Y, Soon r α c Y s T := by
  obtain ⟨K, hK⟩ := drain_seven
  refine ⟨93 + K, fun δ hδ w h7 h3 r hr α c s hEn T hT => ?_⟩
  rw [add_mul] at hT
  obtain ⟨u, e1, e2⟩ := epochs_add _ hT
  have l2 := epochs_le e2
  obtain ⟨ρ, hR, -⟩ := SevenOddEnter.row_height hEn.framed.1 hEn.row
  rcases SevenOddEnter.soon_or_held hδ (by omega) (by rw [h7]; decide) (SevenOddSink.two_of_three h3) hr hEn.framed hEn.row hEn.size hR e1 with ⟨t, t1, t2, h⟩ | ⟨t₁, l, t1, t2, hH⟩
  · exact ⟨_, t, t1, t2.trans l2, h⟩
  · exact hK δ hδ w h7 h3 r hr α c ρ s t₁ l hEn hH T (epochs_earlier t2 e2)

end run

end SevenOddReach

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
