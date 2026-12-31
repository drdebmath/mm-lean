module

public import MobilityMatters.Survey.Separation.Async.SevenLossCalls

@[expose] public section

/-!
# Seventh revision for `separation/async`: after two wrong calls the first complete break is clean (`n = 7`; the general step for odd `n`)

Hub task 7344, continues task 7339.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

`SevenLossCalls.two_calls` has an admitted run (`n = 7`, three colours) with two calls to a wrong row, and stops there.  This file follows it on: **no third follower gets
a new target, and the first complete break leads to a clean run, on every schedule.**

`κ` is the number of colours, `H` the height of the leader's last wrong call, `f` the called follower, `k` the rank shown to it.

| source | Lean | status |
|---|---|---|
| ours: the state after the last wrong call, with any number of followers on their way to wrong rows | `SevenAfterCalls.Sunk`, with the constants `Fixed` | DEFINITION; it holds after the second call of `two_calls` (`fixed_two`, `sunk_two`) |
| ours: in this state no view of the leader is good, for any own colour, and there is no homecoming | `Sunk.unseen` | PROVED (odd `n >= 5`) |
| ours: every event keeps the state while no break is complete; no follower gets a new target | `Sunk.look_foll`, `Sunk.look_lead`, `Sunk.evt` | PROVED (odd `n >= 5`) |
| ours: the first complete break is firm, between `2 κ + 2` below the lowest target and `2 κ + 2` below `U` | `Sunk.firm` | PROVED (odd `n >= 5`) |
| ours: it comes within `N + 1` epochs, `H - M + 2 κ + 3 <= N min (δ / α, 1/10)` | `sunk_breaks` | PROVED (odd `n >= 5`) |
| ours: the whole course, up to a run that is clean for ever, within `1 + 4 N` epochs | `sunk_ends`, `After` | PROVED (odd `n >= 5`) |
| ours: this course after the second call of `two_calls`, on every schedule; the break is between `-58/5` and `-48/5` | `calls_end` | PROVED (`n = 7`, three colours, the start and colours of `two_calls`, any least move `δ > 0`) |
| ours: one run from idle robots through both calls, with the break at exactly `-58/5` and the loss `39/10` up to it | `calls_run`, `lost_eq` | PROVED (`n = 7`, three colours, `0 < δ <= 1/100`; the course within `1 + 4 N` epochs, `13 <= N δ`) |
| ours: an upper bound on the rows lost before the first complete break, over all runs with `n = 7` | none | NOT STATED, open (searched only, see below) |
| ours: odd `n`, whether every run separates | none | NOT STATED, open |

The theorems have no open `Prop` as a hypothesis.  Hypotheses of `sunk_ends`: the run is admitted with least move `δ > 0`, `n` is odd and at least `5`, there are two colours, the
robots are in a frame of spacing `α` at time `s`, and the state at `s` is `Sunk` with `Fixed`.  `Fixed` asks that, whoever is left out, two followers of different ranks have
their targets on `H`; that `f` was called to the row of a rank `k` that is not its own; that `U`, which bounds the place of some follower, is at least `13/12` below `H`; and that no
target is more than `2 κ + 2` below `H`.

## Why nothing more is lost

* Followers of different ranks rest on one height `H`.  A sound view, or a signal, needs one height `Ξ` for the rows; two such followers force `Ξ = H`.
* The leader is at the signal point of `f` for the rank `k`, or outside the circle of the signals about `(0, H)`.  So nobody but `f` is called, `f` only to the row it already has as
  its target, and no view is sound.
* So the leader goes out to `1/2`, down to `2 κ + 2` below the follower that is lowest **at that moment**, and back to `2/5`.  If a called follower goes on falling meanwhile, the
  leader goes down once more.  This is why the height of the break depends on the schedule.  It is always below all targets, so no old move spoils the break.
* From the complete break on this is `SevenOver.firm_ends`, `SevenOver.coming_ends` and `clean_keeps`, as in `SevenMoreLoss`.

`SevenMoreLoss.Fell` is the case in which all other followers are on their rows; `Sunk` is the case in which enough of them are level on `H`.  Neither contains the other.

## Does the program fall?

**No run here endangers the program itself.**  `two_calls` refuted two statements about the way (`OnlyFell`, `TotalLoss`); its run ends in order on every schedule.  Whether
every run with odd `n` separates is not decided here, only for runs that come to a state `Sunk`.

## The search that came first

Literal rules of the program for `n = 7` (images modulo a prime of 61 bits, with a check in floating point), about 9 CPU-minutes.
* From the state after the second call (**planted** in the search; idle robots reach it by `two_calls`), all schedules with the script's stops: 7381 states, not cut.  No target of a
  follower changes; every first complete break is clean, at heights from `-58/5` to `-48/5`.
* A third follower that loses rows: searched from **planted** dropped rows with old targets of rule W, best states first.  22 starts with three colours and ranks `1`, `2` beside the
  middle, 12000 states each, **all cut**; about 90 more starts with 2500 states each, all cut.  Never more than two followers lost rows, never more than `39/10` rows.  Called followers
  that are stopped half-way were not in this search.  **This is evidence for a bound, not a proof of one.**
* Controls: the search finds the run of `two_calls` itself; the known loss of two rows (**planted** start) is found, 35974 states, not cut; the homecoming of task 7160 (`n = 6`, **idle**
  starts, with the program of task 7311) is found 23550 times.

The proofs do not use the search.

## What is left (a flat list)

1. An upper bound on the rows lost before the first complete break for `n = 7`, over all admitted runs.  Two followers and `39/10` rows are the most that was seen.
2. Whether every run with `n = 7` that has a wrong call comes to `Fell` or `Sunk`.
3. Called followers that are stopped half-way: whether they allow a third loss.
4. Odd `n >= 9`: runs with several wrong calls.  `sunk_ends` holds there, but no such run was looked at.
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

namespace SevenAfterCalls

open Settle (Cells same_lead lead_one)
open SevenOver (HomeX WaitX homeAt_iff part_fst part_snd unit_event Toward completes_aims epochs_falls Firm firm_step firm_ends coming_ends)
open SevenRow (toward_side break_dest abs_mix side_mix offs_mid)
open SevenRowRest (cells_run Dropped off_follower leader_breaks image_places)
open SevenSideEnds (foll_of onCol_of same_col sig_same ray_sq one_of_sq same_x)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (view_lead)
open SevenColumnHeight (Evt)
open SevenMoreLoss (Out Back view_ray)

/-! ## The state after the last wrong call -/

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i f g : Fin n} {col : Fin n → Fin m} {H M U Z d q P : ℝ} {k : ℕ}
  {D : Fin n → ℝ} {a z p : ℝ × ℝ}

/-- How far the leader goes below the lowest follower: `2 κ + 2`. -/
def drop (col : Fin n → Fin m) : ℝ := 2 * ((palette col).card : ℝ) + 2

/-- **What does not change after the call** of `f` for the rank `k` under the height `H`: `D` are the heights of the followers' targets, `M` the lowest one.
Whoever is left out, two followers of different ranks have their targets on `H`. -/
structure Fixed (col : Fin n → Fin m) (l f : Fin n) (k : ℕ) (H M U : ℝ) (D : Fin n → ℝ) : Prop where
  pair : ∀ g, ∃ a b, (a ≠ l ∧ a ≠ g ∧ D a = H) ∧ (b ≠ l ∧ b ≠ g ∧ D b = H) ∧ rk (palette col) (col a) ≠ rk (palette col) (col b)
  call : f ≠ l ∧ (1 ≤ k ∧ k ≤ (palette col).card) ∧ rk (palette col) (col f) ≠ k ∧ D f = row H k
  low : (∀ g, g ≠ l → M ≤ D g) ∧ ∃ g, g ≠ l ∧ D g = M
  deep : U + 13 / 12 ≤ H ∧ H - M ≤ drop col

/-- **The state after the last wrong call**, places `x` and targets `y`: every follower rests at its height `D` or is on its way down to it, none above `H`; one is not
above `U`; the leader was at the signal point of `f` for the rank `k` under `H`, and is there, on its way out, down, or back to `2/5`. -/
structure Sunk (col : Fin n → Fin m) (l f : Fin n) (k : ℕ) (H M U : ℝ) (D : Fin n → ℝ) (x y : Fin n → ℝ × ℝ) : Prop where
  foll : ∀ g, g ≠ l → (y g).2 = D g ∧ D g ≤ (x g).2 ∧ (x g).2 ≤ H
  some : ∃ g, g ≠ l ∧ (x g).2 ≤ U
  lead : (Out (sig n (palette col).card 0 H (x f).1 k) H (x l) (y l) ∧ (x l).2 = (sig n (palette col).card 0 H (x f).1 k).2) ∨
    (SevenMoreLoss.Sink (M - drop col) H (x l) (y l) ∨ ∃ Z, (M - drop col ≤ Z ∧ Z ≤ U - drop col) ∧ Back Z (x l) (y l)) ∧
      ∃ g, g ≠ l ∧ (x g).2 - drop col ≤ (y l).2

theorem drop_pos (col : Fin n → Fin m) : 2 ≤ drop col := by
  have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  unfold drop; linarith

theorem Sunk.off (h : Sunk col l f k H M U D x y) : (x l).1 ≠ 0 := by
  rcases h.lead with ⟨⟨-, -, h, -⟩, -⟩ | ⟨⟨⟨h, -⟩, -⟩ | ⟨Z, -, -, h, -⟩, -⟩
  · exact left_ne_zero_of_mul h.ne'
  · exact abs_pos.1 (by linarith)
  · exact left_ne_zero_of_mul h.ne'

/-- A follower whose target is on `H` is there. -/
theorem Sunk.level (h : Sunk col l f k H M U D x y) (hg : g ≠ l) (hD : D g = H) : (x g).2 = H := by
  obtain ⟨-, a, b⟩ := h.foll g hg; linarith

/-- Outside `2/5` the leader is lower than `H` and not lower than `M - (2 κ + 2)`. -/
theorem Sunk.far (hF : Fixed col l f k H M U D)
    (h : (SevenMoreLoss.Sink (M - drop col) H (x l) (y l) ∨ ∃ Z, (M - drop col ≤ Z ∧ Z ≤ U - drop col) ∧ Back Z (x l) (y l))) :
    (2 / 5 ≤ |(x l).1| ∧ |(x l).1| ≤ 1 / 2) ∧ M - drop col ≤ (x l).2 ∧ (x l).2 < H := by
  have k0 := drop_pos col
  have := hF.deep.1
  rcases h with ⟨⟨h1, h2⟩, -, h4, h5, h6⟩ | ⟨Z, ⟨z1, z2⟩, ⟨h1, -⟩, -, h4, h5, h6⟩
  · exact ⟨⟨h1.le, h2⟩, h4.trans h5, h6⟩
  · exact ⟨⟨h4.trans h5, h6⟩, by linarith, by linarith⟩

/-- When the leader is at the height of its return and at `2/5`, the break is complete. -/
theorem Sunk.done (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (h1 : (x l).2 ≤ U - drop col) (h2 : |(x l).1| = 2 / 5) : WaitX x (x l).2 := by
  refine ⟨fun b l' hl' => ?_, fun g hg => ?_⟩
  · obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl, offs_mid]; exact ⟨h2, rfl⟩
  · have hg := (inner_ne ho hn hc hl).1 hg
    have := (h.foll g hg).2.1
    have := hF.low.1 g hg
    linarith [hF.deep.1, hF.deep.2]

/-! ## No view of the leader is good -/

/-- Two followers of different ranks at one height, each on `Ξ'` or on its row under `Ξ'`: the height is `Ξ'`. -/
theorem pin {j j' : Fin n} {Ξ : ℝ} (e1 : (x j).2 = H) (e2 : (x j').2 = H) (hr : rk (palette col) (col j) ≠ rk (palette col) (col j'))
    (h1 : (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j) (h2 : (x j').2 = Ξ ∨ (x j').2 = rowOf col Ξ j') : Ξ = H := by
  rcases h1 with h1 | h1
  · linarith
  rcases h2 with h2 | h2
  · linarith
  have h1 : (x j).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := h1
  have h2 : (x j').2 = Ξ - ((rk (palette col) (col j') : ℕ) + 1 / 2) := h2
  exact absurd (by exact_mod_cast (by linarith : (rk (palette col) (col j) : ℝ) = rk (palette col) (col j'))) hr

/-- **After the last call no view of the leader is good**: no homecoming, and no own colour makes the places sound. -/
theorem Sunk.unseen (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) :
    (¬ ∃ H, HomeAt n (Finset.univ.image x) H) ∧
      ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = l then a else col j)) := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  constructor
  · rintro ⟨T, hT⟩
    have hT := (homeAt_iff (image_places x)).1 hT
    obtain ⟨g, g1, g2⟩ := h.some
    obtain ⟨a, -, ⟨a1, -, a2⟩, -⟩ := hF.pair g
    have e1 := hT.1 a (inn a a1)
    have e2 := hT.1 g (inn g g1)
    rw [h.level a1 a2] at e1
    linarith [hF.deep.1]
  · rintro ⟨c, hcK, hS⟩
    obtain ⟨hnear, Ξ, hall, g, hg, s, s0, s1, hray⟩ := view_ray ho hn hc hl h.off (view_lead x l hcK) hS
    rcases h.lead with ⟨⟨⟨h1, h2⟩, -, -, -, -, h7⟩, -⟩ | ⟨h1, -⟩
    · have key : Ξ = H := by
        by_cases hex : ∃ g₀, g₀ ≠ l ∧ x l = sig n (palette col).card 0 Ξ (x g₀).1 (rk (palette col) (col g₀))
        · obtain ⟨g₀, g1, g2⟩ := hex
          obtain ⟨a, b, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hr⟩ := hF.pair g₀
          have one : ∀ j, j ≠ l → j ≠ g₀ → (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j := fun j j1 j2 => by
            rcases hall j j1 with h | h | h
            · exact .inl h
            · exact .inr h
            · exact absurd (same_col hn hc (inn j j1) (inn g₀ g1) (sig_same ho (onCol_of hn hc (inn j j1)) (foll_of (inn j j1))
                (onCol_of hn hc (inn g₀ g1)) (foll_of (inn g₀ g1)) (rk_pos (mem_palette col j)) (rk_le _ _) (rk_pos (mem_palette col g₀)) (rk_le _ _)
                (h.symm.trans g2)).2.1) j2
          exact pin (h.level a1 a3) (h.level b1 b3) hr (one a a1 a2) (one b b1 b2)
        · push Not at hex
          obtain ⟨a, b, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hr⟩ := hF.pair l
          have one : ∀ j, j ≠ l → (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j := fun j j1 => by
            rcases hall j j1 with h | h | h
            · exact .inl h
            · exact .inr h
            · exact absurd h (hex j j1)
          exact pin (h.level a1 a3) (h.level b1 b3) hr (one a a1) (one b b1)
      subst key
      have sq := ray_sq ho (onCol_of hn hc (inn g hg)) (foll_of (inn g hg)) (rk_pos (mem_palette col g)) (rk_le _ _) Ξ s
      rw [← hray] at sq
      have s2 : s ^ 2 ≤ 1 := by nlinarith
      rcases h7 with h7 | h7
      swap
      · nlinarith
      obtain ⟨hfl, ⟨k1, k2⟩, hk, -⟩ := hF.call
      have circ := (SevenRow.sig_circle ho (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl)) k1 k2 Ξ).1
      rw [← h7, sq] at circ
      obtain rfl := one_of_sq s0 circ
      have e1 : onWay 0 Ξ (sig n (palette col).card 0 Ξ (x g).1 (rk (palette col) (col g))) 1 =
          sig n (palette col).card 0 Ξ (x g).1 (rk (palette col) (col g)) := by
        unfold onWay; exact Prod.ext (by simp) (by simp)
      rw [e1] at hray
      obtain ⟨-, e2, e3⟩ := sig_same ho (onCol_of hn hc (inn g hg)) (foll_of (inn g hg)) (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl))
        (rk_pos (mem_palette col g)) (rk_le _ _) k1 k2 (hray.symm.trans h7)
      obtain rfl := same_col hn hc (inn g hg) (inn f hfl) e2
      exact hk e3
    · have := (Sunk.far hF h1).1.1
      linarith

/-! ## One event -/

/-- What is left of the leader's way: `Z` is the height of the break, `P` the height on which it goes out, `d` a bonus for the turns. -/
def gap (d Z P : ℝ) (a : ℝ × ℝ) : ℝ := if a.2 = Z then |a.1| - 2 / 5 else a.2 - Z + 1 / 10 + d + if P ≤ a.2 then 1 / 2 - |a.1| else 0

/-- **A look of the leader** after the last call: out to `1/2`, down, or back to `2/5`.  When all followers rest, its way gets shorter by `d`. -/
theorem Sunk.look_lead (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hd : 0 ≤ d ∧ d ≤ q ∧ d ≤ 1 / 10) (idle : y l = x l) {σ : ℝ} {Q : GridView m} {s z : ℝ × ℝ}
    (hQ : Sight (lower (x l).2 x) col l Q) (hs : GridStep σ n (palette col) Q (x l).1 s) (hT : Toward q (x l) z s) :
    Sunk col l f k H M U D x (Function.update y l z) ∧ ((∀ g, g ≠ l → (x g).2 = D g) →
      gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 z ≤
        max 0 (gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (x l) - d)) := by
  obtain ⟨u1, u2⟩ := h.unseen hF ho hn hc hl
  have hM := leader_breaks ho hW hQ hs hl u1 u2
  have x0 := h.off
  have k2 := drop_pos col
  have hdr : drop col = 2 * ((palette col).card : ℝ) + 2 := rfl
  obtain ⟨dU, dM⟩ := hF.deep
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  obtain ⟨W, ⟨j, hj, e1⟩, hmin, hdest⟩ := break_dest ho hn hc x0 hW hQ hM hl
  have jl := (inner_ne ho hn hc hl).1 hj
  have WM : M ≤ W := by rw [← e1]; exact (hF.low.1 j jl).trans (h.foll j jl).2.1
  have WU : W ≤ U := by obtain ⟨g, g1, g2⟩ := h.some; exact (hmin g (inn g g1)).trans g2
  have Wr : (∀ g, g ≠ l → (x g).2 = D g) → W = M := fun hr => by
    obtain ⟨g, g1, g2⟩ := hF.low.2
    have := hmin g (inn g g1)
    rw [hr g g1, g2] at this
    exact le_antisymm this WM
  have pos : ∀ {z : ℝ × ℝ}, 0 ≤ (x l).1 * z.1 → 0 < |z.1| → 0 < (x l).1 * z.1 := fun h h' =>
    lt_of_le_of_ne h (mul_ne_zero x0 (abs_pos.1 h')).symm
  have ax : 0 < |(x l).1| := abs_pos.2 x0
  set p := sig n (palette col).card 0 H (x f).1 k with hp
  have mk : ((Out p H (x l) z ∧ (x l).2 = p.2) ∨ (SevenMoreLoss.Sink (M - drop col) H (x l) z ∨ ∃ Z, (M - drop col ≤ Z ∧ Z ≤ U - drop col) ∧ Back Z (x l) z) ∧
      ∃ g, g ≠ l ∧ (x g).2 - drop col ≤ z.2) → Sunk col l f k H M U D x (Function.update y l z) := fun hz =>
    ⟨fun g hg => by rw [Function.update_of_ne hg]; exact h.foll g hg, h.some, by rw [Function.update_self]; exact hz⟩
  -- straight down
  have down : 2 / 5 < |(x l).1| ∧ |(x l).1| ≤ 1 / 2 → (x l).2 < H → W - drop col < (x l).2 → s = ((x l).1, W - drop col - (x l).2) →
      Sunk col l f k H M U D x (Function.update y l z) ∧ ((∀ g, g ≠ l → (x g).2 = D g) →
        gap d (M - drop col) p.2 z ≤ max 0 (gap d (M - drop col) p.2 (x l) - d)) := fun a1 a2 a3 a4 => by
    rw [a4] at hT
    obtain ⟨c1, c2, c3, c4⟩ := hT.vert hq a3.le
    refine ⟨mk (.inr ⟨.inl ⟨a1, c1, by linarith, c3, a2⟩, j, jl, by rw [e1]; exact c2⟩), fun hr => le_max_of_le_right ?_⟩
    rw [Wr hr] at c2 c4 a3
    unfold gap
    rw [ite_eq_right a3.ne', c1]
    split_ifs with b1 b2 b3 b3 <;> rcases le_max_iff.1 c4 with c4 | c4 <;>
      first
      | linarith [a1.1, a1.2, hd.1, hd.2.1, hd.2.2]
      | exact absurd (le_antisymm (by linarith) c2) b1
  -- back to `2/5`
  have back : 2 / 5 ≤ |(x l).1| ∧ |(x l).1| ≤ 1 / 2 → (x l).2 = W - drop col → (∃ T, 0 ≤ (x l).1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) →
      Sunk col l f k H M U D x (Function.update y l z) ∧ ((∀ g, g ≠ l → (x g).2 = D g) →
        gap d (M - drop col) p.2 z ≤ max 0 (gap d (M - drop col) p.2 (x l) - d)) := fun a1 a2 a3 => by
    obtain ⟨T, t1, t2, rfl⟩ := a3
    obtain ⟨c1, c2, -, c3⟩ := toward_side hq hT t1 t2
    obtain ⟨c3, c4, c5⟩ := c3 a1.1
    refine ⟨mk (.inr ⟨.inr ⟨W - drop col, ⟨by linarith, by linarith⟩, ⟨a2, c1.trans a2⟩, pos c2 (by linarith), c3, c4, a1.2⟩, j, jl,
      by rw [e1, c1, a2]⟩), fun hr => ?_⟩
    rw [Wr hr] at a2
    unfold gap
    rw [ite_eq_left a2, ite_eq_left (c1.trans a2)]
    exact c5.trans (max_le_max le_rfl (by linarith [hd.2.1]))
  rcases h.lead with ⟨⟨⟨h1, h2⟩, -, h4, h5, h6, h7⟩, h8⟩ | ⟨h1, g₁, g1, g2⟩
  · have hne : (x l).2 ≠ M - drop col := by intro h; linarith
    rcases hdest with ⟨d1, -, T, t1, t2, rfl⟩ | ⟨d1, -⟩ | ⟨d1, d2, d3⟩
    · obtain ⟨c1, c2, c3, -⟩ := toward_side hq hT t1 t2
      obtain ⟨c3, c4, c5⟩ := c3 (by linarith)
      refine ⟨mk (.inl ⟨⟨⟨h1, h2⟩, c1, pos c2 (by linarith), c3, c4, h7⟩, h8⟩), fun _ => le_max_of_le_right ?_⟩
      unfold gap
      rw [ite_eq_right hne, c1, ite_eq_right hne, ite_eq_left h8.ge, ite_eq_left h8.ge]
      rcases le_max_iff.1 c5 with c5 | c5 <;> linarith [hd.2.1, hd.2.2]
    · linarith
    · have far : 2 / 5 < |(x l).1| := by
        refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (Ne.symm d1)
        obtain ⟨w, ⟨⟨p', hp', hpf, hpw⟩, hm'⟩, hA⟩ := hM
        unfold BreakAt at hA
        rw [offs_mid] at hA
        rcases hA with ⟨hA, -⟩ | ⟨-, ⟨-, hA⟩ | ⟨-, ⟨-, hA⟩ | ⟨hA, hA'⟩⟩⟩
        · exact d1 hA
        · have hA := congrArg Prod.snd hA
          rw [d3] at hA
          have hA : W - 2 * ((palette col).card : ℝ) - 2 - (x l).2 = 0 := hA
          linarith
        · have hA := congrArg Prod.fst hA
          rw [d3] at hA
          have hA : (x l).1 = 0 + outward σ 0 (x l).1 / 2 := hA
          unfold outward at hA
          rw [ite_eq_left rfl, ite_eq_right x0] at hA
          rcases lt_or_gt_of_ne x0 with hx | hx
          · rw [Real.sign_of_neg hx] at hA
            rw [abs_of_neg hx] at hlt; linarith
          · rw [Real.sign_of_pos hx] at hA
            rw [abs_of_pos hx] at hlt; linarith
        · rw [d3] at hA'
          have hA' : W - 2 * ((palette col).card : ℝ) - 2 - (x l).2 = w - 2 * ((palette col).card : ℝ) - 2 := congrArg Prod.snd hA'
          exact hA ⟨hlt, by linarith⟩
      exact down ⟨far, h5.trans h6⟩ h2 (by linarith) (by rw [d3, hdr]; exact Prod.ext rfl (by simp only; ring))
  · obtain ⟨⟨f1, f2⟩, f3, f4⟩ := Sunk.far hF h1
    rw [idle] at g2
    have g3 := hmin g₁ (inn g₁ g1)
    have f1' : 2 / 5 < |(x l).1| := by
      refine lt_of_le_of_ne f1 fun he => ?_
      rcases h1 with ⟨⟨h1, -⟩, -⟩ | ⟨Z, ⟨-, z2⟩, ⟨h1, -⟩, -⟩
      · linarith
      · exact hW ⟨_, h.done hF ho hn hc hl (by rw [h1]; exact z2) he.symm⟩
    rcases hdest with ⟨d1, -⟩ | ⟨d1, d2⟩ | ⟨-, d2, d3⟩
    · linarith
    · exact back ⟨f1, f2⟩ (le_antisymm (by linarith) (by linarith)) d2
    · exact down ⟨f1', f2⟩ f4 (by linarith) (by rw [d3, hdr]; exact Prod.ext rfl (by simp only; ring))

/-- **A look of a follower** after the last call: it stays where it is.  Nobody else is called, and `f` is already on the row of rank `k`. -/
theorem Sunk.look_foll (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hi : i ≠ l) (idle : y i = x i) {σ : ℝ} {Q : GridView m} {s z : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) z s) : z.2 = (x i).2 := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  have stay : s = ((x i).1, 0) → z.2 = (x i).2 := fun hs => by
    subst hs
    obtain ⟨-, c2, c3, -⟩ := Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact le_antisymm c3 c2
  rcases off_follower ho hn hc (fun l' hl' => by rw [lead_one hn hc hl' hl]; exact h.off) hW hQ hs (inn i hi) with
    hs | ⟨Ξ, k', k1, k2, hs, k3, k4, k5⟩
  · exact stay hs
  have hsig := k4 l hl
  obtain ⟨a, b, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, hr⟩ := hF.pair i
  obtain rfl : Ξ = H := pin (h.level a1 a3) (h.level b1 b3) hr (k5 a a2 (inn a a1)) (k5 b b2 (inn b b1))
  obtain ⟨o1, o2, -⟩ := SevenRow.sig_circle ho (onCol_of hn hc (inn i hi)) (foll_of (inn i hi)) k1 k2 Ξ
  rw [← hsig] at o1 o2
  have near : |(x l).1| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((x l).2 - Ξ)]) (by norm_num)
  rcases h.lead with ⟨⟨-, -, -, -, -, h7⟩, -⟩ | ⟨h1, -⟩
  · rcases h7 with h7 | h7
    swap
    · linarith
    obtain ⟨hfl, ⟨m1, m2⟩, -, hD⟩ := hF.call
    obtain ⟨-, e2, e3⟩ := sig_same ho (onCol_of hn hc (inn i hi)) (foll_of (inn i hi)) (onCol_of hn hc (inn f hfl)) (foll_of (inn f hfl))
      k1 k2 m1 m2 (hsig.symm.trans h7)
    obtain rfl := same_col hn hc (inn i hi) (inn f hfl) e2
    refine stay ?_
    have := (h.foll i hi).1
    rw [idle, hD, ← e3] at this
    rw [hs, this, sub_self]
  · have := (Sunk.far hF h1).1.1
    linarith

/-- Moving on outwards. -/
theorem out_moves (hp : p.1 ^ 2 + (p.2 - H) ^ 2 = 1 / 9) (hZ : Z < p.2) (h : Out p H a z) (h8 : a.2 = p.2) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    (Out p H (partWay a z β) z ∧ (partWay a z β).2 = p.2) ∧ gap d Z p.2 (partWay a z β) ≤ gap d Z p.2 a := by
  set t := partWay a z β with ht
  have e1 : t.1 = a.1 + β * (z.1 - a.1) := part_fst a z β
  have e2 : t.2 = a.2 + β * (z.2 - a.2) := part_snd a z β
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨c2, c3⟩ := side_mix h4.le b0 b1
  have c1 := abs_mix h4.le b0 b1
  rw [← e1] at c1 c2 c3
  have a0 : 0 < |a.1| := abs_pos.2 (left_ne_zero_of_mul h4.ne')
  have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
  have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
  rw [h3, sub_self, mul_zero, add_zero] at e2
  have k1 : |a.1| ≤ |t.1| := by linarith
  refine ⟨⟨⟨by rw [e2]; exact ⟨h1, h2⟩, by rw [e2]; exact h3,
    lt_of_le_of_ne c2 (mul_ne_zero (abs_pos.1 (a0.trans_le k1)) (right_ne_zero_of_mul h4.ne')).symm, by linarith, h6, ?_⟩, e2.trans h8⟩, ?_⟩
  · rcases k1.lt_or_eq with hlt | heq
    · have hsq := sq_lt_sq.2 hlt
      refine .inr ?_
      rw [e2]
      rcases h7 with rfl | h7 <;> linarith
    · have ta : t = a := by
        refine Prod.ext ?_ e2
        rcases abs_eq_abs.1 heq with h | h
        · exact h.symm
        · exfalso
          have : a.1 * t.1 = -(a.1 * a.1) := by rw [show t.1 = -a.1 by linarith]; ring
          have := mul_self_pos.2 (abs_pos.1 a0)
          linarith
      rw [ta]; exact h7
  · unfold gap
    have hne : a.2 ≠ Z := by intro h; linarith
    rw [e2, ite_eq_right hne, ite_eq_right hne, ite_eq_left h8.ge, ite_eq_left h8.ge]
    linarith

/-- Moving on, down or back. -/
theorem far_moves (hP : U - drop col < p.2) (hd : 0 ≤ d)
    (h : SevenMoreLoss.Sink (M - drop col) H a z ∨ ∃ Z, (M - drop col ≤ Z ∧ Z ≤ U - drop col) ∧ Back Z a z) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    (SevenMoreLoss.Sink (M - drop col) H (partWay a z β) z ∨ ∃ Z, (M - drop col ≤ Z ∧ Z ≤ U - drop col) ∧ Back Z (partWay a z β) z) ∧
      gap d (M - drop col) p.2 (partWay a z β) ≤ gap d (M - drop col) p.2 a := by
  set t := partWay a z β with ht
  have e1 : t.1 = a.1 + β * (z.1 - a.1) := part_fst a z β
  have e2 : t.2 = a.2 + β * (z.2 - a.2) := part_snd a z β
  rcases h with ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ | ⟨Z, hZ, ⟨h1, h2⟩, h3, h4, h5, h6⟩
  · rw [h3, sub_self, mul_zero, add_zero] at e1
    have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
    have k1 : t.2 ≤ a.2 := by linarith
    have k2 : z.2 ≤ t.2 := by linarith
    refine ⟨.inl ⟨by rw [e1]; exact ⟨h1, h2⟩, by rw [e1]; exact h3, h4, k2, by linarith⟩, ?_⟩
    unfold gap
    rw [e1]
    split_ifs with c1 c2 c3 c4 <;> first | linarith | exact absurd (le_antisymm (by linarith) (h4.trans k2)) c1
  · obtain ⟨c2, c3⟩ := side_mix h3.le b0 b1
    have c1 := abs_mix h3.le b0 b1
    rw [← e1] at c1 c2 c3
    have p1 := mul_nonneg b0 (sub_nonneg.2 h5)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h5)
    rw [h1, h2, sub_self, mul_zero, add_zero] at e2
    have t0 : 0 < |t.1| := by linarith
    refine ⟨.inr ⟨Z, hZ, ⟨e2, h2⟩, lt_of_le_of_ne c2 (mul_ne_zero (abs_pos.1 t0) (right_ne_zero_of_mul h3.ne')).symm, h4, by linarith,
      by linarith⟩, ?_⟩
    unfold gap
    rw [e2, h1, ite_eq_right (by linarith [hZ.2] : ¬ p.2 ≤ Z)]
    split_ifs <;> linarith

/-- The signal point is higher than every place where the leader turns back. -/
theorem Fixed.high (hF : Fixed col l f k H M U D) (hp : p.1 ^ 2 + (p.2 - H) ^ 2 = 1 / 9) : U - drop col < p.2 ∧ M - drop col < p.2 := by
  have : -(1 / 3) ≤ p.2 - H := (abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.1]) (by norm_num : (0 : ℝ) ≤ 1 / 3))).1
  have k2 := drop_pos col
  obtain ⟨a, -, ⟨a1, -, a2⟩, -⟩ := hF.pair l
  have := hF.low.1 a a1
  constructor <;> linarith [hF.deep.1]

theorem Sunk.gap_nonneg (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D)
    (hp : (sig n (palette col).card 0 H (x f).1 k).1 ^ 2 + ((sig n (palette col).card 0 H (x f).1 k).2 - H) ^ 2 = 1 / 9) (hd : 0 ≤ d) (P : ℝ) :
    0 ≤ gap d (M - drop col) P (x l) := by
  obtain ⟨-, hM⟩ := hF.high hp
  unfold gap
  rcases h.lead with ⟨⟨-, -, -, h5, h6, -⟩, h8⟩ | ⟨h1, -⟩
  · rw [ite_eq_right (by intro h; linarith)]; split_ifs <;> linarith
  · obtain ⟨⟨f1, f2⟩, f3, -⟩ := Sunk.far hF h1
    split_ifs <;> linarith

/-- **One event keeps the state** as long as the break is not complete: no target of a follower changes, and the leader never comes back.  When all followers rest,
the leader's way gets no longer. -/
theorem Sunk.evt (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e)
    (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q) (hd : 0 ≤ d ∧ d ≤ q ∧ d ≤ 1 / 10) (hE : Evt col q x y x' y') :
    Sunk col l f k H M U D x' y' ∧ (∀ g, g ≠ l → (x' g).2 ≤ (x g).2) ∧ ((∀ g, g ≠ l → (x g).2 = D g) →
      gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (x' l) ≤ gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (x l) ∧
      gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (y' l) ≤ gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (y l)) := by
  obtain ⟨hfl, ⟨k1, k2⟩, -, -⟩ := hF.call
  have hf : Inner n (x f).1 := (inner_ne ho hn hc hl).2 hfl
  have hp := (SevenRow.sig_circle ho (onCol_of hn hc hf) (foll_of hf) k1 k2 H).1
  obtain ⟨hP, hM⟩ := hF.high hp
  have moved : (∀ g, ∃ γ, 0 ≤ γ ∧ γ ≤ 1 ∧ x' g = partWay (x g) (y g) γ) → y' = y → Sunk col l f k H M U D x' y' ∧
      (∀ g, g ≠ l → (x' g).2 ≤ (x g).2) ∧ ((∀ g, g ≠ l → (x g).2 = D g) →
      gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (x' l) ≤ gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (x l) ∧
      gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (y' l) ≤ gap d (M - drop col) (sig n (palette col).card 0 H (x f).1 k).2 (y l)) :=
      fun hm hy => by
    subst hy
    have fo : ∀ g, g ≠ l → D g ≤ (x' g).2 ∧ (x' g).2 ≤ (x g).2 := fun g hg => by
      obtain ⟨γ, c0, c1, hγ⟩ := hm g
      obtain ⟨r1, r2, r3⟩ := h.foll g hg
      have p1 := mul_nonneg c0 (sub_nonneg.2 r2)
      have p2 := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 r2)
      rw [hγ, part_snd, r1]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨β, b0, b1, hb⟩ := hm l
    have F := fun g hg => (⟨(h.foll g hg).1, (fo g hg).1, (fo g hg).2.trans (h.foll g hg).2.2⟩ : (y' g).2 = D g ∧ D g ≤ (x' g).2 ∧ (x' g).2 ≤ H)
    obtain ⟨g₁, g1, g2⟩ := h.some
    have S : ∃ g, g ≠ l ∧ (x' g).2 ≤ U := ⟨g₁, g1, (fo g₁ g1).2.trans g2⟩
    have ex := same_x hn hc hc' hf
    rcases h.lead with ⟨h1, h2⟩ | ⟨h1, g, g1, g2⟩
    · obtain ⟨w1, w2⟩ := out_moves (d := d) hp hM h1 h2 b0 b1
      rw [← hb] at w1 w2
      exact ⟨⟨F, S, .inl (by rw [ex]; exact w1)⟩, fun g hg => (fo g hg).2, fun _ => ⟨w2, le_rfl⟩⟩
    · obtain ⟨w1, w2⟩ := far_moves (d := d) hP hd.1 h1 b0 b1
      rw [← hb] at w1 w2
      exact ⟨⟨F, S, .inr ⟨w1, g, g1, by linarith [(fo g g1).2]⟩⟩, fun g hg => (fo g hg).2, fun _ => ⟨w2, le_rfl⟩⟩
  have self : ∀ g, x g = partWay (x g) (y g) 0 := fun g => by unfold partWay; exact Prod.ext (by simp) (by simp)
  rcases hE with ⟨rfl, hy⟩ | ⟨i, β, b0, b1, hi, hne, hy⟩ | ⟨i, rfl, idle, hne, Q, σ, s, hQ, hs, hT⟩
  · exact moved (fun g => ⟨0, le_rfl, zero_le_one, self g⟩) hy
  · refine moved (fun g => ?_) hy
    by_cases hg : g = i
    · subst hg; exact ⟨β, b0, b1, hi⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hne g hg]; exact self g⟩
  · by_cases hil : i = l
    · subst hil
      obtain ⟨w1, w2⟩ := h.look_lead hF ho hn hc hl hW hq hd idle hQ hs hT
      have ey : y' = Function.update y i (y' i) := funext fun g => by
        by_cases hg : g = i
        · rw [hg, Function.update_self]
        · rw [Function.update_of_ne hg, hne g hg]
      rw [ey]
      refine ⟨w1, fun _ _ => le_rfl, fun hr => ⟨le_rfl, ?_⟩⟩
      have n0 := h.gap_nonneg (d := d) hF hp hd.1 (sig n (palette col).card 0 H (x' f).1 k).2
      rw [Function.update_self, idle]
      exact (w2 hr).trans (max_le n0 (by linarith [hd.1]))
    · have hz := h.look_foll hF ho hn hc hl hW hq hil idle hQ hs hT
      have el : y' l = y l := hne l (Ne.symm hil)
      refine ⟨⟨fun g hg => ?_, h.some, by rw [el]; exact h.lead⟩, fun _ _ => le_rfl, fun _ => ⟨le_rfl, by rw [el]⟩⟩
      by_cases hgi : g = i
      · subst hgi
        rw [hz, ← idle]; exact ⟨(h.foll g hg).1, by rw [idle]; exact (h.foll g hg).2⟩
      · rw [hne g hgi]; exact h.foll g hg

/-! ## The complete break -/

/-- **When the break is complete, it is firm**, and its height is between `2 κ + 2` below `M` and `2 κ + 2` below `U`. -/
theorem Sunk.firm (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    {T : ℝ} (hW : WaitX x T) : (M - drop col ≤ T ∧ T ≤ U - drop col) ∧ Settled x y ∧ Firm x y T := by
  have inn : ∀ g, g ≠ l → Inner n (x g).1 := fun g h => (inner_ne ho hn hc hl).2 h
  obtain ⟨a1, a2⟩ := hW.1 0 l hl
  rw [offs_mid] at a1
  obtain ⟨dU, dM⟩ := hF.deep
  have k2 := drop_pos col
  rcases h.lead with ⟨⟨⟨h1, -⟩, -⟩, -⟩ | ⟨⟨⟨h1, -⟩, -⟩ | ⟨Z, ⟨z1, z2⟩, ⟨h1, h1'⟩, h2, h3, h4, -⟩, -⟩
  · obtain ⟨g, g1, g2⟩ := h.some
    have := hW.2 g (inn g g1)
    linarith
  · linarith
  have eT : T = Z := by rw [← a2, h1]
  subst eT
  have e1 : (y l).1 = (x l).1 := by
    rcases abs_eq_abs.1 (le_antisymm h4 (by linarith)) with h | h
    · exact h
    · rw [h] at h2; nlinarith [mul_self_nonneg (x l).1]
  have only : ∀ b l', Leads x b l' → b = 0 ∧ l' = l := fun b l' hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one hn hc hl' hl⟩
  have low : ∀ g, g ≠ l → T ≤ (x g).2 ∧ T ≤ (y g).2 := fun g hg => by
    obtain ⟨r1, r2, -⟩ := h.foll g hg
    have := hF.low.1 g hg
    rw [r1]; constructor <;> linarith
  refine ⟨⟨z1, z2⟩, fun b l' hl' => ?_, ⟨fun b l' hl' => ?_, ⟨0, l, hl, h1⟩, fun g hg => ?_⟩⟩
  · obtain ⟨rfl, rfl⟩ := only b l' hl'
    refine ⟨⟨by rw [offs_mid]; exact a1, by rw [offs_mid, e1]; exact a1⟩, fun g hg => ?_⟩
    obtain ⟨c1, c2⟩ := low g ((inner_ne ho hn hc hl).1 hg)
    constructor <;> linarith
  · obtain ⟨rfl, rfl⟩ := only b l' hl'
    exact ⟨by rw [offs_mid]; exact a1, e1, h1'.ge, by rw [h1, h1']⟩
  · obtain ⟨c1, c2⟩ := low g ((inner_ne ho hn hc hl).1 hg)
    exact ⟨⟨by linarith, by linarith⟩, fun h => by linarith⟩

/-- When nothing is left of the leader's way, the break is complete. -/
theorem Sunk.over (h : Sunk col l f k H M U D x y) (hF : Fixed col l f k H M U D) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l)
    (hP : M - drop col < (sig n (palette col).card 0 H (x f).1 k).2) (hd : 0 ≤ d) {P : ℝ} (h0 : gap d (M - drop col) P (x l) ≤ 0) :
    ∃ T, WaitX x T := by
  unfold gap at h0
  rcases h.lead with ⟨⟨-, -, -, h5, h6, -⟩, h8⟩ | ⟨h1, -⟩
  · rw [ite_eq_right (by intro h; linarith)] at h0
    split_ifs at h0 <;> linarith
  · obtain ⟨⟨f1, f2⟩, f3, -⟩ := Sunk.far hF h1
    split_ifs at h0 with c1 c2
    · have MU : M ≤ U := by obtain ⟨g, g1, g2⟩ := h.some; exact ((hF.low.1 g g1).trans (h.foll g g1).2.1).trans g2
      exact ⟨_, h.done hF ho hn hc hl (by linarith) (by linarith)⟩
    · linarith
    · linarith

end grid

/-! ## Runs -/

section runs

variable {δ α c : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {H M U : ℝ} {l f : Fin w.1.n} {k s T N : ℕ} {D : Fin w.1.n → ℝ}

/-- **The whole course after the last wrong call**: up to the time `t` of the first complete break the state is `Sunk`, so no follower gets a new target; the break is
complete at the height `h`, and no pending move spoils it; it is firm up to `t₁`, when all followers are `1/10` lower on one row; from `t₂` on the run is clean. -/
structure After (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f : Fin w.1.n) (k : ℕ) (H M U : ℝ) (D : Fin w.1.n → ℝ) (s t t₁ t₂ : ℕ) (h : ℝ) :
    Prop where
  order : s ≤ t ∧ t ≤ t₁ ∧ t₁ ≤ t₂
  sunk : ∀ u, s ≤ u → u ≤ t → Sunk w.1.col l f k H M U D (placesAt r α c u) (aimsAt r α c u)
  first : ∀ u, s ≤ u → u < t → ¬ ∃ h, WaitX (placesAt r α c u) h
  wait : WaitX (placesAt r α c t) h
  range : M - drop w.1.col ≤ h ∧ h ≤ U - drop w.1.col
  ended : Over r α c t
  firm : ∀ u, t ≤ u → u ≤ t₁ → Firm (placesAt r α c u) (aimsAt r α c u) h
  home : HomeX (placesAt r α c t₁) (h - 1 / 10)
  clean : ∀ u, t₂ ≤ u → Clean α c (r.posAt u) (aimAt r u) w.1.col

/-- **The state lasts until the first complete break**, in every admitted run. -/
theorem sunk_keeps (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hF : Fixed w.1.col l f k H M U D)
    (hS : Sunk w.1.col l f k H M U D (placesAt r α c s) (aimsAt r α c s)) :
    ∀ t, s ≤ t → (∀ u, s ≤ u → u < t → ¬ ∃ h, WaitX (placesAt r α c u) h) →
      Sunk w.1.col l f k H M U D (placesAt r α c t) (aimsAt r α c t) := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hq := (div_pos hδ hFr.1).le
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hS
  | succ t ht ih =>
    intro hno
    have h := ih fun u h1 h2 => hno u h1 (h2.trans (Nat.lt_succ_self t))
    exact (h.evt (d := 0) hF ho hn (hc t ht) (hc (t + 1) (ht.trans (Nat.le_succ t))) (same_lead hn (hc s le_rfl) (hc t ht) hl)
      (hno t ht (Nat.lt_succ_self t)) hq ⟨le_rfl, hq, by norm_num⟩ (unit_event hδ hr hn h2 (fr t ht)).2.1).1

/-- **The break is complete in time**: within `N + 1` epochs, `H - M + 2 κ + 3 ≤ N min (δ / α, 1 / 10)`. -/
theorem sunk_breaks (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hF : Fixed w.1.col l f k H M U D)
    (hS : Sunk w.1.col l f k H M U D (placesAt r α c s) (aimsAt r α c s))
    (hN : H - M + drop w.1.col + 1 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ ∃ h, WaitX (placesAt r α c t) h := by
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hq := div_pos hδ hFr.1
  have sT := epochs_le hT
  obtain ⟨T₁, b1, b2⟩ := epochs_add 1 hT
  have s1 := epochs_le b1
  have sT1 := epochs_le b2
  by_contra hno
  push Not at hno
  have no : ∀ t, s ≤ t → t ≤ T → ¬ ∃ h, WaitX (placesAt r α c t) h := fun t h1 h2 ⟨h, h3⟩ => hno t h1 h2 h h3
  have key : ∀ t, s ≤ t → t ≤ T → Sunk w.1.col l f k H M U D (placesAt r α c t) (aimsAt r α c t) := fun t h1 h3 =>
    sunk_keeps hδ hr ho hn h2 hFr hl hF hS t h1 fun u h4 h5 => no u h4 (h5.le.trans h3)
  have hL : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  set d := min (δ / α) (1 / 10) with hd'
  have hd : 0 ≤ d ∧ d ≤ δ / α ∧ d ≤ 1 / 10 := ⟨le_min hq.le (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have ev := fun t (h1 : s ≤ t) (h4 : t ≤ T) => (key t h1 h4).evt hF ho hn (hc t h1) (hc (t + 1) (h1.trans (Nat.le_succ t))) (hL t h1) (no t h1 h4)
    hq.le hd (unit_event hδ hr hn h2 (fr t h1)).2.1
  -- after one epoch all followers rest at their last heights
  have rest1 : ∀ g, g ≠ l → (placesAt r α c T₁ g).2 = D g := fun g hg => by
    have fall := epochs_falls (r := r) (i := g) (d := (placesAt r α c s g).2 - D g) (sub_nonneg.2 (hS.foll g hg).2.1)
      (X := fun t => (placesAt r α c t g).2 - D g) (Y := fun _ => 0) 1 b1
      (fun t h1 h4 => ⟨le_rfl, le_max_of_le_left (sub_le_sub_right ((ev t h1 (h4.le.trans sT1)).2.1 g hg) _)⟩)
      (fun t h1 h4 => ⟨fun _ => le_max_left _ _, fun hk => by
        show (placesAt r α c (t + 1) g).2 - D g = 0
        rw [completes_aims (α := α) (c := c) hk, ((key t h1 (h4.le.trans sT1)).foll g hg).1, sub_self]⟩)
    have a := (key T₁ s1 sT1).foll g hg
    have b := (le_max_left _ _).trans fall
    have n0 : 0 ≤ (placesAt r α c s g).2 - D g := sub_nonneg.2 (hS.foll g hg).2.1
    rw [max_eq_left n0, Nat.cast_one, one_mul, sub_self, max_self] at b
    linarith [a.2.1]
  have rest : ∀ t, T₁ ≤ t → t ≤ T → ∀ g, g ≠ l → (placesAt r α c t g).2 = D g := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rest1
    | succ t ht ih =>
      intro hT' g hg
      have a := (ev t (s1.trans ht) (by omega)).2.1 g hg
      rw [ih (by omega) g hg] at a
      exact le_antisymm a ((key (t + 1) (by omega) hT').foll g hg).2.1
  obtain ⟨hfl, ⟨k1, k2⟩, -, -⟩ := hF.call
  have hf : ∀ t, s ≤ t → Inner w.1.n (placesAt r α c t f).1 := fun t ht => (inner_ne ho hn (hc t ht) (hL t ht)).2 hfl
  set P := (sig w.1.n (palette w.1.col).card 0 H (placesAt r α c s f).1 k).2 with hP
  have eP : ∀ t, s ≤ t → (sig w.1.n (palette w.1.col).card 0 H (placesAt r α c t f).1 k).2 = P := fun t ht => by
    rw [same_x hn (hc s le_rfl) (hc t ht) (hf s le_rfl)]
  have hp := (SevenRow.sig_circle ho (onCol_of hn (hc s le_rfl) (hf s le_rfl)) (foll_of (hf s le_rfl)) k1 k2 H).1
  obtain ⟨-, hMP⟩ := hF.high hp
  have PH : P < H := (SevenRow.sig_circle ho (onCol_of hn (hc s le_rfl) (hf s le_rfl)) (foll_of (hf s le_rfl)) k1 k2 H).2.1
  set Z := M - drop w.1.col with hZ
  have fall := epochs_falls (r := r) (i := l) hd.1 (X := fun t => gap d Z P (placesAt r α c t l)) (Y := fun t => gap d Z P (aimsAt r α c t l)) N b2
    (fun t h1 h4 => by
      obtain ⟨a1, a2⟩ := (ev t (s1.trans h1) h4.le).2.2 (rest t h1 h4.le)
      rw [eP t (s1.trans h1)] at a1 a2
      exact ⟨a2, a1.trans (le_max_left _ _)⟩)
    (fun t h1 h4 => ⟨fun hk' => by
      have st := s1.trans h1
      obtain ⟨-, idle, -, Q, σ, s', hQ, hs, hz⟩ := (unit_event hδ hr hn h2 (fr t st)).2.2 l hk'
      have := ((key t st h4.le).look_lead hF ho hn (hc t st) (hL t st) (no t st h4.le) hq.le hd idle hQ hs hz).2 (rest t h1 h4.le)
      rwa [eP t st] at this,
      fun hk' => by
        show gap d Z P (placesAt r α c (t + 1) l) = gap d Z P (aimsAt r α c t l)
        rw [completes_aims (α := α) (c := c) hk']⟩)
  have k0 := drop_pos w.1.col
  have MH : M ≤ H := by
    obtain ⟨a, -, ⟨a1, -, a2⟩, -⟩ := hF.pair l
    rw [← a2]; exact hF.low.1 a a1
  have big : max (gap d Z P (placesAt r α c T₁ l)) (gap d Z P (aimsAt r α c T₁ l)) ≤ H - Z + 7 / 10 := by
    have g1 : ∀ a : ℝ × ℝ, a.2 ≤ H → |a.1| ≤ 1 / 2 → gap d Z P a ≤ H - Z + 7 / 10 := fun a a1 a2 => by
      have := abs_nonneg a.1
      unfold gap; split_ifs <;> linarith [hd.2.2]
    rcases (key T₁ s1 sT1).lead with ⟨⟨⟨-, h2⟩, h3, -, h5, h6, -⟩, -⟩ | ⟨h1, -⟩
    · exact max_le (g1 _ h2.le (h5.trans h6)) (g1 _ (h3.trans_lt h2).le h6)
    · obtain ⟨⟨-, f2⟩, -, f4⟩ := Sunk.far hF h1
      refine max_le (g1 _ f4.le f2) ?_
      rcases h1 with ⟨-, h3, -, h5, h6⟩ | ⟨Z', ⟨-, z2⟩, ⟨-, h1'⟩, -, -, h5, h6⟩
      · exact g1 _ (h5.trans h6.le) (by rw [h3]; exact f2)
      · exact g1 _ (by rw [h1']; linarith [hF.deep.1]) (h5.trans h6)
  have h0 : gap d Z P (placesAt r α c T l) ≤ 0 :=
    (le_max_left _ _).trans (fall.trans (max_le le_rfl (by linarith [big])))
  exact no T sT le_rfl ((key T sT le_rfl).over hF ho hn (hc T sT) (hL T sT) (by rw [eP T sT]; exact hMP) hd.1 h0)

/-- **After the last wrong call nothing more is lost, and the start ends in order**: in every admitted run from a state `Sunk`, for odd `n`, within `1 + 4 N` epochs,
the whole course is `After`. -/
theorem sunk_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (placesAt r α c s) 0 l) (hF : Fixed w.1.col l f k H M U D)
    (hS : Sunk w.1.col l f k H M U D (placesAt r α c s) (aimsAt r α c s))
    (hN : H - M + drop w.1.col + 1 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween ((1 + N) + ((N + N) + N)) s T) :
    ∃ t t₁ t₂ h, t₂ ≤ T ∧ After r α c l f k H M U D s t t₁ t₂ h := by
  obtain ⟨T₁, b1, hT⟩ := epochs_add (1 + N) hT
  obtain ⟨T₂, b2, b3⟩ := epochs_add (N + N) hT
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := cells_run hδ hr hn h2 hFr
  have hex := sunk_breaks hδ hr ho hn h2 hFr hl hF hS hN b1
  have hex' : ∃ t, s ≤ t ∧ ∃ h, WaitX (placesAt r α c t) h := by obtain ⟨t, a, -, b⟩ := hex; exact ⟨t, a, b⟩
  obtain ⟨st, Z, hW⟩ := Nat.find_spec hex'
  have hmin : ∀ u, s ≤ u → u < Nat.find hex' → ¬ ∃ h, WaitX (placesAt r α c u) h := fun u h1 h3 h4 => Nat.find_min hex' h3 ⟨h1, h4⟩
  have tT : Nat.find hex' ≤ T₁ := by obtain ⟨t, a, b, d⟩ := hex; exact (Nat.find_min' hex' ⟨a, d⟩).trans b
  generalize Nat.find hex' = t at st hW hmin tT
  have hS' : ∀ u, s ≤ u → u ≤ t → Sunk w.1.col l f k H M U D (placesAt r α c u) (aimsAt r α c u) := fun u h1 h3 =>
    sunk_keeps hδ hr ho hn h2 hFr hl hF hS u h1 fun v h4 h5 => hmin v h4 (h5.trans_le h3)
  have hLt := same_lead hn (hc s le_rfl) (hc t st) hl
  obtain ⟨hrange, hset, hfirm⟩ := (hS' t st le_rfl).firm hF ho hn (hc t st) hLt hW
  have k0 := drop_pos w.1.col
  obtain ⟨dU, dM⟩ := hF.deep
  have hN' : H - M + drop w.1.col + 1 ≤ N * (δ / α) := hN.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg N))
  have MH : M ≤ H := by
    obtain ⟨a, -, ⟨a1, -, a2⟩, -⟩ := hF.pair l
    rw [← a2]; exact hF.low.1 a a1
  obtain ⟨t', H', tt', t'T, -, hH'⟩ := firm_ends hδ hr hn h2 (fr t st) hfirm (N := N) (fun i => by
    by_cases hi : i = l
    · subst hi
      have a1 := (hW.1 0 i hLt).2
      have a2 := (hfirm.lead 0 i hLt).2.2.2
      constructor <;> linarith
    · obtain ⟨a1, a2, a3⟩ := (hS' t st le_rfl).foll i hi
      constructor <;> linarith [hrange.1]) (epochs_earlier tT b2)
  have hex2 : ∃ u, t ≤ u ∧ ∃ H, HomeX (placesAt r α c u) H := ⟨t', tt', H', hH'⟩
  obtain ⟨tt₁, H₁, hH₁⟩ := Nat.find_spec hex2
  have hmin2 : ∀ u, t ≤ u → u < Nat.find hex2 → ¬ ∃ h, HomeX (placesAt r α c u) h := fun u h1 h3 h4 => Nat.find_min hex2 h3 ⟨h1, h4⟩
  have t₁t' : Nat.find hex2 ≤ t' := Nat.find_min' hex2 ⟨tt', H', hH'⟩
  generalize Nat.find hex2 = t₁ at tt₁ hH₁ hmin2 t₁t'
  have hfi : ∀ u, t ≤ u → u ≤ t₁ → Firm (placesAt r α c u) (aimsAt r α c u) Z := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact fun _ => hfirm
    | succ u hu ih => exact fun h => firm_step hδ hr hn h2 (fr u (st.trans hu)) (ih (by omega)) (hmin2 u hu h)
  have hH : H₁ = Z - 1 / 10 := by
    have F := hfi t₁ tt₁ le_rfl
    obtain ⟨b, l', hl', e1⟩ := F.low
    have e2 := (hH₁.2.1 b l' hl').2
    rw [(F.lead b l' hl').1] at e2
    linarith
  obtain ⟨t₂, a1, a2, a3⟩ := coming_ends hδ hr hn h2 (fr t₁ (st.trans tt₁)) ((hfi t₁ tt₁ le_rfl).coming hH₁) (N := N) (by linarith)
    (epochs_earlier (t₁t'.trans t'T) b3)
  refine ⟨t, t₁, t₂, Z, a2, ⟨st, tt₁, a1⟩, hS', hmin, hW, hrange, .inr (.inl hset), hfi, hH ▸ hH₁, fun u hu => ?_⟩
  induction u, hu using Nat.le_induction with
  | base => exact a3
  | succ u _ ih => exact clean_keeps δ hδ w r hr hn h2 α c u ih

end runs

/-! ## The two wrong calls, and all that comes after them -/

section final

open SevenLossRun (seat no_wait Act)
open SevenIdleLoss (vis Fr)
open SevenQuietInstance (tint tint_twice two_cols Norm)
open SevenLossCalls

variable {δ : ℝ}

/-- What does not change after the second call: robot `4` was called for the rank `3` under `-1/10`; the followers' targets are `t₃`, the lowest one is `-18/5`. -/
theorem fixed_two {U : ℝ} (hU : U ≤ -(8 / 5)) : Fixed tint 3 4 3 (-(1 / 10)) (-(18 / 5)) U t₃ := by
  have pK := card_tint
  have dr : drop tint = 8 := by unfold drop; rw [pK]; norm_num
  have e0 : t₃ 0 = -(1 / 10) := rfl
  have e1 : t₃ 1 = -(1 / 10) := rfl
  have e5 : t₃ 5 = -(1 / 10) := rfl
  have e6 : t₃ 6 = -(1 / 10) := rfl
  refine ⟨fun g => ?_, ⟨by decide, ⟨by norm_num, by rw [pK]⟩, by rw [ranks]; decide, ?_⟩, ⟨fun g hg => ?_, 4, by decide, rfl⟩, by linarith, by rw [dr]; norm_num⟩
  · by_cases h0 : g = 0
    · subst h0; exact ⟨1, 6, ⟨by decide, by decide, e1⟩, ⟨by decide, by decide, e6⟩, by rw [ranks, ranks]; decide⟩
    · by_cases h1 : g = 1
      · subst h1; exact ⟨0, 5, ⟨by decide, by decide, e0⟩, ⟨by decide, by decide, e5⟩, by rw [ranks, ranks]; decide⟩
      · exact ⟨0, 1, ⟨by decide, Ne.symm h0, e0⟩, ⟨by decide, Ne.symm h1, e1⟩, by rw [ranks, ranks]; decide⟩
  · rw [row_three]; show -(18 / 5 : ℝ) = _; norm_num
  · have u1 : -(18 / 5 : ℝ) ≤ -(1 / 10) := by norm_num
    have u2 : -(18 / 5 : ℝ) ≤ -(7 / 2) := by norm_num
    fin_cases g; exacts [u1, u1, u2, absurd rfl hg, le_rfl, u1, u1]

/-- The leader at the signal point of the second call: the state is `Sunk`, for all heights `h` of the followers between their targets and `-1/10`. -/
theorem sunk_two {U : ℝ} {h : Fin 7 → ℝ} (hh : ∀ g, g ≠ 3 → t₃ g ≤ h g ∧ h g ≤ -(1 / 10)) (hU : ∃ g, g ≠ 3 ∧ h g ≤ U) :
    Sunk tint 3 4 3 (-(1 / 10)) (-(18 / 5)) U t₃ (st B h) (st B t₃) := by
  obtain ⟨-, ⟨b1, b2⟩, ⟨n1, n2, n3⟩, -⟩ := nums
  have eB : B = sig 7 (palette tint).card 0 (-(1 / 10)) (seat 4) 3 := by rw [sig_four]; exact Prod.ext (one_mul _) rfl
  have c1 : B.1 = Cn 3 := one_mul _
  have c2 : B.2 = -(1 / 10) - Sn 3 := rfl
  refine ⟨fun g hg => ?_, ?_, .inl ?_⟩
  · rw [st_f hg, st_f hg]; exact ⟨rfl, hh g hg⟩
  · obtain ⟨g, g1, g2⟩ := hU
    exact ⟨g, g1, by rw [st_f g1]; exact g2⟩
  · have e4 : (st B h 4).1 = seat 4 := by rw [st_f (by decide)]
    rw [st_l, st_l, e4, ← eB]
    refine ⟨⟨by rw [c2]; constructor <;> linarith, rfl, by rw [c1]; positivity, le_rfl, by rw [c1, abs_of_pos n1]; linarith, .inl rfl⟩, rfl⟩

theorem B_leads (h : Fin 7 → ℝ) : Leads (st B h) 0 3 := by
  obtain ⟨-, -, ⟨n1, n2, n3⟩, -⟩ := nums
  exact st_leads (by show |1 * Cn 3| ≤ _; rw [one_mul, abs_of_pos n1]; linarith)

theorem drop_tint : drop tint = 8 := by unfold drop; rw [card_tint]; norm_num

/-- **After the second call, on every schedule** (`n = 7`, the run of `two_calls` or any other that comes to its last state): no follower gets a new target before the
first complete break, that break is between `-58/5` and `-48/5`, it is firm, and it leads to a clean run. -/
theorem calls_end (h0 : 0 < δ) {r : Run start_inj tint_twice δ} (hr : EAdmitted (axesAt δ) (World start_inj tint_twice).1 r) {s : ℕ}
    (hF : Framed 1 0 (r.posAt s) (aimAt r s)) (hx : placesAt r 1 0 s = st B h₃) (hy : aimsAt r 1 0 s = st B t₃) {N T : ℕ}
    (hN : 25 / 2 ≤ N * min δ (1 / 10)) (hT : r.EpochsBetween ((1 + N) + ((N + N) + N)) s T) :
    ∃ t t₁ t₂ h, t₂ ≤ T ∧ After (w := World start_inj tint_twice) r 1 0 3 4 3 (-(1 / 10)) (-(18 / 5)) (-(8 / 5)) t₃ s t t₁ t₂ h ∧
      (-(58 / 5) ≤ h ∧ h ≤ -(48 / 5)) ∧ ∀ u, s ≤ u → u ≤ t → ∀ g : Fin 7, g ≠ 3 → (aimsAt r 1 0 u g).2 = t₃ g := by
  obtain ⟨-, -, -, ⟨d1, d2⟩, -⟩ := nums
  have S : Sunk tint 3 4 3 (-(1 / 10)) (-(18 / 5)) (-(8 / 5)) t₃ (st B h₃) (st B t₃) := sunk_two (fun g hg => by
    have a1 : -(1 / 10 : ℝ) ≤ -(1 / 10) ∧ -(1 / 10 : ℝ) ≤ -(1 / 10) := ⟨le_rfl, le_rfl⟩
    have a2 : -(7 / 2 : ℝ) ≤ -(1 / 10) - 3 / 2 ∧ -(1 / 10 : ℝ) - 3 / 2 ≤ -(1 / 10) := by norm_num
    have a3 : -(18 / 5 : ℝ) ≤ hi - 3 / 2 ∧ hi - 3 / 2 ≤ -(1 / 10) := ⟨by linarith, by linarith⟩
    fin_cases g; exacts [a1, a1, a2, absurd rfl hg, a3, a1, a1]) ⟨2, by decide, by show -(1 / 10 : ℝ) - 3 / 2 ≤ _; norm_num⟩
  obtain ⟨t, t₁, t₂, h, a, C⟩ := sunk_ends (w := World start_inj tint_twice) (r := r) (l := (3 : Fin 7)) (f := (4 : Fin 7)) (k := 3) (H := -(1 / 10))
    (M := -(18 / 5)) (U := -(8 / 5)) (D := t₃) h0 hr (by show Odd 7; decide) (by show 5 ≤ 7; norm_num) (two_cols tint_twice (by decide)) hF
    (by rw [hx]; exact B_leads _) (fixed_two le_rfl) (by rw [hx, hy]; exact S)
    (by show -(1 / 10) - -(18 / 5) + drop tint + 1 ≤ _; rw [drop_tint, div_one]; linarith) hT
  have hR : -(18 / 5) - drop tint ≤ h ∧ h ≤ -(8 / 5) - drop tint := C.range
  rw [drop_tint] at hR
  exact ⟨t, t₁, t₂, h, a, C, ⟨by linarith [hR.1], by linarith [hR.2]⟩, fun u h1 h2 g hg => ((C.sunk u h1 h2).foll g hg).1⟩

/-- **The loss at these targets is exactly `39/10` rows** under the height `-1/10`: `19/10` by robot `2` and `2` by robot `4`, nothing by the others. -/
theorem lost_eq {y : Fin 7 → ℝ × ℝ} (hy : ∀ g : Fin 7, g ≠ 3 → (y g).2 = t₃ g) : lost tint 3 (-(1 / 10)) y = 39 / 10 := by
  have e : lost tint 3 (-(1 / 10)) y = ∑ g ∈ Finset.univ.erase (3 : Fin 7), max 0 (rowOf tint (-(1 / 10)) g - t₃ g) :=
    Finset.sum_congr rfl fun g hg => by rw [hy g (Finset.mem_erase.1 hg).1]
  rw [e, show Finset.univ.erase (3 : Fin 7) = {0, 1, 2, 4, 5, 6} by decide, rows]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have v0 : max (0 : ℝ) (-(1 / 10) - 7 / 2 - -(1 / 10)) = 0 := max_eq_left (by norm_num)
  have v1 : max (0 : ℝ) (-(1 / 10) - 5 / 2 - -(1 / 10)) = 0 := max_eq_left (by norm_num)
  have v2 : max (0 : ℝ) (-(1 / 10) - 3 / 2 - -(7 / 2)) = 19 / 10 := by rw [max_eq_right (by norm_num)]; norm_num
  have v4 : max (0 : ℝ) (-(1 / 10) - 3 / 2 - -(18 / 5)) = 2 := by rw [max_eq_right (by norm_num)]; norm_num
  show max (0 : ℝ) (-(1 / 10) - 7 / 2 - -(1 / 10)) + (max (0 : ℝ) (-(1 / 10) - 5 / 2 - -(1 / 10)) + (max (0 : ℝ) (-(1 / 10) - 3 / 2 - -(7 / 2)) +
    (max (0 : ℝ) (-(1 / 10) - 3 / 2 - -(18 / 5)) + (max (0 : ℝ) (-(1 / 10) - 5 / 2 - -(1 / 10)) + max (0 : ℝ) (-(1 / 10) - 7 / 2 - -(1 / 10)))))) = _
  rw [v0, v1, v2, v4]; norm_num

/-- After the second call robots `2` and `4` end their moves; the leader has not looked again. -/
theorem seg_five {q : ℝ} : Relation.ReflTransGen (fun p p' => SevenLossRun.Step tint q 3 p p' ∧ p'.2 = st B t₃) (st B h₃, st B t₃) (st B t₃, st B t₃) := by
  obtain ⟨-, -, ⟨n1, n2, n3⟩, ⟨d1, d2⟩, -⟩ := nums
  have l3 : |B.1| < 2 / 5 := by show |1 * Cn 3| < _; rw [one_mul, abs_of_pos n1]; linarith
  have s1 : SevenLossRun.Step tint q 3 (st B h₃, st B t₃)
      (st B ![-(1 / 10), -(1 / 10), -(7 / 2), 0, hi - 3 / 2, -(1 / 10), -(1 / 10)], st B t₃) :=
    mv (j := 2) (by decide) (-(7 / 2)) le_rfl (by show _ ≤ -(1 / 10 : ℝ) - 3 / 2; norm_num) l3
  have s2 : SevenLossRun.Step tint q 3 (st B ![-(1 / 10), -(1 / 10), -(7 / 2), 0, hi - 3 / 2, -(1 / 10), -(1 / 10)], st B t₃) (st B t₃, st B t₃) :=
    mv (j := 4) (by decide) (-(18 / 5)) le_rfl (by show _ ≤ hi - 3 / 2; linarith) l3
  exact (Relation.ReflTransGen.single ⟨s1, rfl⟩).tail ⟨s2, rfl⟩

/-- **One exact run from idle robots through both wrong calls to the first complete break and beyond** (`n = 7`, three colours, least move `δ ≤ 1/100` of the
spacing).  From `s` on the row is `Dropped`; the event `a` is the first wrong call, `b` the second; at time `e` both called robots rest on their wrong rows.  Then,
within `1 + 4 N` epochs for every `N` with `13 ≤ N δ`: nobody else gets a target, the first complete break since `s` is exactly at `-58/5`, all followers meet at
`-117/10`, and the run is clean for ever. -/
theorem calls_run (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Run start_inj tint_twice δ, EAdmitted (axesAt δ) (World start_inj tint_twice).1 r ∧ ∃ s a b e, (s ≤ a ∧ a < b ∧ b < e) ∧
      Framed 1 0 (r.posAt s) (aimAt r s) ∧ Dropped r 1 0 0 s ∧
      ((placesAt r 1 0 a = st A (fun _ => 0) ∧ aimsAt r 1 0 a = st A t₀) ∧ placesAt r 1 0 (a + 1) = st A (fun _ => 0) ∧ aimsAt r 1 0 (a + 1) = st A t₁) ∧
      ((placesAt r 1 0 b = st B h₃ ∧ aimsAt r 1 0 b = st B t₂) ∧ placesAt r 1 0 (b + 1) = st B h₃ ∧ aimsAt r 1 0 (b + 1) = st B t₃) ∧
      (placesAt r 1 0 e = st B t₃ ∧ aimsAt r 1 0 e = st B t₃) ∧
      ∀ N T : ℕ, 13 ≤ N * δ → r.EpochsBetween ((1 + N) + ((N + N) + N)) e T → ∃ t t₁ t₂, t₂ ≤ T ∧ (e ≤ t ∧ t ≤ t₁ ∧ t₁ ≤ t₂) ∧
        (∀ u, s ≤ u → u < t → ¬ ∃ h, WaitX (placesAt r 1 0 u) h) ∧ WaitX (placesAt r 1 0 t) (-(58 / 5)) ∧ Over r 1 0 t ∧
        (∀ u, b < u → u ≤ t → (∀ g : Fin 7, g ≠ 3 → (aimsAt r 1 0 u g).2 = t₃ g) ∧ lost tint 3 (-(1 / 10)) (aimsAt r 1 0 u) = 39 / 10) ∧
        HomeX (placesAt r 1 0 t₁) (-(117 / 10)) ∧ ∀ u, t₂ ≤ u → Clean 1 0 (r.posAt u) (aimAt r u) tint := by
  have h01 : tint 0 ≠ tint 1 := by decide
  have hq : 0 ≤ δ ∧ δ ≤ 1 / 100 := ⟨h0.le, h1⟩
  obtain ⟨-, -, ⟨n1, n2, n3⟩, ⟨d1, d2⟩, -⟩ := nums
  have ab : |-Cn 3| < 2 / 5 := by rw [abs_neg, abs_of_pos n1]; linarith
  let S := SevenLossRun.Step tint δ 3
  let R₁ : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun p p' =>
    p = (st A fun _ => 0, st A t₀) ∧ p' = (st A fun _ => 0, st A t₁)
  let R₂ : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun p p' => p = (st B h₃, st B t₂) ∧ p' = (st B h₃, st B t₃)
  let R₃ : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ) → Prop := fun p p' => S p p' ∧ p'.2 = st B t₃
  have c₁ : ∀ p p', R₁ p p' → S p p' := by rintro _ _ ⟨rfl, rfl⟩; exact call_one
  have c₂ : ∀ p p', R₂ p p' → S p p' := by rintro _ _ ⟨rfl, rfl⟩; exact call_two
  obtain ⟨r₀, s, g₀, F₀, m₀⟩ := reach_drop h0 h1
  obtain ⟨r₁, N₁, g₁, E₁, m₁⟩ := chain_ext h01 h0 (fun _ _ h => h.1) (seg_one hq) g₀ le_rfl F₀ m₀
  have F₁ : Fr (r₁.state s) := by rw [E₁.old s le_rfl]; exact F₀
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := chain_ext h01 h0 (fun _ _ h => (c₁ _ _ h).1) (.single ⟨rfl, rfl⟩ : Relation.ReflTransGen R₁ _ _) g₁ E₁.le F₁ m₁
  have F₂ : Fr (r₂.state s) := by rw [E₂.old s E₁.le]; exact F₁
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := chain_ext h01 h0 (fun _ _ h => h.1) (((seg_two hq).trans seg_three).trans (seg_four hq)) g₂ (E₁.le.trans E₂.le) F₂ m₂
  have F₃ : Fr (r₃.state s) := by rw [E₃.old s (E₁.le.trans E₂.le)]; exact F₂
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := chain_ext h01 h0 (fun _ _ h => (c₂ _ _ h).1) (.single ⟨rfl, rfl⟩ : Relation.ReflTransGen R₂ _ _) g₃
    ((E₁.le.trans E₂.le).trans E₃.le) F₃ m₃
  have F₄ : Fr (r₄.state s) := by rw [E₄.old s ((E₁.le.trans E₂.le).trans E₃.le)]; exact F₃
  obtain ⟨r₅, N₅, g₅, E₅, m₅⟩ := chain_ext h01 h0 (R := R₃) (fun _ _ h => h.1.1) seg_five g₄ (((E₁.le.trans E₂.le).trans E₃.le).trans E₄.le) F₄ m₄
  obtain ⟨r, hr, st'⟩ := fair_run g₅ N₅
  have l₁ := E₁.le
  have l₂ := E₂.le
  have l₃ := E₃.le
  have l₄ := E₄.le
  have l₅ := E₅.le
  have o₄ : ∀ k ≤ N₄, r.state k = r₄.state k := fun k hk => (st' k (hk.trans l₅)).trans (E₅.old k hk)
  have o₃ : ∀ k ≤ N₃, r.state k = r₃.state k := fun k hk => (o₄ k (hk.trans l₄)).trans (E₄.old k hk)
  have o₂ : ∀ k ≤ N₂, r.state k = r₂.state k := fun k hk => (o₃ k (hk.trans l₃)).trans (E₃.old k hk)
  have o₁ : ∀ k ≤ N₁, r.state k = r₁.state k := fun k hk => (o₂ k (hk.trans l₂)).trans (E₂.old k hk)
  have V₀ : vis (r.state s) = (st (-Cn 3, 0) fun _ => 0, st (-Cn 3, 0) t₀) := by rw [o₁ s l₁, E₁.old s le_rfl, m₀.vis]
  have V₁ : vis (r.state N₁) = (st A fun _ => 0, st A t₀) := by rw [o₁ _ le_rfl, m₁.vis]
  have V₂ : vis (r.state N₂) = (st A fun _ => 0, st A t₁) := by rw [o₂ _ le_rfl, m₂.vis]
  have V₃ : vis (r.state N₃) = (st B h₃, st B t₂) := by rw [o₃ _ le_rfl, m₃.vis]
  have V₄ : vis (r.state N₄) = (st B h₃, st B t₃) := by rw [o₄ _ le_rfl, m₄.vis]
  have V₅ : vis (r.state N₅) = (st B t₃, st B t₃) := by rw [st' _ le_rfl, m₅.vis]
  have J₁ : ∀ k, N₁ ≤ k → k < N₂ → vis (r.state (k + 1)) = vis (r.state k) ∨ R₁ (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [o₂ k h'.le, o₂ (k + 1) h']; exact E₂.step k h h'
  have J₂ : ∀ k, N₃ ≤ k → k < N₄ → vis (r.state (k + 1)) = vis (r.state k) ∨ R₂ (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [o₄ k h'.le, o₄ (k + 1) h']; exact E₄.step k h h'
  have J₃ : ∀ k, N₄ ≤ k → k < N₅ → vis (r.state (k + 1)) = vis (r.state k) ∨ R₃ (vis (r.state k)) (vis (r.state (k + 1))) :=
    fun k h h' => by rw [st' k h'.le, st' (k + 1) h']; exact E₅.step k h h'
  have J : ∀ k, s ≤ k → k < N₅ → vis (r.state (k + 1)) = vis (r.state k) ∨ S (vis (r.state k)) (vis (r.state (k + 1))) := by
    intro k h h'
    by_cases k₁ : k < N₁
    · rw [o₁ k k₁.le, o₁ (k + 1) k₁]; exact E₁.step k h k₁
    by_cases k₂ : k < N₂
    · exact (J₁ k (not_lt.1 k₁) k₂).imp_right (c₁ _ _)
    by_cases k₃ : k < N₃
    · rw [o₃ k k₃.le, o₃ (k + 1) k₃]; exact E₃.step k (not_lt.1 k₂) k₃
    by_cases k₄ : k < N₄
    · exact (J₂ k (not_lt.1 k₃) k₄).imp_right (c₂ _ _)
    · exact (J₃ k (not_lt.1 k₄) h').imp_right fun h => h.1
  have near : ∀ k, s ≤ k → k ≤ N₅ → |((vis (r.state k)).1 3).1| < 2 / 5 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [V₀]; show |(st (-Cn 3, 0) (fun _ => 0) 3).1| < _; rw [st_l]; exact ab
    | succ k hk ih =>
      intro hT
      rcases J k hk hT with h | h
      · rw [h]; exact ih (by omega)
      · exact h.2.2
  have ne₁ : ((st A fun _ => 0, st A t₀) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) ≠ (st A fun _ => 0, st A t₁) := fun h => by
    have h : (st A t₀ 2).2 = (st A t₁ 2).2 := congrArg (fun p => (p.2 2).2) h
    rw [st_f (by decide), st_f (by decide)] at h
    have h : (0 : ℝ) = -(7 / 2) := h
    norm_num at h
  have ne₂ : ((st B h₃, st B t₂) : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) ≠ (st B h₃, st B t₃) := fun h => by
    have h : (st B t₂ 4).2 = (st B t₃ 4).2 := congrArg (fun p => (p.2 4).2) h
    rw [st_f (by decide), st_f (by decide)] at h
    have h : hi - 3 / 2 = -(18 / 5) := h
    linarith
  obtain ⟨a, ⟨a1, a2⟩, A1, A2⟩ := jump (f := fun k => vis (r.state k)) ne₁ l₂ V₁ V₂ J₁
  obtain ⟨b, ⟨b1, b2⟩, B1, B2⟩ := jump (f := fun k => vis (r.state k)) ne₂ l₄ V₃ V₄ J₂
  have A1 : vis (r.state a) = _ := A1
  have A2 : vis (r.state (a + 1)) = _ := A2
  have B1 : vis (r.state b) = _ := B1
  have B2 : vis (r.state (b + 1)) = _ := B2
  -- from the second call to `N₅` the targets stay
  have kept : ∀ u, b + 1 ≤ u → u ≤ N₅ → aimsAt r 1 0 u = st B t₃ := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => intro _; rw [aims_vis, B2]
    | succ u hu ih =>
      intro hT
      have ih := ih (by omega)
      rw [aims_vis] at ih ⊢
      by_cases h4 : u < N₄
      · rcases J₂ u (by omega) h4 with h | h
        · rw [h]; exact ih
        · rw [h.2]
      · rcases J₃ u (not_lt.1 h4) hT with h | h
        · rw [h]; exact ih
        · exact h.2
  have hFs : Framed 1 0 (r.posAt s) (aimAt r s) := by
    have : Fr (r.state s) := by rw [o₂ s (l₁.trans l₂)]; exact F₂
    exact this
  have h5 : 5 ≤ (World start_inj tint_twice).1.n := by show 5 ≤ 7; norm_num
  have h2c := two_cols tint_twice h01
  have sN : s ≤ N₅ := by omega
  have pe : placesAt r 1 0 N₅ = st B t₃ := by rw [places_vis, V₅]
  have ye : aimsAt r 1 0 N₅ = st B t₃ := by rw [aims_vis, V₅]
  refine ⟨r, hr, s, a, b, N₅, ⟨l₁.trans a1, by omega, by omega⟩, hFs, ?_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨pe, ye⟩, fun N T hN hT => ?_⟩
  · have hL : |((-Cn 3, 0) : ℝ × ℝ).1| ≤ 1 / 2 := by show |-Cn 3| ≤ _; linarith
    show SevenRowRest.Drop (placesAt r 1 0 s) (aimsAt r 1 0 s) 0 ∧ ∀ l : Fin 7, Leads (placesAt r 1 0 s) 0 l →
      aimsAt r 1 0 s l = placesAt r 1 0 s l ∧ |(placesAt r 1 0 s l).1| < 2 / 5
    rw [places_vis, aims_vis, V₀]
    refine ⟨⟨fun l h => ?_, fun f hf => ?_⟩, fun l h => ?_⟩
    · obtain rfl := lead_one' hL h
      exact ⟨by simp only [st_l], by simp only [st_l]⟩
    · have hne : f ≠ 3 := (inner_ne odd7 (by norm_num) (st_cells hL) (st_leads hL)).1 hf
      show 0 - 1 / 10 ≤ (st (-Cn 3, 0) t₀ f).2 ∧ (st (-Cn 3, 0) t₀ f).2 ≤ (st (-Cn 3, 0) (fun _ => 0) f).2 ∧ (st (-Cn 3, 0) (fun _ => 0) f).2 ≤ 0
      rw [st_f hne, st_f hne]
      have u : ∀ f, 0 - 1 / 10 ≤ t₀ f ∧ t₀ f ≤ 0 := by
        have e1 : (0 - 1 / 10 : ℝ) ≤ -(1 / 10) ∧ -(1 / 10 : ℝ) ≤ 0 := by norm_num
        have e2 : (0 - 1 / 10 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0 := by norm_num
        have e3 : (0 - 1 / 10 : ℝ) ≤ hi ∧ hi ≤ 0 := ⟨by linarith, by linarith⟩
        intro f; fin_cases f; exacts [e1, e1, e2, e2, e3, e1, e1]
      exact ⟨(u f).1, (u f).2, le_rfl⟩
    · obtain rfl := lead_one' hL h
      exact ⟨by simp only [st_l], by simp only [st_l]; exact ab⟩
  · rw [places_vis, A1]
  · rw [aims_vis, A1]
  · rw [places_vis, A2]
  · rw [aims_vis, A2]
  · rw [places_vis, B1]
  · rw [aims_vis, B1]
  · rw [places_vis, B2]
  · rw [aims_vis, B2]
  -- the course from `N₅` on
  have hFe : Framed 1 0 (r.posAt N₅) (aimAt r N₅) := p2_frame δ h0 (World start_inj tint_twice) r hr h5 h2c 1 0 s hFs N₅ sN
  have hS : Sunk tint 3 4 3 (-(1 / 10)) (-(18 / 5)) (-(18 / 5)) t₃ (st B t₃) (st B t₃) := sunk_two (fun g hg => by
    have u1 : -(1 / 10 : ℝ) ≤ -(1 / 10) := le_rfl
    have u2 : -(7 / 2 : ℝ) ≤ -(1 / 10) := by norm_num
    have u3 : -(18 / 5 : ℝ) ≤ -(1 / 10) := by norm_num
    refine ⟨le_rfl, ?_⟩
    fin_cases g; exacts [u1, u1, u2, absurd rfl hg, u3, u1, u1]) ⟨4, by decide, le_rfl⟩
  obtain ⟨t, t₁, t₂, h, c, C⟩ := sunk_ends (w := World start_inj tint_twice) (r := r) (l := (3 : Fin 7)) (f := (4 : Fin 7)) (k := 3) (H := -(1 / 10))
    (M := -(18 / 5)) (U := -(18 / 5)) (D := t₃) h0 hr (by show Odd 7; decide) h5 h2c hFe
    (by rw [pe]; exact B_leads _) (fixed_two (by norm_num)) (by rw [pe, ye]; exact hS)
    (by show -(1 / 10) - -(18 / 5) + drop tint + 1 ≤ _; rw [drop_tint, div_one, min_eq_left (by linarith)]; linarith) hT
  have hR : -(18 / 5) - drop tint ≤ h ∧ h ≤ -(18 / 5) - drop tint := C.range
  rw [drop_tint] at hR
  obtain rfl : h = -(58 / 5) := by linarith [hR.1, hR.2]
  have aim : ∀ u, b < u → u ≤ t → ∀ g : Fin 7, g ≠ 3 → (aimsAt r 1 0 u g).2 = t₃ g := fun u h1 h2 g hg => by
    rcases le_total u N₅ with h3 | h3
    · rw [kept u h1 h3, st_f hg]
    · exact ((C.sunk u h3 h2).foll g hg).1
  refine ⟨t, t₁, t₂, c, C.order, fun u h1 h2 => ?_, C.wait, C.ended, fun u h1 h2 => ⟨aim u h1 h2, lost_eq (aim u h1 h2)⟩, ?_, C.clean⟩
  · rcases le_total u N₅ with h3 | h3
    · rw [places_vis]; exact no_wait odd7 (near u h1 h3)
    · exact C.first u h3 h2
  · have := C.home
    rwa [show (-(58 / 5) - 1 / 10 : ℝ) = -(117 / 10) by norm_num] at this

end final

end SevenAfterCalls

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
