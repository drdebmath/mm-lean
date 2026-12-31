module

public import MobilityMatters.Survey.Separation.Async.SevenLossCalls

@[expose] public section

/-!
# Seventh revision for `separation/async`: an upper bound on the rows lost before the first complete break (odd `n ≥ 7`)

Hub task 7352, continues task 7344.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the seventh revision
(`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is
booked.

**The answer.**  From a dropped row up to the first complete break (that time included), as long as no robot gets a new target by a last
view, at most **two** followers ever have a target below their right row, both next to the middle column, and at each time the loss is at
most `2 (κ - 1)` rows, `κ` the number of colours.  For `n = 7` this is at most `4`; the run of `SevenAfterCalls.calls_run` loses `39/10`.
Called followers may be stopped anywhere: the theorems are about all admitted runs.

The loss is `SevenLossCalls.lost`: the sum over all followers of the depth of the target below the right row under the common height.

| source | Lean | status |
|---|---|---|
| ours: one event keeps the common height `Z` of `SevenColumnHeight` and the floor: no target of a follower is below the row of the last rank under `Z` | `SevenLossBound.evt_floor` | PROVED for odd `n ≥ 7` (no complete break, no new target by a last view) |
| ours: at each time the height holds with the floor, and the loss is at most `2 (κ - 1)`; the height never rises; at most two followers lose at any time from `s` to `t`, both next to the middle | `SevenLossBound.bound` | PROVED for odd `n ≥ 7` (from `Dropped`, while `Quiet`) |
| ours: for seven robots the loss is at most `4` | `SevenLossBound.bound_seven` | PROVED (`n = 7`, same hypotheses) |
| ours: one event after a quiet time, whatever the views are: the loss is at most `2 (κ - 1) + 1/4`; for seven robots `17/4` | `SevenLossBound.bound_next`, `bound_next_seven` | PROVED for odd `n ≥ 7` (from `Dropped`, `Quiet` up to `t`, no complete break at `t`) |
| ours: a bound after the first new target by a last view | none | NOT STATED, open |
| ours: whether every run with a wrong call comes to `SevenMoreLoss.Fell` or `SevenAfterCalls.Sunk` | none | NOT STATED, open |

**Hypotheses about the run**, not proved here: `Dropped` at time `s` (`SevenRowRest`: the leader rests on the row `ρ`, less than `2/5` from
the middle, all followers have places and targets at most `1/10` below), a frame at time `s`, and `Quiet` (`SevenHeightFinal`: before time `t` no
break is complete, and no robot gets a **new** target by a look in a last view, that is a view of the final phase with the leader on the middle
column).  Besides: the run is admitted with least move `δ > 0`, `n` is odd and at least `7`, there are two colours.  No open `Prop` is used.

**`Quiet` is needed for the number of losers and their columns.**  After a last view a follower in column `3` can lose two rows with no complete break
(`SevenLossRun.seven_run`, and the runs of `SevenLateLoss`).

## The proof

* The common height `Z` and the statement about the followers at distance 2 or more are `SevenHeightFinal.evt_step`; its proof goes over the
  phases of `SevenColumnHeight`.  New is the floor.
* A target below its place comes from a signal for some rank `k ≤ κ` under some height `Ξ`.  In the first phase a follower at distance 3 or more
  that is not called is on `Ξ`, so the height may be lowered to `Ξ` (`one_lower`); in the second phase `Ξ = Z`.  So the target is not below the row of
  the rank `κ` under the new height.
* A right row has rank at least `1`, so one follower loses at most `κ - 1`.  Only the two followers next to the middle can lose, and the
  columns do not change.

## The search that came first

About 10 CPU-minutes, `n = 7`, two and three colours, literal rules (images modulo a 61-bit prime, with long doubles for the order), called
followers stopped half-way; **all starts planted** (dropped rows with old targets, and states in the middle of a service), random schedules.  About
75000 runs: losers only next to the middle, never three, at most `4` rows.  It found neither the two losers of `two_calls` nor the loss in column `3` of
`SevenLossRun.seven_run`, so it is no evidence about last views.  Control: the homecoming of task 7160 (`n = 6`, **idle** starts) is found 2825 and 2804 times.
The proofs do not use the search.

## What is left (a flat list)

1. The rows lost after the first new target by a last view.  `bound_next` covers the event of this view only.
2. Whether every run with `n = 7` that has a wrong call comes to `Fell` or `Sunk`.
3. Whether the bound `2 (κ - 1)` is reached: between `39/10` and `4` for three colours nothing is known.
4. Runs from an arbitrary frame that do not pass a `Dropped` row.
5. That `calls_run` is `Quiet` up to its break is not checked in Lean.
6. `n = 5` and even `n`.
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

namespace SevenLossBound

open Settle (Cells)
open SevenOver (WaitX)
open SevenRowRest (Dropped)
open SevenSideEnds (same_x)
open SevenCalledEnds (inner_ne)
open SevenColumnHeight (Geo Evt Team' geo hts Under under_of)
open SevenHeightFinal (LastView)
open SevenLossCalls (lost)

section abstract

variable {F : Type} {κ : ℕ} {G : Geo F κ} {ρ Z Ξ : ℝ} {X Y Y' : F → ℝ} {p q : ℝ × ℝ} {i : F} {k : ℕ}

/-- The first phase allows a lower height. -/
theorem one_lower (h : G.One ρ Z X Y p q) (hZ : Ξ ≤ Z) : G.One ρ Ξ X Y p q :=
  ⟨h.1, h.2.imp (fun ⟨a, t, ht, b, d⟩ => ⟨a, t, ht, b.lower hZ, d.lower hZ⟩) id⟩

/-- **In the second phase a call is for the height `Z`.** -/
theorem two_height (hB : G.Base ρ Z X Y p q) (h : G.Two ρ Z X Y p q) (hC : G.Call X Y' p i Ξ k) : Ξ = Z := by
  refine hC.fixed h.1 ?_
  rcases h.2.2 with h | ⟨-, -, t, ht, ⟨o, -⟩ | ⟨-, -, o, -⟩⟩
  · linarith [(h.high hB).1, hB.high]
  · have b := abs_le.1 (hC.sig.box hC.rank.1 hC.rank.2 zero_le_one le_rfl).2.2.2
    rcases ht with rfl | rfl <;> linarith [b.1, b.2]
  · linarith [hB.high]

theorem row_mono (hZ : Ξ ≤ Z) (k : ℕ) : row Ξ k ≤ row Z k := by unfold row; linarith

theorem row_anti {j k : ℕ} (h : j ≤ k) : row Z k ≤ row Z j := by
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  unfold row; linarith

/-- The target of a call is not below the last row under its height. -/
theorem call_floor (hC : G.Call X Y' p i Ξ k) : row Ξ κ ≤ Y' i := (row_anti hC.rank.2).trans hC.tgt.1

end abstract

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l : Fin n} {col : Fin n → Fin m} {ρ Z q : ℝ}

/-- **One event keeps the height and the floor**: after it there is a height `Z' ≤ Z` with the invariant of `SevenColumnHeight`, and no follower has
a target below the row of the last rank under `Z'`. -/
theorem evt_floor (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (h : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l)) (hY : ∀ f, row Z (palette col).card ≤ hts l y f)
    (hE : Evt col q x y x' y') (hL : ∀ i, y' i ≠ y i → ¬ LastView col x i) :
    ∃ Z' ≤ Z, (geo ho hn col hle).Inv ρ Z' (hts l x') (hts l y') (x' l) (y' l) ∧ ∀ f, row Z' (palette col).card ≤ hts l y' f := by
  have keep : hts l y' = hts l y → ∃ Z' ≤ Z, (geo ho hn col hle).Inv ρ Z' (hts l x') (hts l y') (x' l) (y' l) ∧
      ∀ f, row Z' (palette col).card ≤ hts l y' f := fun e1 => by
    rcases SevenHeightFinal.evt_step ho hn hle hc h2 htw hl hW hq h hE with ⟨Z', hZ, a, -⟩ | ⟨-, i, hF, -, hne, -⟩
    · exact ⟨Z', hZ, a, fun f => by rw [e1]; exact (row_mono hZ _).trans (hY f)⟩
    · exact absurd hF (hL i hne)
  rcases id hE with ⟨-, h4⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨i, hx, hy, hne, Q, σ, s, hQ, hs, hT⟩
  · exact keep (by rw [h4])
  · exact keep (by rw [h4])
  · by_cases hil : i = l
    · exact keep (funext fun f => by unfold hts; rw [hne f.1 (by rw [hil]; exact f.2)])
    · have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hF, -⟩
      · refine keep (funext fun j => ?_)
        by_cases hji : j = ⟨i, hil⟩
        · rw [hji]; show (y' i).2 = (y i).2; rw [hk, hy]
        · exact hj j hji
      · rw [hx, hne l (Ne.symm hil)]
        have low : ∀ Z' ≤ Z, Z' ≤ Ξ → ∀ f, row Z' (palette col).card ≤ hts l y' f := fun Z' h1 h2 f => by
          by_cases hf : f = ⟨i, hil⟩
          · rw [hf]; exact (row_mono h2 _).trans (call_floor hC)
          · rw [hj f hf]; exact (row_mono h1 _).trans (hY f)
        by_cases h2' : (geo ho hn col hle).Two ρ Z (hts l x) (hts l y) (x l) (y l)
        · obtain ⟨a, b⟩ := h2'.call h.1 hj hC
          exact ⟨Z, le_rfl, ⟨a, .inr b⟩, low Z le_rfl (two_height h.1 h2' hC).ge⟩
        · have h1 := h.2.resolve_right h2'
          obtain ⟨Z₁, hZ, a, b⟩ := h1.call h.1 hj hC hS
          obtain ⟨le, ⟨g, -, g3, eg⟩, -⟩ := hC.read hS (h.1.high3 h1.1) h.1.hp
          have hΞ : ρ - 1 / 10 ≤ Ξ := eg ▸ h.1.high3 h1.1 g g3
          have hm : min Z₁ Ξ ≤ Z₁ := min_le_left _ _
          exact ⟨min Z₁ Ξ, hm.trans hZ, ⟨a.sink (le_min a.low hΞ) hm (fun f => le_min (a.xZ f) (le f)) a.hq, .inl (one_lower b hm)⟩,
            low _ (hm.trans hZ) (min_le_right _ _)⟩
      · by_cases hyy : y' i = y i
        · refine keep (funext fun j => ?_)
          by_cases hji : j = ⟨i, hil⟩
          · rw [hji]; exact congrArg Prod.snd hyy
          · exact hj j hji
        · exact absurd hF (hL i hyy)

/-- **The loss of two followers**: with the floor, and at most two followers below their right rows, the loss is at most `2 (κ - 1)`. -/
theorem lost_le (hY : ∀ f, f ≠ l → row Z (palette col).card ≤ (y f).2)
    (h2 : (Finset.univ.filter fun f => f ≠ l ∧ (y f).2 < rowOf col Z f).card ≤ 2) : lost col l Z y ≤ 2 * ((palette col).card - 1) := by
  have h1 : (1 : ℝ) ≤ (palette col).card := by
    exact_mod_cast (rk_pos (mem_palette col l)).trans (rk_le _ _)
  have key : lost col l Z y ≤ ∑ f ∈ Finset.univ.erase l, if (y f).2 < rowOf col Z f then ((palette col).card : ℝ) - 1 else 0 := by
    refine Finset.sum_le_sum fun f hf => ?_
    split_ifs with h
    · refine max_le (by linarith) ?_
      have a := hY f (Finset.mem_erase.1 hf).1
      have b : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
      have d : rowOf col Z f = Z - (rk (palette col) (col f) + 1 / 2) := rfl
      have d' : row Z (palette col).card = Z - ((palette col).card + 1 / 2) := rfl
      linarith
    · exact max_le le_rfl (by linarith [not_lt.1 h])
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have : ((Finset.univ.erase l).filter fun f => (y f).2 < rowOf col Z f).card ≤ 2 := by
    refine (Finset.card_le_card fun f hf => ?_).trans h2
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_erase.1 a).1, b⟩
  exact_mod_cast this

/-- A lower height counts less loss. -/
theorem lost_mono {Ξ : ℝ} (h : Ξ ≤ Z) : lost col l Ξ y ≤ lost col l Z y :=
  Finset.sum_le_sum fun _ _ => max_le_max le_rfl (sub_le_sub_right (row_mono h _) _)

/-- One new target adds at most the way down to it. -/
theorem lost_one {i : Fin n} {d : ℝ} (hd : 0 ≤ d) (hj : ∀ j, j ≠ i → y' j = y j) (hi : i ≠ l → (y i).2 - d ≤ (y' i).2) :
    lost col l Z y' ≤ lost col l Z y + d := by
  have key : lost col l Z y' ≤ ∑ f ∈ Finset.univ.erase l, (max 0 (rowOf col Z f - (y f).2) + if f = i then d else 0) := by
    refine Finset.sum_le_sum fun f hf => ?_
    split_ifs with h
    · subst h
      have a := hi (Finset.mem_erase.1 hf).1
      exact max_le (by positivity) (by linarith [le_max_right 0 (rowOf col Z f - (y f).2)])
    · rw [hj f h, add_zero]
  rw [Finset.sum_add_distrib] at key
  refine key.trans (add_le_add le_rfl ?_)
  rw [Finset.sum_ite_eq']
  split_ifs <;> linarith

end grid

/-! ## Runs -/

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t : ℕ}

/-- The data of a run after a dropped row: cells, leader, and heights `ζ` with the invariant and the floor, which never rise. -/
theorem run_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l ∧ Evt w.1.col (δ / α) (placesAt r α c t) (aimsAt r α c t)
        (placesAt r α c (t + 1)) (aimsAt r α c (t + 1))) ∧
      ∀ t ≥ s, SevenHeightFinal.Quiet r α c s t → ∃ ζ : ℕ → ℝ, (∀ u, s ≤ u → u ≤ t →
        (geo ho hn w.1.col hle).Inv ρ (ζ u) (hts l (placesAt r α c u)) (hts l (aimsAt r α c u)) (placesAt r α c u l) (aimsAt r α c u l) ∧
        ∀ f, row (ζ u) (palette w.1.col).card ≤ hts l (aimsAt r α c u) f) ∧ ∀ u, s ≤ u → u < t → ζ (u + 1) ≤ ζ u := by
  obtain ⟨e, l, hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  refine ⟨e, l, hle, h1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base =>
    intro hO
    obtain ⟨Z, hZ⟩ := h3 s le_rfl hO
    refine ⟨fun _ => Z, fun u a b => ?_, fun u a b => absurd b (not_lt.2 a)⟩
    obtain rfl := le_antisymm b a
    refine ⟨hZ, fun f => ?_⟩
    have a1 := (hD.1.2 f.1 ((inner_ne ho (by omega) (h1 u le_rfl).1 (h1 u le_rfl).2.1).2 f.2)).1
    have a2 := SevenColumnHeight.row_le (Ξ := Z) ((rk_pos (mem_palette w.1.col l)).trans (rk_le _ _))
    exact a2.trans (le_trans (by linarith [hZ.1.high]) a1)
  | succ t ht ih =>
    intro hO
    obtain ⟨ζ, h, hm⟩ := ih (hO.sub (Nat.le_succ t))
    obtain ⟨hW, hF⟩ := hO t ht (Nat.lt_succ_self t)
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    obtain ⟨a, b⟩ := h t ht le_rfl
    obtain ⟨Z', hZ, a', b'⟩ := evt_floor ho hn hle hc h2 w.2.2.2 hl hW (div_pos hδ hFr.1).le a b hE hF
    refine ⟨fun u => if u ≤ t then ζ u else Z', fun u h1 h2 => ?_, fun u h1 h2 => ?_⟩
    · by_cases hu : u ≤ t
      · simp only [hu, ite_true]; exact h u h1 hu
      · obtain rfl : u = t + 1 := by omega
        simp only [hu, ite_false]; exact ⟨a', b'⟩
    · by_cases hu : u + 1 ≤ t
      · simp only [hu, show u ≤ t by omega, ite_true]; exact hm u h1 (by omega)
      · obtain rfl : u = t := by omega
        simp only [hu, le_refl, ite_true, ite_false]; exact hZ

/-- **At most two followers lose rows, and at most `2 (κ - 1)` rows are lost**, for all odd `n ≥ 7`.  From a dropped row on, up to the first complete
break (with this time), as long as no robot gets a new target by a last view, there are heights `ζ` that never rise, at most `1/10` below the row,
such that at each time no target is below the row of the last rank and the loss is at most `2 (κ - 1)`.  All followers that have a target below their
right row **at any of these times** are at distance `1` from the middle column, so there are at most two. -/
theorem bound (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : SevenHeightFinal.Quiet r α c s t) :
    ∃ (l : Fin w.1.n) (ζ : ℕ → ℝ), (∀ u, s ≤ u → Leads (placesAt r α c u) 0 l) ∧ (∀ u, s ≤ u → u < t → ζ (u + 1) ≤ ζ u) ∧
      (∀ u, s ≤ u → u ≤ t → Under r α c ρ (ζ u) u ∧ (∀ f, f ≠ l → row (ζ u) (palette w.1.col).card ≤ (aimsAt r α c u f).2) ∧
        lost w.1.col l (ζ u) (aimsAt r α c u) ≤ 2 * ((palette w.1.col).card - 1)) ∧
      (∀ f, f ≠ l → (∃ u, s ≤ u ∧ u ≤ t ∧ (aimsAt r α c u f).2 < rowOf w.1.col (ζ u) f) → |(placesAt r α c s f).1| = 1) ∧
      (Finset.univ.filter fun f => f ≠ l ∧ ∃ u, s ≤ u ∧ u ≤ t ∧ (aimsAt r α c u f).2 < rowOf w.1.col (ζ u) f).card ≤ 2 := by
  have h5 : 5 ≤ w.1.n := by omega
  obtain ⟨e, l, hle, h1, h3⟩ := run_floor hδ hr ho hn h2 hFr hD
  obtain ⟨ζ, h, hm⟩ := h3 t ht hO
  obtain ⟨hcs, hls, -⟩ := h1 s le_rfl
  have hU : ∀ u, s ≤ u → u ≤ t → Under r α c ρ (ζ u) u := fun u a b => under_of ho hn hle (h1 u a).1 (h1 u a).2.1 (h u a b).1
  have key : ∀ f, f ≠ l → (∃ u, s ≤ u ∧ u ≤ t ∧ (aimsAt r α c u f).2 < rowOf w.1.col (ζ u) f) → |(placesAt r α c s f).1| = 1 := by
    rintro f hf ⟨u, a, b, hlt⟩
    have hi := (inner_ne ho h5 hcs hls).2 hf
    have hi' := (inner_ne ho h5 (h1 u a).1 (h1 u a).2.1).2 hf
    have ex := same_x h5 hcs (h1 u a).1 hi
    refine le_antisymm (not_lt.1 fun h => ?_) (SevenSideEnds.col_far ho (SevenSideEnds.onCol_of h5 hcs hi) (SevenSideEnds.foll_of hi))
    exact absurd ((hU u a b).row f hi' (by rw [ex]; exact h)) (not_le.2 hlt)
  have two : (Finset.univ.filter fun f => f ≠ l ∧ ∃ u, s ≤ u ∧ u ≤ t ∧ (aimsAt r α c u f).2 < rowOf w.1.col (ζ u) f).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (t := {(1 : ℝ), -1}) (fun f => (placesAt r α c s f).1) (fun f hf => ?_) fun f hf g hg hfg => ?_).trans
      Finset.card_le_two
    · obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hf
      rcases (abs_eq zero_le_one).1 (key f a b) with h | h <;> simp [h]
    · exact SevenSideEnds.same_col h5 hcs ((inner_ne ho h5 hcs hls).2 (Finset.mem_filter.1 hf).2.1)
        ((inner_ne ho h5 hcs hls).2 (Finset.mem_filter.1 hg).2.1) hfg
  refine ⟨l, ζ, fun u a => (h1 u a).2.1, hm, fun u a b => ?_, key, two⟩
  have fl : ∀ f, f ≠ l → row (ζ u) (palette w.1.col).card ≤ (aimsAt r α c u f).2 := fun f hf => (h u a b).2 ⟨f, hf⟩
  refine ⟨hU u a b, fl, lost_le fl ((Finset.card_le_card fun f hf => ?_).trans two)⟩
  obtain ⟨-, d, d'⟩ := Finset.mem_filter.1 hf
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, d, u, a, b, d'⟩

/-- Seven robots have at most three colours, since every colour is there twice. -/
theorem seven_colours (h7 : w.1.n = 7) : ((palette w.1.col).card : ℝ) ≤ 3 := by
  have := two_colours_le w
  exact_mod_cast (by omega : (palette w.1.col).card ≤ 3)

/-- **Seven robots lose at most `4` rows** before the first complete break, at each time, under a height that is at most `1/10` below the dropped row; also
under the fixed height `ρ - 1/10`. -/
theorem bound_seven (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : SevenHeightFinal.Quiet r α c s t) :
    ∃ l, Leads (placesAt r α c t) 0 l ∧ lost w.1.col l (ρ - 1 / 10) (aimsAt r α c t) ≤ 4 ∧
      ∃ Z, Under r α c ρ Z t ∧ lost w.1.col l Z (aimsAt r α c t) ≤ 4 := by
  obtain ⟨l, ζ, hl, -, h, -⟩ := bound hδ hr (by rw [h7]; decide) h7.ge h2 hFr hD ht hO
  obtain ⟨a, -, b⟩ := h t ht le_rfl
  have b' : lost w.1.col l (ζ t) (aimsAt r α c t) ≤ 4 := b.trans (by linarith [seven_colours h7])
  exact ⟨l, hl t ht, (lost_mono a.low).trans b', ζ t, a, b'⟩

/-- **The first event after a quiet time, whatever the views are**: the loss is at most `2 (κ - 1) + 1/4`.  In particular this holds after the first new
target by a last view. -/
theorem bound_next (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : SevenHeightFinal.Quiet r α c s t)
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    ∃ l Z, Leads (placesAt r α c (t + 1)) 0 l ∧ (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧
      lost w.1.col l Z (aimsAt r α c (t + 1)) ≤ 2 * ((palette w.1.col).card - 1) + 1 / 4 := by
  by_cases hq : SevenHeightFinal.Quiet r α c s (t + 1)
  · obtain ⟨l, ζ, hl, -, h, -⟩ := bound hδ hr ho hn h2 hFr hD (by omega) hq
    obtain ⟨a, -, b⟩ := h (t + 1) (by omega) le_rfl
    exact ⟨l, ζ (t + 1), hl _ (by omega), ⟨a.low, a.high⟩, by linarith⟩
  · obtain ⟨l, ζ, hl, -, h, -⟩ := bound hδ hr ho hn h2 hFr hD ht hO
    obtain ⟨a, -, b⟩ := h t ht le_rfl
    obtain ⟨e, l', hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
    obtain ⟨hc, hl', hE⟩ := h1 t ht
    obtain rfl := Settle.lead_one (by omega) hc (hl t ht) hl'
    obtain ⟨Z, hZ⟩ := h3 t ht hO
    refine ⟨l, ζ t, hl _ (by omega), ⟨a.low, a.high⟩, ?_⟩
    -- the last event is a new target by a last view
    have hE' : ∃ i, LastView w.1.col (placesAt r α c t) i ∧ aimsAt r α c (t + 1) i ≠ aimsAt r α c t i := by
      by_contra hno
      push Not at hno
      refine hq fun u h1 h2 => ?_
      rcases (Nat.lt_succ_iff.1 h2).lt_or_eq with h | rfl
      · exact hO u h1 h
      · exact ⟨hW, fun i hi hL => hi (hno i hL)⟩
    obtain ⟨i, hL, hi⟩ := hE'
    rcases hE with ⟨-, h4⟩ | ⟨-, -, -, -, -, -, h4⟩ | ⟨j, -, hy, hj, Q, σ, s', hQ, hs, hT⟩
    · exact absurd (by rw [h4]) hi
    · exact absurd (by rw [h4]) hi
    refine (lost_one (i := j) (d := 1 / 4) (by norm_num) hj fun hjl => ?_).trans (add_le_add b le_rfl)
    have hij : i = j := by
      by_contra hne
      exact hi (hj i hne)
    subst hij
    rw [hy]
    rcases SevenHeightFinal.foll_event ho hn hle hc hl' hW (div_pos hδ hFr.1).le ⟨i, hjl⟩ hQ hs hT with hk | ⟨Ξ, k, Ξ', hC, -⟩ | ⟨-, h4⟩
    · have hk : (aimsAt r α c (t + 1) i).2 = (placesAt r α c t i).2 := hk
      linarith
    · -- with the leader on the middle column no signal is there
      exfalso
      have h0 : (placesAt r α c t l).1 = 0 := hL.1 0 l hl'
      have := hC.sig.1
      rw [h0, one_mul] at this
      have a1 := ((geo ho hn w.1.col hle).pos ⟨i, hjl⟩ k hC.rank.1 hC.rank.2).1
      rcases (geo ho hn w.1.col hle).side ⟨i, hjl⟩ with h | h <;> rw [h] at this <;> linarith
    · linarith [(abs_le.1 h4).1]

/-- For seven robots the loss right after a quiet time is at most `17/4`. -/
theorem bound_next_seven (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ht : s ≤ t) (hO : SevenHeightFinal.Quiet r α c s t)
    (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    ∃ l Z, Leads (placesAt r α c (t + 1)) 0 l ∧ (ρ - 1 / 10 ≤ Z ∧ Z ≤ ρ) ∧ lost w.1.col l Z (aimsAt r α c (t + 1)) ≤ 17 / 4 := by
  obtain ⟨l, Z, a, b, d⟩ := bound_next hδ hr (by rw [h7]; decide) h7.ge h2 hFr hD ht hO hW
  exact ⟨l, Z, a, b, d.trans (by linarith [seven_colours h7])⟩

end SevenLossBound

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
