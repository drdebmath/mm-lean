module

public import MobilityMatters.Survey.Separation.Async.SevenRestingView

@[expose] public section

/-!
# Seventh revision for `separation/async`: the first last view with a pending target of the leader, under `Quiet` (odd `n ≥ 7`)

Hub task 7330, continues task 7324 (`Async/SevenRestingView.lean`), item 2 of its list.  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189.  **The program is our own revised program**, the
seventh revision (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that the paper is right or wrong.  No survey
row is booked.

`SevenPendingView.pending_view_ends` (task 7310) asked what the target of the leader can be at the first last view, but under
`SevenColumnHeight.Open`, which excludes every last view (`SevenRestingView.open_no_last`).  Here is the statement under the weaker
`SevenHeightFinal.Quiet`: before the time no complete break, and no robot gets a new target by a last view.  Heights are in units of the
spacing, `κ` is the number of colours, `Z` is the fixed height of the second phase.

**The answer** (`pending_quiet_ends`).  At a last view, of any robot, after a call of a follower at distance at least 3:

1. **Which targets.**  The leader is on `(0, Z)`.  It rests, or its target is `(τ, Z)` with `0 < |τ| ≤ 1/2`.  It is never on its way out to a
   signal (`no_pending_signal`).
2. **The end.**  With a target sideways the start ends in a settled complete break within `2 + 2 N` epochs, where
   `3 κ + 4 ≤ N min (δ/α, 1/10)`; `N = 40 * epochs` is enough (`SevenRestingView.resting_enough`).  There is no exact chain against it.
3. **A viewer not at home.**  Then the start ends in this way within `3 + 2 N` epochs, whether the leader rests or not, and whatever robot acts
   first.

**Hypotheses, not proved**: `Dropped` at the start; `FarCall`; that a robot has a last view, and `Quiet` up to it; in 3 that the viewer is not at
home.  No theorem in this file says that a run meets them together, but one does:
`SevenQuietInstance.quiet_instance` (task 7334), an admitted run from idle robots (`n = 7`, three colours).  So the results are not vacuous.
If the leader looks next in such a run, all hypotheses hold one event later with a target sideways (`resting_then_pending`); so an instance of
`resting_view_ends` with a viewer not at home gives one of the case sideways, once its next event is a look of the leader.

| source | Lean | status |
|---|---|---|
| ours: one event of the second phase, in which no robot with a last view gets a new target, gives no pending signal | `SevenPendingQuiet.quiet_next` | PROVED for odd `n ≥ 7`, for a state `Apart` that has no complete break |
| ours: the same for the first phase | `SevenPendingQuiet.first_quiet` | PROVED (same, for a state `First`) |
| ours: after a far call every state is `Apart`, with one height | `SevenPendingQuiet.run_apart` | PROVED under `Dropped`, `Quiet`, `FarCall` |
| ours, on p. 188, final phase: items 1 to 3 above | `SevenPendingQuiet.pending_quiet_ends` | PROVED under `Dropped`, `Quiet`, `FarCall`, a last view; item 3 also: the viewer is a follower not at home |
| ours: no pending signal at a last view | `SevenPendingQuiet.no_pending_signal` | PROVED under `Dropped`, `Quiet`, `FarCall`, a last view |
| ours: from a resting leader and a viewer not at home, a look of the leader gives the case sideways, with all hypotheses | `SevenPendingQuiet.resting_then_pending` | PROVED under the hypotheses of `resting_view_ends`; the leader looks at `t` |
| ours: an instance of all hypotheses, here or in `resting_view_ends` | none | NOT STATED, open |
| ours: a run from a frame reaches such a view | none | NOT STATED, open |

## The proof

* **No pending signal.**  `SevenPendingView.Fresh` says that no leader is on its way out to a follower that was called before.  At a last view
  with the leader on `(0, Z)` all followers are low, so a leader on its way out would go to a called one.  `Fresh` was shown for events without
  any view of the final phase; but a look that changes a target is, under `Quiet`, not a last view, and for such looks
  `SevenHeightFinal.lead_event` and `foll_event` give the same cases.
* **A lost leader on the middle column.**  Its target is beside this column (`Firm` of task 7324), so it does not look there, and no follower is
  called there, since the leader is not at a signal.  So views of the final phase do no harm.  Off this column `SevenHeightBreak.away_next` needs
  no hypothesis on them.
* **The end** is `SevenPendingView.way_over` and `SevenRestingView.held_over`.

## Search

Own random walks with the literal rules (field numbers as images modulo two 61-bit primes, signs by long double), about 8 CPU-minutes, made after
the plan and next to the proof, not before it; random, so not complete.  Every start is **an idle level row**, none is planted.

* `n = 7`, two colours: 9359 walks; `n = 7`, three colours: 15146; `n = 9`, three colours: 1360.  All had a far call.  At the last views under
  `Quiet` after it, the leader always rested and the viewer was the leader or at home.  No target sideways, none on a signal, no viewer that is
  not at home, and no look of the leader without a sound view.
* So this search did not meet the chain of task 7324, whose first step off the row is an idle loss taken from `Async/SevenIdleLoss.lean`, and
  it says nothing for or against an instance.
* **Control**: the homecoming of task 7160 (`n = 6`) was met by the same rules 1336 times in 20 seconds.

The searches of tasks 7310 and 7324 have planted starts too: 2306 walks with targets sideways, all ended in a complete break.  The theorems do not
use any search.

## What is left (a flat list)

1. An instance of all hypotheses of `pending_quiet_ends`, and of `resting_view_ends`, as a theorem (item 2 of the task).
2. Whether a run from a frame reaches such a view, and one with a target sideways (item 3 of the task).
3. A run in which a robot gets a new target by a last view before the time here (`Quiet` fails).
4. A last view with a resting leader and a viewer at home, and a first last view in the first phase.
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

namespace SevenPendingQuiet

open Settle (Cells same_lead inner_at inner_or lead_one lead_iff)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd unit_event Toward)
open SevenRowRest (cells_run Dropped)
open SevenCalledEnds (inner_ne)
open SevenColumnHeight (Evt Team' geo hts col_dist FixedAt FarCall fixed_of Geo Mix FinX)
open SevenHeightFinal (LastView)
open SevenHeightBreak (Sec Away away_next away_of_near down_flat evt_lead)
open SevenAfterFinal
open SevenFollowerView
open SevenPendingView
open SevenRestingView

section grid

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {l i : Fin n} {col : Fin n → Fin m} {ρ Z q : ℝ}

/-- **The second phase, without a pending signal**: in order with `Fresh`, so that no leader goes out to a follower that was called before; or
the leader goes away, and on the middle column its target is beside this column. -/
def Apart (ho : Odd n) (hn : 7 ≤ n) (col : Fin n → Fin m) (hle : ((e l : ℕ) : ℝ) = half n) (ρ Z : ℝ) (x y : Fin n → ℝ × ℝ) : Prop :=
  Ordered ho hn col hle ρ Z x y ∨ Away ho hn col hle ρ Z x y ∧ ((x l).1 = 0 → (y l).1 ≠ 0)

theorem Apart.sec {ho : Odd n} {hn : 7 ≤ n} {hle : ((e l : ℕ) : ℝ) = half n} (h : Apart ho hn col hle ρ Z x y) :
    Sec (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) := h.elim (·.1) (·.1.1)

/-- Such a state is firm. -/
theorem Apart.firm {ho : Odd n} {hn : 7 ≤ n} {hle : ((e l : ℕ) : ℝ) = half n} (h : Apart ho hn col hle ρ Z x y) :
    Stage ho hn col hle ρ Z x y ∧ Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) := by
  have hs := h.sec
  have hf : Firm (geo ho hn col hle) ρ Z (hts l x) (hts l y) (x l) (y l) := by
    rcases h with h | ⟨h, h0⟩
    · exact ⟨⟨hs.two, hs.one, .inl h.2.1⟩, .inl h.2.1⟩
    · exact ⟨⟨hs.two, hs.one, .inr h.2.1⟩, .inr ⟨h.2.1, h0⟩⟩
  exact ⟨⟨⟨hs.base, .inr hf.1⟩, hs.floor, .inr hf⟩, hf⟩

/-- A look that keeps the target of the one robot that looks changes nothing. -/
theorem same_aims (hne : ∀ j, j ≠ i → y' j = y j) (h : y' i = y i) : y' = y := funext fun j => by
  by_cases hj : j = i
  · rw [hj, h]
  · exact hne j hj

/-- The heights of the targets, if the one robot that looks stays at its height. -/
theorem same_hts (hne : ∀ j, j ≠ i → y' j = y j) (h : (y' i).2 = (y i).2) : hts l y' = hts l y := funext fun j => by
  show (y' j.1).2 = (y j.1).2
  by_cases hj : j.1 = i
  · rw [hj, h]
  · rw [hne j.1 hj]

/-- **One event of the second phase under `Quiet`**: a robot with a last view gets no new target. -/
theorem quiet_next (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e) (hc' : Cells x' e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (hF : ∀ i, LastView col x i → y' i = y i) (h : Apart ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') :
    Apart ho hn col hle ρ Z x' y' := by
  obtain ⟨hst, hfi⟩ := h.firm
  obtain ⟨Z', st, hk⟩ := stage_next ho hn hle hc h2 htw hl hW hq hF hst hE
  obtain ⟨hZ, hfi'⟩ := hk hfi
  rw [hZ] at st
  have hs' : Sec (geo ho hn col hle) ρ Z (hts l x') (hts l y') (x' l) (y' l) := ⟨st.1.1, st.2.1, hfi'.1.1, hfi'.1.2.1⟩
  have hl' : Leads x' 0 l := same_lead (by omega) hc hc' hl
  rcases h with h | ⟨hA, hm⟩
  · have h' := h
    obtain ⟨hs, hG, hf⟩ := h
    rcases hfi'.2 with g' | ⟨L', m'⟩
    swap
    · -- the leader is lost now
      right
      obtain ⟨β, ⟨b0, b1⟩, hM⟩ := evt_lead hE l
      obtain ⟨g, a, a', -, ha, ha', r, r', -⟩ := hG
      have rg := (geo ho hn col hle).rank g
      obtain ⟨c1, -, -, c2⟩ := r.box rg.1 rg.2 ha.1 ha.2
      obtain ⟨d1, -, -, d2⟩ := r'.box rg.1 rg.2 ha'.1 ha'.2
      rw [abs_le] at c2 d2
      refine ⟨away_of_near ho hn hle hc' hl' hs' L' ?_ ?_, m'⟩
      · refine lt_of_le_of_lt (b := (1 : ℝ) / 3) (abs_le.2 ⟨?_, ?_⟩) (by norm_num) <;> rw [hM.1]
        · exact SevenColumnHeight.mix_low b0 b1 c2.1 d2.1
        · exact SevenColumnHeight.mix_high b0 b1 c2.2 d2.2
      · rw [hM.2]; exact (SevenColumnHeight.mix_high b0 b1 c1 d1).trans hs.base.high
    rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hstp, hT⟩
    · exact .inl h'
    · refine .inl ⟨hs', g', ?_⟩
      by_cases hil : i = l
      · subst hil
        have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
        rw [e1]
        exact fresh_go hG hf ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩ b1
      · rw [hne l (Ne.symm hil)]
        exact fresh_fall hf fun f => (SevenColumnFixed.move_foll (hs.base.yx f) b0 b1 hi hne).1
    · by_cases hLV : LastView col x' i
      · rw [same_aims hne (hF i hLV)]; exact .inl h'
      by_cases hil : i = l
      · subst hil
        have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
        have hB := hs.base
        have hG' := hG
        rw [hy] at hB hG'
        have hT2 : (geo ho hn col hle).Two ρ Z (hts i x') (hts i y) (x' i) (x' i) := ⟨hs.two, hs.one, .inl hG'⟩
        obtain ⟨b1, b2⟩ := hG'.high hB
        rcases SevenHeightFinal.lead_event ho hn hle hc h2 htw hl hW hLV hQ hstp hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hK, hno⟩
        · refine absurd ?_ (hT2.no_home hB hH)
          intro hp
          rw [hp] at b2; norm_num at b2
        · obtain rfl := hS.snd.fixed hs.two (by linarith [hB.high])
          refine .inl ⟨hs', g', ?_⟩
          rw [e1]
          exact fresh_sees hs.two hs.one (fun f hf' => (hf.1 f hf').imp id (Or.imp id And.left)) hS
        · obtain ⟨-, -, d⟩ := hT2.brk hB hK (hno Z)
          by_cases hm : (x' i).1 = 0 → (y' i).1 ≠ 0
          · refine .inr ⟨away_of_near ho hn hle hc hl hs' (by rw [e1]; exact d) (by linarith) ?_, hm⟩
            obtain ⟨g, a, a', -, ha, -, r, -⟩ := hG
            exact (r.box ((geo ho hn col hle).rank g).1 ((geo ho hn col hle).rank g).2 ha.1 ha.2).1.trans hB.high
          · push Not at hm
            have := lost_mid d hm.1 hm.2
            rw [same_aims hne (this.trans hy.symm)]; exact .inl h'
      · refine .inl ⟨hs', g', ?_⟩
        rw [hne l (Ne.symm hil)]
        rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hstp hT with hk | ⟨Ξ, k, Ξ', hC, -⟩ | ⟨hv, -⟩
        · rw [same_hts hne (by rw [hy]; exact hk)]; exact hf
        · exact fresh_call hs hG hf (fun j hj => by unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]) hC
        · exact absurd hv hLV
  · by_cases x0 : (x l).1 = 0
    · -- the leader is on the middle column, its target is beside it: it does not look
      have y0 := hm x0
      have hA' := hA
      obtain ⟨hs, hL, hρ, -⟩ := hA
      rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hstp, hT⟩
      · exact .inr ⟨hA', hm⟩
      · by_cases hil : i = l
        · subst hil
          have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
          have hM : Mix (x i) (y' i) (x' i) β := ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩
          have hL' : (geo ho hn col hle).Lost ρ Z (hts i x') (hts i y') (x' i) (y' i) := by rw [e1]; exact hL.go hM b0 b1
          obtain ⟨_, _, t, ht, ⟨o1, -⟩ | ⟨⟨o1, o2⟩, o3, o4, -⟩⟩ := hL
          · rw [x0, mul_zero] at o1; norm_num at o1
          · have e2 : (x' i).2 = (x i).2 := by rw [hM.2, o3]; ring
            refine .inr ⟨⟨hs', hL', by rw [e2]; exact hρ, fun h0 => down_flat ho hn hle hc' hl' hs' ht ?_ ?_ (by rw [e2, o3]) (by rw [e2]; exact o4)
              (by rw [e2]; exact hρ) h0⟩, fun _ => y0⟩
            · exact hM.low b0 b1 o1 (o1.trans o2)
            · have := SevenColumnHeight.mix_high b0 b1 o2 (le_refl (t * (y' i).1))
              rw [hM.1]; linarith
        · have e1 : x' l = x l := hne l (Ne.symm hil)
          have hL' := hL.fall fun f => (SevenColumnFixed.move_foll (hs.base.yx f) b0 b1 hi hne).1
          rw [← e1] at hL'
          exact .inr ⟨⟨hs', hL', by rw [e1]; exact hρ, fun h0 => absurd (by rw [e1]; exact x0) h0⟩, fun _ => y0⟩
      · have hil : i ≠ l := by
          rintro rfl
          exact y0 (by rw [hy]; exact x0)
        have e2 : y' l = y l := hne l (Ne.symm hil)
        rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hstp hT with hk | ⟨Ξ, k, Ξ', hC, -⟩ | ⟨hv, -⟩
        · have e1 : hts l y' = hts l y := same_hts hne (by rw [hy]; exact hk)
          exact .inr ⟨⟨hs', by rw [e1, e2]; exact hL, hρ, fun h0 => absurd x0 h0⟩, fun _ => by rw [e2]; exact y0⟩
        · exact absurd x0 (ray_off ho hn hle hC.rank.1 hC.rank.2 hC.sig)
        · rw [same_aims hne (hF i hv)]; exact .inr ⟨hA', hm⟩
    · refine .inr ⟨away_next ho hn hle hc hc' hl hW (fun h => absurd h x0) hq hA hE, fun h0 => ?_⟩
      rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, -, -, -, -, rfl⟩ | ⟨i, rfl, -⟩
      · exact absurd h0 x0
      · exact lost_off hA.2.1 x0
      · exact absurd h0 x0

/-- **One event of the first phase under `Quiet`.** -/
theorem first_quiet (ho : Odd n) (hn : 7 ≤ n) (hle : ((e l : ℕ) : ℝ) = half n) (hc : Cells x e)
    (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hl : Leads x 0 l) (hW : ¬ ∃ h, WaitX x h) (hq : 0 ≤ q)
    (hF : ∀ i, LastView col x i → y' i = y i) (h : SevenPendingView.First ho hn col hle ρ Z x y) (hE : Evt col q x y x' y') :
    ∃ Z', SevenPendingView.First ho hn col hle ρ Z' x' y' ∨ Ordered ho hn col hle ρ Z' x' y' := by
  have h' := h
  obtain ⟨hB, hf, h1⟩ := h
  have hI : (geo ho hn col hle).Inv ρ Z (hts l x) (hts l y) (x l) (y l) := ⟨hB, .inl h1⟩
  have hf' := quiet_floor ho hn hle hc hl hW hq hI hf hF hE
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hi, hne, rfl⟩ | ⟨i, rfl, hy, hne, Q, σ, s, hQ, hst, hT⟩
  · exact ⟨Z, .inl h'⟩
  · by_cases hil : i = l
    · subst hil
      have e1 : hts i x' = hts i x := funext fun f => by unfold hts; rw [hne f.1 f.2]
      obtain ⟨a, b, -⟩ := hI.go (β := β) (p' := x' i) ⟨by rw [hi, part_fst], by rw [hi, part_snd]⟩ b0 b1
      exact ⟨Z, .inl (by unfold SevenPendingView.First; rw [e1]; exact ⟨a, hf', b h1⟩)⟩
    · have key : ∀ f : Team' l, hts l x' f ≤ hts l x f ∧ hts l y' f ≤ hts l x' f := fun f =>
        SevenColumnFixed.move_foll (hB.yx f) b0 b1 hi hne
      obtain ⟨a, b, -⟩ := hI.fall (fun f => (key f).1) fun f => (key f).2
      exact ⟨Z, .inl (by unfold SevenPendingView.First; rw [hne l (Ne.symm hil)]; exact ⟨a, hf', b h1⟩)⟩
  · by_cases hLV : LastView col x' i
    · rw [same_aims hne (hF i hLV)]; exact ⟨Z, .inl h'⟩
    by_cases hil : i = l
    · subst hil
      have e1 : hts i y' = hts i y := funext fun f => by unfold hts; rw [hne f.1 f.2]
      rw [hy] at hB h1
      rcases SevenHeightFinal.lead_event ho hn hle hc h2 htw hl hW hLV hQ hst hT with ⟨H, hH⟩ | ⟨Ξ, hS⟩ | ⟨hK, -⟩
      · obtain ⟨a, b⟩ := h1.home hB hH
        rw [← e1] at a b
        exact ⟨Z, .inl ⟨a, hf', b⟩⟩
      · obtain ⟨Z', -, a, b⟩ := h1.look hB hS
        have a' := a
        rw [← e1] at a b
        rcases b with b | ⟨b2, b1, b | b⟩
        · exact ⟨Z', .inl ⟨a, hf', b⟩⟩
        · obtain rfl := hS.snd.fixed b2 (by linarith [(b.high a).1, a.high])
          exact ⟨Ξ, .inr ⟨⟨a, hf', b2, b1⟩, b, fresh_sees b2 b1 (fun f hf => .inl (by rw [e1]; exact h1.1 f hf)) hS⟩⟩
        · rw [e1] at b
          exact absurd hS fun hS => b.still.no_look (a'.sink a'.low le_rfl a'.xZ a'.hp) b2 hS
      · obtain ⟨a, b⟩ := h1.brk hB hK
        rw [← e1] at a b
        exact ⟨Z, .inl ⟨a, hf', b⟩⟩
    · have e2 : y' l = y l := hne l (Ne.symm hil)
      have hj : ∀ j : Team' l, j ≠ ⟨i, hil⟩ → hts l y' j = hts l y j := fun j hj => by
        unfold hts; rw [hne j.1 fun h => hj (Subtype.ext h)]
      rcases SevenHeightFinal.foll_event ho hn hle hc hl hW hq ⟨i, hil⟩ hQ hst hT with hk | ⟨Ξ, k, Ξ', hC, hS⟩ | ⟨hv, -⟩
      · have e1 : hts l y' = hts l y := same_hts hne (by rw [hy]; exact hk)
        exact ⟨Z, .inl (by unfold SevenPendingView.First; rw [e1, e2]; exact ⟨hB, hf, h1⟩)⟩
      · obtain ⟨Z', -, a, b⟩ := h1.call hB hj hC hS
        exact ⟨Z', .inl (by unfold SevenPendingView.First; rw [e2]; exact ⟨a, hf', b⟩)⟩
      · exact absurd hv hLV

end grid

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ : ℝ} {s t a : ℕ}

/-- **After a call of a follower at distance at least 3, under `Quiet`**, there is no pending signal: the state is `Apart`, with one height. -/
theorem run_apart (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hO : SevenHeightFinal.Quiet r α c s (a + 1)) (hC : FarCall r α c ρ a) :
    ∃ (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (hle : ((e l : ℕ) : ℝ) = half w.1.n) (Z : ℝ),
      (∀ t ≥ s, Cells (placesAt r α c t) e ∧ Leads (placesAt r α c t) 0 l) ∧
      ∀ t ≥ a, SevenHeightFinal.Quiet r α c s t → Apart ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
  have hq := (div_pos hδ hFr.1).le
  obtain ⟨e, l, hle, h1, h3⟩ := SevenHeightFinal.run_held hδ hr ho hn h2 hFr hD
  have keep : ∀ {t}, s ≤ t → SevenHeightFinal.Quiet r α c s (t + 1) → (¬ ∃ h, WaitX (placesAt r α c t) h) ∧
      ∀ i, LastView w.1.col (placesAt r α c t) i → aimsAt r α c (t + 1) i = aimsAt r α c t i := fun {t} ht hO =>
    ⟨(hO t ht (Nat.lt_succ_self t)).1, fun i hL => by by_contra hne; exact (hO t ht (Nat.lt_succ_self t)).2 i hne hL⟩
  have next : ∀ {t Z}, s ≤ t → SevenHeightFinal.Quiet r α c s (t + 1) → Apart ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) →
      Apart ho hn w.1.col hle ρ Z (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := fun {t Z} ht hO h => by
    obtain ⟨hW, hF⟩ := keep ht hO
    obtain ⟨hc, hl, hE⟩ := h1 t ht
    exact quiet_next ho hn hle hc (h1 (t + 1) (by omega)).1 h2 w.2.2.2 hl hW hq hF h hE
  have stage : ∀ t ≥ s, SevenHeightFinal.Quiet r α c s t → ∃ Z, SevenPendingView.First ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) ∨
      Apart ho hn w.1.col hle ρ Z (placesAt r α c t) (aimsAt r α c t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro hO
      obtain ⟨Z, hI⟩ := h3 s le_rfl hO
      obtain ⟨hc, hl, -⟩ := h1 s le_rfl
      exact ⟨Z, .inl (dropped_first ho hn hle hc hl hD hI)⟩
    | succ t ht ih =>
      intro hO
      obtain ⟨Z, h | h⟩ := ih (hO.sub (Nat.le_succ t))
      · obtain ⟨hW, hF⟩ := keep ht hO
        obtain ⟨hc, hl, hE⟩ := h1 t ht
        obtain ⟨Z', h⟩ := first_quiet ho hn hle hc h2 w.2.2.2 hl hW hq hF h hE
        exact ⟨Z', h.imp id .inl⟩
      · exact ⟨Z, .inr (next ht hO h)⟩
  obtain ⟨Z, hZ⟩ := stage a ha (hO.sub (Nat.le_succ a))
  obtain ⟨hc, hl, hE⟩ := h1 a ha
  have start := hZ.resolve_left fun h => far_not_one ho hn hle hc hl hq hE ha hO hC h.1 h.2.2
  refine ⟨e, l, hle, Z, fun t ht => ⟨(h1 t ht).1, (h1 t ht).2.1⟩, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => start
  | succ t ht ih => exact fun hO' => next (ha.trans ht) hO' (ih (hO'.sub (Nat.le_succ t)))

/-- **The first last view with a leader that has a pending target, under `Quiet`**, for odd `n ≥ 7`.  Hypotheses about the run: `Dropped` at
`s`; a call of a follower at distance at least 3 at `a < t`; `Quiet` up to `t` (no complete break, no new target by a last view); at `t` some
robot `i`, the leader or a follower, has a last view.  Then, with the fixed height `Z`, the leader `l` is on `(0, Z)`, and
* it rests, or its target is `(τ, Z)` with `0 < |τ| ≤ 1/2`: **never the way out to a signal**; in the second case some follower is below its
  right row, or `i` has a target above its right row, and within `2 + 2 N` epochs the start is over in a settled complete break;
* if `i` is a follower that is not at home, the start is over in the same way within `3 + 2 N` epochs, whether the leader rests or not. -/
theorem pending_quiet_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) i) :
    ∃ Z, FixedAt r α c ρ Z t ∧ placesAt r α c t l = (0, Z) ∧
      (aimsAt r α c t l = placesAt r α c t l ∨
        ((aimsAt r α c t l).2 = Z ∧ 0 < |(aimsAt r α c t l).1| ∧ |(aimsAt r α c t l).1| ≤ 1 / 2) ∧
        (∃ f, f ≠ l ∧ ((placesAt r α c t f).2 < rowOf w.1.col Z f ∨ f = i ∧ rowOf w.1.col Z f < (aimsAt r α c t f).2)) ∧
        ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + N + N)) t T →
          ∃ u, t ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u) ∧
      (i ≠ l → ¬ AtHome w.1.col (placesAt r α c t) Z i →
        ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) → r.EpochsBetween (1 + (1 + (1 + N + N))) t T →
          ∃ u, t ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u) := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  have fr := p2_frame δ hδ w r hr h5 h2 α c s hFr t hst
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_apart hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  have hA := hI t hat.le hO
  obtain ⟨hS, hF⟩ := hA.firm
  have hw : |(aimsAt r α c t l).1| ≤ 1 / 2 := by
    obtain ⟨-, e', he⟩ := fr
    have a' := (same_lead (x' := aimsAt r α c t) h5 (fun j => (he j).1) (fun j => (he j).2) hl).2
    unfold Wide at a'
    rwa [ite_eq_left rfl] at a'
  obtain ⟨hx, hy⟩ := last_state ho hn hle hc hl hw (hA.imp id And.left) hV
  have ends : Way w.1.col Z (placesAt r α c t) (aimsAt r α c t) l → ∀ N T : ℕ, 3 * ((palette w.1.col).card : ℝ) + 4 ≤ N * min (δ / α) (1 / 10) →
      r.EpochsBetween (1 + (1 + N + N)) t T → ∃ u, t ≤ u ∧ u ≤ T ∧ Settled (placesAt r α c u) (aimsAt r α c u) ∧ Over r α c u :=
    fun k N T hN hT => by
      obtain ⟨u, a1, a2, a3⟩ := way_over hδ hr ho hn h2 fr k hN hT
      exact ⟨u, a1, a2, a3, .inr (.inl a3)⟩
  refine ⟨Z, fixed_of ho hn hle hc hl hS.1 hF.1, hx, hy.imp id fun ⟨k1, k2, k3⟩ => ⟨k1, k2, ends k3⟩, fun hil hH N T hN hT => ?_⟩
  rcases hy with hy | ⟨-, -, k3⟩
  · obtain ⟨u, a1, a2, a3⟩ := held_over hδ hr ho hn h2 fr (held_of ho hn hle hc hl hS hF hil hV hy hH) hN hT
    exact ⟨u, a1, a2, a3, .inr (.inl a3)⟩
  · obtain ⟨C, ⟨C', hC1, hC2⟩, hCT⟩ := epochs_add 1 hT
    have hC2 : C' ≤ C := hC2
    rw [Nat.add_comm 1 (1 + N + N)] at hCT
    have hT' := epochs_early hCT (hC1.1.trans hC2)
    rw [Nat.add_comm (1 + N + N) 1] at hT'
    exact ends k3 N T hN hT'

/-- **No pending signal at a last view**: the leader has its target at its own height. -/
theorem no_pending_signal (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hV : LastView w.1.col (placesAt r α c t) i) :
    (aimsAt r α c t l).2 = (placesAt r α c t l).2 := by
  obtain ⟨Z, -, hx, h, -⟩ := pending_quiet_ends hδ hr ho hn h2 hFr hD ha hC hat hO hl hV
  rcases h with h | ⟨⟨h, -⟩, -⟩
  · rw [h]
  · rw [h, hx]

/-- **A target sideways is as real as a resting leader**: in the case of `SevenRestingView.resting_view_ends` (the leader rests at `t`, the
follower `i` with the last view is not at home), if the leader is the next robot to look, then at `t + 1` all hypotheses hold again: `Quiet` up to
`t + 1`, and a last view of `i`, still not at home; and now the target of the leader is beside the middle column at its height.  So a run of the
one kind has a continuation of the other kind; that there is a run of the one kind is not proved. -/
theorem resting_then_pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 7 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hD : Dropped r α c ρ s) (ha : s ≤ a) (hC : FarCall r α c ρ a) (hat : a < t)
    (hO : SevenHeightFinal.Quiet r α c s t) {l i : Fin w.1.n} (hl : Leads (placesAt r α c t) 0 l) (hil : i ≠ l) (hV : LastView w.1.col (placesAt r α c t) i)
    (hy : aimsAt r α c t l = placesAt r α c t l) (hH : ¬ AtHome w.1.col (placesAt r α c t) (placesAt r α c t l).2 i) (hk : r.Looks t l) :
    SevenHeightFinal.Quiet r α c s (t + 1) ∧ LastView w.1.col (placesAt r α c (t + 1)) i ∧
      ¬ AtHome w.1.col (placesAt r α c (t + 1)) (placesAt r α c (t + 1) l).2 i ∧
      (aimsAt r α c (t + 1) l).2 = (placesAt r α c (t + 1) l).2 ∧ (placesAt r α c (t + 1) l).1 = 0 ∧ (aimsAt r α c (t + 1) l).1 ≠ 0 := by
  have h5 : 5 ≤ w.1.n := by omega
  have hst : s ≤ t := ha.trans hat.le
  have hq := div_pos hδ hFr.1
  obtain ⟨e, l', hle, Z, hcl, hI⟩ := run_apart hδ hr ho hn h2 hFr hD ha (hO.sub hat) hC
  obtain ⟨hc, hl'⟩ := hcl t hst
  obtain rfl := lead_one h5 hc hl hl'
  obtain ⟨hS, hF⟩ := (hI t hat.le hO).firm
  have hx := (foll_rows ho hn hle hc hl hS.1.1 hF.1 hil hV).1
  have x0 : (placesAt r α c t l).1 = 0 := by rw [hx]
  have xZ : (placesAt r α c t l).2 = Z := by rw [hx]
  rw [xZ] at hH
  have hK := held_of ho hn hle hc hl hS hF hil hV hy hH
  obtain ⟨e1, hyl, e3, Q, σ, z, hσ, hQ, hstp, hTo⟩ := SevenHeightBreak.look_sign hδ hr h5 h2 (p2_frame δ hδ w r hr h5 h2 α c s hFr t hst) hk
  rw [hK.break ho hn hle hc hQ hstp] at hTo
  obtain ⟨g1, -, g3, -⟩ := SevenRow.toward_side (r := 1 / 2) hq.le hTo (by rw [x0, zero_mul])
    (by rcases hσ with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_nonpos])
  obtain ⟨-, -, g5⟩ := g3 (by rw [x0, abs_zero]; norm_num)
  have y0 : (aimsAt r α c (t + 1) l).1 ≠ 0 := fun h => by
    rw [h, x0, abs_zero] at g5
    rcases le_max_iff.1 g5 with g5 | g5 <;> linarith
  refine ⟨fun u h1 h3 => ?_, by rw [e1]; exact hV, by rw [e1, xZ]; exact hH, by rw [e1]; exact g1, by rw [e1]; exact x0, y0⟩
  rcases (Nat.lt_succ_iff.1 h3).lt_or_eq with h | rfl
  · exact hO u h1 h
  refine ⟨fun ⟨_, hW, _⟩ => ?_, fun j hj hLj => ?_⟩
  · have := (hW 0 l hl).1
    rw [SevenRow.offs_mid, x0, abs_zero] at this
    norm_num at this
  · by_cases hjl : j = l
    swap
    · exact hj (e3 j hjl)
    subst hjl
    have := (view_rows ho hn hle hc hl hS.1.1 hF.1 hLj).2.1 i hil
    rcases hK.spoil with ⟨-, b, -⟩ | ⟨-, b, -⟩ <;> linarith [this.2.2.1, this.2.2.2.1]

end runs

end SevenPendingQuiet

end
