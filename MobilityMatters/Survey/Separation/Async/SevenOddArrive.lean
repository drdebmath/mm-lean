module

public import MobilityMatters.Survey.Separation.Async.SevenOddEntry
public import MobilityMatters.Survey.Separation.Async.SevenOddMates

/-!
# Seventh revision, seven robots, three colours: two low targets after an `Entry`, and a service that is never `Start (3/50)`

`SevenOddMates.sunk_seven_all` ends every run of seven robots with three colours from the state `Start (3/50)`: the places of a service, **one** follower `a` with a target more than `3/50` below its right row, and no other old target that is
low.  Task 7547 asks whether a run comes to this state after an `Entry`, and whether a second follower with a far target occurs.  **This file answers the second question and gives an obstacle for the first.**
`SevenOddDrain.LooseDrain` stays open, also for `n = 7` and three colours.

**Results.**  Seven robots in the columns `-3, ..., 3`, robot `3` leads; robots `0, 5` have rank `1`, robots `2, 4` rank `2`, robots `1, 3, 6` rank `3`; spacing `1`, `0 < δ ≤ 1/100`; admitted runs from idle robots, with an `Entry`, a state
`Held` at `t₁` and no crowd before `t₁`.

* `two_far`: **two followers can have far targets** at one time after an `Entry`.  At a sound view of a service both stand on their right rows, both targets are more than `9/10` lower, and neither is being served in the sense of
  `Start`.  So "a second far target does not occur after an `Entry`" (item (3) as worded) is false.
* `never_start`: a run comes to a sound view of a service with two low targets, **and at no time from the entry to this view is it in `Start (3/50)`**, for any level and any follower.  One of the two targets is more than `9/10`
  below its row, the other one less than `3/50`.  So at this view neither `sunk_seven_all` nor an earlier use of it applies.
* `low_pair`: the run behind both, for every target `A` with `-7/2 ≤ A < U - 5/2` at which robot `2` is stopped after its wrong call.  `Start.soon`: `Start` is what `sunk_seven_all` needs.

**What this does not say.**  At the last state the start is not over (`last_open`), but nothing is said about the time after it.  So "within a constant times `epochs` the start is over **or** comes to `Start (3/50)`" is **not refuted**, and it is
not proved.  In the run of `two_far` the state `Start (3/50)` very likely holds earlier, at the first good view (by hand, see below), and then `sunk_seven_all` ends that run; this is not claimed in Lean.  `never_start` is the run for which that way out is
closed.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals.  The program is our seventh revision (`RevisedSeven`), not the program of the paper; rule W is ours.  The runs, the
numbers and the states are ours and are not in the paper.

## The run

`τ = π/21`, `C k = cos (k τ) / 3`, `D k = sin (k τ) / 3`; `Z = D 2 - D 3` (about `-0.046`), `V = Z - 1/1000`, `U = V - D 3 + D 2` (about `-0.094`).  Rule W allows `1/10`.  The row is at `0`.

1. The leader comes from `-3/5` and passes `-2/5`.  All followers but robot `2` look and get targets by rule W: robot `4` is stopped at `Z`, the others go to `-1/10`.  The leader stops at `(-C 3, 0)`.
2. It goes straight down to the signal point of robot `2` for the **wrong** rank `3` under `0`.  Robot `2` obeys and **is stopped at the target `A`**: `A = -7/2`, the whole way, for `two_far`; `A = Z - 5/2 - 3/50` for `never_start`.
3. Robot `2` passes its right row under `Z`.  The leader goes sideways to the signal point of robot `2` for its right rank under `Z`; the others come to `Z`.  This view is sound, the first good *Look*.
4. The leader goes home to `(0, Z)`, calls robot `4` for its **right** rank, and goes home again when robot `4` rests on its row under `Z`.
5. It goes towards the signal point of robot `5` and is stopped at the height `V - D 3`.  The others come to `V`, robot `2` to its row under `V`; robot `4` is now `1/1000` above its row, so the view is not sound and the leader goes sideways.
6. It is stopped at the signal point of robot `4` for the **wrong** rank `3` under `V`.  Robot `4`, which was served, obeys again: target `V - 7/2`.
7. Robot `4` passes its row under `U`, the leader goes sideways to the signal point of robot `4` for its right rank under `U`, the others come to `U` and robot `2` to its row under `U`.  The view is sound again.

The whole run costs `2 (D 3 - D 2) + 1/1000`, less than `1/10`.

*Why `Start` never holds in `never_start`* (`Kept`, `Kept.no_start`).  The level of a service is at most `1/3` from the height of the leader.  So the follower with the far target can only be robot `2` or `4`, below `-1`.  Robot `2` stands at `Z - 5/2` or
lower with the target `A`, so its target is at most `3/50` below the row on which it stands.  Robot `4` is low only while robot `2` is low and pending, not on its row at rest, and not being served, since the leader is not on its side.

## Status

`Run δ` is: `0 < δ ≤ 1/100`, the team and the colours above.  `Row` is: `0 ≤ q ≤ 1/100` (`q` is the least distance before an early stop) and `A < U - 5/2`.

| statement | status | hypotheses |
|---|---|---|
| `Start.soon` | PROVED | `Start` at `s`, `0 < δ`, admitted run, `n = 7`, three colours or more, a frame at `s`, `l` leads at `s`, `SevenOddRank.time 7 (δ / α)` epochs |
| `bounds`, `numbers`, `sig_two`, `sig_four`, `sig_five` | PROVED | none |
| `mid_of`, `mid_hts`, `falls`, `lead_goes`, `serves`, `home_look`, `home`, `out`, `obeys`, `side` | PROVED | the places and targets in each statement; literal events for the colours above |
| `part_one` | PROVED | `Row`, `-7/2 ≤ A` |
| `part_home`, `last_sound` | PROVED | none (fixed places) |
| `mid_home` | PROVED | `A < U - 5/2` |
| `part_two`, `part_three`, `part_four` | PROVED | `Row` |
| `srv_level` | PROVED | the places of a service under `v` |
| `Kept.no_start` | PROVED | `Kept A`, `A ≥ Z - 5/2 - 3/50`, and from `Start`: `Srv`, `a ≠ 3`, the place and the target of `a`, the condition on the others |
| `opened_ex`, `Opened.entry` | PROVED | `Run δ`; for `entry` also `Opened` and an admitted run |
| `low_pair` | PROVED | `Run δ`, `-7/2 ≤ A < U - 5/2` |
| `last_open` | PROVED | the last places and targets, `A < U - 5/2` |
| `two_far` | PROVED | `Run δ` |
| `never_start` | PROVED | `Run δ` |
| item (3), "a second far target does not occur after an `Entry`" | REFUTED by `two_far` | |
| item (1), arrival: soon over, or `Start (3/50)`, in time after an `Entry` | OPEN; the run of `never_start` is not a counterexample | |
| item (2), others with old targets of rule W between `3/50` and `1/10` below the level, beside a far target | OPEN in Lean; which step of `sunk_seven_all` uses `3/50` is not answered here; see the remark by hand | |
| item (4), `LooseDrain` for `n = 7` and three colours | OPEN | |

## By hand, not in Lean

*Item (2).*  A wrong call for a lower row at the level `0` or lower, followed by a good view, costs at least `D 3 - D 2`, about `.0464`.  Then a target of rule W, which is at least `-1/10`, is at most about `.0536` below the new level, so less than `3/50`.  This suggests
that `3/50` is wide enough for the targets of rule W, and that what is too narrow is the condition on **called** followers that were stopped early: a target less than `3/50` below the right row, not at rest.

*A form of `Start` for the next step.*  Allow such followers beside `a` (target between `3/50` below the right row and the row, still on the way).  Such a follower spoils every later view when it lands, unless the level sinks by the same amount.
In the run of `never_start` robot `2` lands about `.013` below its row under `U`, and only about `.006` of rule W is left.  So probably there is no further good view, but this is not proved.

No random search was run for this file: the recorded states of task 7521 were not to be replayed, and the run was found by hand and then checked by Lean, event by event.

Limits.  Seven robots, one colouring, spacing `1`.  The lemmas on events and the opening follow `SevenOddEntry`, which has them for two colours only; what does not depend on the colours is imported from there.
Import closure: 152 modules of this library with this file.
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

namespace SevenOddArrive

/-! ## The hypotheses of `sunk_seven_all` as one state -/

section state

open SevenSpan (plc tgt)
open SevenSpanOdd (Srv)
open SevenOddHeld (Dn)
open SevenOddEnter (Soon)
open SevenOddRank (time)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c v : ℝ} {l a : Fin w.1.n} {s T : ℕ}

/-- **The state `Start (3/50)`**: the places and targets that `SevenOddMates.sunk_seven_all` asks for at the time `s`, for the level `v` and the follower `a` with the far target. -/
structure Start (r : SepERun (axesAt δ) program w.1 w.junk) (α c v : ℝ) (l a : Fin w.1.n) (s : ℕ) : Prop where
  srv : Srv w.1.col (plc r α c s) l v
  ly : (tgt r α c s l).2 = (plc r α c s l).2 ∧ 0 ≤ (plc r α c s l).1 * (tgt r α c s l).1 ∧ |(plc r α c s l).1| ≤ |(tgt r α c s l).1|
  ne : a ≠ l
  hx : (plc r α c s a).2 ≤ rowOf w.1.col v a
  far : (tgt r α c s a).2 < rowOf w.1.col v a - 3 / 50
  lo : ∀ j, j ≠ l → row v (palette w.1.col).card ≤ (tgt r α c s j).2 ∧ (tgt r α c s j).2 ≤ (plc r α c s j).2
  ot : ∀ j, j ≠ l → j ≠ a → v - 3 / 50 ≤ (tgt r α c s j).2 ∨ Dn w.1.col (plc r α c s) (tgt r α c s) v j ∨
    (plc r α c s l = signalFor w.1.col (plc r α c s) 0 v j ∧ rowOf w.1.col v j ≤ (tgt r α c s j).2)

/-- `Start` is what `sunk_seven_all` needs. -/
theorem Start.soon (I : Start r α c v l a s) (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (h7 : w.1.n = 7) (k3 : 3 ≤ (palette w.1.col).card)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) : Soon r α c (v * α) s T :=
  SevenOddMates.sunk_seven_all hδ hr h7 k3 hFr hl I.srv I.ly I.ne I.hx I.far I.lo I.ot hE

end state

open Settle (Cells lead_one)
open SevenOver (HomeX WaitX)
open SevenSideEnds (foll_of onCol_of own_zero team_near)
open SevenCalledEnds (inner_ne)
open SevenColumnFixed (View)
open SevenColumnFirst (sight_ex obeys_any)
open SevenLossRun (Act leads_of toward_down goes_down goes_wide serve_order goes_home dest_unit way_one)
open SevenIdleLoss (look_act)
open SevenOddLoose (Go Dip third_unsound)
open Six.Service (InOrder)
open SevenOddEntry (goes_first odd7 seven seat st hts st_l st_f st_cells st_leads seat_two seat_four seat_five far hts_g upd_st upd_lead arrives near_two between)

/-! ## Seven robots, three colours -/

/-- The ranks: robots `0`, `5` have rank `1`; `2`, `4` rank `2`; the leader `3` and `1`, `6` rank `3`. -/
def shade : Fin 7 → Fin 3 := ![0, 2, 1, 2, 1, 0, 2]

theorem shade_twice : ∀ i : Fin 7, ∃ j, j ≠ i ∧ shade j = shade i := by decide

theorem two_shades : ∃ i j : Fin 7, shade i ≠ shade j := ⟨0, 2, by decide⟩

theorem card_shade : (palette shade).card = 3 := by decide

theorem rk_shade (j : Fin 7) : rk (palette shade) (shade j) = (shade j : ℕ) + 1 := by
  have : palette shade = Finset.univ := by unfold palette; decide
  rw [this]; unfold rk; revert j; decide

theorem row_shade (Ξ : ℝ) (j : Fin 7) : rowOf shade Ξ j = Ξ - (((shade j : ℕ) : ℝ) + 3 / 2) := by
  show Ξ - (((rk (palette shade) (shade j) : ℕ) : ℝ) + 1 / 2) = _
  rw [rk_shade]; push_cast; ring

theorem rk_mid {j : Fin 7} (h : j = 2 ∨ j = 4) : rk (palette shade) (shade j) = 2 := by
  rw [rk_shade]; rcases h with rfl | rfl <;> rfl

theorem row_mid {j : Fin 7} (h : j = 2 ∨ j = 4) (Ξ : ℝ) : rowOf shade Ξ j = Ξ - 5 / 2 := by
  show Ξ - (((rk (palette shade) (shade j) : ℕ) : ℝ) + 1 / 2) = _
  rw [rk_mid h]; push_cast; ring

theorem row_far (Ξ : ℝ) (j : Fin 7) : rowOf shade Ξ j ≤ Ξ - 3 / 2 := by
  rw [row_shade]; have := Nat.cast_nonneg (α := ℝ) (shade j : ℕ); linarith

theorem st_team {L : ℝ × ℝ} {h : Fin 7 → ℝ} (hL : |L.1| < 1 / 3) : Team (st L h) shade (Equiv.refl _) :=
  team_near seven odd7 (st_cells (by linarith)) two_shades shade_twice (st_leads (by linarith)) (by
    rw [st_l]; unfold Near; rw [sub_zero]; exact hL)

/-- The angle of the first signal point. -/
def tau : ℝ := Real.pi / 21

/-- Abscissa and depth of the signal point with the number `k`. -/
def C (k : ℕ) : ℝ := Real.cos (k * tau) / 3

@[inherit_doc C]
def D (k : ℕ) : ℝ := Real.sin (k * tau) / 3

/-- The level after the first wrong call. -/
def Z : ℝ := D 2 - D 3

/-- The level at the second wrong call. -/
def V : ℝ := Z - 1 / 1000

/-- The level after the second wrong call. -/
def U : ℝ := V - D 3 + D 2

/-- The part of the way to the signal point of robot `5` after which the leader is stopped. -/
def part : ℝ := (D 3 + 1 / 1000) / D 4

/-- Bounds for the signal points. -/
theorem bounds : (0.316 ≤ C 2 ∧ C 2 ≤ 0.32) ∧ (0.298 ≤ C 3 ∧ C 3 ≤ 0.303) ∧ (0.27 ≤ C 4 ∧ C 4 ≤ 0.28) ∧ (0.097 ≤ D 2 ∧ D 2 ≤ 0.0995) ∧
    (0.143 ≤ D 3 ∧ D 3 ≤ 0.147) ∧ (0.185 ≤ D 4 ∧ D 4 ≤ 0.19) ∧ (0.045 ≤ D 3 - D 2 ∧ D 3 - D 2 ≤ 0.048) := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  have t1 : 0.14959 ≤ tau := by unfold tau; linarith
  have t2 : tau ≤ 0.1496 := by unfold tau; linarith
  have s1 : 0.1487 ≤ Real.sin tau := by
    have h := Real.sin_gt_sub_cube (x := tau) (by linarith)
    have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ tau) t2 3
    norm_num at this h ⊢
    linarith
  have s2 : Real.sin tau ≤ 0.1496 := (Real.sin_lt (by linarith)).le.trans t2
  have c0 : 0 < Real.cos tau := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h3 := Real.sin_sq_add_cos_sq tau
  have a2 : C 2 = Real.cos (2 * tau) / 3 := by unfold C; push_cast; rfl
  have a3 : C 3 = Real.cos (3 * tau) / 3 := by unfold C; push_cast; rfl
  have a4 : C 4 = Real.cos (2 * (2 * tau)) / 3 := by unfold C; push_cast; ring_nf
  have b2 : D 2 = Real.sin (2 * tau) / 3 := by unfold D; push_cast; rfl
  have b3 : D 3 = Real.sin (3 * tau) / 3 := by unfold D; push_cast; rfl
  have b4 : D 4 = Real.sin (2 * (2 * tau)) / 3 := by unfold D; push_cast; ring_nf
  rw [Real.sin_two_mul (2 * tau), Real.sin_two_mul, Real.cos_two_mul] at b4; rw [Real.cos_two_mul (2 * tau), Real.cos_two_mul] at a4
  rw [Real.sin_two_mul] at b2; rw [Real.cos_two_mul] at a2; rw [Real.sin_three_mul] at b3; rw [Real.cos_three_mul] at a3
  generalize Real.sin tau = s at *
  generalize Real.cos tau = c at *
  obtain ⟨u1, u2⟩ := between (by norm_num) s1 s2 (by norm_num) s1 s2
  have c1 : 0.988 ≤ c := by
    by_contra h; push Not at h; nlinarith
  have c2 : c ≤ 0.989 := by
    by_contra h; push Not at h; nlinarith
  have hcc : c ^ 2 = 1 - s * s := by linear_combination h3
  have f2 : C 2 = (1 - 2 * (s * s)) / 3 := by rw [a2]; linear_combination 2 / 3 * hcc
  have f3 : C 3 = c * (1 - 4 * (s * s)) / 3 := by rw [a3]; linear_combination 4 / 3 * c * hcc
  have e2 : D 2 = s * c * 2 / 3 := by rw [b2]; ring
  have e3 : D 3 = s * (3 - 4 * (s * s)) / 3 := by rw [b3]; ring
  have e4 : D 4 = (s * c) * (1 - 2 * (s * s)) * 4 / 3 := by rw [b4, hcc]; ring
  have f4 : C 4 = (2 * ((1 - 2 * (s * s)) * (1 - 2 * (s * s))) - 1) / 3 := by rw [a4, hcc]; ring
  have e5 : D 3 - D 2 = s * (3 - 4 * (s * s) - 2 * c) / 3 := by rw [e3, e2]; ring
  obtain ⟨v1, v2⟩ := between (by norm_num) s1 s2 (by norm_num) c1 c2
  norm_num at u1 u2 v1 v2
  obtain ⟨w1, w2⟩ := between (a := 0.1487) (b := 0.1496) (c := 2.91) (d := 2.912) (y := 3 - 4 * (s * s)) (by norm_num) s1 s2 (by norm_num) (by linarith) (by linarith)
  obtain ⟨z1, z2⟩ := between (a := 0.988) (b := 0.989) (c := 0.91) (d := 0.912) (y := 1 - 4 * (s * s)) (by norm_num) c1 c2 (by norm_num) (by linarith) (by linarith)
  obtain ⟨y1, y2⟩ := between (a := 0.955) (b := 0.956) (c := 0.955) (d := 0.956) (x := 1 - 2 * (s * s)) (y := 1 - 2 * (s * s)) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨x1, x2⟩ := between (a := 0.1469) (b := 0.148) (c := 0.955) (d := 0.956) (x := s * c) (y := 1 - 2 * (s * s)) (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨q1, q2⟩ := between (a := 0.1487) (b := 0.1496) (c := 0.932) (d := 0.936) (y := 3 - 4 * (s * s) - 2 * c) (by norm_num) s1 s2 (by norm_num) (by linarith) (by linarith)
  norm_num at w1 w2 z1 z2 y1 y2 x1 x2 q1 q2
  rw [e5, f2, f3, f4, e2, e3, e4]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem numbers : 1 / 4 < C 3 ∧ C 3 + 1 / 100 ≤ C 2 ∧ C 2 < 1 / 3 ∧ 9 / 100 < D 2 ∧ 7 / 50 < D 3 ∧ D 3 < 3 / 20 ∧ -(1 / 10) < U ∧ Z ≤ -(1 / 25) ∧ U < V ∧
    -(1 / 20) < Z ∧ 0 < part ∧ part < 1 ∧ part * D 4 = D 3 + 1 / 1000 ∧ 1 / 100 < part * C 4 ∧ part * C 4 + 1 / 100 ≤ C 3 := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, g1, g2⟩ := bounds
  have hp : part * D 4 = D 3 + 1 / 1000 := div_mul_cancel₀ _ (by linarith)
  have p0 : 0.7 ≤ part := (le_div_iff₀ (by linarith)).2 (by linarith)
  have p1 : part ≤ 0.81 := (div_le_iff₀ (by linarith)).2 (by linarith)
  obtain ⟨q1, q2⟩ := between (by norm_num) p0 p1 (by norm_num) c1 c2
  norm_num at q1 q2
  have hz : Z = D 2 - D 3 := rfl
  have hv : V = Z - 1 / 1000 := rfl
  have hu : U = V - D 3 + D 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp, ?_, ?_⟩ <;> linarith

theorem sig_at (Ξ : ℝ) (j : Fin 7) (k : ℕ) (d : ℕ) (σ : ℝ) (hσ : Real.sign (seat j) = σ) (hd : |seat j| = d + 1) :
    sig 7 (palette shade).card 0 Ξ (seat j) k = (σ * C (d * 3 + k), Ξ - D (d * 3 + k)) := by
  have ea : ang 7 3 0 (seat j) k = ((d * 3 + k : ℕ) : ℝ) * tau := by unfold ang tau; rw [sub_zero, hd]; push_cast; ring
  unfold sig
  rw [card_shade, ea, sub_zero, hσ, zero_add]
  unfold C D
  exact Prod.ext (by simp only) rfl

theorem sig_two (Ξ : ℝ) (k : ℕ) : sig 7 (palette shade).card 0 Ξ (seat 2) k = (-C k, Ξ - D k) := by
  have := sig_at Ξ 2 k 0 (-1) (by rw [seat_two]; exact Real.sign_of_neg (by norm_num)) (by rw [seat_two]; norm_num)
  rwa [zero_mul, zero_add, neg_one_mul] at this

theorem sig_four (Ξ : ℝ) (k : ℕ) : sig 7 (palette shade).card 0 Ξ (seat 4) k = (C k, Ξ - D k) := by
  have := sig_at Ξ 4 k 0 1 (by rw [seat_four]; exact Real.sign_one) (by rw [seat_four]; norm_num)
  rwa [zero_mul, zero_add, one_mul] at this

theorem sig_five (Ξ : ℝ) : sig 7 (palette shade).card 0 Ξ (seat 5) 1 = (C 4, Ξ - D 4) := by
  have := sig_at Ξ 5 1 1 1 (by rw [seat_five]; exact Real.sign_of_pos (by norm_num)) (by rw [seat_five]; norm_num)
  rwa [one_mul] at this

/-! ## Events -/

/-- What excludes `Start` (`Kept.no_start`): the leader is at a height in `[-1/2, 0]`, the robots `0, 1, 5, 6` are near the row; robot `2` is near the row, or at `Z - 5/2` or lower with the target `A`; robot `4` is
near the row, or robot `2` is low and pending and the leader is not on its side. -/
def Kept (A : ℝ) (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop :=
  (-(1 / 2) ≤ (p.1 3).2 ∧ (p.1 3).2 ≤ 0) ∧ (∀ j : Fin 7, j ≠ 2 → j ≠ 3 → j ≠ 4 → -1 ≤ (p.1 j).2) ∧
    (-1 ≤ (p.1 2).2 ∨ (p.1 2).2 ≤ Z - 5 / 2 ∧ (p.2 2).2 = A) ∧
    (-1 ≤ (p.1 4).2 ∨ (p.1 2).2 ≤ -1 ∧ (p.2 2).2 < (p.1 2).2 ∧ 0 ≤ (p.1 3).1) ∧ (p.1 2).1 = seat 2

/-- What every state of the chain has: the leader is nearer than `2/5` to the middle, the followers but robot `2` have targets below the row `0`, some follower is not at its target, and `Kept`. -/
def Mid (A : ℝ) (p : (Fin 7 → ℝ × ℝ) × (Fin 7 → ℝ × ℝ)) : Prop := (|(p.1 3).1| < 2 / 5 ∧ Dip 3 2 p) ∧ Kept A p

/-- A chain of literal events through such states. -/
abbrev Ch (q A : ℝ) := Relation.ReflTransGen (Go shade q (Mid A))

section chain

variable {q A : ℝ} {L M z d : ℝ × ℝ} {h h' k k' : Fin 7 → ℝ} {a c g ka kc kg Ξ : ℝ}

theorem mid_of {f : Fin 7} (hL : |L.1| < 2 / 5) (hy : -(1 / 2) ≤ L.2 ∧ L.2 ≤ 0) (neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0) (hf : f ≠ 3) (pend : k f < h f)
    (hg : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → -1 ≤ h j) (ha : -1 ≤ h 2 ∨ h 2 ≤ Z - 5 / 2 ∧ k 2 = A) (hc : -1 ≤ h 4 ∨ h 2 ≤ -1 ∧ k 2 < h 2 ∧ 0 ≤ L.1) :
    Mid A (st L h, st M k) := by
  refine ⟨⟨hL, fun j h1 h2 => ?_, f, hf, fun e' => ?_⟩, hy, fun j h2 h3 h4 => ?_, ha, hc, rfl⟩
  · show (st M k j).2 < 0
    rw [st_f h1]; exact neg j h1 h2
  · have e' : st M k f = st L h f := e'
    rw [st_f hf, st_f hf] at e'
    exact pend.ne (congrArg Prod.snd e')
  · show -1 ≤ (st L h j).2
    rw [st_f h3]; exact hg j h2 h3 h4

/-- What holds for the three groups holds for all followers. -/
theorem all {P : Fin 7 → ℝ → Prop} (h2 : P 2 a) (h4 : P 4 c) (hg : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → P j g) : ∀ j, j ≠ 3 → P j (hts a c g j) := by
  intro j hj
  by_cases j2 : j = 2
  · subst j2; exact h2
  by_cases j4 : j = 4
  · subst j4; exact h4
  rw [hts_g j j2 hj j4]; exact hg j j2 hj j4

/-- The same for three heights and three targets. -/
theorem mid_hts (hL : |L.1| < 2 / 5) (hy : -(1 / 2) ≤ L.2 ∧ L.2 ≤ 0) (h1 : kc < 0) (h2 : kg < 0) (hg : -1 ≤ g) (ha : -1 ≤ a ∨ a ≤ Z - 5 / 2 ∧ ka = A)
    (hc : -1 ≤ c ∨ a ≤ -1 ∧ ka < a ∧ 0 ≤ L.1) (pend : ka < a ∨ kg < g) : Mid A (st L (hts a c g), st M (hts ka kc kg)) := by
  have neg : ∀ j, j ≠ 3 → j ≠ 2 → hts ka kc kg j < 0 := fun j h3 h2' =>
    all (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => h1) (fun _ _ _ _ _ => h2) j h3 h2'
  have hg' : ∀ j, j ≠ 2 → j ≠ 3 → j ≠ 4 → -1 ≤ hts a c g j := fun j j2 j3 j4 => by rw [hts_g j j2 j3 j4]; exact hg
  rcases pend with pend | pend
  · exact mid_of (f := 2) hL hy neg (by decide) pend hg' ha hc
  · exact mid_of (f := 0) hL hy neg (by decide) pend hg' ha hc

/-- Followers go down on their columns, not further than their targets; robot `2` stays above its target. -/
theorem falls {a' c' g' : ℝ} (a1 : ka < a') (a2 : a' ≤ a) (c1 : kc ≤ c') (c2 : c' ≤ c) (g1 : kg ≤ g') (g2 : g' ≤ g) (hL : |L.1| < 2 / 5) (hy : -(1 / 2) ≤ L.2 ∧ L.2 ≤ 0)
    (n1 : kc < 0) (n2 : kg < 0) (hg : -1 ≤ g') (ha : -1 ≤ a ∨ a ≤ Z - 5 / 2 ∧ ka = A) (ha' : -1 ≤ a' ∨ a' ≤ Z - 5 / 2 ∧ ka = A)
    (hc : -1 ≤ c' ∨ a ≤ -1 ∧ 0 ≤ L.1) : Ch q A (st L (hts a c g), st M (hts ka kc kg)) (st L (hts a' c' g'), st M (hts ka kc kg)) := by
  set h := hts a c g with eh
  set h' := hts a' c' g' with eh'
  set k := hts ka kc kg with ek
  have neg : ∀ j, j ≠ 3 → j ≠ 2 → k j < 0 := fun j h3 h2' =>
    all (P := fun j t => j ≠ 2 → t < 0) (fun h => absurd rfl h) (fun _ => n1) (fun _ _ _ _ _ => n2) j h3 h2'
  have h1 : ∀ j, j ≠ 3 → k j ≤ h' j := fun j hj => by
    by_cases j2 : j = 2
    · subst j2; exact a1.le
    by_cases j4 : j = 4
    · subst j4; exact c1
    rw [ek, eh', hts_g j j2 hj j4, hts_g j j2 hj j4]; exact g1
  have h2 : ∀ j, j ≠ 3 → h' j ≤ h j := fun j hj => by
    by_cases j2 : j = 2
    · subst j2; exact a2
    by_cases j4 : j = 4
    · subst j4; exact c2
    rw [eh, eh', hts_g j j2 hj j4, hts_g j j2 hj j4]; exact g2
  have key : ∀ S : Finset (Fin 7), Ch q A (st L h, st M k) (st L (fun j => if j ∈ S then h' j else h j), st M k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, ite_false]; exact .refl
    | insert i S hi ih =>
      by_cases h3 : i = 3
      · have : st L (fun j => if j ∈ insert i S then h' j else h j) = st L (fun j => if j ∈ S then h' j else h j) := funext fun j => by
          by_cases hj : j = 3
          · rw [hj]; rfl
          · rw [st_f hj, st_f hj]
            simp only [Finset.mem_insert, show j ≠ i from fun e' => hj (e'.trans h3), false_or]
        rw [this]; exact ih
      refine ih.tail ⟨?_, ?_⟩
      · obtain ⟨β, b0, b1, hβ⟩ : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ h i + β * (k i - h i) = h' i := by
          rcases ((h1 i h3).trans (h2 i h3)).eq_or_lt with e' | hlt
          · exact ⟨0, le_rfl, zero_le_one, by linarith [h1 i h3, h2 i h3]⟩
          · have hD : 0 < h i - k i := sub_pos.2 hlt
            refine ⟨(h i - h' i) / (h i - k i), div_nonneg (by linarith [h2 i h3]) hD.le, (div_le_one hD).2 (by linarith [h1 i h3]), ?_⟩
            have := div_mul_cancel₀ (h i - h' i) hD.ne'
            linear_combination -this
        have := Act.move (col := shade) (q := q) (st L (fun j => if j ∈ S then h' j else h j)) (st M k) i β b0 b1
        rw [st_f h3, st_f h3, show partWay (seat i, (if i ∈ S then h' i else h i)) (seat i, k i) β = (seat i, h' i) from by
          rw [ite_eq_right hi, ← hβ]; unfold partWay; exact Prod.ext (by simp) rfl] at this
        rwa [upd_st h3 (h' := fun j => if j ∈ insert i S then h' j else h j) (by simp) fun j hj _ => by simp [hj]] at this
      · have mix : ∀ {j : Fin 7} {P : ℝ → Prop}, P (h' j) → P (h j) → P (if j ∈ insert i S then h' j else h j) := fun {j P} p1 p2 => by
          by_cases hj : j ∈ insert i S
          · rw [ite_eq_left hj]; exact p1
          · rw [ite_eq_right hj]; exact p2
        have p2 : k 2 < h 2 := a1.trans_le a2
        refine mid_of (f := 2) hL hy neg (by decide) (mix (j := 2) (P := fun t => k 2 < t) a1 p2) (fun j j2 j3 j4 => ?_)
          (mix (j := 2) (P := fun t => -1 ≤ t ∨ t ≤ Z - 5 / 2 ∧ k 2 = A) ha' ha) ?_
        · refine mix (P := fun t => -1 ≤ t) ?_ ?_
          · rw [eh', hts_g j j2 j3 j4]; exact hg
          · rw [eh, hts_g j j2 j3 j4]; exact hg.trans g2
        · rcases hc with hc | ⟨hc, hx⟩
          · exact .inl (mix (j := 4) (P := fun t => -1 ≤ t) hc (hc.trans c2))
          · exact .inr ⟨mix (j := 2) (P := fun t => t ≤ -1) (a2.trans hc) hc, mix (j := 2) (P := fun t => k 2 < t) a1 p2, hx⟩
  have := key Finset.univ
  simpa only [Finset.mem_univ, ite_true] using this

/-- The leader looks and goes to its target, or is stopped on the way. -/
theorem lead_goes (hs : ∀ Q, Sight (lower (st L h 3).2 (st L h)) shade 3 Q → GridStep 1 7 (palette shade) Q (st L h 3).1 d)
    (hT : SevenOver.Toward q L z d) (h1 : Mid A (st L h, st z k)) (h2 : Mid A (st z h, st z k)) : Ch q A (st L h, st L k) (st z h, st z k) := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) shade 3 (st L h 3).2
  refine (Relation.ReflTransGen.single ⟨look_act (z := z) rfl hQ (hs Q hQ) upd_lead.symm hT, h1⟩).tail ⟨?_, h2⟩
  have := Act.move (col := shade) (q := q) (st L h) (st z k) 3 1 zero_le_one le_rfl
  rwa [show partWay (st L h 3) (st z k 3) 1 = z from by rw [st_l, st_l]; unfold partWay; exact Prod.ext (by simp) (by simp), upd_lead] at this

/-- **The places of a service** in such a state. -/
theorem serves {f : Fin 7} (hf : f ≠ 3) (hL : |L.1| < 1 / 3) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hx : L = onWay 0 Ξ (signalFor shade (st L h) 0 Ξ f) s)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf shade Ξ j) (hcl : 0 < s → ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf shade Ξ j) :
    Serve shade (st L h) (st L h) Ξ ∧ InOrder shade (st L h) (st L h) Ξ := by
  refine serve_order odd7 (st_team hL) (st_cells (by linarith)) (st_leads (by linarith)) (by rw [st_l]; unfold Near; rw [sub_zero]; exact hL) hf h0 h1 hx
    (fun j hj => by rw [st_f hj]; exact good j hj) (fun hs j hj hlt => ?_) ⟨0, 2, by decide, by decide, by decide⟩
  rw [st_f hj, st_f hf] at hlt
  rw [st_f hj]; exact hcl hs j hj hlt

/-- **Home from the signal point** of a follower that is on its row, while another one is off its row: the view is sound, and the leader goes to `(0, Ξ)`. -/
theorem home_look {f o : Fin 7} (hf : f ≠ 3) (ho : o ≠ 3) (hL : |L.1| < 1 / 3) (hx : L = signalFor shade (st L h) 0 Ξ f)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf shade Ξ j) (hcl : ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf shade Ξ j) (hr : h f = rowOf shade Ξ f)
    (hne : h o ≠ rowOf shade Ξ o) (hlow : L.2 < Ξ) (hfo : h f ≠ h o) :
    (∀ Q, Sight (lower (st L h 3).2 (st L h)) shade 3 Q → GridStep 1 7 (palette shade) Q (st L h 3).1 (0, Ξ - L.2)) ∧ SevenMixed.Snd shade (st L h) 3 := by
  obtain ⟨hS, hO⟩ := serves hf hL zero_le_one le_rfl (by rw [way_one]; exact hx) good fun _ => hcl
  have hc := st_cells (L := L) (h := h) (by linarith)
  have hl := st_leads (L := L) (h := h) (by linarith)
  have step : ∀ Q, Sight (lower (st L h 3).2 (st L h)) shade 3 Q → GridStep 1 7 (palette shade) Q (st L h 3).1 (0, Ξ - L.2) := fun Q hQ => by
    obtain ⟨s, hs, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
    have hu := dest_unit (.inl rfl) (st_team hL) hO hQ hs
    have := goes_home odd7 (st_team hL) hc hl (by rw [st_l]; unfold Near; rw [sub_zero]; exact hL) hf hx
      (by rw [st_f hf]; exact hr) hS ⟨o, ho, by rw [st_f ho]; exact hne⟩ hu
    have e1 : s.1 = 0 := congrArg Prod.fst this
    have e2 : s.2 + L.2 = Ξ := congrArg Prod.snd this
    rwa [show s = (0, Ξ - L.2) from Prod.ext e1 (by linarith)] at hs
  refine ⟨step, ?_⟩
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) shade 3 (st L h 3).2
  have hW : ¬ ∃ h', WaitAt 7 (Finset.univ.image (st L h)) h' := fun h' =>
    SevenLossRun.no_wait (l := 3) odd7 (by rw [st_l]; linarith) (SevenMixed.wait_x.1 h')
  rcases SevenOddHeld.lead_see (z := (0, Ξ)) (ρ := 1) odd7 seven hc hl hW
    ⟨Q, 1, 1, _, .inl rfl, hQ, step Q hQ, zero_le_one, le_rfl, by rw [st_l]; unfold partWay; exact Prod.ext (by simp) (by simp), .inl rfl⟩ with
    ⟨-, V, h1, -⟩ | h1 | h1
  · have a1 := h1 f hf
    have a2 := h1 o ho
    rw [st_f hf] at a1; rw [st_f ho] at a2
    exact absurd (Eq.trans a1 a2.symm) hfo
  · exact absurd h1.le (not_le.2 hlow)
  · exact h1.1

theorem home {f o : Fin 7} (hf : f ≠ 3) (ho : o ≠ 3) (hL : |L.1| < 1 / 3) (hx : L = signalFor shade (st L h) 0 Ξ f)
    (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf shade Ξ j) (hcl : ∀ j, j ≠ 3 → |seat j| < |seat f| → h j = rowOf shade Ξ j) (hr : h f = rowOf shade Ξ f)
    (hne : h o ≠ rowOf shade Ξ o) (hlow : L.2 < Ξ) (hfo : h f ≠ h o) (m1 : Mid A (st L h, st (0, Ξ) k)) (m2 : Mid A (st (0, Ξ) h, st (0, Ξ) k)) :
    Ch q A (st L h, st L k) (st (0, Ξ) h, st (0, Ξ) k) :=
  lead_goes (home_look hf ho hL hx good hcl hr hne hlow hfo).1 (arrives rfl (by show Ξ = Ξ - L.2 + L.2; ring)) m1 m2

/-- **From home towards the signal point** of the first follower off its row, or stopped on the way. -/
theorem out {f : Fin 7} (hf : f ≠ 3) {s : ℝ} (good : ∀ j, j ≠ 3 → h j = Ξ ∨ h j = rowOf shade Ξ j) (hne : h f ≠ rowOf shade Ξ f)
    (hfirst : ∀ j, j ≠ 3 → j ≠ f → h j ≠ rowOf shade Ξ j → |seat f| < |seat j| ∨ |seat f| = |seat j| ∧ seat j < seat f)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (hz : z = onWay 0 Ξ (sig 7 (palette shade).card 0 Ξ (seat f) (rk (palette shade) (shade f))) s)
    (hq : s = 1 ∨ q ^ 2 ≤ z.1 ^ 2 + (z.2 - Ξ) ^ 2) (m1 : Mid A (st (0, Ξ) h, st z k)) (m2 : Mid A (st z h, st z k)) :
    Ch q A (st (0, Ξ) h, st (0, Ξ) k) (st z h, st z k) := by
  have z0 : |((0, Ξ) : ℝ × ℝ).1| < 1 / 3 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num
  obtain ⟨hS, hO⟩ := serves (L := (0, Ξ)) (Ξ := Ξ) hf z0 le_rfl zero_le_one (by unfold onWay; exact Prod.ext (by simp) (by simp)) good
    fun h => absurd h (lt_irrefl _)
  have hc := st_cells (L := (0, Ξ)) (h := h) (by linarith)
  have esig : signalFor shade (st (0, Ξ) h) 0 Ξ f = sig 7 (palette shade).card 0 Ξ (seat f) (rk (palette shade) (shade f)) := by unfold signalFor; rw [st_f hf]
  refine lead_goes (fun Q hQ => ?_) ?_ m1 m2 (d := ((signalFor shade (st (0, Ξ) h) 0 Ξ f).1, (signalFor shade (st (0, Ξ) h) 0 Ξ f).2 - Ξ))
  · obtain ⟨t, ht, -⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) (SevenHeightFinal.facts_of seven hc hQ)
    have := goes_first odd7 (st_team z0) hc (st_leads (by linarith)) rfl hS hO hf (by rw [st_f hf]; exact hne) (fun j hj hjf hr => by
      rw [st_f hj] at hr ⊢; rw [st_f hf]; exact hfirst j hj hjf hr) hQ ht
    rw [this] at ht; exact ht
  · rw [esig]
    refine ⟨s, s0, s1, ?_, hq.imp id fun h => ?_⟩
    · rw [hz]; unfold partWay onWay; exact Prod.ext (by simp only) (by simp only; ring)
    · unfold Six.Service.sqDist; simp only; rw [sub_zero]; exact h

/-- **A call is obeyed**, the right one or a wrong one; the follower can be stopped at any target `t` at least `q` below its place. -/
theorem obeys {i : Fin 7} (hi : i ≠ 3) {r : ℕ} (hr : 1 ≤ r ∧ r ≤ 3) (hL : |L.1| ≤ 1 / 2) (hx : L = sig 7 (palette shade).card 0 Ξ (seat i) r)
    (h1 : row Ξ r < h i ∧ h i ≤ Ξ) (hg : ∀ j, j ≠ 3 → j ≠ i → h j = rowOf shade Ξ j ∨ h j = Ξ ∧ ¬ |seat j| < |seat i|)
    (h2 : ∃ j, j ≠ 3 ∧ j ≠ i ∧ rk (palette shade) (shade j) ≠ r) (hy : k i = h i) {t : ℝ} (t1 : row Ξ r ≤ t) (hq : 0 ≤ q) (t2 : q ≤ h i - t) (e1 : k' i = t)
    (e2 : ∀ j, j ≠ i → j ≠ 3 → k' j = k j) (hm : Mid A (st L h, st M k')) : Ch q A (st L h, st M k) (st L h, st M k') := by
  obtain ⟨Q, hQ⟩ := sight_ex (st L h) shade i (st L h i).2
  have hs := obeys_any (σ := 1) odd7 seven (st_cells hL) (st_leads hL) hi ⟨hr.1, by rw [card_shade]; exact hr.2⟩ (by rw [st_f hi]; exact hx) (by rw [st_f hi]; exact h1)
    (fun j hj hji => by rw [st_f hj, st_f hi]; exact hg j hj hji) h2 hQ
  refine .single ⟨look_act (z := (seat i, t)) (by rw [st_f hi, st_f hi, hy]) hQ hs (upd_st hi e1 e2).symm ?_, hm⟩
  rw [st_f hi]
  have := toward_down (p := (seat i, h i)) (D := row Ξ r - h i) (w := t - h i) (by linarith [h1.1]) (by linarith) (by linarith) hq (by linarith)
  rwa [show ((seat i, h i).1, (seat i, h i).2 + (t - h i)) = (seat i, t) from Prod.ext rfl (by simp)] at this

/-- **The leader breaks sideways** and is stopped at the abscissa `σ * t`. -/
theorem side {σ s t v H : ℝ} (hσ : σ = 1 ∨ σ = -1) (hL : L = (σ * s, v)) (s0 : 0 < s) (st1 : s + q ≤ t) (t1 : t < 2 / 5) (q0 : 0 ≤ q)
    {i j b f : Fin 7} (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) (hb : b ≠ 3) (hf : f ≠ 3) (h1 : h i = H) (h2 : h j = H) (hv : v ≤ H) (b1 : h b ≠ H)
    (b2 : h b ≠ rowOf shade H b) (b3 : L ≠ sig 7 (palette shade).card 0 H (seat b) (rk (palette shade) (shade b))) (hlow : h f + 3 / 4 < v)
    (m1 : Mid A (st L h, st (σ * t, v) k)) (m2 : Mid A (st (σ * t, v) h, st (σ * t, v) k)) : Ch q A (st L h, st L k) (st (σ * t, v) h, st (σ * t, v) k) := by
  have ab : ∀ {w : ℝ}, 0 < w → |σ * w| = w := fun hw => by
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, abs_of_pos hw]
    · rw [neg_one_mul, abs_neg, abs_of_pos hw]
  have aL : |L.1| = s := by rw [hL]; exact ab s0
  have L0 : L.1 ≠ 0 := fun h => by rw [h, abs_zero] at aL; exact s0.ne aL
  have L2 : L.2 = v := by rw [hL]
  have hc := st_cells (L := L) (h := h) (by linarith)
  have hl := st_leads (L := L) (h := h) (by linarith)
  have sg : Real.sign L.1 = σ := by
    rw [hL]; show Real.sign (σ * s) = σ
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul]; exact Real.sign_of_pos s0
    · rw [neg_one_mul]; exact Real.sign_of_neg (by linarith)
  refine lead_goes (d := (Real.sign L.1 / 2, 0)) (fun Q hQ => goes_wide odd7 seven hc hl (by rw [st_l]; linarith) (by rw [st_l]; exact L0) hf
      (by rw [st_f hf, st_l, L2]; exact hlow) ?_ (fun S hV => third_unsound (H := H) odd7 seven hc hl (by rw [st_l]; exact L0) hi hj hij hb
        (by rw [st_f hi]; exact h1) (by rw [st_f hj]; exact h2) (by rw [st_l, L2]; exact hv) (by rw [st_f hb]; exact b1) (by rw [st_f hb]; exact b2)
        (by unfold signalFor; rw [st_f hb]; exact b3) hV) hQ) ?_ m1 m2
  · rintro ⟨V, e1, -⟩
    have a1 := e1 i ((inner_ne odd7 seven hc hl).2 hi)
    have a2 := e1 b ((inner_ne odd7 seven hc hl).2 hb)
    rw [st_f hi] at a1; rw [st_f hb] at a2
    exact b1 (by linarith [show h i = V from a1, show h b = V from a2])
  · have den : 0 < 1 / 2 - s := by linarith
    have s2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    refine ⟨(t - s) / (1 / 2 - s), div_nonneg (by linarith) den.le, (div_le_one den).2 (by linarith), ?_, .inr ?_⟩
    · have := div_mul_cancel₀ (t - s) den.ne'
      rw [sg, hL]; unfold partWay
      refine Prod.ext ?_ (by simp)
      simp only
      linear_combination -σ * this
    · rw [hL]; unfold Six.Service.sqDist; simp only
      have : (σ * t - σ * s) ^ 2 + (v - v) ^ 2 = (t - s) ^ 2 := by linear_combination (t - s) ^ 2 * s2
      rw [this]; exact pow_le_pow_left₀ q0 (by linarith) 2

end chain

/-! ## The run -/

section run

variable {q A : ℝ} {a c g Ξ : ℝ}

theorem good_mid (ha : a = Ξ - 5 / 2) (hc : c = Ξ ∨ c = Ξ - 5 / 2) : ∀ j, j ≠ 3 → hts a c Ξ j = Ξ ∨ hts a c Ξ j = rowOf shade Ξ j :=
  all (P := fun j t => t = Ξ ∨ t = rowOf shade Ξ j) (.inr (ha.trans (row_mid (.inl rfl) Ξ).symm)) (hc.imp id fun h => h.trans (row_mid (.inr rfl) Ξ).symm) fun _ _ _ _ => .inl rfl

theorem off_far (Ξ : ℝ) (j : Fin 7) : Ξ ≠ rowOf shade Ξ j := fun h => by have := row_far Ξ j; linarith

theorem abs_neg_pos {t : ℝ} (h : 0 < t) : |-t| = t := by rw [abs_neg, abs_of_pos h]

theorem rows_eq (Ξ : ℝ) : row Ξ 2 = Ξ - 5 / 2 ∧ row Ξ 3 = Ξ - 7 / 2 := by unfold row; constructor <;> push_cast <;> ring

/-- The first part: robot `2` gets the wrong call, is stopped at the target `A` and passes its right row under `Z`; the leader comes to the signal point for this row. -/
theorem part_one (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) (A1 : -(7 / 2) ≤ A) (A2 : A < U - 5 / 2) :
    Ch q A (st (-C 3, 0) (hts 0 0 0), st (-C 3, 0) (hts 0 Z (-(1 / 10)))) (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z), st (-C 2, 0 - D 3) (hts A Z (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  have hZ : Z = D 2 - D 3 := rfl
  have a0 : |((-C 3, 0) : ℝ × ℝ).1| = C 3 := abs_neg_pos (by linarith)
  have a3 : |((-C 3, 0 - D 3) : ℝ × ℝ).1| = C 3 := abs_neg_pos (by linarith)
  have a2 : |((-C 2, 0 - D 3) : ℝ × ℝ).1| = C 2 := abs_neg_pos (by linarith)
  have y0 : -(1 / 2) ≤ ((-C 3, 0) : ℝ × ℝ).2 ∧ ((-C 3, 0) : ℝ × ℝ).2 ≤ 0 := by constructor <;> norm_num
  have y3 : ∀ x : ℝ, -(1 / 2) ≤ ((x, 0 - D 3) : ℝ × ℝ).2 ∧ ((x, 0 - D 3) : ℝ × ℝ).2 ≤ 0 := fun x => by constructor <;> simp only <;> linarith
  have hi : ∀ {p : Prop}, -1 ≤ (0 : ℝ) ∨ p := .inl (by norm_num)
  -- the leader goes down to the wrong signal point of robot 2
  have E1 : Ch q A (st (-C 3, 0) (hts 0 0 0), st (-C 3, 0) (hts 0 Z (-(1 / 10)))) (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts 0 Z (-(1 / 10)))) := by
    refine lead_goes (d := (-C 3, 0 - 2 * ((palette shade).card : ℝ) - 2)) (fun Q hQ => ?_) ?_
      (mid_hts (by rw [a0]; linarith) y0 (by linarith) (by norm_num) (by norm_num) hi hi (.inr (by norm_num)))
      (mid_hts (by rw [a3]; linarith) (y3 _) (by linarith) (by norm_num) (by norm_num) hi hi (.inr (by norm_num)))
    · exact goes_down (f := 0) (g := 1) odd7 seven (st_cells (by rw [a0]; linarith)) (st_leads (by rw [a0]; linarith)) (by rw [st_l, a0]; linarith)
        (by rw [st_l]; show -C 3 ≠ 0; linarith) (by decide) (by decide) (by decide)
        (fun j hj => by rw [st_f hj, st_l]; exact all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj) hQ
    · have := toward_down (q := q) (p := (-C 3, (0 : ℝ))) (D := 0 - 2 * ((palette shade).card : ℝ) - 2) (w := 0 - D 3) (by rw [card_shade]; norm_num)
        (by rw [card_shade]; push_cast; linarith) (by linarith) q0 (by linarith)
      rwa [show ((-C 3, (0 : ℝ)).1, (-C 3, (0 : ℝ)).2 + (0 - D 3)) = (-C 3, 0 - D 3) from Prod.ext rfl (by simp)] at this
  -- the first wrong call
  have E2 : Ch q A (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts 0 Z (-(1 / 10))))
      (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts A Z (-(1 / 10)))) := by
    refine obeys (i := 2) (r := 3) (Ξ := 0) (t := A) (by decide) ⟨by norm_num, le_rfl⟩ (by rw [a3]; linarith) (sig_two 0 3).symm (by rw [(rows_eq 0).2]; exact ⟨by show _ < (0 : ℝ); norm_num, le_rfl⟩)
      (fun j hj hji => .inr ⟨all (P := fun _ t => t = 0) rfl rfl (fun _ _ _ _ => rfl) j hj, by rw [seat_two, abs_neg, abs_one]; exact near_two j hj⟩)
      ⟨4, by decide, by decide, by rw [rk_mid (.inr rfl)]; norm_num⟩ rfl (by rw [(rows_eq 0).2]; linarith) q0 (by show q ≤ 0 - A; linarith) rfl (fun j h2 h3 => ?_)
      (mid_hts (by rw [a3]; linarith) (y3 _) (by linarith) (by norm_num) (by norm_num) hi hi (.inr (by norm_num)))
    by_cases h4 : j = 4
    · subst h4; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  -- robot 2 passes its row under `Z`
  have low : ∀ {p : Prop}, p ∨ Z - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨le_rfl, rfl⟩
  have E3 : Ch q A (st (-C 3, 0 - D 3) (hts 0 0 0), st (-C 3, 0 - D 3) (hts A Z (-(1 / 10))))
      (st (-C 3, 0 - D 3) (hts (Z - 5 / 2) 0 0), st (-C 3, 0 - D 3) (hts A Z (-(1 / 10)))) :=
    falls (by linarith) (by linarith) (by linarith) le_rfl (by norm_num) le_rfl (by rw [a3]; linarith) (y3 _) (by linarith) (by norm_num) (by norm_num) hi low hi
  -- the leader goes sideways to the right signal point of robot 2 under `Z`
  have E4 : Ch q A (st (-C 3, 0 - D 3) (hts (Z - 5 / 2) 0 0), st (-C 3, 0 - D 3) (hts A Z (-(1 / 10))))
      (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) 0 0), st (-C 2, 0 - D 3) (hts A Z (-(1 / 10)))) := by
    have := side (q := q) (A := A) (L := (-C 3, 0 - D 3)) (σ := -1) (s := C 3) (t := C 2) (v := 0 - D 3) (H := 0) (h := hts (Z - 5 / 2) 0 0) (k := hts A Z (-(1 / 10))) (.inr rfl)
      (by rw [neg_one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 2) (f := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 5 / 2 ≠ 0; intro h; linarith) (by rw [row_mid (.inl rfl)]; show Z - 5 / 2 ≠ 0 - 5 / 2; intro h; linarith)
      (by rw [rk_mid (.inl rfl), sig_two]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 5 / 2 + 3 / 4 < 0 - D 3; linarith)
    rw [neg_one_mul] at this
    exact this (mid_hts (by rw [a3]; linarith) (y3 _) (by linarith) (by norm_num) (by norm_num) low hi (.inr (by norm_num)))
      (mid_hts (by rw [a2]; linarith) (y3 _) (by linarith) (by norm_num) (by norm_num) low hi (.inr (by norm_num)))
  -- the others come to `Z`
  have E5 : Ch q A (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) 0 0), st (-C 2, 0 - D 3) (hts A Z (-(1 / 10))))
      (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z), st (-C 2, 0 - D 3) (hts A Z (-(1 / 10)))) :=
    falls (by linarith) le_rfl le_rfl (by linarith) (by linarith) (by linarith) (by rw [a2]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low low (.inl (by linarith))
  exact E1.trans (E2.trans (E3.trans (E4.trans E5)))

/-- **The first sound view**: the leader sees the places of a service under `Z` and goes home to `(0, Z)`. -/
theorem part_home : (∀ Q, Sight (lower (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z) 3).2 (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z))) shade 3 Q →
      GridStep 1 7 (palette shade) Q (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z) 3).1 (0, Z - (0 - D 3))) ∧
    SevenMixed.Snd shade (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z)) 3 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hZ : Z = D 2 - D 3 := rfl
  have a2 : |((-C 2, 0 - D 3) : ℝ × ℝ).1| = C 2 := abs_neg_pos (by linarith)
  exact home_look (f := 2) (o := 0) (by decide) (by decide) (by rw [a2]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_mid (.inl rfl), sig_two]; exact Prod.ext rfl (by simp only; linarith)) (good_mid rfl (.inl rfl))
      (fun j hj hlt => absurd (by rwa [seat_two, abs_neg, abs_one] at hlt) (near_two j hj)) (row_mid (.inl rfl) Z).symm (off_far Z 0)
      (by show 0 - D 3 < Z; linarith) (by show Z - 5 / 2 ≠ Z; intro h; linarith)

theorem home_abs (Ξ : ℝ) : |((0, Ξ) : ℝ × ℝ).1| < 2 / 5 := by show |(0 : ℝ)| < _; rw [abs_zero]; norm_num

theorem mid_home (A2 : A < U - 5 / 2) : Mid A (st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z), st (0, Z) (hts A Z (-(1 / 10)))) ∧
    Mid A (st (0, Z) (hts (Z - 5 / 2) Z Z), st (0, Z) (hts A Z (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  have a2 : |((-C 2, 0 - D 3) : ℝ × ℝ).1| = C 2 := abs_neg_pos (by linarith)
  exact ⟨mid_hts (by rw [a2]; linarith) ⟨by simp only; linarith, by simp only; linarith⟩ (by linarith) (by norm_num) (by linarith) (.inr ⟨le_rfl, rfl⟩) (.inl (by linarith)) (.inl (by linarith)),
    mid_hts (home_abs Z) ⟨by simp only; linarith, by simp only; linarith⟩ (by linarith) (by norm_num) (by linarith) (.inr ⟨le_rfl, rfl⟩) (.inl (by linarith)) (.inl (by linarith))⟩

/-- The second part: robot `4` gets its right call and rests on its row under `Z`; robot `2` is still pending. -/
theorem part_two (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) (A2 : A < U - 5 / 2) : Ch q A (st (0, Z) (hts (Z - 5 / 2) Z Z), st (0, Z) (hts A Z (-(1 / 10))))
    (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts A (Z - 5 / 2) (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hZ : Z = D 2 - D 3 := rfl
  have hV : V = Z - 1 / 1000 := rfl
  have a2 : |((C 2, Z - D 2) : ℝ × ℝ).1| = C 2 := abs_of_pos (by linarith)
  have y2 : -(1 / 2) ≤ ((C 2, Z - D 2) : ℝ × ℝ).2 ∧ ((C 2, Z - D 2) : ℝ × ℝ).2 ≤ 0 := by constructor <;> simp only <;> linarith
  have yh : -(1 / 2) ≤ ((0, Z) : ℝ × ℝ).2 ∧ ((0, Z) : ℝ × ℝ).2 ≤ 0 := by constructor <;> simp only <;> linarith
  have low : ∀ {p : Prop}, p ∨ Z - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨le_rfl, rfl⟩
  have pen : A < Z - 5 / 2 := by linarith
  have x2 : (0 : ℝ) ≤ ((C 2, Z - D 2) : ℝ × ℝ).1 := by simp only; linarith
  -- robot 4 gets its right call
  have E7 : Ch q A (st (0, Z) (hts (Z - 5 / 2) Z Z), st (0, Z) (hts A Z (-(1 / 10)))) (st (C 2, Z - D 2) (hts (Z - 5 / 2) Z Z), st (C 2, Z - D 2) (hts A Z (-(1 / 10)))) :=
    out (f := 4) (s := 1) (by decide) (good_mid rfl (.inl rfl)) (off_far Z 4) (fun j hj hj4 hr => .inl (by
        have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_mid (.inl rfl) Z).symm)
        have := far j h2 hj hj4; rw [seat_four, abs_one]; linarith)) zero_le_one le_rfl
      (by rw [rk_mid (.inr rfl), sig_four, way_one]) (.inl rfl)
      (mid_hts (home_abs Z) yh (by linarith) (by norm_num) (by linarith) low (.inl (by linarith)) (.inl pen))
      (mid_hts (by rw [a2]; linarith) y2 (by linarith) (by norm_num) (by linarith) low (.inl (by linarith)) (.inl pen))
  have E8 : Ch q A (st (C 2, Z - D 2) (hts (Z - 5 / 2) Z Z), st (C 2, Z - D 2) (hts A Z (-(1 / 10))))
      (st (C 2, Z - D 2) (hts (Z - 5 / 2) Z Z), st (C 2, Z - D 2) (hts A (Z - 5 / 2) (-(1 / 10)))) := by
    refine obeys (i := 4) (r := 2) (Ξ := Z) (t := Z - 5 / 2) (by decide) ⟨by norm_num, by norm_num⟩ (by rw [a2]; linarith) (sig_four Z 2).symm
      (by rw [(rows_eq Z).1]; exact ⟨by show Z - 5 / 2 < Z; linarith, le_refl Z⟩)
      (fun j hj hji => (good_mid rfl (.inl rfl) j hj).symm.imp id fun h => ⟨h, by rw [seat_four, abs_one]; exact near_two j hj⟩)
      ⟨0, by decide, by decide, by rw [rk_shade]; decide⟩ rfl (by rw [(rows_eq Z).1]) q0 (by show q ≤ Z - (Z - 5 / 2); linarith) rfl (fun j h4 h3 => ?_)
      (mid_hts (by rw [a2]; linarith) y2 (by linarith) (by norm_num) (by linarith) low (.inl (by linarith)) (.inl pen))
    by_cases h2 : j = 2
    · subst h2; rfl
    · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  have E9 : Ch q A (st (C 2, Z - D 2) (hts (Z - 5 / 2) Z Z), st (C 2, Z - D 2) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (C 2, Z - D 2) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (C 2, Z - D 2) (hts A (Z - 5 / 2) (-(1 / 10)))) :=
    falls pen le_rfl le_rfl (by linarith) (by linarith) le_rfl (by rw [a2]; linarith) y2 (by linarith) (by norm_num) (by linarith) low low (.inr ⟨by linarith, x2⟩)
  have E10 : Ch q A (st (C 2, Z - D 2) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (C 2, Z - D 2) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts A (Z - 5 / 2) (-(1 / 10)))) :=
    home (f := 4) (o := 0) (by decide) (by decide) (by rw [a2]; exact n3) (by
        unfold signalFor; rw [st_f (by decide), rk_mid (.inr rfl), sig_four]) (good_mid rfl (.inr rfl))
      (fun j hj hlt => absurd (by rwa [seat_four, abs_one] at hlt) (near_two j hj)) (row_mid (.inr rfl) Z).symm (off_far Z 0)
      (by show Z - D 2 < Z; linarith) (by show Z - 5 / 2 ≠ Z; intro h; linarith)
      (mid_hts (by rw [a2]; linarith) y2 (by linarith) (by norm_num) (by linarith) low (.inr ⟨by linarith, pen, x2⟩) (.inl pen))
      (mid_hts (home_abs Z) yh (by linarith) (by norm_num) (by linarith) low (.inr ⟨by linarith, pen, le_refl (0 : ℝ)⟩) (.inl pen))
  exact E7.trans (E8.trans (E9.trans E10))

/-- The third part: the leader is stopped on its way to robot `5`, the level falls to `V`, and robot `4` is called again, for the wrong rank. -/
theorem part_three (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) (A2 : A < U - 5 / 2) : Ch q A (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts A (Z - 5 / 2) (-(1 / 10))))
    (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, p0, p1, p2, p3, p4⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  have yh : -(1 / 2) ≤ ((0, Z) : ℝ × ℝ).2 ∧ ((0, Z) : ℝ × ℝ).2 ≤ 0 := by constructor <;> simp only <;> linarith
  have y3 : ∀ x : ℝ, -(1 / 2) ≤ ((x, V - D 3) : ℝ × ℝ).2 ∧ ((x, V - D 3) : ℝ × ℝ).2 ≤ 0 := fun x => by constructor <;> simp only <;> linarith
  have low : ∀ {p : Prop}, p ∨ Z - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨le_rfl, rfl⟩
  have low' : ∀ {p : Prop}, p ∨ V - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨by linarith, rfl⟩
  have pen : A < Z - 5 / 2 := by linarith
  have pen' : A < V - 5 / 2 := by linarith
  have b1 : |((part * C 4, V - D 3) : ℝ × ℝ).1| = part * C 4 := abs_of_pos (by linarith)
  have xb : (0 : ℝ) ≤ ((part * C 4, V - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have x3 : (0 : ℝ) ≤ ((C 3, V - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have d3 : |((C 3, V - D 3) : ℝ × ℝ).1| = C 3 := abs_of_pos (by linarith)
  have E11 : Ch q A (st (0, Z) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (0, Z) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (part * C 4, V - D 3) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (part * C 4, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10)))) :=
    out (f := 5) (s := part) (by decide) (good_mid rfl (.inr rfl)) (off_far Z 5) (fun j hj hj5 hr => by
        have h2 : j ≠ 2 := fun h => hr (by rw [h]; exact (row_mid (.inl rfl) Z).symm)
        have h4 : j ≠ 4 := fun h => hr (by rw [h]; exact (row_mid (.inr rfl) Z).symm)
        rw [seat_five]
        have e2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
        rw [e2]
        rcases (far j h2 hj h4).lt_or_eq with h | h
        · exact .inl h
        · refine .inr ⟨h, ?_⟩
          have hj' : seat j ≠ 2 := fun h' => hj5 (by
            unfold seat at h'
            have : ((j : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
            exact Fin.ext (by exact_mod_cast this))
          exact lt_of_le_of_ne (h ▸ le_abs_self _) hj') p0.le p1.le
      (by rw [show rk (palette shade) (shade 5) = 1 from by rw [rk_shade]; rfl, sig_five]; unfold onWay; exact Prod.ext (by simp) (by simp only; linear_combination hV + p2))
      (.inr (by simp only; nlinarith [sq_nonneg (V - D 3 - Z)]))
      (mid_hts (home_abs Z) yh (by linarith) (by norm_num) (by linarith) low (.inr ⟨by linarith, pen, le_refl (0 : ℝ)⟩) (.inl pen))
      (mid_hts (by rw [b1]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low (.inr ⟨by linarith, pen, xb⟩) (.inl pen))
  -- the others pass `V`, robot 2 its row under `V`
  have E12 : Ch q A (st (part * C 4, V - D 3) (hts (Z - 5 / 2) (Z - 5 / 2) Z), st (part * C 4, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (part * C 4, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (part * C 4, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10)))) :=
    falls pen' (by linarith) le_rfl le_rfl (by linarith) (by linarith) (by rw [b1]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low low' (.inr ⟨by linarith, xb⟩)
  -- the leader goes sideways to the wrong signal point of robot 4 under `V`
  have E13 : Ch q A (st (part * C 4, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (part * C 4, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10)))) := by
    have := side (q := q) (A := A) (L := (part * C 4, V - D 3)) (σ := 1) (s := part * C 4) (t := C 3) (v := V - D 3) (H := V) (h := hts (V - 5 / 2) (Z - 5 / 2) V)
      (k := hts A (Z - 5 / 2) (-(1 / 10))) (.inl rfl)
      (by rw [one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 4) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show Z - 5 / 2 ≠ V; intro h; linarith) (by rw [row_mid (.inr rfl)]; show Z - 5 / 2 ≠ V - 5 / 2; intro h; linarith)
      (by rw [rk_mid (.inr rfl), sig_four]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show Z - 5 / 2 + 3 / 4 < V - D 3; linarith)
    rw [one_mul] at this
    exact this (mid_hts (by rw [b1]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' (.inr ⟨by linarith, pen', xb⟩) (.inl pen'))
      (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
  -- the second wrong call
  have E14 : Ch q A (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (Z - 5 / 2) (-(1 / 10))))
      (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) := by
    refine obeys (i := 4) (r := 3) (Ξ := V) (t := V - 7 / 2) (by decide) ⟨by norm_num, le_rfl⟩ (by rw [d3]; linarith) (sig_four V 3).symm
      (by rw [(rows_eq V).2]; exact ⟨by show V - 7 / 2 < Z - 5 / 2; linarith, by show Z - 5 / 2 ≤ V; linarith⟩)
      (fun j hj hji => ?_) ⟨2, by decide, by decide, by rw [rk_mid (.inl rfl)]; norm_num⟩ rfl (by rw [(rows_eq V).2]) q0
      (by show q ≤ Z - 5 / 2 - (V - 7 / 2); linarith) rfl (fun j h4 h3 => ?_)
      (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
    · by_cases h2 : j = 2
      · subst h2; exact .inl (row_mid (.inl rfl) V).symm
      · exact .inr ⟨hts_g j h2 hj hji, by rw [seat_four, abs_one]; exact near_two j hj⟩
    · by_cases h2 : j = 2
      · subst h2; rfl
      · rw [hts_g j h2 h3 h4, hts_g j h2 h3 h4]
  exact E11.trans (E12.trans (E13.trans E14))

/-- The last part: robot `4` comes to its right row under `U`, the leader goes sideways to the right signal point under `U`, and the others come to `U`, robot `2` to its right row. -/
theorem part_four (q0 : 0 ≤ q) (q1 : q ≤ 1 / 100) (A2 : A < U - 5 / 2) :
    Ch q A (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))))
    (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U), st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  have y3 : ∀ x : ℝ, -(1 / 2) ≤ ((x, V - D 3) : ℝ × ℝ).2 ∧ ((x, V - D 3) : ℝ × ℝ).2 ≤ 0 := fun x => by constructor <;> simp only <;> linarith
  have low' : ∀ {p : Prop}, p ∨ V - 5 / 2 ≤ Z - 5 / 2 ∧ A = A := .inr ⟨by linarith, rfl⟩
  have pen' : A < V - 5 / 2 := by linarith
  have x3 : (0 : ℝ) ≤ ((C 3, V - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have x2 : (0 : ℝ) ≤ ((C 2, V - D 3) : ℝ × ℝ).1 := by simp only; linarith
  have d3 : |((C 3, V - D 3) : ℝ × ℝ).1| = C 3 := abs_of_pos (by linarith)
  have d2 : |((C 2, V - D 3) : ℝ × ℝ).1| = C 2 := abs_of_pos (by linarith)
  have E15 : Ch q A (st (C 3, V - D 3) (hts (V - 5 / 2) (Z - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))))
      (st (C 3, V - D 3) (hts (V - 5 / 2) (U - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) :=
    falls pen' le_rfl (by linarith) (by linarith) (by linarith) le_rfl (by rw [d3]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' low' (.inr ⟨by linarith, x3⟩)
  have E16 : Ch q A (st (C 3, V - D 3) (hts (V - 5 / 2) (U - 5 / 2) V), st (C 3, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))))
      (st (C 2, V - D 3) (hts (V - 5 / 2) (U - 5 / 2) V), st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) := by
    have := side (q := q) (A := A) (L := (C 3, V - D 3)) (σ := 1) (s := C 3) (t := C 2) (v := V - D 3) (H := V) (h := hts (V - 5 / 2) (U - 5 / 2) V)
      (k := hts A (V - 7 / 2) (-(1 / 10))) (.inl rfl)
      (by rw [one_mul]) (by linarith) (by linarith) (by linarith) q0 (i := 0) (j := 1) (b := 4) (f := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl (by linarith) (by show U - 5 / 2 ≠ V; intro h; linarith) (by rw [row_mid (.inr rfl)]; show U - 5 / 2 ≠ V - 5 / 2; intro h; linarith)
      (by rw [rk_mid (.inr rfl), sig_four]; intro h; have := congrArg Prod.fst h; simp only at this; linarith) (by show U - 5 / 2 + 3 / 4 < V - D 3; linarith)
    rw [one_mul] at this
    exact this (mid_hts (by rw [d3]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' (.inr ⟨by linarith, pen', x3⟩) (.inl pen'))
      (mid_hts (by rw [d2]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low' (.inr ⟨by linarith, pen', x2⟩) (.inl pen'))
  have E17 : Ch q A (st (C 2, V - D 3) (hts (V - 5 / 2) (U - 5 / 2) V), st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))))
      (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U), st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) :=
    falls A2 (by linarith) (by linarith) le_rfl (by linarith) (by linarith) (by rw [d2]; linarith) (y3 _) (by linarith) (by norm_num) (by linarith) low'
      (.inr ⟨by linarith, rfl⟩) (.inr ⟨by linarith, x2⟩)
  exact E15.trans (E16.trans E17)

/-- **The last state is a service under `U`**: the view of the leader is sound, and the places are those of a service, with the leader on the right signal point of robot `4`. -/
theorem last_sound : SevenMixed.Snd shade (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U)) 3 ∧
    SevenSpanOdd.Srv shade (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U)) 3 U := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hU : U = V - D 3 + D 2 := rfl
  have d2 : |((C 2, V - D 3) : ℝ × ℝ).1| = C 2 := abs_of_pos (by linarith)
  have hs : (C 2, V - D 3) = signalFor shade (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U)) 0 U 4 := by
    unfold signalFor; rw [st_f (by decide), rk_mid (.inr rfl), sig_four]; exact Prod.ext rfl (by simp only; linarith)
  refine ⟨(home_look (f := 4) (o := 0) (by decide) (by decide) (by rw [d2]; exact n3) hs (good_mid rfl (.inr rfl))
      (fun j hj hlt => absurd (by rwa [seat_four, abs_one] at hlt) (near_two j hj)) (row_mid (.inr rfl) U).symm (off_far U 0)
      (by show V - D 3 < U; linarith) (by show U - 5 / 2 ≠ U; intro h; linarith)).2,
    4, by decide, ⟨1, zero_le_one, le_rfl, by rw [way_one]; exact hs⟩, fun j hj hlt => ?_, fun j hj => ?_⟩
  · rw [st_f hj, st_f (by decide)] at hlt
    exact absurd (by rwa [seat_four, abs_one] at hlt) (near_two j hj)
  · rw [st_f hj]; exact (good_mid rfl (.inr rfl) j hj).imp id .inl

end run

/-! ## No `Start` along the run -/

/-- The level of the places of a service is at most `1/3` from the height of the leader. -/
theorem srv_level {x : Fin 7 → ℝ × ℝ} {v : ℝ} (S : SevenSpanOdd.Srv shade x 3 v) : (x 3).2 - 1 / 3 ≤ v ∧ v ≤ (x 3).2 + 1 / 3 := by
  obtain ⟨q, -, ⟨t, t0, t1, hl⟩, -⟩ := S
  have e : (x 3).2 = v - t * (Real.sin (ang 7 (palette shade).card 0 (x q).1 (rk (palette shade) (shade q))) / 3) := by
    rw [hl]; unfold onWay signalFor sig; simp only; ring
  have s1 := Real.sin_le_one (ang 7 (palette shade).card 0 (x q).1 (rk (palette shade) (shade q)))
  have s2 := Real.neg_one_le_sin (ang 7 (palette shade).card 0 (x q).1 (rk (palette shade) (shade q)))
  constructor <;> nlinarith

/-- **`Kept` excludes `Start (3/50)`** for every level `v` and every follower `a`, if the target `A` is at most `3/50` below `Z - 5/2`: the hypotheses are those of `Start` that are used. -/
theorem Kept.no_start {A v : ℝ} {x y : Fin 7 → ℝ × ℝ} (h : Kept A (x, y)) (hA : Z - 5 / 2 - 3 / 50 ≤ A) {a : Fin 7} (S : SevenSpanOdd.Srv shade x 3 v) (ha : a ≠ 3)
    (hx : (x a).2 ≤ rowOf shade v a) (hfar : (y a).2 < rowOf shade v a - 3 / 50)
    (ot : ∀ j, j ≠ 3 → j ≠ a → v - 3 / 50 ≤ (y j).2 ∨ SevenOddHeld.Dn shade x y v j ∨ (x 3 = signalFor shade x 0 v j ∧ rowOf shade v j ≤ (y j).2)) : False := by
  obtain ⟨⟨l1, l2⟩, hg, h2, h4, hs⟩ := h
  simp only at l1 l2 hg h2 h4 hs
  obtain ⟨n1, n2, n3, -⟩ := numbers
  obtain ⟨v1, v2⟩ := srv_level S
  have hv : -(5 / 6) ≤ v ∧ v ≤ 1 / 3 := by constructor <;> linarith
  obtain ⟨-, -, -, -, good⟩ := S
  have hr := row_far v a
  have low : (x a).2 < -1 := by linarith
  by_cases a2 : a = 2
  · subst a2
    obtain ⟨h2, h2'⟩ := h2.resolve_left (not_le.2 low)
    rcases good 2 ha with h | h | h
    · linarith
    · linarith
    · linarith [h.1]
  by_cases a4 : a = 4
  · subst a4
    obtain ⟨b1, b2, b3⟩ := h4.resolve_left (not_le.2 low)
    rcases ot 2 (by decide) (by decide) with h | h | h
    · linarith
    · exact b2.ne (congrArg Prod.snd h.1)
    · have e := congrArg Prod.fst h.1
      unfold signalFor at e
      rw [hs, rk_mid (.inl rfl), sig_two] at e
      simp only at e; linarith
  · exact absurd (hg a a2 ha a4) (not_le.2 low)

/-! ## The start and the entry -/

section start

open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenRow (offs_mid)
open SevenRowRest (Dropped OldWait)
open SevenOddLoose (plane shape_plane plane_shape World Run Norm Ext vis Fr fr_of init look_ext move_ext chain_ext dest_grid fair_run isFrame_of)
open SevenOddEnter (Entry)
open SevenOddEntry (level first level_f level_hts passing level_cells level_leads first_lt first_inj seat_far first_no_frame first_left first_right)

/-- The targets after the looks of rule W of the robots in `S`; the leader is on its way to `(-C 3, 0)`. -/
def olds (S : Finset (Fin 7)) : Fin 7 → ℝ × ℝ := st (-C 3, 0) fun j => if j ∈ S then hts 0 Z (-(1 / 10)) j else 0

theorem olds_none : olds ∅ = level (-C 3) := by unfold olds level; simp only [Finset.notMem_empty, ite_false]

theorem olds_all : olds Finset.univ = st (-C 3, 0) (hts 0 Z (-(1 / 10))) := by unfold olds; simp only [Finset.mem_univ, ite_true]

/-- **Rule C at the start**: the leader has three robots on each side, so its place is the middle. -/
theorem first_dest : worldDest 1 (plane first 3) (othersOf (fun j => (plane first j, shade j)) 3) = pt 0 0 := by
  have hv := Two.viewOf (c := shade) first_inj shade_twice 3
  have hsc := scene_of_world (World seven shade_twice first_inj).2 (p := plane first) first_inj (3 : Fin 7)
  refine step_unique (.inl rfl) hsc (worldDest_spec (.inl rfl) hsc) ?_
  change Step 1 (plane first 3) (othersOf (fun j => (plane first j, shade j)) 3) (pt 0 0)
  set O := othersOf (fun j => (plane first j, shade j)) 3
  have hO : O.card + 1 = 7 := hv.card
  have mO : ∀ j : Fin 7, j ≠ 3 → (plane first j, shade j) ∈ O := fun j hj => (hv.mem _).2 ⟨j, hj, rfl⟩
  have hK : 1 < (pal O).card := Finset.one_lt_card.2
    ⟨shade 0, Finset.mem_image.2 ⟨_, mO 0 (by decide), rfl⟩, shade 2, Finset.mem_image.2 ⟨_, mO 2 (by decide), rfl⟩, by decide⟩
  have hS : pos (plane first 3) O = Finset.univ.image (plane first) := hv.pos_eq
  have p0 : ∀ j, plane first j 0 = (first j).1 := fun j => pt_zero _ _
  have ff : ∀ {j : Fin 7}, j ≠ 3 → first j = (seat j, 0) := fun h => level_f _ h
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have p1 : ∀ j, plane first j 1 = 0 := fun j => by
    unfold plane; rw [pt_one]
    by_cases hj : j = 3
    · rw [hj, fl]
    · rw [ff hj]
  have f0 : (first 0).1 = -3 := by rw [ff (by decide)]; show (((0 : Fin 7) : ℕ) : ℝ) - 3 = -3; norm_num
  have f6 : (first 6).1 = 3 := by rw [ff (by decide)]; show (((6 : Fin 7) : ℕ) : ℝ) - 3 = 3; norm_num
  have mS : ∀ j, plane first j ∈ pos (plane first 3) O := fun j => by rw [hS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine .inr ⟨fun h => absurd h.1 (by omega), .inr ⟨?_, .inr ⟨by omega, .inr ⟨by omega, .inl ⟨⟨?_, ?_⟩, ?_⟩⟩⟩⟩⟩
  · rintro ⟨p, hp, q, hq, hne, h⟩
    rw [hS] at hp hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    rw [p0, p0] at h
    rcases lt_trichotomy i j with h' | h' | h'
    · exact (first_lt h').ne h
    · exact hne (by rw [h'])
    · exact (first_lt h').ne' h
  · intro q hq
    obtain ⟨j, -, rfl⟩ := (hv.mem q).1 hq
    exact (p1 j).trans (p1 3).symm
  · rintro ⟨α, c, h⟩
    rw [hO, hS] at h
    exact first_no_frame h
  · refine ⟨by rw [pt_one, p1], plane first 0, mS 0, plane first 6, mS 6, fun z hz => ?_, 0, ?_, .inr ⟨?_, pt_zero _ _⟩⟩
    · rw [hS] at hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [p0, p0, p0]
      constructor
      · rcases eq_or_ne j 0 with rfl | h
        · exact le_rfl
        · exact (first_lt (Fin.pos_of_ne_zero h)).le
      · rcases eq_or_ne j 6 with rfl | h
        · exact le_rfl
        · exact (first_lt (by
            have h1 := j.isLt
            have h2 : (j : ℕ) ≠ 6 := fun k => h (Fin.ext k)
            show (j : ℕ) < 6; omega)).le
    · unfold IsSpot
      rw [hS, first_left, first_right, p0, p0, f0, f6]; norm_num
    · rintro ⟨q, hq, h⟩
      obtain ⟨j, hj, rfl⟩ := (hv.mem q).1 hq
      have h : (plane first j 0 - plane first 3 0) * (plane first j 0 - 0) ≤ 0 := h
      rw [p0, p0, ff hj, fl] at h
      have h : (seat j - -(3 / 5)) * (seat j - 0) ≤ 0 := h
      have hs := seat_far j hj
      rcases le_abs.1 hs with h1 | h1 <;> nlinarith

/-- The heights of the targets of rule W. -/
theorem old_bounds {j : Fin 7} (h2 : j ≠ 2) (h3 : j ≠ 3) : -(1 / 10) ≤ hts 0 Z (-(1 / 10)) j ∧ hts 0 Z (-(1 / 10)) j ≤ -(1 / 25) := by
  obtain ⟨-, -, -, -, -, -, -, n8, -, n10, -⟩ := numbers
  by_cases h4 : j = 4
  · subst h4; exact ⟨by show -(1 / 10) ≤ Z; linarith, n8⟩
  · rw [hts_g j h2 h3 h4]; constructor <;> norm_num

/-- **Rule W for one follower**, while the leader passes `(-2/5, 0)`: it gets the destination `-1/10` and is stopped before it. -/
theorem wait_look {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) {i : Fin 7} (h3 : i ≠ 3) (h2 : i ≠ 2) {S : Finset (Fin 7)} (hS : i ∉ S) :
    Act shade q (level (-(2 / 5)), olds S) (level (-(2 / 5)), olds (insert i S)) := by
  obtain ⟨b1, b2⟩ := old_bounds h2 h3
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have hc := level_cells p25
  have hl := level_leads p25
  have xi := level_f (-(2 / 5)) h3
  have xl : level (-(2 / 5)) 3 = (-(2 / 5), 0) := rfl
  have inn : ∀ {f}, Inner 7 (level (-(2 / 5)) f).1 ↔ f ≠ 3 := inner_ne odd7 seven hc hl
  obtain ⟨Q, hQ⟩ := sight_ex (level (-(2 / 5))) shade i (level (-(2 / 5)) i).2
  have hv := view_pts hQ
  have hwt : WaitX (level (-(2 / 5))) (0 + (level (-(2 / 5)) i).2) := by
    rw [xi]
    refine ⟨fun b l h => ?_, fun f hf => ?_⟩
    · obtain rfl := (base_odd odd7).1 h.1
      obtain rfl := lead_one seven hc h hl
      rw [xl, offs_mid]
      exact ⟨passing, by norm_num⟩
    · rw [level_f _ (inn.1 hf)]; norm_num
  have hwt := (waitAt_iff hv).2 hwt
  have hs : GridStep 1 7 (palette shade) Q (level (-(2 / 5)) i).1 ((level (-(2 / 5)) i).1, 0 - 1 / 10) := by
    refine .inr ⟨?_, .inl ⟨⟨0, hwt⟩, 0, hwt, .inl ⟨inn.2 h3, rfl⟩⟩⟩
    rintro ⟨H, h⟩
    obtain ⟨h1, h2, -⟩ := (homeAt_iff hv).1 h
    have a1 := h1 0 (inn.2 (by decide))
    have a2 := (h2 0 3 hl).2
    rw [level_f _ (by decide)] at a1
    rw [xl, offs_mid] at a2
    have a1 : (0 : ℝ) = _ := a1
    have a2 : (0 : ℝ) = _ + |(-(2 / 5) : ℝ)| / 4 := a2
    rw [passing] at a2
    linarith
  have hy : olds S i = level (-(2 / 5)) i := by
    rw [xi]; unfold olds; rw [st_f h3]; simp only [hS, ite_false]
  refine look_act (z := (seat i, hts 0 Z (-(1 / 10)) i)) hy hQ hs (upd_st h3 (by simp) fun j hj _ => by simp [hj]).symm ?_
  rw [xi]
  have := toward_down (p := (seat i, (0 : ℝ))) (D := 0 - 1 / 10) (w := hts 0 Z (-(1 / 10)) i) (by norm_num) (by linarith) (by linarith) hq.1 (by linarith [hq.2])
  rwa [show ((seat i, (0 : ℝ)).1, (seat i, (0 : ℝ)).2 + hts 0 Z (-(1 / 10)) i) = (seat i, hts 0 Z (-(1 / 10)) i) from by rw [zero_add]] at this

theorem wait_looks {q : ℝ} (hq : 0 ≤ q ∧ q ≤ 1 / 100) (S : Finset (Fin 7)) :
    Relation.ReflTransGen (Go shade q fun p => p.1 = level (-(2 / 5)) ∧ p.2 3 = (-C 3, 0)) (level (-(2 / 5)), level (-C 3)) (level (-(2 / 5)), olds S) := by
  induction S using Finset.induction_on with
  | empty => rw [olds_none]
  | insert i S hi ih =>
    by_cases h : i = 3 ∨ i = 2
    · have e1 : olds (insert i S) = olds S := funext fun j => by
        by_cases h3 : j = 3
        · rw [h3]; rfl
        unfold olds; rw [st_f h3, st_f h3]
        by_cases hj : j = i
        · have h2 : j = 2 := by rcases h with h | h; exacts [absurd (hj.trans h) h3, hj.trans h]
          have h0 : hts 0 Z (-(1 / 10)) j = 0 := by rw [h2]; rfl
          simp only [h0, ite_self]
        · simp only [Finset.mem_insert, hj, false_or]
      rw [e1]; exact ih
    · exact ih.tail ⟨wait_look hq (fun k => h (.inl k)) (fun k => h (.inr k)) hi, rfl, rfl⟩

variable {δ : ℝ}

/-- The event runs from the start `first`. -/
abbrev Runs (δ : ℝ) := Run seven shade_twice first_inj δ

/-- **The first part of the runs**: the leader goes from `-3/5` to `(-C 3, 0)`; it is at `-2/5` from the time `N₂` to the time `N₃`, and then the
followers have the targets of `olds`; it is at `(-C 3, 0)` at the time `N₄`. -/
structure Opened (r : Runs δ) (N₂ N₃ N₄ : ℕ) : Prop where
  le₁ : N₂ ≤ N₃
  le₂ : N₃ ≤ N₄
  one : ∀ k ≤ N₂, (vis (r.state k)).1 = first ∨ vis (r.state k) = (level (-(2 / 5)), level (-C 3))
  two : ∀ k, N₂ ≤ k → k ≤ N₃ → (vis (r.state k)).1 = level (-(2 / 5)) ∧ (vis (r.state k)).2 3 = (-C 3, 0)
  start : vis (r.state N₂) = (level (-(2 / 5)), level (-C 3))
  aims : vis (r.state N₃) = (level (-(2 / 5)), olds Finset.univ)
  three : ∀ k, N₃ ≤ k → k ≤ N₄ → vis (r.state k) = (level (-(2 / 5)), olds Finset.univ) ∨ vis (r.state k) = (level (-C 3), olds Finset.univ)
  stop : vis (r.state N₄) = (level (-C 3), olds Finset.univ)

theorem Opened.congr {r r' : Runs δ} {N₂ N₃ N₄ : ℕ} (h : Opened r N₂ N₃ N₄) (e : ∀ k ≤ N₄, r'.state k = r.state k) : Opened r' N₂ N₃ N₄ := by
  obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨a, b, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, fun k k1 k2 => ?_, ?_⟩
  · rw [e k (by omega)]; exact h1 k hk
  · rw [e k (by omega)]; exact h2 k k1 k2
  · rw [e _ (by omega)]; exact h3
  · rw [e _ b]; exact h4
  · rw [e k k2]; exact h5 k k1 k2
  · rw [e _ le_rfl]; exact h6

theorem opened_ex (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ (r : Runs δ) (N₂ N₃ N₄ : ℕ), SevenOddLoose.Good r ∧ Opened r N₂ N₃ N₄ ∧ Norm shade (r.state N₄) (level (-C 3)) (olds Finset.univ) ∧ Fr (r.state N₂) := by
  obtain ⟨n1, n2, n3, -⟩ := numbers
  obtain ⟨r₀, g₀, m₀⟩ := init (x₀ := first) seven shade_twice δ first_inj
  have fl : first 3 = (-(3 / 5), 0) := rfl
  have den : 0 < 3 / 5 - C 3 := by linarith
  have ez : ((-C 3, (0 : ℝ)) : ℝ × ℝ) = partWay (first 3) (0, 0) (1 - 5 / 3 * C 3) := by
    rw [fl]; unfold partWay
    exact Prod.ext (by simp only; ring) (by simp)
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level (-C 3))) odd7 g₀ m₀ (i := 3) (d := (0, 0)) rfl
    first_dest (β := 1 - 5 / 3 * C 3) (by linarith) (by linarith) ez (.inr (by
      rw [fl]; unfold Six.Service.sqDist
      show δ ^ 2 ≤ (-C 3 - -(3 / 5)) ^ 2 + (0 - 0) ^ 2
      nlinarith)) (y' := level (-C 3)) upd_lead (.inl rfl) (.inl rfl)
  obtain ⟨r₂, N₂, g₂, E₂, m₂⟩ := move_ext (O := fun p => p.1 = first ∨ p = (level (-(2 / 5)), level (-C 3))) (i := 3) (β := 1 / 5 / (3 / 5 - C 3)) odd7 g₁ m₁
    (by positivity) ((div_le_one den).2 (by linarith)) (.inl rfl) (x' := level (-(2 / 5))) (by
      have := div_mul_cancel₀ (1 / 5 : ℝ) den.ne'
      have e : partWay (first 3) (level (-C 3) 3) (1 / 5 / (3 / 5 - C 3)) = (-(2 / 5), 0) := by
        rw [fl]; show partWay _ (-C 3, 0) _ = _
        unfold partWay
        refine Prod.ext ?_ (by simp)
        simp only
        linear_combination this
      rw [e]; exact upd_lead) (.inr rfl)
  have aC : |-C 3| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos (by linarith)]; linarith
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have F₂ : Fr (r₂.state N₂) := fr_of (m₂.vis odd7) (level_cells p25) (level_cells aC)
  obtain ⟨r₃, N₃, g₃, E₃, m₃, -⟩ := chain_ext odd7 two_shades h0 (wait_looks ⟨h0.le, h1⟩ Finset.univ) ⟨rfl, rfl⟩ g₂ le_rfl F₂ m₂
  obtain ⟨r₄, N₄, g₄, E₄, m₄⟩ := move_ext (O := fun p => p = (level (-(2 / 5)), olds Finset.univ) ∨ p = (level (-C 3), olds Finset.univ)) (i := 3) (β := 1) odd7 g₃ m₃
    zero_le_one le_rfl (.inl rfl) (x' := level (-C 3)) (by
      have e : partWay (level (-(2 / 5)) 3) (olds Finset.univ 3) 1 = (-C 3, 0) := by
        show partWay (-(2 / 5), 0) (-C 3, 0) 1 = _; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [e]; exact upd_lead) (.inr rfl)
  have E := E₁.trans E₂
  have i3 := E₃.le
  have i4 := E₄.le
  have s₃ : ∀ k ≤ N₃, r₄.state k = r₃.state k := E₄.old
  have s₂ : ∀ k ≤ N₂, r₄.state k = r₂.state k := fun k hk => (s₃ k (hk.trans i3)).trans (E₃.old k hk)
  refine ⟨r₄, N₂, N₃, N₄, g₄, ⟨i3, i4, fun k hk => ?_, fun k k1 k2 => ?_, ?_, ?_, E₄.ok, m₄.vis odd7⟩, m₄, by rw [s₂ _ le_rfl]; exact F₂⟩
  · rw [s₂ k hk]; exact E.ok k (Nat.zero_le k) hk
  · rw [s₃ k k2]; exact E₃.ok k k1 k2
  · rw [s₂ _ le_rfl]; exact m₂.vis odd7
  · rw [s₃ _ le_rfl]; exact m₃.vis odd7

/-- **What the first part gives**: a time `s` with `Entry`, the row at the height `0`; the crossing of `2/5` with an old target; the first
`Dropped` row is the one with the leader at `(-C 3, 0)`. -/
theorem Opened.entry {r : Runs δ} {N₂ N₃ N₄ : ℕ} (h : Opened r N₂ N₃ N₄) (h0 : 0 < δ) (hr : EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r) :
    ∃ s ≤ N₂, Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ Leads (placesAt r 1 0 s) 0 (3 : Fin 7) ∧ (∃ t, OldWait r 1 0 s (3 : Fin 7) t) ∧
      Dropped r 1 0 0 N₄ ∧ (∀ t, s ≤ t → t ≤ N₄ → Dropped r 1 0 0 t → vis (r.state t) = (level (-C 3), olds Finset.univ)) ∧
      ∀ t, s ≤ t → t ≤ N₄ → ∃ d, (vis (r.state t)).1 = level d := by
  obtain ⟨i3, i4, H1, H2, H3, H4, H5, H6⟩ := h
  obtain ⟨n1, n2, n3, -⟩ := numbers
  have a2 : |-C 3| = C 3 := by rw [abs_neg, abs_of_pos (by linarith)]
  have aC : |-C 3| ≤ 1 / 2 := by rw [a2]; linarith
  have p25 : |(-(2 / 5) : ℝ)| ≤ 1 / 2 := by rw [passing]; norm_num
  have isF : ∀ t, vis (r.state t) = (level (-(2 / 5)), level (-C 3)) → IsFrame 7 1 0 (Finset.univ.image (r.posAt t)) := fun t ht =>
    isFrame_of (e := Equiv.refl _) (by
      have : shape 7 1 0 (r.posAt t) = level (-(2 / 5)) := congrArg Prod.fst ht
      rw [this]; exact level_cells p25)
  have noF : ∀ t, (vis (r.state t)).1 = first → ∀ α c, ¬ IsFrame 7 α c (Finset.univ.image (r.posAt t)) := fun t ht α c => by
    have e : r.posAt t = plane first := (plane_shape odd7 (r.posAt t)).symm.trans (congrArg plane ht)
    rw [e]; exact first_no_frame
  obtain ⟨s, sN, ⟨α, c, hs⟩, hmin⟩ := first_frame (r := r) ⟨1, 0, isF N₂ H3⟩
  have Vs : vis (r.state s) = (level (-(2 / 5)), level (-C 3)) := (H1 s sN).resolve_left fun h => noF s h α c hs
  have s0 : s ≠ 0 := by
    rintro rfl
    have h1 : (vis (r.state 0)).1 = first := by
      have e : r.posAt 0 = plane first := start_at hr
      show shape 7 1 0 (r.posAt 0) = first
      rw [e]; exact shape_plane odd7 first
    exact noF 0 h1 α c hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero s0
  have hF := isF _ Vs
  have hE : Entry r 1 0 (d + 1) := ⟨hmin, p2_enter δ h0 _ r hr seven two_shades 1 0 _ hF,
    enterRow δ h0 _ r hr seven two_shades 1 0 d (fun u hu => hmin u (by omega)) hF, spacing δ h0 _ r hr seven two_shades 1 0 _ hmin hF⟩
  have all : ∀ t, d + 1 ≤ t → t ≤ N₂ → vis (r.state t) = (level (-(2 / 5)), level (-C 3)) := fun t h1 h2 => (H1 t h2).resolve_left fun h =>
    noF t h 1 0 (p2_frame δ h0 _ r hr seven two_shades 1 0 _ hE.framed t h1).isFrame
  have pass : ∀ t, d + 1 ≤ t → t ≤ N₃ → (vis (r.state t)).1 = level (-(2 / 5)) ∧ (vis (r.state t)).2 3 = (-C 3, 0) := fun t h1 h2 => by
    rcases Nat.lt_or_ge N₂ t with h | h
    · exact H2 t h.le h2
    · rw [all t h1 h]; exact ⟨rfl, rfl⟩
  have l25 := level_leads p25
  have lD := level_leads aC
  have l3 : ∀ d, level d 3 = (d, 0) := fun _ => rfl
  have o3 : olds Finset.univ 3 = (-C 3, 0) := rfl
  refine ⟨d + 1, sN, hE, fun i => ?_, ?_, ?_, ?_, fun t h1 h2 hd => ?_, fun t h1 h2 => ?_⟩
  · have e : (r.posAt (d + 1) i 1 - 0) / 1 = (level (-(2 / 5)) i).2 := congrArg Prod.snd (congrFun (congrArg Prod.fst Vs) i)
    have : (level (-(2 / 5)) i).2 = 0 := by
      by_cases hi : i = 3
      · rw [hi]; rfl
      · rw [level_f _ hi]
    rw [this, sub_zero] at e; exact e
  · show Leads (vis (r.state (d + 1))).1 0 3
    rw [Vs]; exact l25
  · -- the first change of the target of robot `0`
    by_contra hno
    have key : ∀ t, N₂ ≤ t → t ≤ N₃ → (vis (r.state t)).2 0 = (seat 0, 0) := fun t ht => by
      induction t, ht using Nat.le_induction with
      | base => intro _; rw [H3]; exact level_f (-C 3) (j := 0) (by decide)
      | succ t ht ih =>
        intro h2
        by_contra hne
        refine hno ⟨t, by omega, fun t' h3 h4 h => ?_, ?_, (0 : Fin 7), by decide, fun h => hne (Eq.trans h (ih (by omega)))⟩
        · obtain ⟨e1, e2⟩ := pass t' h3 (by omega)
          have h : (vis (r.state t')).2 3 = (vis (r.state t')).1 3 := h
          rw [e1, e2, l3] at h
          have := congrArg Prod.fst h
          simp only at this; linarith
        · show |((vis (r.state t)).1 3).1| = 2 / 5
          rw [(pass t (by omega) (by omega)).1, l3]; exact passing
    have h1 := key N₃ i3 le_rfl
    rw [H4] at h1
    have h1 : olds Finset.univ 0 = (seat 0, 0) := h1
    rw [olds_all, st_f (by decide)] at h1
    have := congrArg Prod.snd h1
    have b := (old_bounds (j := 0) (by decide) (by decide)).2
    simp only at this; linarith
  · have hd : SevenRowRest.Drop (level (-C 3)) (olds Finset.univ) 0 := by
      refine ⟨fun l h => ?_, fun f hf => ?_⟩
      · obtain rfl := lead_one seven (level_cells aC) h lD
        rw [l3, o3]; exact ⟨rfl, rfl⟩
      · have hne : f ≠ 3 := (inner_ne odd7 seven (level_cells aC) lD).1 hf
        rw [level_f _ hne, olds_all, st_f hne]
        by_cases h2 : f = 2
        · subst h2; show (0 : ℝ) - 1 / 10 ≤ 0 ∧ (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 0; norm_num
        · obtain ⟨b1, b2⟩ := old_bounds h2 hne
          exact ⟨by simp only; linarith, by simp only; linarith, le_rfl⟩
    show SevenRowRest.Drop (vis (r.state N₄)).1 (vis (r.state N₄)).2 0 ∧ ∀ l, Leads (vis (r.state N₄)).1 0 l →
      (vis (r.state N₄)).2 l = (vis (r.state N₄)).1 l ∧ |((vis (r.state N₄)).1 l).1| < 2 / 5
    rw [H6]
    refine ⟨hd, fun l h => ?_⟩
    obtain rfl := lead_one seven (level_cells aC) h lD
    show olds Finset.univ 3 = level (-C 3) 3 ∧ |(level (-C 3) 3).1| < 2 / 5
    rw [o3, l3]; exact ⟨rfl, by show |-C 3| < _; rw [a2]; linarith⟩
  · have no : (vis (r.state t)).1 ≠ level (-(2 / 5)) := fun e => by
      have h := (hd.2 (3 : Fin 7) (by show Leads (vis (r.state t)).1 0 3; rw [e]; exact l25)).2
      have h : |((vis (r.state t)).1 3).1| < 2 / 5 := h
      rw [e, l3] at h
      have h : |(-(2 / 5) : ℝ)| < 2 / 5 := h
      rw [passing] at h; exact lt_irrefl _ h
    rcases Nat.lt_or_ge N₃ t with h | h
    · exact (H5 t h.le h2).resolve_left fun e => no (by rw [e])
    · exact absurd (pass t h1 h).1 no
  · rcases Nat.lt_or_ge N₃ t with h | h
    · rcases H5 t h.le h2 with e | e
      · exact ⟨_, congrArg Prod.fst e⟩
      · exact ⟨_, congrArg Prod.fst e⟩
    · exact ⟨_, (pass t h1 h).1⟩

/-- **What the runs do after the entry**, for every target `A` at which robot `2` is stopped after its wrong call (`-7/2 ≤ A < U - 5/2`): seven robots, three colours, spacing `1`, `δ ≤ 1/100`.
There is an admitted run from idle robots with an `Entry` at the time `s`, a state `Held` at the time `t₁`, no crowd before `t₁`, and a time `t ≥ t₁` with a sound view of the leader and the places of a
service under `U`; robots `2` and `4` are then on their right rows under `U` with the targets `A` and `V - 7/2`, the other followers are on `U`; and at all times from `s` to `t` the state is `Kept`. -/
theorem low_pair {A : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) (A1 : -(7 / 2) ≤ A) (A2 : A < U - 5 / 2) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t, s ≤ t₁ ∧ t₁ ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ t', s ≤ t' → t' ≤ t₁ → Dropped r 1 0 0 t' → ¬ SevenOddHeld.Crowd r 1 0 0 t') ∧
      SevenSpan.plc r 1 0 t = st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U) ∧ SevenSpan.tgt r 1 0 t = st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10))) ∧
      ∀ t', s ≤ t' → t' ≤ t → Kept A (SevenSpan.plc r 1 0 t', SevenSpan.tgt r 1 0 t') := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  obtain ⟨r₁, N₂, N₃, N₄, g₁, O₁, m₁, F₁⟩ := opened_ex h0 h1
  have iN := O₁.le₁.trans O₁.le₂
  have eo := olds_all
  have el := level_hts (-C 3)
  have d0 : Mid A (level (-C 3), olds Finset.univ) := by
    rw [el, eo]
    exact mid_hts (by rw [abs_neg_pos (by linarith)]; linarith) ⟨by norm_num, le_rfl⟩ (by linarith) (by norm_num) (by norm_num) (.inl (by norm_num)) (.inl (by norm_num)) (.inr (by norm_num))
  have c1 := part_one h0.le h1 A1 A2
  rw [← el, ← eo] at c1
  obtain ⟨r₂, N₅, g₂, E₂, m₂, d2⟩ := chain_ext odd7 two_shades h0 c1 d0 g₁ iN F₁ m₁
  have F₂ : Fr (r₂.state N₂) := by rw [E₂.old _ iN]; exact F₁
  set xc := st (-C 2, 0 - D 3) (hts (Z - 5 / 2) Z Z) with hxc
  set yc := st (-C 2, 0 - D 3) (hts A Z (-(1 / 10))) with hyc
  obtain ⟨step, snd⟩ := part_home
  have hcc : Cells xc (Equiv.refl _) := st_cells (by show |-C 2| ≤ _; rw [abs_neg_pos (by linarith)]; linarith)
  obtain ⟨Q, hQ⟩ := sight_ex xc shade 3 (xc 3).2
  have go2 := dest_grid odd7 seven two_shades shade_twice hcc hQ (step Q hQ)
  have e02 : Z - (0 - D 3) + (xc 3).2 = Z := by show Z - (0 - D 3) + (0 - D 3) = Z; ring
  simp only at go2
  rw [e02] at go2
  obtain ⟨r₃, N₆, g₃, E₃, m₃, k, k1, k2, kL, kv, kv', kb, ka⟩ := look_ext (O := Mid A) (i := 3) (z := (0, Z)) (d := (0, Z))
    (β := 1) odd7 g₂ m₂ rfl go2 zero_le_one le_rfl
    (by unfold partWay; exact Prod.ext (by simp) (by simp)) (.inl rfl) upd_lead d2 (mid_home A2).1
  have i₅ : N₂ ≤ N₅ := iN.trans E₂.le
  have F₃ : Fr (r₃.state N₂) := by rw [E₃.old _ i₅]; exact F₂
  have c3 : Ch δ A (xc, st (0, Z) (hts A Z (-(1 / 10)))) _ :=
    (Relation.ReflTransGen.single ⟨by
      have := Act.move (col := shade) (q := δ) xc (st (0, Z) (hts A Z (-(1 / 10)))) 3 1 zero_le_one le_rfl
      rwa [show partWay (xc 3) (st (0, Z) (hts A Z (-(1 / 10))) 3) 1 = (0, Z) from by
        show partWay (-C 2, 0 - D 3) (0, Z) 1 = _; unfold partWay; exact Prod.ext (by simp) (by simp), upd_lead] at this, (mid_home A2).2⟩).trans
      ((part_two h0.le h1 A2).trans ((part_three h0.le h1 A2).trans (part_four h0.le h1 A2)))
  obtain ⟨r₄, N₇, g₄, E₄, m₄, -⟩ := chain_ext odd7 two_shades h0 c3 (mid_home A2).1 g₃ (i₅.trans E₃.le) F₃ m₃
  obtain ⟨r, hr, sr, ev⟩ := fair_run g₄ N₇
  have j4 := E₂.le
  have j5 := E₃.le
  have j6 := E₄.le
  have s3 : ∀ t ≤ N₆, r.state t = r₃.state t := fun t h => (sr t (h.trans j6)).trans (E₄.old t h)
  have s2 : ∀ t ≤ N₅, r.state t = r₂.state t := fun t h => (s3 t (h.trans j5)).trans (E₃.old t h)
  have s1 : ∀ t ≤ N₄, r.state t = r₁.state t := fun t h => (s2 t (h.trans j4)).trans (E₂.old t h)
  have O := O₁.congr s1
  obtain ⟨s, sN, hE, hρ, hl, hw, hD, hd, hlev⟩ := O.entry h0 hr
  have i1 : s ≤ N₄ := sN.trans iN
  -- all states from the row on
  have mids : ∀ t, N₄ ≤ t → t ≤ N₇ → Mid A (vis (r.state t)) := fun t h h' => by
    rcases Nat.lt_or_ge N₆ t with h2 | h2
    · rw [sr t h']; exact E₄.ok t h2.le h'
    rcases Nat.lt_or_ge N₅ t with h3 | h3
    · rw [s3 t h2]; exact E₃.ok t h3.le h2
    · rw [s2 t h3]; exact E₂.ok t h h3
  have looks : r.Looks k (3 : Fin 7) :=
    ⟨(ev k (by omega)).trans ((E₄.evs k k2).trans kL.1), by rw [s3 k k2.le]; exact kL.2⟩
  have Vk : vis (r.state k) = (xc, yc) := by rw [s3 k k2.le]; exact kv
  have good : SevenRowRest.Good r 1 0 k (3 : Fin 7) := ⟨.inl looks, .inr (by
    show SevenMixed.Snd shade (vis (r.state k)).1 3
    rw [Vk]; exact snd)⟩
  have hx : ∃ t, N₄ ≤ t ∧ SevenRowRest.Good r 1 0 t (3 : Fin 7) := ⟨k, by omega, good⟩
  obtain ⟨p1, p2⟩ := Nat.find_spec hx
  have p3 : Nat.find hx ≤ k := Nat.find_min' hx ⟨by omega, good⟩
  have p4 : ∀ t, N₄ ≤ t → t < Nat.find hx → ¬ SevenRowRest.Good r 1 0 t (3 : Fin 7) := fun t h h' hG => Nat.find_min hx h' ⟨h, hG⟩
  generalize Nat.find hx = t₁ at p1 p2 p3 p4
  have noC : ∀ t, Mid A (vis (r.state t)) → ¬ SevenOddHeld.Crowd r 1 0 0 t := by
    rintro t ⟨⟨-, hdip, -⟩, -⟩ ⟨B, ⟨a, b, d, ha, hb, hd', ab, ad, bd⟩, -, hA⟩
    have only : ∀ j : Fin 7, B j → j = 3 ∨ j = 2 := fun j hj => by
      obtain ⟨-, q2, q3⟩ := hA j hj
      by_contra h
      have q4 : ((vis (r.state t)).2 j).2 = 0 := (congrArg Prod.snd q2).trans q3
      exact (hdip j (fun k => h (.inl k)) (fun k => h (.inr k))).ne q4
    rcases only a ha with h1 | h1 <;> rcases only b hb with h2 | h2 <;> rcases only d hd' with h3 | h3 <;>
      first | exact ab (h1.trans h2.symm) | exact ad (h1.trans h3.symm) | exact bd (h2.trans h3.symm)
  have S4 : vis (r.state N₄) = (level (-C 3), olds Finset.univ) := O.stop
  have V7 := m₄.vis odd7
  rw [← sr _ le_rfl] at V7
  refine ⟨r, hr, s, t₁, N₇, i1.trans p1, by omega, hE, hρ, ⟨hl, hw, ⟨N₄, i1, p1, hD, .inr ⟨?_, p2, p4⟩⟩, ?_⟩, fun t h h' hdt => ?_,
    congrArg Prod.fst V7, congrArg Prod.snd V7, fun t h h' => ?_⟩
  · show ((vis (r.state N₄)).1 3).1 ≠ 0
    rw [S4]; show -C 3 ≠ 0; linarith
  · exact (mids t₁ p1 (by omega)).1.2.2
  · rcases Nat.lt_or_ge N₄ t with h2 | h2
    · exact noC t (mids t h2.le (by omega))
    · refine noC t ?_
      rw [hd t h h2 hdt]; exact d0
  · show Kept A (vis (r.state t))
    rcases Nat.lt_or_ge N₄ t with h2 | h2
    · exact (mids t h2.le h').2
    · obtain ⟨d, hd⟩ := hlev t h h2
      unfold Kept
      rw [hd]
      have l3 : level d 3 = (d, 0) := rfl
      have lf : ∀ j : Fin 7, j ≠ 3 → (level d j).2 = 0 := fun j hj => by rw [level_f _ hj]
      refine ⟨by rw [l3]; constructor <;> norm_num, fun j _ j3 _ => by rw [lf j j3]; norm_num, .inl (by rw [lf 2 (by decide)]; norm_num), .inl (by rw [lf 4 (by decide)]; norm_num), rfl⟩

/-- **The last state is not over**: robot `2` is pending with a target below its row, the other followers are not on their rows, and the leader is neither at `2/5` nor above the followers. -/
theorem last_open {A : ℝ} {r : Runs δ} {t : ℕ} (A2 : A < U - 5 / 2) (ex : SevenSpan.plc r 1 0 t = st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U))
    (ey : SevenSpan.tgt r 1 0 t = st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) : ¬ Over r 1 0 t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have d2 : |C 2| = C 2 := abs_of_pos (by linarith)
  have ex : shape 7 1 0 (r.posAt t) = _ := ex
  have ey : shape 7 1 0 (aimAt r t) = _ := ey
  have hL : |((C 2, V - D 3) : ℝ × ℝ).1| ≤ 1 / 2 := by show |C 2| ≤ _; rw [d2]; linarith
  have F : SevenOddHeld.Fix shade (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U)) (st (C 2, V - D 3) (hts A (V - 7 / 2) (-(1 / 10)))) (Equiv.refl _) 3 :=
    ⟨odd7, seven, two_shades, shade_twice, st_cells hL, st_cells hL, st_leads hL⟩
  have fo : ∀ {j}, j ≠ 3 → Foll 7 (st (C 2, V - D 3) (hts (U - 5 / 2) (U - 5 / 2) U) j).1 := fun hj => SevenSideEnds.foll_of (F.inn hj)
  rintro (hc | hs | hm)
  · obtain ⟨⟨-, -, Ξ, hS | hF⟩, -⟩ := hc
    · have hS : Serve shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hS
      rw [ex, ey] at hS
      obtain ⟨g1, g2⟩ := hS.foll 2 (fo (by decide))
      rcases g2 with ⟨h3, -⟩ | h3
      · have h3 : A = U - 5 / 2 := congrArg Prod.snd h3
        linarith
      · obtain ⟨-, -, -, b, l, hl, -, h1, -⟩ := h3
        obtain ⟨rfl, rfl⟩ := F.ld hl
        have h1 := congrArg Prod.fst h1
        unfold signalFor at h1
        rw [st_f (j := 2) (by decide), rk_mid (.inl rfl), sig_two] at h1
        have h1 : C 2 = -C 2 := h1
        linarith
    · have hF : Finish shade (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) Ξ := hF
      rw [ex, ey] at hF
      have g0 := abs_le.1 (hF.foll 0 (fo (by decide))).2.1
      have g2 := abs_le.1 (hF.foll 2 (fo (by decide))).2.1
      unfold gap at g0 g2
      rw [row_shade, st_f (by decide)] at g0
      rw [row_mid (.inl rfl), st_f (by decide)] at g2
      have g0 : -(1 / 4) ≤ U - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ∧ U - (Ξ - (((0 : ℕ) : ℝ) + 3 / 2)) ≤ 1 / 4 := g0
      have g2 : -(1 / 4) ≤ U - 5 / 2 - (Ξ - 5 / 2) ∧ U - 5 / 2 - (Ξ - 5 / 2) ≤ 1 / 4 := g2
      push_cast at g0
      linarith [g0.1, g0.2, g2.1, g2.2]
  · have hs : Settled (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hs
    rw [ex, ey] at hs
    have h1 := (hs 0 3 F.hl).1.2
    rw [offs_mid, st_l] at h1
    have h1 : |C 2| = 2 / 5 := h1
    linarith
  · have hm : Homing (shape 7 1 0 (r.posAt t)) (shape 7 1 0 (aimAt r t)) := hm
    rw [ex, ey] at hm
    obtain ⟨H, hH, -⟩ := hm
    obtain ⟨h1, -⟩ := (SevenSpan.home_iff (SevenSpan.image_iff _)).1 hH
    have a1 : U - 0 = H := h1 0 (F.inn (by decide))
    have a2 : U - 5 / 2 - 0 = H := h1 2 (F.inn (by decide))
    linarith

/-- **(3), as it is worded, is REFUTED: two followers with far targets after an `Entry`.**  Seven robots, three colours.  There is an admitted run from idle robots with an `Entry` at `s`, a state `Held` at
`t₁`, no crowd before `t₁`, and a time `t ≥ t₁` at which the leader has a sound view and is at a place of a service under `U`, and robots `2` and `4`, on their right rows, both have targets more than
`9/10` below these rows.  Neither is being served (its target is below its right row), and `Start (3/50)` holds at `t` for no level and no follower. -/
theorem two_far (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t, s ≤ t₁ ∧ t₁ ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ t', s ≤ t' → t' ≤ t₁ → Dropped r 1 0 0 t' → ¬ SevenOddHeld.Crowd r 1 0 0 t') ∧ (palette shade).card = 3 ∧ ¬ Over r 1 0 t ∧
      SevenMixed.Snd shade (SevenSpan.plc r 1 0 t) 3 ∧ SevenSpanOdd.Srv shade (SevenSpan.plc r 1 0 t) 3 U ∧
      (∀ i : Fin 7, i = 2 ∨ i = 4 → (SevenSpan.plc r 1 0 t i).2 = rowOf shade U i ∧ (SevenSpan.tgt r 1 0 t i).2 < rowOf shade U i - 9 / 10) ∧
      ∀ v (a : Fin 7), ¬ Start r 1 0 v (3 : Fin 7) a t := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hV : V = Z - 1 / 1000 := rfl
  have hU : U = V - D 3 + D 2 := rfl
  have hZ : Z = D 2 - D 3 := rfl
  obtain ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, ex, ey, a7⟩ := low_pair (A := -(7 / 2)) h0 h1 le_rfl (by linarith)
  refine ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, card_shade, last_open (by linarith) ex ey, by rw [ex]; exact last_sound.1, by rw [ex]; exact last_sound.2, fun i hi => ?_, fun v a I => ?_⟩
  · rw [ex, ey, row_mid hi]
    rcases hi with rfl | rfl
    · exact ⟨rfl, by show -(7 / 2 : ℝ) < _; linarith⟩
    · exact ⟨rfl, by show V - 7 / 2 < _; linarith⟩
  · obtain ⟨S, -, ne, hx, -, -, ot⟩ := I
    have S : SevenSpanOdd.Srv shade (SevenSpan.plc r 1 0 t) 3 v := S
    have v1 := (srv_level S).1
    have hx : (SevenSpan.plc r 1 0 t a).2 ≤ rowOf shade v a := hx
    have ot : ∀ j : Fin 7, j ≠ 3 → j ≠ a → v - 3 / 50 ≤ (SevenSpan.tgt r 1 0 t j).2 ∨ SevenOddHeld.Dn shade (SevenSpan.plc r 1 0 t) (SevenSpan.tgt r 1 0 t) v j ∨
      (SevenSpan.plc r 1 0 t (3 : Fin 7) = signalFor shade (SevenSpan.plc r 1 0 t) 0 v j ∧ rowOf shade v j ≤ (SevenSpan.tgt r 1 0 t j).2) := ot
    rw [ex, ey] at ot
    rw [ex] at v1
    have v1 : V - D 3 - 1 / 3 ≤ v := v1
    -- the one of the robots `2` and `4` that is not `a` satisfies none of the three conditions
    by_cases a2 : a = 2
    · rcases ot 4 (by decide) (by rw [a2]; decide) with h | h | h
      · have h : v - 3 / 50 ≤ V - 7 / 2 := h
        linarith
      · have h : V - 7 / 2 = U - 5 / 2 := congrArg Prod.snd h.1
        linarith
      · have h := h.2
        rw [row_mid (.inr rfl)] at h
        have h : v - 5 / 2 ≤ V - 7 / 2 := h
        linarith
    · rcases ot 2 (by decide) (fun h => a2 h.symm) with h | h | h
      · have h : v - 3 / 50 ≤ -(7 / 2) := h
        linarith
      · have h : -(7 / 2) = U - 5 / 2 := congrArg Prod.snd h.1
        linarith
      · have h := h.2
        rw [row_mid (.inl rfl)] at h
        have h : v - 5 / 2 ≤ -(7 / 2) := h
        linarith

/-- **After an `Entry` a run can come to a sound service with two low targets and never satisfy `Start (3/50)` up to then.**  Seven robots, three colours; the run, `s` and `t₁` as in `two_far`.  Robot `2` is stopped
after its wrong call `3/50` below its right row under `Z`, so its target is never *more* than `3/50` below a right row at which it stands.  At `t` the leader has a sound view and is at a place of a service
under `U`; robots `2` and `4` are on their right rows under `U` and pending; the target of `4` is more than `9/10` below its row, the target of `2` is below its row, but less than `3/50`.  At **no** time from the
entry to `t` does `Start (3/50)` hold, for any level and any follower. -/
theorem never_start (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    ∃ r : Runs δ, EAdmitted (axesAt δ) (World seven shade_twice first_inj).1 r ∧ ∃ s t₁ t, s ≤ t₁ ∧ t₁ ≤ t ∧
      Entry r 1 0 s ∧ (∀ i, r.posAt s i 1 / 1 = 0) ∧ SevenOddEnter.Held r 1 0 0 s t₁ (3 : Fin 7) ∧
      (∀ t', s ≤ t' → t' ≤ t₁ → Dropped r 1 0 0 t' → ¬ SevenOddHeld.Crowd r 1 0 0 t') ∧ (palette shade).card = 3 ∧ ¬ Over r 1 0 t ∧
      SevenMixed.Snd shade (SevenSpan.plc r 1 0 t) 3 ∧ SevenSpanOdd.Srv shade (SevenSpan.plc r 1 0 t) 3 U ∧
      (∀ i : Fin 7, i = 2 ∨ i = 4 → (SevenSpan.plc r 1 0 t i).2 = rowOf shade U i ∧ (SevenSpan.tgt r 1 0 t i).2 < rowOf shade U i) ∧
      (SevenSpan.tgt r 1 0 t (4 : Fin 7)).2 < rowOf shade U 4 - 9 / 10 ∧ rowOf shade U 2 - 3 / 50 < (SevenSpan.tgt r 1 0 t (2 : Fin 7)).2 ∧
      ∀ t', s ≤ t' → t' ≤ t → ∀ v (a : Fin 7), ¬ Start r 1 0 v (3 : Fin 7) a t' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, -⟩ := numbers
  have hd := bounds.2.2.2.2.2.2
  have hV : V = Z - 1 / 1000 := rfl
  have hU : U = V - D 3 + D 2 := rfl
  obtain ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, ex, ey, a7⟩ := low_pair (A := Z - 5 / 2 - 3 / 50) h0 h1 (by linarith) (by linarith [hd.2])
  refine ⟨r, hr, s, t₁, t, a1, a2, a3, a4, a5, a6, card_shade, last_open (by linarith [hd.2]) ex ey, by rw [ex]; exact last_sound.1, by rw [ex]; exact last_sound.2, fun i hi => ?_, ?_, ?_,
    fun t' h h' v a I => (a7 t' h h').no_start le_rfl I.srv I.ne I.hx I.far I.ot⟩
  · rw [ex, ey, row_mid hi]
    rcases hi with rfl | rfl
    · exact ⟨rfl, by show Z - 5 / 2 - 3 / 50 < _; linarith [hd.2]⟩
    · exact ⟨rfl, by show V - 7 / 2 < _; linarith⟩
  · rw [ey, row_mid (.inr rfl)]; show V - 7 / 2 < _; linarith
  · rw [ey, row_mid (.inl rfl)]; show _ < Z - 5 / 2 - 3 / 50; linarith

end start

end SevenOddArrive

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
