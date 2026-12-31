module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutSoon

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `StuckOld` is reached with a pending follower and both leaders at rest

Hub task 7914, after 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the
printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, an admitted run that reaches `StuckOld`.  It answers one half of item (1): the case of a pending follower with both
leaders at rest **does occur**, so it cannot be excluded for all admitted runs.  Whether the start is over in time from there is open, and item (2) is open.

`StuckOld` (7904) is the state in which a leader reads a service on `H` while some robot has an *old target*, that is a target from a look before the present state that is not its place: both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H`
or on its own row under `H`.

## The run

Eight robots `0, …, 7` from left to right with the colours `1 0 0 1 1 0 0 1` (rank `1` for colour `0`, rank `2` for colour `1`); `0` and `7` are the leaders; `H = 0`; rank `1` has the row `-3/2`, rank `2` the row `-5/2`.  All robots are idle at the start (`origin`): the left leader at its
end, `1`, `2`, `3`, `4`, `6` on `0`, `5` on its row, and the right leader exactly at the signal point that sends `6` to the row of rank `2`.  The rank of `6` is `1`, so this signal is wrong.

1. `6` looks.  It does not see its own colour; with a colour of rank `2` the places are a service, and it obeys: its target is `-5/2`.  It moves to `-3/2`, which is its own row, and is not activated again up to `σ`.
2. `7` looks.  With the true colours its place is on no ray, the view is not good, and it breaks level outwards.  The move stops on the ray of follower `4`.
3. `7` looks again.  Now `5` and `6` are on their rows and `7` is on the ray of `4`: a service.  It serves `4` and goes home to `(7/2, 0)`.
4. At `σ` it looks again.  Both leaders rest at their ends, the left half holds `0` with two colours (`Split`, so `Firm`), the right half is on its rows, and `6` still has the target `-5/2`.

**Not over up to `σ`** (`phase_open`): at the places of the start the view is not good for the true colours; and once `6` has the target `-5/2`, the places are not sound with `6` further down on its way, so the state is not clean.  The leaders do not wait, and there is no homecoming.

## Status

`δ` is the least move.  *Step* is `hδ : 0 < δ` and `hδ' : δ ≤ 1/50`.  *Caught* is `h : Caught r σ`: what the run has at `σ` (admitted, idle start in a frame, `RestRooted` at `0`, not over up to `σ`, the places and the targets at `σ`, and that `7` looks).

| Statement | Hypotheses | Status |
|---|---|---|
| **`stuck_reached`**, item (3) | Step | PROVED: an admitted run and a time `σ` with `StuckOld` and `SoonOld` (from `σ` to `σ`), both leaders at rest, exactly one old target, that of follower `6`; not over up to `σ`; `n = 8` |
| **`not_leadersBusy`**, item (1), "it cannot occur" | none | PROVED: `LeadersBusy` is false |
| `stuck_follower` | `h : StuckOld`, Duo (an admitted run, `n ≥ 5` even, two colours, the two leaders), `z`, `z'` (both leaders rest) | PROVED: some follower has an old target |
| `caught_reached`; `arrives` | Step | PROVED: the run; its places and targets step by step |
| `Caught.stuck`; `Caught.only`; `Caught.split`; `Caught.foll` | Caught | PROVED: `StuckOld`; the only old target is that of `6`; the left half is `Split`; the followers are `1` to `6` |
| `phase_open` | `h : Phase` (the state is one of the run) | PROVED: the start is not over |
| `goes_6`, `goes_out`, `goes_on`, `goes_4`, `goes_home` | none | PROVED: the destinations of the five looks that change a target |
| `caught_post`, `caught_snd` | none | PROVED: the last places are a service on `0`; every robot has a good view |
| `served_flat`, `served_wrong` | `S : Side` (the names of the robots of one half), the places of this half, for `served_wrong` two colours | PROVED: one half of a service |
| `Arrives.zero`; `Arrives.move`, `Arrives.look`; `Phase.inn` | none; a run so far (`Arrives`) and one move or look with its data; numbers | PROVED: the run goes on; the state is one of the run |
| `halt_nums`, `halt_eq`, `halt_end`, `near_BL`, `origin_cells`, `caught_cells` | none | PROVED: numbers and cells |
| `LeadersBusy` | | DEFINED, and refuted |
| `wrong`, `halt₁`, `origin`, `caught`, `caught'`, `Phase`, `Arrives`, `Caught` | | DEFINED |

No theorem is only stated.  No search and no simulation was run for this file; everything above is a proof.  The run uses the places, rays and looks of `SevenLastManyRoot.lean`; `Arrives.move`, `Arrives.look`, `phase_open` and `caught_reached` follow `Comes.move`, `Comes.look`,
`now_open` and `root_reached` there, which are stated for another start.

**Not covered here.**

* **Whether the start is over in time from `StuckOld`**, for this run or in general: neither proved nor refuted.  No residual is made smaller: `StuckOld` and `HomeStuck` of 7904 stay as they are.
* **Whether `StuckOld` occurs where the reduction needs it**, that is after a first last step of case B with both leaders home and the target of `l'` outside.  The run here starts from rest, and nothing is stated about last steps in it.  So a proof that uses what
  happens before `σ` in the reduction could still exclude a pending follower there; a proof from `StuckOld`, an admitted run, an idle start and `RestRooted` alone cannot.
* The run has `n = 8`, two colours in the order above and `δ ≤ 1/50`; other teams are not treated.
* **What can be pending in `StuckOld`**, with nothing proved from there on:
  * a follower, with any old target, in either half; both leaders at rest (which occurs) or not;
  * a leader whose half holds `H` with one colour, its target straight below (then `Sunk` applies: a `Dip` comes);
  * a leader with its target `Below` whose half has all its resting followers on their rows;
  * a leader with its target `Below` whose half has all its resting followers on `H` and does not hold `H`, since others of this half are pending.

  For the three cases of a leader neither a run is given nor a proof that there is none.
* Everything else that `SevenLastHomeOutSoon.lean` lists as not covered: `Dip`; `HalfServed`; `Meets` in the cases named there; `Back`; `Ended`; `OldLead`; `Falsely`; `InLess`; a leader off its base column at the last step; case C; `n = 6`, odd teams, case A2.1.  So
  the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutStuck

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (homeAt_iff)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base Fol fol_iff)
open SevenRowsNear (foll_of)
open SevenPoor (In)
open SevenNotRich (points framed_points team)
open SevenLooseRun (Run Norm vis look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 cell_l cell_r fol8 offs_l offs_r r1 r2 Ends s₁ c₁ nums)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyRoot (hue two_hues twice Side sideL sideR sg₁ sg₂ sg₃ offs_pt blind_A st upd st_ends st_foll cells_st lead_or BL BR ends_B ends_BR not_clean two_clean part_zero Served
  post_mk way_pt served_home served_3 served_far Dest look_call rowOf₀ look_far look_home look_break endR near_st near_R near_BR in_c cell_4 cell_6 full full' wh wh' wf Post dest_ex)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (At)
open SevenLastHomeOutMeets (Split Firm)
open SevenLastHomeOutSwing (SoonOld)
open SevenLastHomeOutSoon (StuckOld)

/-! ## 0. With both leaders at rest a follower is pending -/

section general

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' : Fin w.1.n} {σ : ℕ}

/-- **If both leaders rest, the old target in `StuckOld` is that of a follower.** -/
theorem stuck_follower (h : StuckOld r α c b b' l l' H σ) (D : Duo r α c e b b' l l') (z : tgt r α c σ l = plc r α c σ l) (z' : tgt r α c σ l' = plc r α c σ l') :
    ∃ f, Fo r α c f ∧ tgt r α c σ f ≠ plc r α c σ f := by
  obtain ⟨i, hi⟩ := h.old
  refine ⟨i, fun β hβ hw => ?_, hi⟩
  rcases D.third (t := 0) ⟨hβ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hi z
  · exact hi z'

/-- "In `StuckOld` some leader has an old target", for all admitted runs from idle robots in a frame that are not over yet.  REFUTED: `not_leadersBusy`. -/
def LeadersBusy : Prop :=
  ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ),
    Duo r α c e b b' l l' → IsFrame w.1.n α c (Finset.univ.image w.1.start) → RestRooted r α c b b' l l' 0 → tgt r α c 0 = plc r α c 0 → (∀ s ≤ σ, ¬ Over r α c s) →
      StuckOld r α c b b' l l' H σ → tgt r α c σ l ≠ plc r α c σ l ∨ tgt r α c σ l' ≠ plc r α c σ l'

end general

/-! ## 1. The places of the run -/

section places

variable {b : ℝ} {l f₁ f₂ f₃ : Fin 8} {x : Fin 8 → ℝ × ℝ} {κ : Fin 8 → Fin 2}

/-- The right leader at the signal point that sends the nearest follower to the row of rank `2`. -/
abbrev wrong : ℝ × ℝ := SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)
/-- The distance from the base at which the right leader stops, on the ray of follower `4`. -/
def halt₁ : ℝ := s₁ / c₁ * s₁

theorem halt_nums : (0 < halt₁ ∧ halt₁ ≤ 4 / 25) ∧ (0 < s₁ / c₁ ∧ s₁ / c₁ ≤ 1) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have p : 0 < c₁ := by linarith
  have q : s₁ / c₁ ≤ 4 / 5 := (div_le_iff₀ p).2 (by linarith)
  have q0 : 0 < s₁ / c₁ := div_pos s0 p
  unfold halt₁
  exact ⟨⟨by positivity, by nlinarith⟩, q0, by linarith⟩

theorem halt_eq : SevenLastManyRoot.pt b halt₁ (-s₁) = SevenLastManyRoot.pt b (s₁ / c₁ * s₁) (-(s₁ / c₁ * c₁)) := by
  obtain ⟨-, c0, -⟩ := nums
  rw [div_mul_cancel₀ _ (by linarith : (0 : ℝ) < c₁).ne']; rfl

/-- A half whose leader is at its end and whose followers are all on `0`. -/
theorem served_flat (S : Side b l f₁ f₂ f₃) (h : x l = (b, 0)) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = 0) (h3 : (x f₃).2 = 0) : Served κ x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 0, le_rfl, zero_le_one, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inl h2, .inl h3⟩
  rw [h]; unfold onWay; exact Prod.ext (by simp) (by simp)

/-- A half whose leader calls `f₁` to the row of rank `2`, with `f₂` on its row. -/
theorem served_wrong (S : Side b l f₁ f₂ f₃) (k1 : κ f₁ = 1) (k2 : κ f₂ = 0) (h : x l = SevenLastManyRoot.pt b c₁ (-s₁)) (h1 : (x f₁).2 = 0) (h2 : (x f₂).2 = -(3 / 2)) (h3 : (x f₃).2 = 0) :
    Served κ x b l f₁ f₂ f₃ := by
  refine ⟨f₁, 1, zero_le_one, le_rfl, .inl rfl, ?_, fun h => absurd rfl h, fun h => absurd h S.ne.1.2.1, .inl h1, .inr ?_, .inl h3⟩
  · rw [k1, SevenLastManyRoot.rk1, (sg₁ S).2, way_pt, h, one_mul, one_mul]
  · rw [k2, SevenLastManyRoot.rk0, r1, h2]; norm_num

/-- **The start**: the left leader at its end, the right one at `wrong`; follower `5` on its row, the others on `0`. -/
abbrev origin : Fin 8 → ℝ × ℝ := st BL wrong 0 0 0 0 (-(3 / 2)) 0

/-- **The places of `StuckOld`**, and the targets: only follower `6` has a target that is not its place. -/
abbrev caught : Fin 8 → ℝ × ℝ := st BL BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))
@[inherit_doc caught] abbrev caught' : Fin 8 → ℝ × ℝ := st BL BR 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(5 / 2))

theorem halt_end : 7 / 2 - 1 / 3 < (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)).1 ∧ (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)).1 ≤ 4 := by
  obtain ⟨⟨h0, h1⟩, -⟩ := halt_nums
  exact endR ⟨by linarith, by linarith⟩

theorem origin_cells : Cells origin (Equiv.refl _) := cells_st ⟨ends_B.1, endR in_c.1⟩
theorem caught_cells : Cells caught (Equiv.refl _) := cells_st ends_B
theorem near_BL : Near BL.1 (-(7 / 2)) := by unfold Near BL; norm_num

/-- Follower `6` obeys the signal for the wrong rank: with the own colour of rank `2` it sees a service. -/
theorem goes_6 : Dest origin 6 (5 / 2, -(5 / 2)) := by
  have T := post_mk (κ := Function.update hue 6 1) origin_cells ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_wrong sideR (by decide) (by decide) rfl rfl rfl rfl)
  exact look_call sideR T (fun j hj => Function.update_of_ne hj _ _) (sideR.mem.2 (by decide)) ((sg₁ sideR).2.trans (by rw [zero_sub]; rfl) |>.symm) rfl

/-- The right leader sees no service and breaks level outwards. -/
theorem goes_out : Dest (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 7 (SevenLastManyRoot.pt (7 / 2) (-(1 / 2)) (-s₁)) := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  have hc : Cells (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨ends_B.1, endR in_c.1⟩
  exact (look_break sideR hc (near_st near_BL (near_R ⟨by linarith, by linarith⟩) hc) rfl fun v W hV => blind_A sideR hc (sideR.leads hc) rfl (.inr (.inl rfl)) rfl (.inr rfl) hV).2
    ⟨6, fol8.2 (by decide), rfl⟩ (by linarith)

/-- From its stop on the ray of follower `4` the right leader goes to the signal point of `4`. -/
theorem goes_on : Dest (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 7 (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) := by
  obtain ⟨-, q0, q1⟩ := halt_nums
  have hc : Cells (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨ends_B.1, halt_end⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_far sideR (by decide) (by decide) (by decide) q0.le q1 halt_eq rfl rfl (.inl rfl))
  exact look_far sideR T q0 halt_eq rfl rfl rfl

/-- Follower `4` obeys. -/
theorem goes_4 : Dest (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) 4 (1 / 2, -(5 / 2)) := by
  have hc : Cells (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨ends_B.1, endR in_c.2.2.1⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inl rfl))
  exact look_call sideR T (fun _ _ => rfl) (sideR.mem.2 (by decide)) ((sg₃ sideR).trans (by rw [zero_sub]; rfl) |>.symm) rfl

/-- The right leader goes home. -/
theorem goes_home : Dest (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) 7 BR := by
  have hc : Cells (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (Equiv.refl _) := cells_st ⟨ends_B.1, endR in_c.2.2.1⟩
  have T := post_mk (κ := hue) hc ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_3 sideR (by decide) (by decide) (by decide) rfl rfl rfl (.inr rfl))
  refine look_home sideR T rfl rfl rfl rfl ⟨1, foll_of five8 hc (fol8.2 (by decide)), ?_⟩
  rw [(rowOf₀ sideL).1]; show (0 : ℝ) ≠ _; norm_num

/-- **The last places are those of a service on `0`** for the true colours. -/
theorem caught_post : Post (Equiv.refl _) hue hue 0 caught :=
  post_mk caught_cells ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_home sideR (by decide) (by decide) (by decide) rfl rfl rfl rfl)

/-- Every robot has a good view there. -/
theorem caught_snd (i : Fin 8) : Snd hue caught i :=
  ⟨hue i, mem_palette hue i, caught_post.sound five8 odd8 (fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, rfl, fun _ => by by_cases h : j = i <;> simp [h]⟩)
    fun j => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), fun _ => by by_cases h : j = i <;> simp [h]⟩⟩

end places

/-! ## 2. The states of the run, and why the start is not over -/

section states

variable {δ : ℝ} {t : ℕ}

/-- **The states of the run**: (one) the places of the start; (two) follower `6` has the target `-5/2`, the left leader is at its end, and the right one is strictly inside or at its end. -/
inductive Phase : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {y : Fin 8 → ℝ × ℝ} : Phase (origin, y)
  | two {R R' : ℝ × ℝ} {h₄ h₄' h₆ : ℝ} (hR : 7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) (hb : R.1 < 7 / 2 ∨ R = BR) (hr : -(1 / 3) ≤ R.2) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
      Phase (st BL R 0 0 0 h₄ (-(3 / 2)) h₆, st BL R' 0 0 0 h₄' (-(3 / 2)) (-(5 / 2)))

theorem Phase.inn {u v h₄ h₄' h₆ : ℝ} {R' : ℝ × ℝ} (hu : 0 < u ∧ u < 1 / 3) (hv : -(1 / 3) ≤ v) (h6 : h₆ = 0 ∨ h₆ = -(3 / 2)) :
    Phase (st BL (SevenLastManyRoot.pt (7 / 2) u v) 0 0 0 h₄ (-(3 / 2)) h₆, st BL R' 0 0 0 h₄' (-(3 / 2)) (-(5 / 2))) :=
  .two (endR ⟨by linarith, hu.2⟩) (.inl (by rw [SevenLastManyRoot.pt_R]; show 7 / 2 - u < 7 / 2; linarith)) hv h6

/-- **The start is not over in these states.** -/
theorem phase_open {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 twice δ x₀ h₀} (h : Phase (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  obtain ⟨-, c0, c1⟩ := nums
  have P : ∃ R h₄ h₆, plc r 1 0 t = st BL R 0 0 0 h₄ (-(3 / 2)) h₆ ∧ (7 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 4) ∧ (R.1 < 7 / 2 ∨ R = BR) := by
    generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | ⟨hR, hb, -, -⟩
    · refine ⟨_, _, _, congrArg Prod.fst e, endR in_c.1, .inl ?_⟩
      show (SevenLastManyRoot.pt (7 / 2) c₁ (-s₁)).1 < 7 / 2
      rw [SevenLastManyRoot.pt_R]; show 7 / 2 - c₁ < 7 / 2; linarith
    · exact ⟨_, _, _, congrArg Prod.fst e, hR, hb⟩
  obtain ⟨R, h₄, h₆, ex, hR, hb⟩ := P
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact cells_st ⟨ends_B.1, hR⟩
  have l0 := sideL.leads hc
  have l7 := sideR.leads hc
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | ⟨hR, -, hr, h6⟩
    · have ex := congrArg Prod.fst e
      rw [show plc r 1 0 t = _ from ex] at hc l7
      exact not_clean ex rfl (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _) (fun S hV => blind_A sideR hc l7 rfl (.inr (.inl rfl)) rfl (.inl rfl) hV) hC
    · exact two_clean ⟨ends_B.1, hR⟩ hr (.inr rfl) h6 (congrArg Prod.fst e) (congrArg Prod.snd e) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 l0).1.1
    rw [ex, st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l] at h
    norm_num at h
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    rcases hb with hb | rfl
    · have h := (hA.2.1 _ _ l7).1.1
      rw [ex, st_ends.2, offs_r] at h
      linarith
    · obtain ⟨b, l, hl, hne⟩ := hA.2.2
      rcases lead_or hc hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [ex] at hne <;> exact hne rfl

/-! ## 3. The run -/

/-- Some run from `origin` comes to the places `x` with the targets `y`, through states of `Phase`. -/
def Arrives (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 twice δ origin origin_cells) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Phase (vis (r.state s))) ∧ Norm hue (r.state N) x y

variable {x x' y y' : Fin 8 → ℝ × ℝ} {z d p g : ℝ × ℝ}

theorem Arrives.zero (δ : ℝ) : Arrives δ origin origin := by
  obtain ⟨r, g, m⟩ := SevenLooseRun.init five8 twice δ origin origin_cells
  exact ⟨r, 0, g, fun s hs => by rw [Nat.le_zero.1 hs, m.vis five8]; exact .one, m⟩

theorem Arrives.move (a : Arrives δ x y) (i : Fin 8) (hp : x i = p) (hg : y i = g) (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p g β = z) (hx' : Function.update x i z = x')
    (hc : Cells x' (Equiv.refl _)) (h1 : Phase (x', y)) : Arrives δ x' y := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, rfl⟩ := h
  rw [← hp, ← hg] at hx'
  have h0 : Phase (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m'⟩ := move_ext (O := Phase) odd8 g m b0 b1 h0 hx' hc h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

theorem Arrives.look (a : Arrives δ x y) (i : Fin 8) (hp : x i = p) (hy : y i = p) (hd : Dest x i d) (hcd : FCol 8 (i : ℕ) d.1)
    (h : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay p d β = z ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist p z)) (hy' : Function.update y i z = y')
    (hc : Cells y' (Equiv.refl _)) (h1 : Phase (x, y')) : Arrives δ x y' := by
  obtain ⟨r, N, g, ok, m⟩ := a
  obtain ⟨β, b0, b1, e, far⟩ := h
  rw [← hp] at e far
  have h0 : Phase (x, y) := by rw [← m.vis five8]; exact ok N le_rfl
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Phase) odd8 two_hues g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

/-- **The run**: `6` obeys the wrong signal and stops on its own row, its target pending; the right leader breaks, stops on the ray of `4`, serves `4` and goes home. -/
theorem arrives (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : Arrives δ caught caught' := by
  obtain ⟨⟨s0, s1⟩, c0, c1⟩ := nums
  obtain ⟨⟨h0, h1⟩, -⟩ := halt_nums
  have eW : Ends BL wrong := ⟨ends_B.1, endR in_c.1⟩
  have eH : Ends BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) := ⟨ends_B.1, halt_end⟩
  have eS : Ends BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) := ⟨ends_B.1, endR in_c.2.2.1⟩
  have a1 : Arrives δ origin (st BL wrong 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    (Arrives.zero δ).look 6 st_foll.2.2.2 st_foll.2.2.2 goes_6 (cell_6 _) (full' δ _ _) (upd (0, 0) _).2.2.2.2 (cells_st eW) .one
  have a2 : Arrives δ (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL wrong 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a1.move 6 st_foll.2.2.2 st_foll.2.2.2 (wf _) (upd (0, 0) _).2.2.2.2 (cells_st eW) (.inn ⟨by linarith, c1⟩ (by linarith) (.inr rfl))
  have a3 : Arrives δ (st BL wrong 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a2.look 7 st_ends.2 st_ends.2 goes_out (cell_r (endR ⟨le_rfl, by norm_num⟩)) (wh' sideR hδ (by linarith) (by linarith) (by linarith)) (upd _ 0).1.2 (cells_st eH)
      (.inn ⟨by linarith, c1⟩ (by linarith) (.inr rfl))
  have a4 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a3.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st eH) (.inn ⟨h0, by linarith⟩ (by linarith) (.inr rfl))
  have a5 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) halt₁ (-s₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a4.look 7 st_ends.2 st_ends.2 goes_on (cell_r eS.2) (full' δ _ _) (upd _ 0).1.2 (cells_st eS) (.inn ⟨h0, by linarith⟩ (by linarith) (.inr rfl))
  have a6 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(5 / 2))) :=
    a5.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st eS) (.inn ⟨s0, by linarith⟩ (by linarith) (.inr rfl))
  have a7 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 0 (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(5 / 2))) :=
    a6.look 4 st_foll.2.1 st_foll.2.1 goes_4 (cell_4 _) (full' δ _ _) (upd (0, 0) _).2.2.1 (cells_st eS) (.inn ⟨s0, by linarith⟩ (by linarith) (.inr rfl))
  have a8 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(5 / 2))) :=
    a7.move 4 st_foll.2.1 st_foll.2.1 (full _ _) (upd (0, 0) _).2.2.1 (cells_st eS) (.inn ⟨s0, by linarith⟩ (by linarith) (.inr rfl))
  have a9 : Arrives δ (st BL (SevenLastManyRoot.pt (7 / 2) s₁ (-c₁)) 0 0 0 (-(5 / 2)) (-(3 / 2)) (-(3 / 2))) caught' :=
    a8.look 7 st_ends.2 st_ends.2 goes_home (cell_r ends_BR) (full' δ _ _) (upd _ 0).1.2 (cells_st ends_B) (.inn ⟨s0, by linarith⟩ (by linarith) (.inr rfl))
  exact a9.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ends_B) (.two ends_BR (.inr rfl) (by unfold BR; norm_num) (.inr rfl))

/-! ## 4. `StuckOld` is reached, with a follower pending and both leaders at rest -/

/-- **What the run has at `σ`**: it is admitted, from idle robots in a frame, `RestRooted` at `0`; the start is not over up to `σ`; the right leader looks at `σ` at the places `caught` with the targets `caught'`. -/
structure Caught (r : Run five8 twice δ origin origin_cells) (σ : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 hue twice origin origin_cells).1 r
  duo : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7
  frame : IsFrame 8 1 0 (Finset.univ.image (points origin))
  idle : plc r 1 0 0 = origin ∧ tgt r 1 0 0 = origin
  root : RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0
  opn : ∀ s ≤ σ, ¬ Over r 1 0 s
  places : plc r 1 0 σ = caught
  targets : tgt r 1 0 σ = caught'
  looks : r.Looks σ 7

theorem caught_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ origin origin_cells) (σ : ℕ), Caught r σ := by
  obtain ⟨-, c0, c1⟩ := nums
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := arrives hδ hδ'
  obtain ⟨d, hd, hcd, -⟩ := dest_ex caught_cells 7
  obtain ⟨r₀, N, g, X, -, t, t1, htN, hl, vt, -, hall⟩ := look_ext (O := fun _ => True) (i := 7) (d := d) odd8 two_hues g₁ m (st_ends.2.trans st_ends.2.symm) hd hcd zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) rfl (fun j => by
      by_cases h : j = 7
      · subst h; rw [Function.update_self]; exact hcd
      · rw [Function.update_of_ne h]; exact cells_st ends_B j) trivial trivial
  have hO : ∀ s ≤ t, Phase (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [X.old s h]; exact ok s h
    · rw [hall s h hs, ← m.vis five8]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 two_hues hδ hr
  have hF := (framed_points five8 origin_cells).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 7 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have xt : plc r 1 0 t = caught := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = caught' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have D : Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := 7 / 2) (l' := 7) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideR.leads caught_cells)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or caught_cells h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl D₂.ne
    · exact D₂
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => phase_open (by rw [V s (by omega)]; exact hO s h)
  have e0 : plc r 1 0 0 = origin := e0
  have O : SevenLooseBreak.Opn r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = origin := O.idle.trans e0
  have W : offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 ∧ offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show origin 0 = _ from st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l]; norm_num, by rw [show origin 7 = _ from st_ends.2, offs_pt sideR]; linarith⟩
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W, no, xt, yt, L⟩

variable {r : Run five8 twice δ origin origin_cells} {σ : ℕ}

theorem Caught.foll (h : Caught r σ) {j : Fin 8} : Fo r 1 0 j ↔ j ≠ 0 ∧ j ≠ 7 := by
  show Inner 8 (plc r 1 0 0 j).1 ↔ _
  rw [h.idle.1]; exact (fol_iff five8 origin_cells).symm.trans fol8

/-- The left half holds `0` with two colours. -/
theorem Caught.split (h : Caught r σ) : Split r 1 0 (-(7 / 2)) 0 σ := by
  have a : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → At r 1 0 0 σ j := fun j hj => by
    unfold At; rw [h.places, h.targets]
    rcases hj with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have o : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → Own (-(7 / 2)) (plc r 1 0 0 j).1 := fun j hj => by
    rw [h.idle.1]; unfold Own
    rcases hj with rfl | rfl | rfl
    · show (0 : ℝ) ≤ -(5 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(3 / 2) * -(7 / 2); norm_num
    · show (0 : ℝ) ≤ -(1 / 2) * -(7 / 2); norm_num
  have b : ∀ j : Fin 8, j = 1 ∨ j = 2 ∨ j = 3 → SevenLastHomeOutCalled.By r 1 0 0 σ j := fun j hj => by
    obtain ⟨h1, h2⟩ := a j hj
    unfold SevenLastHomeOutCalled.By; rw [h1, h2]; norm_num
  exact ⟨(1 : Fin 8), (2 : Fin 8), (3 : Fin 8),
    ⟨⟨h.foll.2 (by decide), h.foll.2 (by decide), h.foll.2 (by decide)⟩, ⟨o 1 (by decide), o 2 (by decide), o 3 (by decide)⟩, by decide,
      .inl ⟨show hue 3 ≠ hue 1 by decide, show hue 3 ≠ hue 2 by decide⟩⟩,
    ⟨a 1 (by decide), b 2 (by decide), b 3 (by decide), fun _ => a 2 (by decide)⟩, show hue 3 ≠ hue 1 by decide⟩

/-- **`StuckOld` holds at `σ`.** -/
theorem Caught.stuck (h : Caught r σ) : StuckOld r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 σ := by
  refine ⟨.inl (.inl h.split), ?_, ⟨7 / 2, (7 : Fin 8), h.duo.lead' σ, h.looks, by rw [h.places]; exact caught_snd 7⟩, fun f hf => ?_, ⟨(6 : Fin 8), ?_⟩, .inl ?_, .inl ?_⟩
  · rw [h.places]; exact ⟨rfl, rfl⟩
  · have hf := h.foll.1 hf
    obtain ⟨a1, a2, a3⟩ := rowOf₀ sideR
    rw [h.places]
    have six : f = (1 : Fin 8) ∨ f = (2 : Fin 8) ∨ f = (3 : Fin 8) ∨ f = (4 : Fin 8) ∨ f = (5 : Fin 8) ∨ f = (6 : Fin 8) := by
      have key : ∀ f : Fin 8, f ≠ 0 ∧ f ≠ 7 → f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 ∨ f = 5 ∨ f = 6 := by decide
      exact key f hf
    rcases six with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr a3.symm
    · exact .inr a2.symm
    · exact .inr a1.symm
  · rw [h.places, h.targets]
    intro e
    have e : (-(5 / 2) : ℝ) = -(3 / 2) := congrArg Prod.snd e
    norm_num at e
  · rw [h.targets]; rfl
  · rw [h.targets]; rfl

/-- **The only old target is that of follower `6`**: both leaders and the five other followers rest. -/
theorem Caught.only (h : Caught r σ) (j : Fin 8) : tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6 := by
  rw [h.places, h.targets]
  constructor
  · intro hne
    by_contra hj
    have key : ∀ j : Fin 8, j ≠ 6 → j = 0 ∨ j = 7 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    rcases key j hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne (st_ends.1.trans st_ends.1.symm)
    · exact hne (st_ends.2.trans st_ends.2.symm)
    · exact hne (st_foll.1.1.trans st_foll.1.1.symm)
    · exact hne (st_foll.1.2.1.trans st_foll.1.2.1.symm)
    · exact hne (st_foll.1.2.2.trans st_foll.1.2.2.symm)
    · exact hne (st_foll.2.1.trans st_foll.2.1.symm)
    · exact hne (st_foll.2.2.1.trans st_foll.2.2.1.symm)
  · rintro rfl e
    have e : (-(5 / 2) : ℝ) = -(3 / 2) := congrArg Prod.snd e
    norm_num at e

/-- **`StuckOld` with a pending follower and both leaders at rest is reached from rest**: eight robots, two colours, every least move `0 < δ ≤ 1/50`.  There are an admitted run from idle robots in a frame, `RestRooted` at time `0`, and
a time `σ` with: the start is not over up to `σ`; at `σ` both `StuckOld` and `SoonOld` (with `s = σ`) hold; both leaders rest; and exactly one robot has an old target, follower `6`, which is on its own row `3/2` under `H = 0` and has its
target `1` below this row. -/
theorem stuck_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 50) : ∃ (r : Run five8 twice δ origin origin_cells) (σ : ℕ),
    (EAdmitted (axesAt δ) (team five8 hue twice origin origin_cells).1 r ∧ Duo r 1 0 (Equiv.refl _) (-(7 / 2)) (7 / 2) 0 7 ∧ IsFrame 8 1 0 (Finset.univ.image (points origin)) ∧
      (plc r 1 0 0 = origin ∧ tgt r 1 0 0 = origin) ∧ RestRooted r 1 0 (-(7 / 2)) (7 / 2) 0 7 0) ∧
    (∀ s ≤ σ, ¬ Over r 1 0 s) ∧ (StuckOld r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 σ ∧ SoonOld r 1 0 (-(7 / 2)) (7 / 2) 0 7 0 σ σ) ∧
    (tgt r 1 0 σ 0 = plc r 1 0 σ 0 ∧ tgt r 1 0 σ 7 = plc r 1 0 σ 7) ∧ (∀ j : Fin 8, tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 6) ∧
    Fo r 1 0 6 ∧ plc r 1 0 σ 6 = (5 / 2, rowOf hue 0 6) ∧ tgt r 1 0 σ 6 = (5 / 2, rowOf hue 0 6 - 1) := by
  obtain ⟨r, σ, h⟩ := caught_reached hδ hδ'
  have k := h.stuck
  refine ⟨r, σ, ⟨h.adm, h.duo, h.frame, h.idle, h.root⟩, h.opn, ⟨k, k.soonOld h.duo⟩, ⟨?_, ?_⟩, h.only, h.foll.2 (by decide), ?_, ?_⟩
  · by_contra e; exact absurd ((h.only 0).1 e) (by decide)
  · by_contra e; exact absurd ((h.only 7).1 e) (by decide)
  · rw [h.places, (rowOf₀ sideR).1]; rfl
  · rw [h.targets, (rowOf₀ sideR).1]; exact Prod.ext rfl (by show (-(5 / 2) : ℝ) = _; norm_num)

/-- **A pending follower with both leaders at rest cannot be excluded.** -/
theorem not_leadersBusy : ¬ LeadersBusy := fun hall => by
  obtain ⟨r, σ, ⟨-, D, hF, ⟨h1, h2⟩, K⟩, no, ⟨hS, -⟩, ⟨z, z'⟩, -⟩ := stuck_reached (δ := 1 / 50) (by norm_num) le_rfl
  exact (hall _ _ r 1 0 _ _ _ _ _ 0 σ D hF K (h2.trans h1.symm) no hS).elim (fun h => h z) fun h => h z'

end states
end SevenLastHomeOutStuck
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
