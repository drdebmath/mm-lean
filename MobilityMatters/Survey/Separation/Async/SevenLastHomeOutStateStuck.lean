module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutStuckLast

@[expose] public section

/-!
# Even teams, `n ≥ 8`, case B with both leaders home, the target of `l'` outside: `StateStuck` is not smaller than `StuckOld`, and a run reaches `CallReady`

Hub task 8021, after 7932 (`SevenLastHomeOutStuckLast.lean`), 7914 (`SevenLastHomeOutStuck.lean`) and 7904 (`SevenLastHomeOutSoon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, an admitted run with `RowsStuck`, is settled in the negative: there is none.  For item (1), what follows `CallReady`,
only this is proved: a run from rest reaches `CallReady`, so it cannot be excluded.  What follows it is open, and so is item (2) of the task.

`StuckOld` (7904) is the state in which a leader looks and reads a service on `H` while some robot has an *old target*, that is a target from an earlier look that is not its place: both leaders are exactly at their ends `(b, H)`, `(b', H)`, and every follower is on `H` or on its own row
under `H`.  A robot is *pending* if it has an old target.  `RowsStuck` (7932): `l'` is pending, and every follower of the half of `l` is on its own row under `H`.  `CallReady` (7932): `StuckOld` with `l'` pending and a follower of the half of `l` on `H`.  `StateStuck` (7932): `StuckOld`, and both
leaders rest with a pending follower, or `CallReady` for one of the two leaders.

## Results

1. **`no_rowsStuck`: `RowsStuck` never holds in a `StuckOld`**, in any admitted run, open or not.  So **`not_rowsReached`**: the statement `RowsReached`, "an admitted run reaches a `StuckOld` that is `RowsStuck`", is REFUTED.
2. **`stateStuck_iff_stuckOld`: in an open run `StateStuck` and `StuckOld` are the same.**  7932 left open whether its residual is smaller; it is not.  Likewise `homeStateStuck_iff`: `HomeStateStuck` and `HomeStuck` are the same.  What 7932 gives is thus a finer description of `StuckOld`, not a smaller
   residual.
3. **`stuck_ready`**: in an open run a `StuckOld` with `l'` pending is `CallReady` at once; no epochs are needed (compare `called_of` of 7932).
4. **`callReady_reached`: an admitted run reaches `CallReady`**, and so `CallPending`: eight robots, two colours, every `0 < δ ≤ 1/2`, from idle robots in a frame, `RestRooted` at time `0`, and not over up to that time.  All followers rest on `H`, and the only old target is that of the left leader.
   So **`not_neverReady`**: the statement `NeverReady`, that no such run reaches `CallReady`, is REFUTED.

## Why

* **`RowsStuck`**: if `l'` is pending, the field `lead'` of `StuckOld` says that the half of `l'` does not hold `H` with two colours (`Split`).  If no follower of the half of `l` rested on `H`, all followers at rest on `H` would be in the half of `l'`.  Then `Firm`, in its last form, gives three of them that
  do not all have one colour, and this is `Split` for the half of `l'`.  In its other forms `Firm` gives a follower of the half of `l` at rest on `H`, or `Split` for the half of `l'`.  A row is at least `1` under `H`, so such a follower is not on its row.
* **The run**, with `H = 0`: all followers are on `0`; the left half has colour `0`, the right half the colours `1 1 0`; the left leader is at its end `(-7/2, 0)`, the right one at `(7/2, 1/2)`, above its end.  Two leaders on their base columns at different heights cannot both be on a service, and followers of
  two colours at one height are not a final phase (`blind_apart`).  So both leaders look, have no good view and break straight down, to the height `-6` (`goes_down`).  The left one does not move.  The scheduler stops the right one after `1/2 ≥ δ`, which is its end.  Now the places are those of a service on
  `0`, the right leader looks, and the target of the left one is still `(-7/2, -6)`.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).

| Statement | Hypotheses | Status |
|---|---|---|
| `split_mk` | `f` (`x`, `y`, `z` are followers), `o` (all of the half of `b'`), `a` (all at rest on `H`), `ne : x ≠ y`, `h1`, `h2` (the colour of `z` is not that of `x`, nor that of `y`) | PROVED: `Split` for the half of `b'` |
| `firm_half` | Duo, `F : Firm`, `nS` (not `Split` for the half of `l'`) | PROVED: some follower of the half of `l` rests on `H` |
| `stuck_rest` | `h : StuckOld`, Duo, `hz` (the target of `l'` is not its end) | PROVED: the same |
| **`no_rowsStuck`** | `h : StuckOld`, Duo | PROVED: not `RowsStuck` |
| **`stuck_ready`** | Open, `ht : t ≤ T`, `h : StuckOld`, `hz` (the same) | PROVED: `CallReady` |
| **`stateStuck_iff_stuckOld`** | Open, `ht : t ≤ T` | PROVED: `StateStuck` at `t` if and only if `StuckOld` at `t` |
| **`homeStateStuck_iff`** | Open, `hT : T₁ ≤ T` | PROVED: `HomeStateStuck` if and only if `HomeStuck` |
| **`RowsReached`** | | REFUTED: `not_rowsReached` |
| `on_top` | `S : Side`, `hc : Cells`, `h` (the leader is on its base column), `hV : Shows`, `hX : InService` on the height `Y` | PROVED: the leader is at the height `Y` |
| `blind_apart` | `hc : Cells`, `h0`, `h7` (both leaders on their base columns), `ne` (at different heights), `h1`, `h4` (the followers `1` and `4` on `0`), `hj` (a leader looks), `hV : Shows` | PROVED: the view is not sound |
| `goes_down` | `S : Side`, `hc : Cells`, `home` (leaders on their base columns), `h` (the leader is at `(b, y)`), `flat` (all followers on `0`), `hy : -1 < y ∧ y ≤ 3/4`, `blind` (no view of it is sound) | PROVED: its destination is `(b, -6)` |
| `dest_some` | `hc : Cells` | PROVED: every robot has a destination, in its cell |
| `not_clean` | `ex`, `ey` (places and targets), `hs`, `hz` (the robots can come to `z`), `hB` (no view of `z` is sound) | PROVED: not `Clean` |
| `phase_open` | `h : Phase` | PROVED: the start is not over |
| `arrives`, `caught_reached` | `hδ : 0 < δ`, `hδ' : δ ≤ 1/2` | PROVED: the run |
| `Caught.stuck` | `h : Caught` | PROVED: `StuckOld` at `σ` |
| **`callReady_reached`** | `hδ`, `hδ'` (the same) | PROVED: the run reaches `CallReady` and `CallPending` |
| **`NeverReady`** | | REFUTED: `not_neverReady` |

The statements not in the table are small facts on the colours, the places and the run (`tint_two`, `tint_twice`, `tint_pal`, `tint_card`, `tint_rk0`, `tint_rk1`, `tint_mem`, `ends_high`, `ends_deep`, `ends_both`, `flat_foll`, `st_home`, `goes_0`, `goes_7`, `ready_post`, `ready_snd`, `Arrives.zero`,
`Arrives.move`, `Arrives.look`, `stop_7`, `Caught.foll`, `Caught.rests`, `Caught.left`, `Caught.split`, `deep_below`, `Caught.only`), all PROVED.  `RowsReached` and `NeverReady` are only ever stated to be refuted.  No search and no simulation was run for this file; everything above is a proof.

**Not covered here.**

* **Item (1): what follows `CallReady`**: whether the start is over in time from there, or some admitted run is never over.  `l` is called inside; it may serve its whole half before `l'` looks again.  Then one colour may be all that is left by `H`, and nothing shown so far keeps the views of the leaders bad.
* **The run of `callReady_reached` is followed only up to `CallReady`**: nothing is said on whether it is over later.  It starts from rest and is not tied to a first last step of case B; it has `n = 8`, two colours and `δ ≤ 1/2`.
* **Item (2)**, the items (1) and (2) of 7932: a pending follower with both leaders at rest, after a first last step of case B, is neither excluded nor given by a run; and what follows from there is open.  Both are untouched.
* **No smaller residual**: what is left of `StuckOld` is all of it, in the two forms of `StateStuck`.  Case B gets no smaller either: by `homeStateStuck_iff` the reduction `over_or_homeStateStuck` of 7932 gives no more than `over_or_homeStuck` of 7904.
* **`Dip`**: a leader looks below `H` and reads a final phase beside its half that holds `H` with one colour.  Leaders that are `Apart` in a `Level` state.
* **`HalfServed`** and its parts `HalfAway` and `HalfStuck`, and **`Rejoin`**: other tasks, not touched.
* **`Meets`** outside the cases of 7904 (too few followers at rest on `H`; the other leader `l` inside, above `H`, going down or outside), as listed in 7932; **`Back`** with no follower at rest on `H`; **`Ended`**; **`OldLead`**; **`Falsely`** if all followers of the half of `l` have one colour.  Each is taken over as it is.
* **The target of `l'` strictly inside**: `InLess` is taken over.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**, odd teams, case A2.1.
* So the correctness of the program for even teams stays open; so does the headline row.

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

namespace SevenLastHomeOutStateStuck

open Settle (Cells)
open SevenSpan (plc tgt)
open SevenOver (homeAt_iff waitAt_iff view_pts)
open SevenMixed (Snd Duo)
open SevenLooseBreak (Opn)
open SevenRowGroups (offs_base Fol Shows fol_iff at_col on_col shows_lead)
open SevenRowsNear (foll_of shown)
open SevenNotRich (points framed_points team)
open SevenLooseRun (Run Norm vis look_ext move_ext fair_run even_run part_one)
open SevenLastHomeOld (five8 odd8 cell_l cell_r fol8 offs_l offs_r r1 r2 Ends)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyRoot (Post Side sideL sideR st upd st_ends cells_st lead_or part_zero post_mk no_fol0 in_of near_st near_BR way_f full full' BL BR ends_B)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeOutCalled (At By Trio Holds)
open SevenLastHomeOutMeets (Split Firm Below)
open SevenLastHomeOutSoon (StuckOld HomeStuck)
open SevenLastHomeOutStuck (served_flat near_BL)
open SevenLastHomeOutStuckLast (CallPending CallReady StateStuck RowsStuck HomeStateStuck callReady_of state_or_rows)

/-! ## 1. `RowsStuck` does not occur in `StuckOld` -/

section general

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' x y z : Fin w.1.n}
  {t t₀ T T₁ : ℕ} {H : ℝ}

/-- Three followers of one half at rest on `H`, one of them, `z`, with a colour of its own: the half holds `H` with two colours. -/
theorem split_mk (f : Fo r α c x ∧ Fo r α c y ∧ Fo r α c z) (o : Own b' (plc r α c 0 x).1 ∧ Own b' (plc r α c 0 y).1 ∧ Own b' (plc r α c 0 z).1)
    (a : At r α c H t x ∧ At r α c H t y ∧ At r α c H t z) (ne : x ≠ y) (h1 : w.1.col z ≠ w.1.col x) (h2 : w.1.col z ≠ w.1.col y) : Split r α c b' H t :=
  ⟨x, y, z, ⟨f, o, ⟨ne, fun h => h1 (congrArg w.1.col h), fun h => h2 (congrArg w.1.col h)⟩, .inl ⟨h1, h2⟩⟩, ⟨a.1, a.2.1.by, a.2.2.by, fun _ => a.2.1⟩, h1⟩

/-- **`Firm` without two colours in the half of `l'`**: some follower of the half of `l` rests on `H`. -/
theorem firm_half (D : Duo r α c e b b' l l') (F : Firm r α c b b' H t) (nS : ¬ Split r α c b' H t) : ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ At r α c H t f := by
  rcases F with (⟨g, k, q, C, h, -⟩ | S) | ⟨g, k, q, g', k', q', ⟨C, h⟩, -, -⟩ | h
  · exact ⟨g, C.foll.1, C.own.1, h.1⟩
  · exact absurd S nS
  · exact ⟨g, C.foll.1, C.own.1, h.1⟩
  by_contra no
  have own : ∀ f, Fo r α c f → At r α c H t f → Own b' (plc r α c 0 f).1 := fun f h1 h2 => (SevenLastCaseOne.half_own D _).resolve_left fun h3 => no ⟨f, h1, h3, h2⟩
  obtain ⟨x, y, -, -, ⟨fx, ax⟩, ⟨fy, ay⟩, xy⟩ := h l
  have third : ∃ z, z ≠ x ∧ z ≠ y ∧ Fo r α c z ∧ At r α c H t z := by
    obtain ⟨u, v, ux, vx, ⟨fu, au⟩, ⟨fv, av⟩, uv⟩ := h x
    by_cases k : u = y
    · exact ⟨v, vx, fun k' => uv (by rw [k, k']), fv, av⟩
    · exact ⟨u, ux, k, fu, au⟩
  obtain ⟨z, zx, zy, fz, az⟩ := third
  have ne : x ≠ y := fun k => xy (by rw [k])
  by_cases k : w.1.col z = w.1.col x
  · exact nS (split_mk ⟨fx, fz, fy⟩ ⟨own x fx ax, own z fz az, own y fy ay⟩ ⟨ax, az, ay⟩ zx.symm xy.symm (by rw [k]; exact xy.symm))
  by_cases k' : w.1.col z = w.1.col y
  · exact nS (split_mk ⟨fy, fz, fx⟩ ⟨own y fy ay, own z fz az, own x fx ax⟩ ⟨ay, az, ax⟩ zy.symm xy (by rw [k']; exact xy))
  · exact nS (split_mk ⟨fx, fy, fz⟩ ⟨own x fx ax, own y fy ay, own z fz az⟩ ⟨ax, ay, az⟩ ne k k')

/-- **In `StuckOld` with an old target of `l'`, a follower of the half of `l` rests on `H`.** -/
theorem stuck_rest (h : StuckOld r α c b b' l l' H t) (D : Duo r α c e b b' l l') (hz : tgt r α c t l' ≠ (b', H)) : ∃ f, Fo r α c f ∧ Own b (plc r α c 0 f).1 ∧ At r α c H t f :=
  firm_half D h.firm (h.lead'.resolve_left hz).1.2

/-- **`RowsStuck` never holds in a `StuckOld`**, whatever the run is. -/
theorem no_rowsStuck (h : StuckOld r α c b b' l l' H t) (D : Duo r α c e b b' l l') : ¬ RowsStuck r α c b b' l' H t := fun k => by
  obtain ⟨f, h1, h2, h3⟩ := stuck_rest h D k.1
  have h4 := k.2 f h1 h2
  have h5 := SevenLastHomeOutSoon.rank_one_le (w := w) f
  rw [h3.1] at h4
  unfold rowOf row at h4
  linarith

/-- **In an open run `StuckOld` with an old target of `l'` is `CallReady`.** -/
theorem stuck_ready (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (h : StuckOld r α c b b' l l' H t) (hz : tgt r α c t l' ≠ (b', H)) : CallReady r α c b b' l l' H t := by
  obtain ⟨f, h1, h2, h3⟩ := stuck_rest h O.duo hz
  exact callReady_of O ht h hz h1 h2 h3.1

/-- **In an open run `StateStuck` and `StuckOld` are the same**: the residual of 7932 is not smaller. -/
theorem stateStuck_iff_stuckOld (O : Opn r α c e b b' l l' T) (ht : t ≤ T) : StateStuck r α c b b' l l' H t ↔ StuckOld r α c b b' l l' H t :=
  ⟨fun h => h.stuck, fun h => (state_or_rows O ht h).resolve_right fun k =>
    k.elim (no_rowsStuck h O.duo) (no_rowsStuck (SevenLastHomeOutStuckLast.stuck_symm h) O.duo.symm)⟩

/-- **In an open run `HomeStateStuck` and `HomeStuck` are the same**, without any epochs after `T₁`. -/
theorem homeStateStuck_iff (O : Opn r α c e b b' l l' T) (hT : T₁ ≤ T) : HomeStateStuck r α c b b' l l' t₀ T₁ T ↔ HomeStuck r α c b b' l l' t₀ T₁ :=
  ⟨fun h => h.stuck, fun h => ⟨h, fun σ hσ _ k => ⟨σ, ⟨le_rfl, hσ.trans hT⟩, (stateStuck_iff_stuckOld O (hσ.trans hT)).2 k⟩⟩⟩

end general

/-- "Some admitted run from idle robots in a frame comes, before its start is over, to a `StuckOld` that is `RowsStuck`": what item (3) asks for.  REFUTED: `not_rowsReached`. -/
def RowsReached : Prop :=
  ∃ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ),
    Duo r α c e b b' l l' ∧ IsFrame w.1.n α c (Finset.univ.image w.1.start) ∧ tgt r α c 0 = plc r α c 0 ∧ (∀ s ≤ σ, ¬ Over r α c s) ∧
      StuckOld r α c b b' l l' H σ ∧ (RowsStuck r α c b b' l' H σ ∨ RowsStuck r α c b' b l H σ)

/-- **There is no such run**: the reduction from `StuckOld` to `StateStuck` is not strict. -/
theorem not_rowsReached : ¬ RowsReached := by
  rintro ⟨δ, w, r, α, c, e, b, b', l, l', H, σ, D, -, -, -, h, k | k⟩
  · exact no_rowsStuck h D k
  · exact no_rowsStuck (SevenLastHomeOutStuckLast.stuck_symm h) D.symm k

/-! ## 2. The colours and the places of the run -/

/-- **The colours**, from left to right: the leaders have colour `1`; the followers of the left half have colour `0`, those of the right half the colours `1 1 0`. -/
def tint : Fin 8 → Fin 2 := ![1, 0, 0, 0, 1, 1, 0, 1]

theorem tint_two : ∃ i j : Fin 8, tint i ≠ tint j := by decide
theorem tint_twice : ∀ i : Fin 8, ∃ j, j ≠ i ∧ tint j = tint i := by decide
theorem tint_pal : palette tint = Finset.univ := by unfold palette; decide
theorem tint_card : (palette tint).card = 2 := by rw [tint_pal]; rfl
theorem tint_rk0 : rk (palette tint) 0 = 1 := by rw [tint_pal]; unfold rk; decide
theorem tint_rk1 : rk (palette tint) 1 = 2 := by rw [tint_pal]; unfold rk; decide
theorem tint_mem (a : Fin 2) : a ∈ palette tint := by rw [tint_pal]; exact Finset.mem_univ a

/-- The right leader at the start, `1/2` above its end. -/
def high : ℝ × ℝ := (7 / 2, 1 / 2)
/-- The old target of the left leader, straight below its end. -/
def deep : ℝ × ℝ := (-(7 / 2), -6)

/-- **The start**: all followers on `0`, the left leader at its end, the right one above its end. -/
abbrev begin₀ : Fin 8 → ℝ × ℝ := st BL high 0 0 0 0 0 0
/-- **The places of `CallReady`**, and the targets: only the left leader has a target that is not its place. -/
abbrev ready : Fin 8 → ℝ × ℝ := st BL BR 0 0 0 0 0 0
@[inherit_doc ready] abbrev ready' : Fin 8 → ℝ × ℝ := st deep BR 0 0 0 0 0 0

theorem ends_high : Ends BL high := ⟨ends_B.1, ends_B.2⟩
theorem ends_deep : Ends deep BR := ⟨ends_B.1, ends_B.2⟩
theorem ends_both : Ends deep high := ⟨ends_B.1, ends_B.2⟩

theorem flat_foll {L R : ℝ × ℝ} {j : Fin 8} (h : j ≠ 0 ∧ j ≠ 7) : (st L R 0 0 0 0 0 0 j).2 = 0 := by
  fin_cases j
  · exact absurd rfl h.1
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h.2

section places

variable {b y v Y : ℝ} {l f₁ f₂ f₃ j : Fin 8} {x : Fin 8 → ℝ × ℝ}

/-- **In a service a leader on its base column is at the height that is read.** -/
theorem on_top (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (h : (x l).1 = b) {W : GridView 2} (hV : Shows tint x j v W) (hX : InService 8 (palette tint) W Y) :
    (x l).2 - v = Y := by
  have hl := S.leads hc
  obtain ⟨a, haW, -⟩ := hV.all l
  rcases hX.2.2 b hl.1 _ haW hl.2 with h4 | ⟨p, hp, hf, ho, ⟨t, t0, t1, h4, h5⟩, -⟩
  · exact congrArg Prod.snd h4
  obtain ⟨k, hk, -⟩ := hV.back p hp
  have hpi : p.1.1 = (x k).1 := by rw [hk]
  have hkf := in_of S hc hl (by rw [h]; unfold Near; norm_num) (hpi ▸ hf) (hpi ▸ ho)
  have off : (sigOf 8 (palette tint) b Y p).1 ≠ b := by
    refine SevenMixed.sig_off hl.1 ?_ ho hf (rk_pos (tint_mem p.2)) (rk_le _ _)
    rw [hpi, at_col five8 hc hkf.1]; exact on_col k
  have h4 : (x l).1 - b = t * ((sigOf 8 (palette tint) b Y p).1 - b) := h4
  have h5 : (x l).2 - v - Y = t * ((sigOf 8 (palette tint) b Y p).2 - Y) := h5
  rw [h, sub_self] at h4
  have ht : t = 0 := (mul_eq_zero.1 h4.symm).resolve_right (sub_ne_zero.2 off)
  rw [ht, zero_mul] at h5
  linarith

/-- **Both leaders on their base columns at different heights, followers `1` and `4` on `0`**: not sound. -/
theorem blind_apart (hc : Cells x (Equiv.refl _)) (h0 : (x 0).1 = -(7 / 2)) (h7 : (x 7).1 = 7 / 2) (ne : (x 0).2 ≠ (x 7).2) (h1 : (x 1).2 = 0) (h4 : (x 4).2 = 0)
    (hj : j = 0 ∨ j = 7) {W : GridView 2} (hV : Shows tint x j v W) : ¬ Sound 8 (palette tint) W := by
  have i1 : Fol (Equiv.refl (Fin 8)) 1 := fol8.2 (by decide)
  have i4 : Fol (Equiv.refl (Fin 8)) 4 := fol8.2 (by decide)
  have m1 := shown five8 hc hV i1 (by rcases hj with rfl | rfl <;> decide)
  have m4 := shown five8 hc hV i4 (by rcases hj with rfl | rfl <;> decide)
  rintro ⟨-, Y, hX | hX⟩
  · exact ne (by linarith [on_top sideL hc h0 hV hX, on_top sideR hc h7 hV hX])
  · have h3 : |(x 1).2 - v - row Y (rk (palette tint) (tint 1))| ≤ 1 / 4 := (hX.1 _ m1 (foll_of five8 hc i1)).1
    have h5 : |(x 4).2 - v - row Y (rk (palette tint) (tint 4))| ≤ 1 / 4 := (hX.1 _ m4 (foll_of five8 hc i4)).1
    rw [show tint 1 = 0 by decide, tint_rk0, r1, h1, abs_le] at h3
    rw [show tint 4 = 1 by decide, tint_rk1, r2, h4, abs_le] at h5
    linarith [h3.1, h3.2, h5.1, h5.2]

/-- The destination of the look of `i` at the places `x` is `d`. -/
def Dest (x : Fin 8 → ℝ × ℝ) (i : Fin 8) (d : ℝ × ℝ) : Prop :=
  ∀ Q s, Sight (lower (x i).2 x) tint i Q → GridStep 1 8 (palette tint) Q (x i).1 s → (s.1, s.2 + (x i).2) = d

/-- **A leader on its base column whose view is not sound breaks straight down**, if all followers are on `0` and it is not far from them. -/
theorem goes_down (S : Side b l f₁ f₂ f₃) (hc : Cells x (Equiv.refl _)) (home : ∀ b j, Leads x b j → (x j).1 = b) (h : x l = (b, y)) (flat : ∀ j, j ≠ 0 ∧ j ≠ 7 → (x j).2 = 0)
    (hy : -1 < y ∧ y ≤ 3 / 4) (blind : ∀ (v : ℝ) (W : GridView 2), Shows tint x l v W → ¬ Sound 8 (palette tint) W) : Dest x l (b, -6) := fun Q s hQ hs => by
  have hl := S.leads hc
  have on : offs b (x l).1 = 0 := by rw [h]; exact offs_base S.sign.1
  have yy : (x l).2 = y := by rw [h]
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, h'⟩, -⟩ | ⟨-, ⟨-, _, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · obtain ⟨β, p, hp, hne⟩ := ((homeAt_iff hv).1 h').2.2
    exact absurd (home β p hp) hne
  · have := (((waitAt_iff hv).1 hW).1 _ _ hl).1
    rw [on] at this; norm_num at this
  · exact absurd hl.2 (h' _ hl.1)
  obtain rfl := wide_unique five8 hb₁ hl.1 hw₁ hl.2
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, -⟩, hB⟩
  · exact absurd hS (blind _ _ (shows_lead hQ k))
  have near : ∀ {β p}, Leads x β p → Near (x p).1 β := fun hp => by rw [home _ _ hp]; unfold Near; norm_num
  have hT : tidy 8 Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near (show Leads x b' j from ⟨hb', hw⟩)
  rw [hT] at hq
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  have hj : Fol (Equiv.refl _) j := fun hb => hqf _ hb (near ((Settle.lead_iff five8 hc).2 ⟨hb, rfl⟩))
  have hqw : (x j).2 - (x l).2 = w := hqw
  rw [flat j (fol8.1 hj), yy] at hqw
  unfold BreakAt at hB
  rw [on, tint_card] at hB
  push_cast at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h2, -⟩ | ⟨-, ⟨⟨-, h2⟩, -⟩ | ⟨-, rfl⟩⟩⟩
  · norm_num at h25
  · linarith [hy.1]
  · linarith [hy.2]
  · rw [yy, h]
    refine Prod.ext rfl ?_
    show w - 2 * 2 - 2 + y = -6
    rw [← hqw]; ring

/-- Both leaders are on their base columns at places of this form. -/
theorem st_home {L R : ℝ × ℝ} (hL : L.1 = -(7 / 2)) (hR : R.1 = 7 / 2) (hE : Ends L R) : ∀ b j, Leads (st L R 0 0 0 0 0 0) b j → (st L R 0 0 0 0 0 0 j).1 = b := fun b j hl => by
  rcases lead_or (cells_st hE) hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hR, hL]

/-- The left leader reads no service, since the right one is above it, and breaks straight down. -/
theorem goes_0 : Dest begin₀ 0 deep :=
  goes_down sideL (cells_st ends_high) (st_home rfl rfl ends_high) (y := 0) rfl (fun _ h => flat_foll h) (by norm_num)
    fun _ _ hV => blind_apart (cells_st ends_high) rfl rfl (by show (0 : ℝ) ≠ 1 / 2; norm_num) rfl rfl (.inl rfl) hV

/-- So does the right leader. -/
theorem goes_7 : Dest begin₀ 7 (7 / 2, -6) :=
  goes_down sideR (cells_st ends_high) (st_home rfl rfl ends_high) (y := 1 / 2) rfl (fun _ h => flat_foll h) (by norm_num)
    fun _ _ hV => blind_apart (cells_st ends_high) rfl rfl (by show (0 : ℝ) ≠ 1 / 2; norm_num) rfl rfl (.inr rfl) hV

/-- **The last places are those of a service on `0`.** -/
theorem ready_post : Post (Equiv.refl _) tint tint 0 ready := by
  obtain ⟨h1, h2, h3, h4⟩ : Post (Equiv.refl _) SevenLastManyRoot.hue tint 0 ready :=
    post_mk (cells_st ends_B) ⟨3, 5, by decide, by decide, by decide⟩ (served_flat sideL rfl rfl rfl rfl) (served_flat sideR rfl rfl rfl rfl)
  have e : palette tint = palette SevenLastManyRoot.hue := tint_pal.trans SevenLastManyRoot.pal.symm
  exact ⟨h1, by rw [e]; exact h2, h3, by rw [e]; exact h4⟩

/-- Every robot has a good view there. -/
theorem ready_snd (i : Fin 8) : Snd tint ready i :=
  ⟨tint i, mem_palette tint i, ready_post.sound five8 odd8 (fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, rfl, fun _ => by by_cases h : j = i <;> simp [h]⟩)
    fun j => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), fun _ => by by_cases h : j = i <;> simp [h]⟩⟩

/-- There is a destination, in the cell of the robot. -/
theorem dest_some (hc : Cells x (Equiv.refl _)) (i : Fin 8) : ∃ d : ℝ × ℝ, Dest x i d ∧ FCol 8 (i : ℕ) d.1 := by
  have hQ : Sight (lower (x i).2 x) tint i ((Finset.univ.erase i).image fun j => (lower (x i).2 x j, tint j)) := fun q => by
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩
  have hF := Settle.facts_of (x := lower (x i).2 x) five8 hc hQ
  obtain ⟨s₀, h₀, hu⟩ := gridStep_existsUnique (σ := 1) (.inl rfl) hF
  have cell : FCol 8 (i : ℕ) s₀.1 := gridStep_cell (.inl rfl) hF (hc i) h₀
  refine ⟨(s₀.1, s₀.2 + (x i).2), fun Q s hQ' hs => ?_, cell⟩
  obtain rfl : Q = _ := Finset.ext fun q => (hQ' q).trans (hQ q).symm
  rw [hu s hs]

end places

/-! ## 3. The states of the run, and why the start is not over -/

section states

variable {δ : ℝ} {t : ℕ}

/-- **The states of the run**: the places of the start; or both leaders at their ends, the left one with its target straight below. -/
inductive Phase : (Fin 8 → ℝ × ℝ) × (Fin 8 → ℝ × ℝ) → Prop
  | one {y : Fin 8 → ℝ × ℝ} : Phase (begin₀, y)
  | two : Phase (ready, ready')

/-- If the robots can come to places `z` that are not sound, the state is not clean. -/
theorem not_clean {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 tint_twice δ x₀ h₀} {x y z : Fin 8 → ℝ × ℝ} (ex : plc r 1 0 t = x) (ey : tgt r 1 0 t = y)
    (s : Fin 8 → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (hz : ∀ i, partWay (x i) (y i) (s i) = z i) (hB : ∀ (S : GridView 2), Shows tint z 0 0 S → ¬ Sound 8 (palette tint) S) :
    ¬ Clean 1 0 (r.posAt t) (aimAt r t) tint := fun hC => by
  refine hB _ ?_ (hC.2 s hs)
  have e : ∀ j : Fin 8, (((plc r 1 0 t j).1 + s j * ((tgt r 1 0 t j).1 - (plc r 1 0 t j).1), (plc r 1 0 t j).2 + s j * ((tgt r 1 0 t j).2 - (plc r 1 0 t j).2)) : ℝ × ℝ) =
      ((z j).1, (z j).2 - 0) := fun j => by rw [ex, ey, sub_zero]; exact hz j
  refine ⟨fun q hq => ?_, fun j => ?_⟩
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, e j, fun _ _ => rfl⟩
  · exact ⟨tint j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩

/-- **The start is not over in these states.** -/
theorem phase_open {x₀ : Fin 8 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five8 tint_twice δ x₀ h₀} (h : Phase (plc r 1 0 t, tgt r 1 0 t)) : ¬ Over r 1 0 t := by
  have P : ∃ R, plc r 1 0 t = st BL R 0 0 0 0 0 0 ∧ R.1 = 7 / 2 := by
    generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | _
    exacts [⟨_, congrArg Prod.fst e, rfl⟩, ⟨_, congrArg Prod.fst e, rfl⟩]
  obtain ⟨R, ex, hR⟩ := P
  have hE : Ends BL R := ⟨ends_B.1, by rw [hR]; norm_num⟩
  have hc : Cells (plc r 1 0 t) (Equiv.refl _) := by rw [ex]; exact cells_st hE
  rintro (hC | hS | hH)
  · generalize e : (plc r 1 0 t, tgt r 1 0 t) = q at h
    rcases h with _ | _
    · exact not_clean (congrArg Prod.fst e) (congrArg Prod.snd e) (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩) (fun i => part_zero _ _)
        (fun S hV => blind_apart (cells_st ends_high) rfl rfl (by show (0 : ℝ) ≠ 1 / 2; norm_num) rfl rfl (.inl rfl) hV) hC
    · refine not_clean (z := st deep BR 0 0 0 0 0 0) (congrArg Prod.fst e) (congrArg Prod.snd e) (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) (fun i => part_one _ _)
        (fun S hV => blind_apart (cells_st ends_deep) rfl rfl (by show (-6 : ℝ) ≠ 0; norm_num) rfl rfl (.inl rfl) hV) hC
  · have h : offs (-(7 / 2)) (plc r 1 0 t 0).1 = 2 / 5 := (hS _ 0 (sideL.leads hc)).1.1
    rw [ex, st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l] at h
    norm_num at h
  · obtain ⟨H, hA, -, -⟩ := hH
    have hA := (homeAt_iff (x := plc r 1 0 t) (v := 0) (S := Finset.univ.image (plc r 1 0 t)) (fun p => by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, sub_zero]
      exact ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩)).1 hA
    obtain ⟨b, l, hl, hne⟩ := hA.2.2
    rw [ex] at hl hne
    exact hne (st_home rfl hR hE b l hl)

/-! ## 4. The run -/

/-- Some run from `begin₀` comes to the places `x` with the targets `y`, through states of `Phase`. -/
def Arrives (δ : ℝ) (x y : Fin 8 → ℝ × ℝ) : Prop :=
  ∃ (r : Run five8 tint_twice δ begin₀ (cells_st ends_high)) (N : ℕ), SevenLooseRun.Good r ∧ (∀ s ≤ N, Phase (vis (r.state s))) ∧ Norm tint (r.state N) x y

variable {x x' y y' : Fin 8 → ℝ × ℝ} {z d p g : ℝ × ℝ}

theorem Arrives.zero (δ : ℝ) : Arrives δ begin₀ begin₀ := by
  obtain ⟨r, g, m⟩ := SevenLooseRun.init five8 tint_twice δ begin₀ (cells_st ends_high)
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
  obtain ⟨r', N', g', E, m', -⟩ := look_ext (O := Phase) odd8 tint_two g m (hy.trans hp.symm) hd hcd b0 b1 e.symm far hy' hc h0 h1
  exact ⟨r', N', g', fun s hs => (le_total s N).elim (fun h => by rw [E.old s h]; exact ok s h) fun h => E.ok s h hs, m'⟩

/-- The right leader is stopped at its end, `1/2` on its way of length `13/2`. -/
theorem stop_7 (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : ∃ β : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ partWay high (7 / 2, -6) β = BR ∧ (β = 1 ∨ δ ^ 2 ≤ Service.sqDist high BR) := by
  refine ⟨1 / 13, by norm_num, by norm_num, ?_, .inr ?_⟩
  · unfold high BR; rw [way_f]; exact Prod.ext rfl (by norm_num)
  · have e : Service.sqDist high BR = 1 / 4 := by unfold Service.sqDist high BR; norm_num
    rw [e]; nlinarith

/-- **The run**: both leaders look at the start and break straight down; the left one does not move; the right one is stopped at its end. -/
theorem arrives (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : Arrives δ ready ready' := by
  have a1 : Arrives δ begin₀ (st deep high 0 0 0 0 0 0) :=
    (Arrives.zero δ).look 0 st_ends.1 st_ends.1 goes_0 (cell_l ends_deep.1) (full' δ _ _) (upd _ 0).1.1 (cells_st ends_both) .one
  have a2 : Arrives δ begin₀ ready' :=
    a1.look 7 st_ends.2 st_ends.2 goes_7 (cell_r ends_B.2) (stop_7 hδ hδ') (upd _ 0).1.2 (cells_st ends_deep) .one
  exact a2.move 7 st_ends.2 st_ends.2 (full _ _) (upd _ 0).1.2 (cells_st ends_B) .two

/-! ## 5. `CallReady` is reached -/

/-- **What the run has at `σ`**: it is admitted, from idle robots in a frame, `RestRooted` at `0`; the start is not over up to `σ`; the right leader looks at `σ` at the places `ready` with the targets `ready'`. -/
structure Caught (r : Run five8 tint_twice δ begin₀ (cells_st ends_high)) (σ : ℕ) : Prop where
  adm : EAdmitted (axesAt δ) (team five8 tint tint_twice begin₀ (cells_st ends_high)).1 r
  duo : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0
  frame : IsFrame 8 1 0 (Finset.univ.image (points begin₀))
  idle : plc r 1 0 0 = begin₀ ∧ tgt r 1 0 0 = begin₀
  root : RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0
  opn : ∀ s ≤ σ, ¬ Over r 1 0 s
  places : plc r 1 0 σ = ready
  targets : tgt r 1 0 σ = ready'
  looks : r.Looks σ 7

theorem caught_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : ∃ (r : Run five8 tint_twice δ begin₀ (cells_st ends_high)) (σ : ℕ), Caught r σ := by
  have hcE : Cells ready (Equiv.refl _) := cells_st ends_B
  obtain ⟨r₁, N₁, g₁, ok, m⟩ := arrives hδ hδ'
  obtain ⟨d, hd, hcd⟩ := dest_some hcE 7
  obtain ⟨r₀, N, g, E, -, t, t1, htN, hl, vt, -, hall⟩ := look_ext (O := fun _ => True) (i := 7) (d := d) odd8 tint_two g₁ m (st_ends.2.trans st_ends.2.symm) hd hcd zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) rfl (fun j => by
      by_cases h : j = 7
      · subst h; rw [Function.update_self]; exact hcd
      · rw [Function.update_of_ne h]; exact (cells_st ends_deep : Cells ready' (Equiv.refl _)) j) trivial trivial
  have hO : ∀ s ≤ t, Phase (vis (r₀.state s)) := fun s hs => by
    rcases le_total s N₁ with h | h
    · rw [E.old s h]; exact ok s h
    · rw [hall s h hs, ← m.vis five8]; exact ok N₁ le_rfl
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D₀, e0⟩ := even_run odd8 tint_two hδ hr
  have hF := (framed_points five8 (cells_st ends_high : Cells begin₀ (Equiv.refl _))).isFrame
  have V : ∀ s ≤ N, (plc r 1 0 s, tgt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : r.Looks t 7 := ⟨(he _ htN).trans hl.1, by rw [hs _ htN.le]; exact hl.2⟩
  have xt : plc r 1 0 t = ready := (congrArg Prod.fst (V t htN.le)).trans (congrArg Prod.fst vt)
  have yt : tgt r 1 0 t = ready' := (congrArg Prod.snd (V t htN.le)).trans (congrArg Prod.snd vt)
  have D : Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 := by
    obtain ⟨b, l, D₂⟩ := SevenCalledBack.duo_of D₀ (s := t) (b' := -(7 / 2)) (l' := 0) (by show Leads (plc r 1 0 t) _ _; rw [xt]; exact sideL.leads hcE)
    have h1 := D₂.lead t
    rw [xt] at h1
    rcases lead_or hcE h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact D₂
    · exact absurd rfl D₂.ne
  have no : ∀ s ≤ t, ¬ Over r 1 0 s := fun s h => phase_open (by rw [V s (by omega)]; exact hO s h)
  have e0 : plc r 1 0 0 = begin₀ := e0
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 0 := ⟨D, hF, fun s h => no s (h.trans (Nat.zero_le t))⟩
  have f0 : tgt r 1 0 0 = begin₀ := O.idle.trans e0
  have W : offs (7 / 2) (plc r 1 0 0 7).1 ≤ 0 ∧ offs (-(7 / 2)) (plc r 1 0 0 0).1 ≤ 0 := by
    rw [e0]
    exact ⟨by rw [show begin₀ 7 = _ from st_ends.2, show high.1 = 7 / 2 from rfl, offs_r]; norm_num, by rw [show begin₀ 0 = _ from st_ends.1, show BL.1 = -(7 / 2) from rfl, offs_l]; norm_num⟩
  exact ⟨r, t, hr, D, hF, ⟨e0, f0⟩, SevenLastOutsideOld.restRooted_rest D (by show 6 ≤ 8; norm_num) (f0.trans e0.symm) W, no, xt, yt, L⟩

variable {r : Run five8 tint_twice δ begin₀ (cells_st ends_high)} {σ : ℕ}

theorem Caught.foll (h : Caught r σ) {j : Fin 8} : Fo r 1 0 j ↔ j ≠ 0 ∧ j ≠ 7 := by
  show Inner 8 (plc r 1 0 0 j).1 ↔ _
  rw [h.idle.1]; exact (fol_iff five8 (cells_st ends_high)).symm.trans fol8

/-- All followers rest on `0`. -/
theorem Caught.rests (h : Caught r σ) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) : At r 1 0 0 σ j := by
  unfold At; rw [h.places, h.targets]
  exact ⟨flat_foll hj, flat_foll hj⟩

/-- A follower of the left half has colour `0`. -/
theorem Caught.left (h : Caught r σ) {j : Fin 8} (hj : j ≠ 0 ∧ j ≠ 7) (ho : Own (-(7 / 2)) (plc r 1 0 0 j).1) : tint j = 0 := by
  rw [h.idle.1] at ho
  have six : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → tint j = 0 ∨ j = 4 ∨ j = 5 := by decide
  rcases six j hj with k | rfl | rfl
  · exact k
  · have ho : (0 : ℝ) ≤ 1 / 2 * -(7 / 2) := ho; norm_num at ho
  · have ho : (0 : ℝ) ≤ 3 / 2 * -(7 / 2) := ho; norm_num at ho

/-- The right half holds `0` with two colours. -/
theorem Caught.split (h : Caught r σ) : Split r 1 0 (7 / 2) 0 σ := by
  have o : ∀ j : Fin 8, j = 4 ∨ j = 5 ∨ j = 6 → Own (7 / 2) (plc r 1 0 0 j).1 := fun j hj => by
    rw [h.idle.1]; unfold Own
    rcases hj with rfl | rfl | rfl
    · show (0 : ℝ) ≤ 1 / 2 * (7 / 2); norm_num
    · show (0 : ℝ) ≤ 3 / 2 * (7 / 2); norm_num
    · show (0 : ℝ) ≤ 5 / 2 * (7 / 2); norm_num
  have f : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → Fo r 1 0 j := fun j hj => h.foll.2 hj
  have a : ∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → At r 1 0 0 σ j := fun j hj => h.rests hj
  have n4 : (4 : Fin 8) ≠ 0 ∧ (4 : Fin 8) ≠ 7 := by decide
  have n5 : (5 : Fin 8) ≠ 0 ∧ (5 : Fin 8) ≠ 7 := by decide
  have n6 : (6 : Fin 8) ≠ 0 ∧ (6 : Fin 8) ≠ 7 := by decide
  have c4 : tint 6 ≠ tint 4 := by decide
  have c5 : tint 6 ≠ tint 5 := by decide
  have ne : (4 : Fin 8) ≠ 5 := by decide
  exact split_mk (w := team five8 tint tint_twice begin₀ (cells_st ends_high)) (r := r) ⟨f 4 n4, f 5 n5, f 6 n6⟩ ⟨o 4 (.inl rfl), o 5 (.inr (.inl rfl)), o 6 (.inr (.inr rfl))⟩
    ⟨a 4 n4, a 5 n5, a 6 n6⟩ ne c4 c5

/-- The target of the left leader is `Below` its home line. -/
theorem deep_below : Below (-(7 / 2)) 0 deep := by
  have e : offs (-(7 / 2)) deep.1 = 0 := offs_base (by norm_num)
  refine ⟨e.ge, .inl ?_⟩
  rw [e, min_eq_right (by norm_num)]; show (-6 : ℝ) < _; norm_num

/-- **`StuckOld` holds at `σ`.** -/
theorem Caught.stuck (h : Caught r σ) : StuckOld r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ := by
  refine ⟨.inl (.inl h.split), ?_, ⟨7 / 2, (7 : Fin 8), h.duo.lead σ, h.looks, by rw [h.places]; exact ready_snd 7⟩, fun f hf => .inl (h.rests (h.foll.1 hf)).1, ⟨(0 : Fin 8), ?_⟩, .inl ?_,
    .inr ⟨⟨?_, ?_⟩, ?_, fun _ => ?_⟩⟩
  · rw [h.places]; exact ⟨rfl, rfl⟩
  · rw [h.places, h.targets]
    intro k
    have k : (-6 : ℝ) = 0 := congrArg Prod.snd k
    norm_num at k
  · rw [h.targets]; rfl
  · rw [h.targets]; exact deep_below
  · rintro ⟨g, k, q, C, -, ne⟩
    exact ne ((h.left (h.foll.1 C.foll.2.2) C.own.2.2).trans (h.left (h.foll.1 C.foll.1) C.own.1).symm)
  · rintro ⟨g, k, R⟩
    have h1 := (h.rests (h.foll.1 R.foll.2)).1.symm.trans R.low.1
    have h2 := SevenLastHomeOutSoon.rank_one_le (w := team five8 tint tint_twice begin₀ (cells_st ends_high)) k
    unfold rowOf row at h1
    linarith
  · rw [h.targets]; rfl

/-- The only old target is that of the left leader. -/
theorem Caught.only (h : Caught r σ) (j : Fin 8) : tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 0 := by
  rw [h.places, h.targets]
  constructor
  · intro hne
    by_contra hj
    refine hne ?_
    rw [← show Function.update ready (0 : Fin 8) deep = ready' from (upd _ 0).1.1, Function.update_of_ne hj]
  · rintro rfl k
    have k : (-6 : ℝ) = 0 := congrArg Prod.snd k
    norm_num at k

/-- **`CallReady` is reached from rest**: eight robots, two colours, every least move `0 < δ ≤ 1/2`.  There are an admitted run from idle robots in a frame, `RestRooted` at time `0`, and a time `σ` with: the start is not over up to `σ`; at `σ` the state is
`CallReady`, and `CallPending`, on the height `0`, for the right leader `7`; all followers rest on `0`; and exactly one robot has an old target, the left leader `0`, straight below its end. -/
theorem callReady_reached (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) : ∃ (r : Run five8 tint_twice δ begin₀ (cells_st ends_high)) (σ : ℕ),
    (EAdmitted (axesAt δ) (team five8 tint tint_twice begin₀ (cells_st ends_high)).1 r ∧ Duo r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 ∧ IsFrame 8 1 0 (Finset.univ.image (points begin₀)) ∧
      (plc r 1 0 0 = begin₀ ∧ tgt r 1 0 0 = begin₀) ∧ RestRooted r 1 0 (7 / 2) (-(7 / 2)) 7 0 0) ∧
    (∀ s ≤ σ, ¬ Over r 1 0 s) ∧ (CallReady r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ ∧ CallPending r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ) ∧
    (∀ j : Fin 8, j ≠ 0 ∧ j ≠ 7 → At r 1 0 0 σ j) ∧ (∀ j : Fin 8, tgt r 1 0 σ j ≠ plc r 1 0 σ j ↔ j = 0) ∧ tgt r 1 0 σ 0 = (-(7 / 2), -6) := by
  obtain ⟨r, σ, h⟩ := caught_reached hδ hδ'
  have O : Opn r 1 0 (Equiv.refl _) (7 / 2) (-(7 / 2)) 7 0 σ := ⟨h.duo, h.frame, h.opn⟩
  have k : CallReady r 1 0 (7 / 2) (-(7 / 2)) 7 0 0 σ := stuck_ready O le_rfl h.stuck (by
    rw [h.targets]
    intro k
    have k : (-6 : ℝ) = 0 := congrArg Prod.snd k
    norm_num at k)
  exact ⟨r, σ, ⟨h.adm, h.duo, h.frame, h.idle, h.root⟩, h.opn, ⟨k, k.pending O le_rfl⟩, fun j hj => h.rests hj, h.only, by rw [h.targets]; rfl⟩

end states

/-- "No admitted run from idle robots in a frame, `RestRooted` at `0`, comes to `CallReady` before its start is over."  REFUTED: `not_neverReady`. -/
def NeverReady : Prop :=
  ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ : ℕ),
    8 ≤ w.1.n → Duo r α c e b b' l l' → IsFrame w.1.n α c (Finset.univ.image w.1.start) → RestRooted r α c b b' l l' 0 → tgt r α c 0 = plc r α c 0 →
      (∀ s ≤ σ, ¬ Over r α c s) → ¬ CallReady r α c b b' l l' H σ

/-- **`CallReady` cannot be excluded.** -/
theorem not_neverReady : ¬ NeverReady := fun hall => by
  obtain ⟨r, σ, ⟨-, D, hF, ⟨h1, h2⟩, K⟩, no, ⟨k, -⟩, -⟩ := callReady_reached (δ := 1 / 2) (by norm_num) le_rfl
  exact hall _ _ r 1 0 _ _ _ _ _ 0 σ (by show 8 ≤ 8; exact le_rfl) D hF K (h2.trans h1.symm) no k

end SevenLastHomeOutStateStuck

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven
