module

public import MobilityMatters.Survey.Separation.Async.RevisedTwo
public import MobilityMatters.Survey.Separation.Shared.OldrunStateCommon
public import MobilityMatters.Survey.Separation.Async.RevisedOrder

@[expose] public section

/-!
# The second revision of the program for `separation/async`: before the first row; three Props are false as stated

Hub task 6901.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Sections II to IV, pp. 184-189.  The program is **the revised program** (second revision, `Async/RevisedTwo.lean`,
task 6900), never the algorithm as printed.  P2, P3 and P4 are statements of ours about it, not of the paper.
**P2 and P3 are false for this program**: see
`Async/OrderTwoMain.lean`.  No survey row is booked.

| source | Lean name | status |
|---|---|---|
| what a leader at `α/2` can rely on (ours), as stated in #6900 | `not_P2_high` | REFUTED as stated; the reason is the statement, not the program |
| the complete break (ours), as stated in #6900 | `not_P2_break` | REFUTED as stated; same reason |
| the unfinished row (ours), as stated in #6900 | `not_P2_row` | REFUTED as stated; same reason |
| the same three with the right target | `P2_high_aim`, `P2_break_aim`, `P2_row_aim` | STATED ONLY here (approved by the coordinator, 24 Dec 2026); `P2_row_aim` is REFUTED in `Async/SkewRowRefuted.lean`, the other two are not decided |
| rule A (repair of p. 187): while a sideways move is pending there is no row and no frame, leaders off their bases included | `spread_pending` | PROVED (CONDITIONAL: `0 < δ`; an admitted run; `n ≥ 5`; two colours; a shared abscissa at the start; no earlier row with distinct abscissae) |
| before the first row there is no frame at all | `no_frame_before_row` | PROVED (CONDITIONAL: the same) |
| on the first row nobody has a move left | `first_row_idle` | PROVED (CONDITIONAL: the same) |
| no collision up to the first row | `no_collision_before_row` | PROVED (CONDITIONAL: the same) |
| p. 187, distinct columns at some time within `n` epochs | `exists_distinct_columns` | PROVED (CONDITIONAL: `0 < δ`; an admitted run; two colours) |
| P3, distinct columns for ever | `P3_columns_of_P2_order_vacuous` | VACUOUS: `P2_order` is false (`not_P2_order` in `Async/OrderTwoMain.lean`) |
| P2, order and collisions | `P2_order`, `P2_collision` of `Async/RevisedTwo.lean` | REFUTED in `Async/OrderTwoMain.lean` |
| P4 (p. 188) | `p4_transit` of `Async/RevisedTwo.lean` | proved there, not here |

## Why the three Props are false as stated

They read the pending target with `Columns.aimOf`.  For a robot that has looked and has not computed yet,
`Columns.aimOf` calls `Columns.stopOf`, and this is the destination of the **first** program (`aimOf_eq`).  In a
frame with a leader at `α/2` the first program sees no grid and sends every robot up to the greatest height; the
second revision does not.  One run gives all three: six robots, colours `0,1,1,1,1,0`, abscissae
`-7/2,-2,-1,0,1,2`, heights `0,-7/8,-2,-7/8,-7/8,1`.
* `not_P2_high`: robot 1 looks.
* `not_P2_break`: robot 0 looks.  Robot 5 comes to height `0` and goes out.  The break is complete.
* `not_P2_row`: then robots 1 to 4 go up to the row, while robot 0 still has not computed.

In this run robot 0 stays, as it should.  So this run says nothing against the program; the run of
`Async/OrderTwoMain.lean` does.

## Before the first row

`Pre` extends `Columns.Inv` (task 6872) beyond the first moment with distinct abscissae.  *Row*: a robot with a
sideways move left is below the highest robot of its starting column, which stays there, and nobody goes down.
*Frame*: in a frame two robots are at least `α/2` apart, a set of robots and the rest are at most `3α/2` apart
somewhere, and two pairs at distance `α/2` share the middle robot.  With two starting columns at distance `D`
the robots that left are within `D/5` of their columns, so `D = 5α/2` and both columns have a pair at distance
`α/2`; these pairs are disjoint.  With one starting column the lowest robot is at least five times as far away as
all others, so the others are within `3α/8`, too close.

## Tests of the frame phase (evidence, not proof)

`ownscratch/lane7/6901/bf.cpp`, breadth first over schedules, floating point, a transcription by hand from the
Lean rules; stops also at the heights of the others and at the abscissae of the signal points.  In total 1272927
starts, `n = 5, 6, 7`, two and three colours: no violation of the three Props with the right target; 1229 starts reached the
state limit.  The same search finds a violation when a leader at `α/2` does not stay, and when the margin `α` is
`α/2`; it finds none when only `Away` is dropped.
The search missed the run that refutes `P2_row_aim` (`Async/SkewRowRefuted.lean`): there both halves act at once.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Two

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## `P2_high`, `P2_break` and `P2_row` are false as stated: the target of a robot that has only looked

The three Props read the pending target with `Columns.aimOf`.  For a robot that has looked and has not
computed yet, this is the target of the **first** program (`Async/Program.lean`), not of the second revision. -/

/-- The heights of the start: the left leader is at `1/2` from its base, the right one higher, at `h`. -/
def highY (h : ℝ) : Fin 6 → ℝ := ![0, -(7 / 8), -2, -(7 / 8), -(7 / 8), h]

/-- The world of the counterexample. -/
def lookWorld : ColouredWorld := ⟨6, 2, col6, cexPos (gridX (-(7 / 2)) 2) (highY 1)⟩

theorem gridX_mono {r : ℝ} (hr : 2 ≤ r) (hr' : r ≤ 5 / 2) : StrictMono (gridX (-(7 / 2)) r) :=
  (framedX le_rfl (by norm_num) hr hr').mono

theorem lookWorld_wf : lookWorld.WellFormed :=
  ⟨by decide, cexPos_inj (gridX_mono le_rfl (by norm_num)), by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def lookW : SepWorld := ⟨lookWorld, lookWorld_wf⟩

/-- The event runs of the second revision on this world, for the minimum move `1`. -/
abbrev LookRun := SepERun (axesAt 1) program lookW.1 lookW.junk

/-- The algorithm of these runs. -/
abbrev lookAlg := progAlg (axesAt 1) program 6 2 lookW.junk

/-- The paths of these runs. -/
abbrev lookWays := colouredPaths (axesAt 1) 6 2

/-- The state `s` occurs in a run from the start with frames of the axes. -/
def Occ (s : CexState 1) : Prop :=
  ∃ r : LookRun, r.c₀ = startConf (axesAt 1) lookWorld ∧
    (∀ t, FramesOk (framesValue (axesAt 1).frames) (r.adv t)) ∧ ∃ N, r.state N = s

theorem Occ.step {s : CexState 1} (h : Occ s) (e : Ev 6 P) :
    Occ (s.run lookAlg lookWays (stopAdv 1) e) := by
  obtain ⟨r, h0, hf, N, rfl⟩ := h
  exact ⟨glue (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays) r N
    (fun _ => e) (fun _ => stopAdv 1), h0,
    glue_adv (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays)
      r N _ _ _ hf fun _ => stopAdv_ok 1 1, N + 1,
    glue_succ (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays)
      r N e (stopAdv 1)⟩

theorem Occ.congr {s s' : CexState 1} (h : Occ s) (e : s' = s) : Occ s' := e ▸ h

theorem Occ.admitted {s : CexState 1} (h : Occ s) :
    ∃ r : LookRun, EAdmitted (axesAt 1) lookW.1 r ∧ ∃ N, r.state N = s := by
  obtain ⟨r, h0, hf, N, rfl⟩ := h
  exact ⟨glue (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays) r N
    tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays) r N _,
    glue_adv (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays)
      r N _ _ _ hf fun _ => stopAdv_ok 1 1⟩, N,
    glue_state (sys := colouredSystem (axesAt 1) 6 2) (alg := lookAlg) (paths := lookWays)
      r N _ _ N le_rfl⟩

/-- The phases of six robots. -/
abbrev Phases := Fin 6 → Phase (colouredSystem (axesAt 1) 6 2)

/-- The state with abscissae `x`, heights `y` and phases `φ`. -/
def seeState (x y : Fin 6 → ℝ) (φ : Phases) : CexState 1 :=
  ⟨fun i => ((cexPos x y i, col6 i), col6 i), φ⟩

section moves

variable {x y : Fin 6 → ℝ} {φ : Phases}

theorem Occ.start : Occ (seeState (gridX (-(7 / 2)) 2) (highY 1) fun _ => .idle) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt 1) program lookWorld lookW.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, ?_⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState 1) = _
  rw [hr.1]
  rfl

/-- Robot `i` looks, and does not compute yet. -/
theorem Occ.look (h : Occ (seeState x y φ)) (i : Fin 6) (hi : φ i = .idle) :
    Occ (seeState x y (Function.update φ i
      (.looked (stopAdv 1) fun j => (cexPos x y j, col6 j)))) :=
  (h.step (.look i)).congr
    (run_look (alg := lookAlg) (paths := lookWays) (seeState x y φ) (stopAdv 1) i hi).symm

/-- Robot `i` does a complete cycle. -/
theorem Occ.turn (h : Occ (seeState x y φ)) (i : Fin 6) (hi : φ i = .idle) {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = pt a b) :
    Occ (seeState (Function.update x i a) (Function.update y i b) φ) := by
  have hl := program_look 1 (stopAdv 1) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok 1 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e2 : ((seeState x y φ).run lookAlg lookWays (stopAdv 1) (.look i)).run lookAlg lookWays
      (stopAdv 1) (.compute i) = seeState x y (Function.update φ i (.moving (pt a b))) := by
    refine (run_look_compute (alg := lookAlg) (paths := lookWays) (seeState x y φ) (stopAdv 1)
      (stopAdv 1) i hi).trans (EState.ext' (update_ext rfl fun _ _ => rfl).symm ?_)
    refine congrArg (Function.update φ i) (congrArg Phase.moving ?_)
    have hq := stop_eq (δ := 1) (τ := 1) (p := cexPos x y i) (D := pt a b) (.inl ⟨rfl, rfl⟩)
    rw [← hD, ← hl] at hq
    rw [← hD, ← hl]
    exact hq
  have h3 := ((h.step (.look i)).step (.compute i)).congr e2.symm
  have e4 := run_arrive (alg := lookAlg) (paths := lookWays)
    (seeState x y (Function.update φ i (.moving (pt a b)))) (stopAdv 1) i (pt a b)
    (Function.update_self ..)
  refine (h3.step (.arrive i)).congr (Eq.trans (EState.ext' ?_ ?_) e4.symm)
  · exact conf_update 1 x y (fun _ => none) i a b
  · show φ = Function.update (Function.update φ i _) i .idle
    rw [Function.update_idem, ← hi, Function.update_eq_self]

/-- For a robot that has only looked, `Columns.aimOf` is the destination of the **first** program. -/
theorem aim_looked (x' y' : Fin 6 → ℝ) (i : Fin 6)
    (hi : φ i = .looked (stopAdv 1) fun j => (cexPos x' y' j, col6 j)) :
    Columns.aimOf (seeState x y φ) i = Async.worldDest 1 (cexPos x' y' i) (sees x' y' i) := by
  have hl := Async.program_look 1 (stopAdv 1) (fun j => (cexPos x' y' j, col6 j)) i (stopAdv_ok 1 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e : Columns.aimOf (seeState x y φ) i =
      Columns.stopOf 1 (stopAdv 1) (fun j => (cexPos x' y' j, col6 j)) i := by
    unfold Columns.aimOf
    rw [show (seeState x y φ).phase i = _ from hi]
    rfl
  rw [e, ← hl]
  exact stop_eq (δ := 1) (τ := 1) (.inl ⟨rfl, rfl⟩)

end moves

/-! ### The destinations -/

section dests

variable {x y : Fin 6 → ℝ}

theorem not_allRow {i j0 j1 : Fin 6} (h : y j1 < y j0) : ¬ AllRow (cexPos x y i) (sees x y i) := by
  unfold AllRow; rw [all_sees]; intro h'
  have key : ∀ j, y j = y i := fun j => by
    by_cases hj : j = i
    · rw [hj]
    · simpa [cexPos] using h' j hj
  linarith [key j0, key j1]

theorem rise_top {i j0 : Fin 6} (hy : ∀ j, y j ≤ y j0) :
    Rise (cexPos x y i) (sees x y i) (pt (x i) (y j0)) := by
  refine ⟨by simp [cexPos], ?_, ?_⟩
  · rw [ex_pos6]; exact ⟨j0, by simp [cexPos]⟩
  · rw [all_pos6]; intro j; simpa [cexPos] using hy j

/-- The first program sees no grid when a leader is at `1/2` from its base; so the robots go up. -/
theorem old_rise (i : Fin 6) {r : ℝ} (hr : 2 ≤ r) (hr' : r ≤ 5 / 2) {j0 j1 : Fin 6}
    (hlt : y j1 < y j0) (hy : ∀ j, y j ≤ y j0) :
    Async.worldDest 1 (cexPos (gridX (-(7 / 2)) r) y i) (sees (gridX (-(7 / 2)) r) y i) =
      pt (gridX (-(7 / 2)) r i) (y j0) := by
  have hx := gridX_mono hr hr'
  have h2 : ¬ (Finset.univ : Finset (Fin 2)).card ≤ 1 := by decide
  have hrow := not_allRow (x := gridX (-(7 / 2)) r) (i := i) hlt
  have hg : ¬ ∃ α c, IsGrid 6 α c (pos (cexPos (gridX (-(7 / 2)) r) y i)
      (sees (gridX (-(7 / 2)) r) y i)) := by
    rintro ⟨α, c, h⟩
    rw [pos_sees] at h
    have e1 := grid_gaps hx h 1 (by decide) (by decide)
    have e2 := grid_gaps hx h 2 (by decide) (by decide)
    have e0 := sorted_columns hx h.1
      (R := fun k v => Sel (Base 6 (k - half 6)) (Near v (k - half 6)) (v = k - half 6))
      (fun k v e => by
        rcases e with ⟨-, e⟩ | ⟨-, e⟩
        · exact e
        · rw [e]; norm_num) h.2 0
    change (-2 : ℝ) = c + α * (((1 : ℕ) : ℝ) - 5 / 2) at e1
    change (-1 : ℝ) = c + α * (((2 : ℕ) : ℝ) - 5 / 2) at e2
    push_cast at e1 e2
    obtain rfl : α = 1 := by linarith
    obtain rfl : c = -(1 / 2) := by linarith
    have e : gridX (-(7 / 2)) r 0 = -(7 / 2) := rfl
    rw [e, half6] at e0
    rcases e0 with ⟨-, e0⟩ | ⟨-, e0⟩
    · unfold Near at e0; norm_num [abs_of_neg] at e0
    · norm_num at e0
  have key : ∀ t, Async.Step 1 (cexPos (gridX (-(7 / 2)) r) y i) (sees (gridX (-(7 / 2)) r) y i) t ↔
      Rise (cexPos (gridX (-(7 / 2)) r) y i) (sees (gridX (-(7 / 2)) r) y i) t := by
    intro t
    unfold Async.Step
    rw [pal_sees, card_sees hx]
    simp only [Sel, not_shared hx, h2, hrow, hg, false_and, not_false_eq_true, true_and, false_or,
      show ¬ (5 : ℕ) = 3 by norm_num, show 5 + 1 = 6 from rfl]
  refine Async.worldDest_eq ((key _).2 (rise_top hy)) fun t' ht' => ?_
  exact rise_existsUnique.unique ((key _).1 ht') (rise_top hy)

theorem dest_of2 (hx : StrictMono x) {i : Fin 6} {t : P}
    (h : Step 1 (cexPos x y i) (sees x y i) t) : worldDest 1 (cexPos x y i) (sees x y i) = t :=
  only_eq h fun _ h' => step_unique (.inl rfl) (scene6 hx i) h' h

/-- The rules of the second revision on this instance. -/
theorem step_sees2 (hx : StrictMono x) (i : Fin 6) (t : P) :
    Step 1 (cexPos x y i) (sees x y i) t ↔
      Sel (AllRow (cexPos x y i) (sees x y i) ∧
          ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)))
        (Line (cexPos x y i) (sees x y i) t)
        (Sel (∃ α c, InFrame 6 α c (pos (cexPos x y i) (sees x y i)))
          (OnFrame 1 (cexPos x y i) (sees x y i) t) (Rise (cexPos x y i) (sees x y i) t)) := by
  have h2 : ¬ (Finset.univ : Finset (Fin 2)).card ≤ 1 := by decide
  unfold Step
  rw [pal_sees, card_sees hx]
  simp only [Sel, not_shared hx, h2, false_and, not_false_eq_true, true_and, false_or,
    show ¬ (5 : ℕ) = 3 by norm_num, show 5 + 1 = 6 from rfl]

/-- The start is a frame whose break is not complete: the right leader is on its base. -/
theorem inFrame_start (i : Fin 6) : InFrame 6 1 (0 - 1 / 2)
    (pos (cexPos (gridX (-(7 / 2)) 2) y i) (sees (gridX (-(7 / 2)) 2) y i)) := by
  have F := framedX (l := -(7 / 2)) (r := 2) le_rfl (by norm_num) le_rfl (by norm_num)
  refine ⟨F.isFrame i, fun hb => ?_⟩
  unfold Broken at hb
  rw [all_pos6] at hb
  have e : cexPos (gridX (-(7 / 2)) 2) y 5 0 = 2 := by
    show pt 2 _ 0 = _
    rw [pt_zero]
  have := (hb 5 (5 / 2) ((base6 _).2 (.inl rfl)) (by
    rw [e]; exact wide_r (by norm_num) (by norm_num))).1
  rw [e] at this
  norm_num at this

/-- The rule of the break for the right leader, on its base while the left one is at `1/2`. -/
theorem look5 {g g' h' p q : ℝ} (L : Leads (5 / 2) (5 / 2) (-3) g g' h')
    (hv : unitView 1 (0 - 1 / 2) (y 5) (sees (gridX (-(7 / 2)) 2) y 5) = leadQ g g' (-3) h')
    {j0 j1 : Fin 6} (hlt : y j1 < y j0)
    (hs : UpStep 1 6 (leadQ g g' (-3) h') (5 / 2) (5 / 2) (p, q)) :
    worldDest 1 (cexPos (gridX (-(7 / 2)) 2) y 5) (sees (gridX (-(7 / 2)) 2) y 5) =
      pt (0 - 1 / 2 + p) (y 5 + q) := by
  have hx := gridX_mono (r := 2) le_rfl (by norm_num)
  have ht : ¬ Tight 6 (pts (leadQ g g' (-3) h') (5 / 2)) := by
    intro ht
    have := ht (-3, h') (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ L.mem)) _ L.hb' L.hw'
    unfold Near at this
    norm_num [abs_of_neg] at this
  have hk : ¬ OtherSkew 6 Finset.univ (leadQ g g' (-3) h') (5 / 2) (5 / 2) := by
    rintro ⟨b', hb', -, l, hl, hw, -, hc, -⟩
    obtain ⟨rfl, -⟩ := L.lead l hl b' hb' hw
    exact L.gh (L.crowd hc).symm
  have hG : GridStep 1 6 Finset.univ (leadQ g g' (-3) h') (5 / 2) (p, q) :=
    .inr ⟨not_inner L.hb L.hw, _, L.hb, L.hw, .inr ⟨fun h => ht h.1, .inr ⟨fun h => h.1 rfl,
      .inr ⟨hk, .inl ⟨ht, hs⟩⟩⟩⟩⟩
  refine dest_of2 hx ((step_sees2 hx 5 _).2 (.inr ⟨fun h => not_allRow hlt h.1,
    .inl ⟨⟨_, _, inFrame_start 5⟩, 1, 0 - 1 / 2, ?_, ?_⟩⟩))
  · rw [card_sees hx]; exact inFrame_start 5
  have e1 : cexPos (gridX (-(7 / 2)) 2) y 5 1 = y 5 := by simp [cexPos]
  have e0 : cexPos (gridX (-(7 / 2)) 2) y 5 0 = 2 := by
    show pt 2 _ 0 = _
    rw [pt_zero]
  have eu : unit 1 (0 - 1 / 2) (y 5) (pt (0 - 1 / 2 + p) (y 5 + q)) = (p, q) := by
    unfold unit; ext <;> simp
  have eo : (unit 1 (0 - 1 / 2) (y 5) (cexPos (gridX (-(7 / 2)) 2) y 5)).1 = 5 / 2 := by
    show (cexPos (gridX (-(7 / 2)) 2) y 5 0 - (0 - 1 / 2)) / 1 = _
    rw [e0]; norm_num
  rw [card_sees hx, pal_sees, e1, eu, eo, hv]
  exact hG

theorem view_high (h : ℝ) : unitView 1 (0 - 1 / 2) (highY h 5) (sees (gridX (-(7 / 2)) 2) (highY h) 5) =
    leadQ (-(7 / 8) - h) (-2 - h) (-3) (0 - h) := by
  have F := framedX (l := -(7 / 2)) (r := 2) le_rfl (by norm_num) le_rfl (by norm_num)
  have := F.view5 (y := highY h) rfl rfl
  rw [this]
  have a0 : gridX (-(7 / 2)) 2 0 = -(7 / 2) := rfl
  have a1 : highY h 1 = -(7 / 8) := rfl
  have a2 : highY h 2 = -2 := rfl
  have a3 : highY h 0 = 0 := rfl
  have a4 : highY h 5 = h := rfl
  rw [a0, a1, a2, a3, a4]
  norm_num

theorem leads_high {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    Leads (5 / 2) (5 / 2) (-3) (-(7 / 8) - h) (-2 - h) (0 - h) where
  hb := (base6 _).2 (.inl rfl)
  hw := wide_r le_rfl (by norm_num)
  hw' := wide_l le_rfl (by norm_num)
  ho := by norm_num
  ho' := by norm_num
  g0 := by linarith
  g1 := by linarith
  gh := by intro e; linarith
  gg := by rw [abs_of_pos (by linarith)]; linarith

/-- The left leader is out, for the right one. -/
theorem gone_left (h' : ℝ) : Gone 6 (5 / 2) (((-3, h'), 0) : (ℝ × ℝ) × Fin 2) :=
  ⟨-(5 / 2), (base6 _).2 (.inr rfl), by norm_num, wide_l le_rfl (by norm_num), by
    show |(-3 : ℝ) - -(5 / 2)| = 1 / 2
    norm_num [abs_of_neg]⟩

/-- First cycle of the right leader: down to the height of the left one. -/
theorem look5_down : worldDest 1 (cexPos (gridX (-(7 / 2)) 2) (highY 1) 5)
    (sees (gridX (-(7 / 2)) 2) (highY 1) 5) = pt 2 0 := by
  have L := leads_high (h := 1) zero_le_one le_rfl
  have hh : High 6 (pts (leadQ (-(7 / 8) - 1) (-2 - 1) (-3) (0 - 1)) (5 / 2)) (0 - 1) :=
    L.high.2 ⟨by norm_num, by norm_num⟩
  rw [look5 (p := 5 / 2) (q := 0 - 1) L (view_high 1) (j0 := 5) (j1 := 0)
    (by show (0 : ℝ) < 1; norm_num)
    (.inr ⟨fun h => by norm_num at h, .inl ⟨⟨_, L.mem, gone_left _, hh⟩, _, L.mem, gone_left _, hh,
      .inr ⟨by norm_num, .inr ⟨fun h => h rfl, rfl⟩⟩⟩⟩)]
  exact congrArg₂ pt (by norm_num) (by show (1 : ℝ) + (0 - 1) = 0; norm_num)

/-- Second cycle of the right leader: out, and the break is complete. -/
theorem look5_out : worldDest 1 (cexPos (gridX (-(7 / 2)) 2) (highY 0) 5)
    (sees (gridX (-(7 / 2)) 2) (highY 0) 5) = pt (5 / 2) 0 := by
  have L := leads_high (h := 0) le_rfl zero_le_one
  have hh : High 6 (pts (leadQ (-(7 / 8) - 0) (-2 - 0) (-3) (0 - 0)) (5 / 2)) (0 - 0) :=
    L.high.2 ⟨by norm_num, by norm_num⟩
  rw [look5 (p := 5 / 2 + outward 1 (5 / 2) (5 / 2) / 2) (q := 0) L (view_high 0) (j0 := 0) (j1 := 1)
    (by show (-(7 / 8) : ℝ) < 0; norm_num)
    (.inr ⟨fun h => by norm_num at h, .inl ⟨⟨_, L.mem, gone_left _, hh⟩, _, L.mem, gone_left _, hh,
      .inl ⟨by norm_num, rfl⟩⟩⟩)]
  have ho : outward 1 (5 / 2) (5 / 2) = 1 := by
    unfold outward
    rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
  rw [ho]
  exact congrArg₂ pt (by norm_num) (by show (0 : ℝ) + 0 = 0; norm_num)

/-- With both leaders out at the greatest height `0` the break is complete. -/
theorem broken_top (i : Fin 6) (h0 : y 0 = 0) (h5 : y 5 = 0) (hy : ∀ j, y j ≤ 0) :
    Broken 6 1 (0 - 1 / 2)
      (pos (cexPos (gridX (-(7 / 2)) (5 / 2)) y i) (sees (gridX (-(7 / 2)) (5 / 2)) y i)) := by
  unfold Broken
  rw [all_pos6]
  have ex : ∀ j, cexPos (gridX (-(7 / 2)) (5 / 2)) y j 0 = gridX (-(7 / 2)) (5 / 2) j := fun j => by
    simp [cexPos]
  have top : ∀ j, y j = 0 → ∀ q ∈ pos (cexPos (gridX (-(7 / 2)) (5 / 2)) y i)
      (sees (gridX (-(7 / 2)) (5 / 2)) y i), q 1 ≤ cexPos (gridX (-(7 / 2)) (5 / 2)) y j 1 := by
    intro j hj
    rw [all_pos6]
    intro k
    simp only [cexPos, pt_one, hj]
    exact hy k
  intro j b hb hw
  have hx : j = 0 ∨ j = 5 ∨ Mid ((gridX (-(7 / 2)) (5 / 2) j - (0 - 1 / 2)) / 1) := by
    fin_cases j
    · exact .inl rfl
    · right; right; left; show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; left; show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; right; left; show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; right; right; show ((1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · exact .inr (.inl rfl)
  rw [ex] at hw ⊢
  rcases hx with rfl | rfl | hx
  · refine ⟨?_, top 0 h0⟩
    have e : gridX (-(7 / 2)) (5 / 2) 0 = -(7 / 2) := rfl
    rw [e] at hw ⊢
    have := abs_le.1 hw.abs
    rw [base6] at hb
    rcases hb with rfl | rfl
    · norm_num at this
    · norm_num [abs_of_neg]
  · refine ⟨?_, top 5 h5⟩
    have e : gridX (-(7 / 2)) (5 / 2) 5 = 5 / 2 := rfl
    rw [e] at hw ⊢
    have := abs_le.1 hw.abs
    rw [base6] at hb
    rcases hb with rfl | rfl
    · norm_num [abs_of_pos]
    · norm_num at this
  · exact absurd hw (hx.inner b hb)

/-- After the break a lower robot goes up to the height `0`. -/
theorem look_up_row (i j1 : Fin 6) (h0 : y 0 = 0) (h5 : y 5 = 0) (hy : ∀ j, y j ≤ 0) (h1 : y j1 < 0) :
    worldDest 1 (cexPos (gridX (-(7 / 2)) (5 / 2)) y i) (sees (gridX (-(7 / 2)) (5 / 2)) y i) =
      pt (gridX (-(7 / 2)) (5 / 2) i) 0 := by
  have F := framedX (l := -(7 / 2)) (r := 5 / 2) le_rfl (by norm_num) (by norm_num) le_rfl
  have hr := rise_top (x := gridX (-(7 / 2)) (5 / 2)) (i := i) (j0 := 0) (y := y) (by rwa [h0])
  rw [h0] at hr
  refine dest_of2 F.mono ((step_sees2 F.mono i _).2 (.inr
    ⟨fun h => not_allRow (j0 := 0) (j1 := j1) (by rwa [h0]) h.1, .inr ⟨?_, hr⟩⟩))
  rintro ⟨α, c, hg, hb⟩
  obtain ⟨rfl, rfl⟩ := F.unique hg
  exact hb (broken_top i h0 h5 hy)

end dests

/-! ### The run -/

/-- Everybody waits, but the robot `i` has looked at the start. -/
def onePhase (i : Fin 6) : Phases := Function.update (fun _ => .idle) i
  (.looked (stopAdv 1) fun j => (cexPos (gridX (-(7 / 2)) 2) (highY 1) j, col6 j))

theorem highY_le (j : Fin 6) : highY 1 j ≤ highY 1 5 := by
  fin_cases j <;> norm_num [highY, Matrix.cons_val]

/-- The target that `Columns.aimOf` gives to the robot that has looked at the start: up to the height `1`. -/
theorem aim_onePhase (x y : Fin 6 → ℝ) (i : Fin 6) :
    Columns.aimOf (seeState x y (onePhase i)) i = pt (gridX (-(7 / 2)) 2 i) 1 := by
  refine (aim_looked (gridX (-(7 / 2)) 2) (highY 1) i (Function.update_self ..)).trans ?_
  exact old_rise i le_rfl (by norm_num) (j0 := 5) (j1 := 0) (by show (0 : ℝ) < 1; norm_num) highY_le

theorem occ_broken : Occ (seeState (gridX (-(7 / 2)) (5 / 2)) (highY 0) (onePhase 0)) := by
  have h1 := (Occ.start.look 0 rfl).turn 5 rfl look5_down
  have e1 : Function.update (gridX (-(7 / 2)) 2) 5 2 = gridX (-(7 / 2)) 2 := by
    funext j; fin_cases j <;> rfl
  have e2 : Function.update (highY 1) 5 0 = highY 0 := by funext j; fin_cases j <;> rfl
  rw [e1, e2] at h1
  have h2 := h1.turn 5 rfl look5_out
  have e3 : Function.update (gridX (-(7 / 2)) 2) 5 (5 / 2) = gridX (-(7 / 2)) (5 / 2) := by
    funext j; fin_cases j <;> rfl
  have e4 : Function.update (highY 0) 5 0 = highY 0 := by funext j; fin_cases j <;> rfl
  rwa [e3, e4] at h2

theorem occ_row : Occ (seeState (gridX (-(7 / 2)) (5 / 2)) flat (onePhase 0)) := by
  have up : ∀ {y : Fin 6 → ℝ} (i : Fin 6), i ≠ 0 → y 0 = 0 → y 5 = 0 → (∀ j, y j ≤ 0) → y i < 0 →
      Occ (seeState (gridX (-(7 / 2)) (5 / 2)) y (onePhase 0)) →
      Occ (seeState (gridX (-(7 / 2)) (5 / 2)) (Function.update y i 0) (onePhase 0)) := by
    intro y i hi h0 h5 hy h1 h
    have := h.turn i (by unfold onePhase; rw [Function.update_of_ne hi]) (look_up_row i i h0 h5 hy h1)
    rwa [Function.update_eq_self] at this
  have h1 := up 1 (by decide) rfl rfl (by intro j; fin_cases j <;> norm_num [highY, Matrix.cons_val])
    (by show (-(7 / 8) : ℝ) < 0; norm_num) occ_broken
  have e1 : Function.update (highY 0) 1 0 = ![0, 0, -2, -(7 / 8), -(7 / 8), 0] := by
    funext j; fin_cases j <;> rfl
  rw [e1] at h1
  have h2 := up 2 (by decide) rfl rfl (by intro j; fin_cases j <;> norm_num [Matrix.cons_val])
    (by show (-2 : ℝ) < 0; norm_num) h1
  have e2 : Function.update ![0, 0, -2, -(7 / 8), -(7 / 8), 0] 2 0 =
      (![0, 0, 0, -(7 / 8), -(7 / 8), 0] : Fin 6 → ℝ) := by funext j; fin_cases j <;> rfl
  rw [e2] at h2
  have h3 := up 3 (by decide) rfl rfl (by intro j; fin_cases j <;> norm_num [Matrix.cons_val])
    (by show (-(7 / 8) : ℝ) < 0; norm_num) h2
  have e3 : Function.update ![0, 0, 0, -(7 / 8), -(7 / 8), 0] 3 0 =
      (![0, 0, 0, 0, -(7 / 8), 0] : Fin 6 → ℝ) := by funext j; fin_cases j <;> rfl
  rw [e3] at h3
  have h4 := up 4 (by decide) rfl rfl (by intro j; fin_cases j <;> norm_num [Matrix.cons_val])
    (by show (-(7 / 8) : ℝ) < 0; norm_num) h3
  have e4 : Function.update ![0, 0, 0, 0, -(7 / 8), 0] 4 0 = flat := by
    funext j; fin_cases j <;> rfl
  rwa [e4] at h4

/-! ### The refutations -/

theorem image_pos (x y : Fin 6 → ℝ) (i : Fin 6) :
    Finset.univ.image (cexPos x y) = pos (cexPos x y i) (sees x y i) := by
  ext p
  have h := ex_pos6 (x := x) (y := y) (i := i) (p := (· = p))
  rw [exists_eq_right] at h
  rw [h]; simp

theorem posAt_see {r : LookRun} {N : ℕ} {x y : Fin 6 → ℝ} {φ : Phases}
    (h : r.state N = seeState x y φ) : r.posAt N = cexPos x y := by
  funext i
  show ((r.state N).conf i).1.1 = _
  rw [h]; rfl

theorem inj_see {x y : Fin 6 → ℝ} (hx : StrictMono x) :
    Function.Injective fun i => cexPos x y i 0 := by
  intro i j h
  exact hx.injective (by simpa [cexPos] using h)

/-- **`P2_high` is false as stated**, for a reason that is not the program: robot 1 has looked and not
computed, and `Columns.aimOf` gives it the target of the first program, the height of the higher leader. -/
theorem not_P2_high : ¬ P2_high := by
  intro h
  obtain ⟨r, hr, N, hN⟩ := (Occ.start.look 1 rfl).admitted
  have hx := gridX_mono (r := 2) le_rfl (by norm_num)
  have hpos := posAt_see hN
  have ex : ∀ i, cexPos (gridX (-(7 / 2)) 2) (highY 1) i 0 = gridX (-(7 / 2)) 2 i := fun i => by
    simp [cexPos]
  have ey : ∀ i, cexPos (gridX (-(7 / 2)) 2) (highY 1) i 1 = highY 1 i := fun i => by simp [cexPos]
  have a0 : (gridX (-(7 / 2)) 2 0 - (0 - 1 / 2)) / 1 = -3 := by
    show ((-(7 / 2) : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  have key := h 1 one_pos lookW r hr (by decide) ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N
    (by rw [hpos]; exact inj_see hx) 1 (0 - 1 / 2)
    (by rw [hpos]; exact (image_pos _ _ 5).symm ▸ inFrame_start 5) (0 : Fin 6) (-(5 / 2))
    ((base6 _).2 (.inr rfl))
    (by rw [hpos]; show Wide ((cexPos _ _ 0 0 - _) / _) _; rw [ex, a0]
        exact wide_l le_rfl (by norm_num))
    (by rw [hpos]; show |(cexPos _ _ 0 0 - _) / _ - _| = _; rw [ex, a0]; norm_num [abs_of_neg])
    (by
      rw [hpos]; intro (i : Fin 6) hi
      show cexPos _ _ i 1 + 1 / 2 ≤ cexPos _ _ 0 1
      change Inner 6 ((cexPos _ _ i 0 - _) / _) at hi
      rw [ex] at hi
      rw [ey, ey]
      have h5 : i ≠ 5 := by
        rintro rfl
        refine hi (5 / 2) ((base6 _).2 (.inl rfl)) ?_
        show Wide ((2 - (0 - 1 / 2)) / 1) _
        exact wide_r (by norm_num) (by norm_num)
      have h0 : i ≠ 0 := by
        rintro rfl
        refine hi (-(5 / 2)) ((base6 _).2 (.inr rfl)) ?_
        rw [a0]; exact wide_l le_rfl (by norm_num)
      fin_cases i <;> first | exact absurd rfl h5 | exact absurd rfl h0 | norm_num [highY, Matrix.cons_val])
    (1 : Fin 6)
    (by rw [hpos]; show Inner 6 ((cexPos _ _ 1 0 - _) / _); rw [ex]
        exact Mid.inner (.inl (by show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num)))
  rw [hN, hpos] at key
  have e := aim_onePhase (gridX (-(7 / 2)) 2) (highY 1) 1
  have key' : Columns.aimOf (seeState (gridX (-(7 / 2)) 2) (highY 1) (onePhase 1)) 1 1 + 1 / 2 ≤
    cexPos (gridX (-(7 / 2)) 2) (highY 1) 0 1 := key
  rw [e, ey, pt_one] at key'
  have : highY 1 0 = 0 := rfl
  rw [this] at key'
  norm_num at key'

/-- **`P2_break` is false as stated**, for the same reason: the left leader has looked at the start; when the
break is complete, `Columns.aimOf` gives it the target `1` above its place. -/
theorem not_P2_break : ¬ P2_break := by
  intro h
  obtain ⟨r, hr, N, hN⟩ := occ_broken.admitted
  have F := framedX (l := -(7 / 2)) (r := 5 / 2) le_rfl (by norm_num) (by norm_num) le_rfl
  have hpos := posAt_see hN
  have hy : ∀ j, highY 0 j ≤ 0 := by
    intro j; fin_cases j <;> norm_num [highY, Matrix.cons_val]
  have ey : ∀ i, cexPos (gridX (-(7 / 2)) (5 / 2)) (highY 0) i 1 = highY 0 i := fun i => by
    simp [cexPos]
  have key := (h 1 one_pos lookW r hr (by decide) ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N
    (by rw [hpos]; exact inj_see F.mono)
    (by
      rw [hpos]; intro h'
      have := h' (0 : Fin 6) (1 : Fin 6)
      change cexPos _ _ 0 1 = cexPos _ _ 1 1 at this
      rw [ey, ey] at this
      change (0 : ℝ) = -(7 / 8) at this
      norm_num at this) 1 (0 - 1 / 2)
    (by rw [hpos]; exact (image_pos _ _ 5).symm ▸ F.isFrame 5)
    (by rw [hpos]; exact (image_pos _ _ 5).symm ▸ broken_top 5 rfl rfl hy) (0 : Fin 6)
    (by rw [hpos]; intro (j : Fin 6); show cexPos _ _ j 1 ≤ cexPos _ _ 0 1; rw [ey, ey]; exact hy j)).1
  rw [hN, hpos] at key
  have e := aim_onePhase (gridX (-(7 / 2)) (5 / 2)) (highY 0) 0
  have key' : pt (gridX (-(7 / 2)) 2 0) 1 = cexPos (gridX (-(7 / 2)) (5 / 2)) (highY 0) 0 :=
    e.symm.trans key
  have := congrArg (fun p : P => p 1) key'
  simp only [pt_one, ey] at this
  change (1 : ℝ) = 0 at this
  norm_num at this

/-- **`P2_row` is false as stated**, for the same reason, on the row that is formed after this break. -/
theorem not_P2_row : ¬ P2_row := by
  intro h
  obtain ⟨r, hr, N, hN⟩ := occ_row.admitted
  have hm := gridX_mono (r := 5 / 2) (by norm_num) le_rfl
  have hpos := posAt_see hN
  have ex : ∀ i, cexPos (gridX (-(7 / 2)) (5 / 2)) flat i 0 = gridX (-(7 / 2)) (5 / 2) i := fun i => by
    simp [cexPos]
  have hspot : IsSpot (Finset.univ.image (cexPos (gridX (-(7 / 2)) (5 / 2)) flat))
      (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 0) (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 0)
      (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5) (-(7 / 2)) := by
    unfold IsSpot
    rw [image_pos _ _ 0, pos_sees, ex 5, ex 0, leftOf_sees hm, rightOf_sees hm]
    show (((0 : ℕ) : ℝ) + ((5 - 0 : ℕ) : ℝ)) * (-(7 / 2)) =
      ((5 - 0 : ℕ) : ℝ) * (-(7 / 2)) + ((0 : ℕ) : ℝ) * (5 / 2)
    norm_num
  have key := (h 1 one_pos lookW r hr (by decide) ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N
    (by rw [hpos]; exact inj_see hm)
    (by rw [hpos]; intro i j; simp [cexPos, flat])
    (by
      rw [hpos]
      rintro ⟨α, c, he⟩
      have he' : Equi 6 α c (pos (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5)
        (Async.sees (gridX (-(7 / 2)) (5 / 2)) flat 5)) := by
        rw [← pos_sees, ← image_pos]; exact he
      have h0 : (-(7 / 2) : ℝ) = c + α * (((0 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 0
      have h3 : (0 : ℝ) = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 3
      have h4 : (1 : ℝ) = c + α * (((4 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 4
      norm_num at h0 h3 h4
      linarith)
    (0 : Fin 6) (0 : Fin 6) (5 : Fin 6)
    (by
      rw [hpos]; intro (j : Fin 6)
      exact ⟨(ex 0).trans_le ((hm.monotone (Fin.zero_le j)).trans_eq (ex j).symm),
        (ex j).trans_le ((hm.monotone (Fin.le_last j)).trans_eq (ex 5).symm)⟩)
    (-(7 / 2)) (by rw [hpos]; exact hspot)).1
  rw [hN, hpos] at key
  have e := aim_onePhase (gridX (-(7 / 2)) (5 / 2)) flat 0
  have key' : pt (gridX (-(7 / 2)) 2 0) 1 1 = cexPos (gridX (-(7 / 2)) (5 / 2)) flat 0 1 :=
    (congrArg (fun p : P => p 1) e).symm.trans key
  simp [cexPos, flat] at key'

/-! ## Distinct columns within `n` epochs, for the second revision

The text of `Async/RevisedOrder.lean` (task 6887) for the new program. -/

section transfer

variable {n m : ℕ}

/-- The two programs compute the same in a *Look* in which two robots share an abscissa. -/
theorem dest_same {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cfg : Fin n → P × Fin m} (hp : Function.Injective fun j => (cfg j).1)
    (hs : ∃ i j, i ≠ j ∧ (cfg i).1 0 = (cfg j).1 0) (i : Fin n) :
    program.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) =
      Async.program.dest m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) := by
  have h1 := program_look δ adv cfg i hF
  have h2 := Async.program_look δ adv cfg i hF
  have hpos : ∀ k, (cfg k).1 ∈ pos (cfg i).1 (othersOf cfg i) := by
    intro k
    unfold pos
    by_cases hk : k = i
    · rw [hk]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hsh : Shared (cfg i).1 (othersOf cfg i) := by
    obtain ⟨a, b, hab, h⟩ := hs
    exact ⟨_, hpos a, _, hpos b, fun h' => hab (hp h'), h⟩
  rw [worldDest_early (.inl hsh), ← h2] at h1
  have := congrArg (adv.frames i).toLocal h1
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

variable {δ : ℝ} {w : SepWorld}

/-- The run of the old program with the same events and choices. -/
def oldRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Async.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem oldRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((oldRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (oldRun_kind r t) (r.adv t) (r.ev t) i

theorem oldRun_looks (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (oldRun r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := oldRun_kind r t i
  rw [h.2] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem oldRun_completes (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (oldRun r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := oldRun_kind r t i
  rw [hy] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem oldRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (oldRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, oldRun_completes r h⟩, hr.2.2⟩

theorem oldRun_epochs {r : SepERun (axesAt δ) program w.1 w.junk} {T : ℕ} :
    ∀ {k s : ℕ}, r.EpochsBetween k s T → (oldRun r).EpochsBetween k s T
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      exact ⟨a, b, h1, h2, h3, oldRun_looks r h4, oldRun_completes r h5⟩⟩, oldRun_epochs h⟩
/-- As long as two robots share an abscissa, the two runs are in the same state. -/
theorem oldRun_state (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∀ t, (∀ s < t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) →
      (oldRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          SharedIn fun j => (cf j).1
  := Shared.oldRunOf_state hδ hr h2 dest_same
/-- **P3 without "for ever"** (p. 187, repaired rule A), for the second revision: with at least two
colours, at some time within the first `n` epochs the abscissae are pairwise distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hE : r.EpochsBetween w.1.n 0 T) : ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have hT : ∀ t ≤ T, ∃ i j, i ≠ j ∧ r.posAt t i 0 = r.posAt t j 0 := by
    intro t ht
    by_contra hs
    refine hcon ⟨t, ht, fun i j hij => ?_⟩
    by_contra hne
    exact hs ⟨i, j, hne, hij⟩
  obtain ⟨t, ht, hi⟩ := Columns.exists_distinct_columns hδ (oldRun_admitted hr) h2 (oldRun_epochs hE)
  obtain ⟨i, j, hij, h⟩ := hT t ht
  refine hij (hi ?_)
  show Columns.placeOf ((oldRun r).state t) i 0 = Columns.placeOf ((oldRun r).state t) j 0
  rw [(oldRun_state hδ hr h2 t fun s hs => hT s (by omega)).1]
  exact h
/-- P3 from P2 for the second revision, with `C = 1`.  Vacuous: `P2_order` is false (`not_P2_order`). -/
theorem P3_columns_of_P2_order_vacuous (hP2 : P2_order) : P3_columns := by
  refine ⟨1, fun δ hδ w r hr h2 T hE t ht i j hij => ?_⟩
  rw [one_mul] at hE
  obtain ⟨t0, ht0, hinj⟩ := exists_distinct_columns hδ hr h2 hE
  have hij' : r.posAt t i 0 = r.posAt t j 0 := hij
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hinj h) : r.posAt t0 i 0 ≠ r.posAt t0 j 0) with h | h
  · exact absurd hij' (hP2 δ hδ w r hr t0 hinj t (by omega) i j h).ne
  · exact absurd hij' (hP2 δ hδ w r hr t0 hinj t (by omega) j i h).ne'

end transfer

/-! ## The target of a robot, for any program -/

section aim

variable {n m : ℕ}

/-- What robot `i` aims at after a *Look* of `cfg`, for the program `π`.  `Columns.stopOf` is the case of
the **first** program, `Async/Program.lean`. -/
def stopBy (π : ColouredProgram PlaneMultiplicity.none.level) (δ : ℝ) (adv : PlaneAdv n)
    (cfg : Fin n → P × Fin m) (i : Fin n) : P :=
  (colouredSystem (axesAt δ) n m).move adv cfg i (π.dest m
    (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)))

/-- The target of robot `i` in the state `s`, for the program `π`. -/
def aimBy (π : ColouredProgram PlaneMultiplicity.none.level) {δ : ℝ}
    (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (i : Fin n) : P :=
  match s.phase i with
  | .idle => (s.conf i).1.1
  | .looked a cf => stopBy π δ a cf i
  | .moving y => y

/-- `Columns.aimOf` is the target for the first program. -/
theorem aimOf_eq {δ : ℝ} (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (i : Fin n) :
    Columns.aimOf s i = aimBy Async.program s i := by
  unfold Columns.aimOf aimBy
  cases s.phase i <;> rfl

/-- **One event**: nothing changes, or one robot advances towards its target, or one waiting robot
looks and gets a target. -/
theorem run_casesBy (π : ColouredProgram PlaneMultiplicity.none.level) {δ : ℝ} {c : Fin n → Fin m} (j0 : Fin m)
    (s : EState (colouredSystem (axesAt δ) n m) (Fin m)) (hc : Columns.Coloured c s) (adv : PlaneAdv n)
    (e : Ev n P) (s' : EState (colouredSystem (axesAt δ) n m) (Fin m))
    (hs' : s' = s.run (progAlg (axesAt δ) π n m j0) (colouredPaths (axesAt δ) n m) adv e) :
    Columns.Coloured c s' ∧ ((Columns.placeOf s' = Columns.placeOf s ∧ aimBy π s' = aimBy π s) ∨
      (∃ i, ∃ q ∈ segment ℝ (Columns.placeOf s i) (aimBy π s i),
        Columns.placeOf s' = Function.update (Columns.placeOf s) i q ∧ aimBy π s' = aimBy π s) ∨
      ∃ i, s.phase i = .idle ∧ Columns.placeOf s' = Columns.placeOf s ∧
        aimBy π s' = Function.update (aimBy π s) i (stopBy π δ adv s.seen i)) := by
  have stay : s' = s → Columns.Coloured c s' ∧ ((Columns.placeOf s' = Columns.placeOf s ∧ aimBy π s' = aimBy π s) ∨
      (∃ i, ∃ q ∈ segment ℝ (Columns.placeOf s i) (aimBy π s i),
        Columns.placeOf s' = Function.update (Columns.placeOf s) i q ∧ aimBy π s' = aimBy π s) ∨
      ∃ i, s.phase i = .idle ∧ Columns.placeOf s' = Columns.placeOf s ∧
        aimBy π s' = Function.update (aimBy π s) i (stopBy π δ adv s.seen i)) := by
    rintro rfl; exact ⟨hc, Or.inl ⟨rfl, rfl⟩⟩
  -- the robot `i` moves to `q` on its way to `y`, and its phase becomes `f`
  have advance : ∀ (i : Fin n) (q y : P) (f : Phase (colouredSystem (axesAt δ) n m)),
      s.phase i = .moving y → q ∈ segment ℝ (Columns.placeOf s i) y → (f = .moving y ∨ (f = .idle ∧ q = y)) →
      s' = ⟨Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2),
        Function.update s.phase i f⟩ → Columns.Coloured c s' ∧
      ∃ i, ∃ q ∈ segment ℝ (Columns.placeOf s i) (aimBy π s i),
        Columns.placeOf s' = Function.update (Columns.placeOf s) i q ∧ aimBy π s' = aimBy π s := by
    intro i q y f hpi hq hf hs
    have haim : aimBy π s i = y := by unfold aimBy; rw [hpi]
    have hplace : ∀ j, Columns.placeOf s' j = Function.update (Columns.placeOf s) i q j := by
      intro j
      rw [hs]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact Columns.update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = q) (fun _ => rfl)
          (fun h => absurd rfl h)
      · rw [Function.update_of_ne hj]
        exact Columns.update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = Columns.placeOf s j)
          (fun h => absurd h hj) (fun _ => rfl)
    refine ⟨fun j => ?_, i, q, by rw [haim]; exact hq, funext hplace, funext fun j => ?_⟩
    · rw [hs]
      exact Columns.update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.2 = c j ∧ x.2 = c j)
        (fun h => by subst h; exact hc j) (fun _ => hc j)
    · have hph : s'.phase j = Function.update s.phase i f j := by rw [hs]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hph
        rw [haim]
        have h1 := hplace j
        rw [Function.update_self] at h1
        unfold aimBy
        rcases hf with hf | ⟨hf, hqy⟩
        · rw [hph, hf]
        · rw [hph, hf]; exact h1.trans hqy
      · rw [Function.update_of_ne hj] at hph
        have h1 := hplace j
        rw [Function.update_of_ne hj] at h1
        unfold aimBy
        rw [hph]
        cases s.phase j with
        | idle => exact h1
        | looked a cf => rfl
        | moving y => rfl
  cases e with
  | idle => exact stay hs'
  | look i =>
    cases hpi : s.phase i with
    | idle =>
      have e' : s' = ⟨s.conf, Function.update s.phase i (.looked adv s.seen)⟩ := by
        rw [hs']; simp only [EState.run, hpi]
      subst e'
      refine ⟨hc, Or.inr (Or.inr ⟨i, hpi, rfl, funext fun j => ?_⟩)⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        simp only [aimBy, Function.update_self]
      · rw [Function.update_of_ne hj]
        simp only [aimBy, Function.update_of_ne hj]
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y => exact stay (by rw [hs']; simp only [EState.run, hpi])
  | compute i =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf =>
      have e' : s' = ⟨Function.update s.conf i
          (((s.conf i).1.1, (s.conf i).2), (s.conf i).2),
          Function.update s.phase i (.moving (stopBy π δ a cf i))⟩ := by
        rw [hs']; simp only [EState.run, hpi]; rfl
      have hplace : ∀ j, Columns.placeOf s' j = Columns.placeOf s j := by
        intro j
        rw [e']
        exact Columns.update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.1 = Columns.placeOf s j)
          (fun h => by subst h; rfl) (fun _ => rfl)
      refine ⟨fun j => ?_, Or.inl ⟨funext hplace, funext fun j => ?_⟩⟩
      · rw [e']
        exact Columns.update_ind (α := (P × Fin m) × Fin m) (fun x => x.1.2 = c j ∧ x.2 = c j)
          (fun h => by subst h; exact ⟨(hc j).2, (hc j).2⟩) (fun _ => hc j)
      · have hph : s'.phase j = Function.update s.phase i (.moving (stopBy π δ a cf i)) j := by
          rw [e']
        have h1 := hplace j
        by_cases hj : j = i
        · subst hj
          rw [Function.update_self] at hph
          unfold aimBy; rw [hph, hpi]
        · rw [Function.update_of_ne hj] at hph
          unfold aimBy
          rw [hph]
          cases s.phase j with
          | idle => exact h1
          | looked a cf => rfl
          | moving y => rfl
  | progress i q =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y =>
      by_cases hq : (colouredPaths (axesAt δ) n m).on (s.conf i).1.1 y q
      · have h := advance i q y (.moving y) hpi hq (Or.inl rfl) (by
          rw [hs', ← hpi, Function.update_eq_self]
          simp only [EState.run, hpi, ite_eq_left hq])
        exact ⟨h.1, Or.inr (Or.inl h.2)⟩
      · exact stay (by rw [hs']; simp only [EState.run, hpi, ite_eq_right hq])
  | arrive i =>
    cases hpi : s.phase i with
    | idle => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | looked a cf => exact stay (by rw [hs']; simp only [EState.run, hpi])
    | moving y =>
      have h := advance i y y .idle hpi (right_mem_segment ℝ _ _) (Or.inr ⟨rfl, rfl⟩) (by
        rw [hs']; simp only [EState.run, hpi])
      exact ⟨h.1, Or.inr (Or.inl h.2)⟩

end aim

/-! ## The gaps of a frame -/

section gaps

variable {n : ℕ} {p : Fin n → P} {α c : ℝ}

/-- In a frame of `n` robots with distinct places, every robot has a column of its own. -/
theorem frame_index (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p)) :
    ∃ e : Fin n ≃ Fin n, ∀ j, FCol n (e j) ((p j 0 - c) / α) := by
  have h' : ∀ i : Fin n, ∃ j : Fin n, FCol n i ((p j 0 - c) / α) := fun i => by
    obtain ⟨q, hq, hc⟩ := h.2 i i.isLt
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨j, hc⟩
  choose f hf using h'
  have hi : Function.Injective f := fun a b hab => by
    have h1 := hf a
    rw [hab] at h1
    exact Fin.ext (h1.index hn (hf b))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hi)
  refine ⟨e.symm, fun j => ?_⟩
  have := hf (e.symm j)
  rwa [show f (e.symm j) = j from e.apply_symm_apply j] at this

/-- Two columns of a frame are at least `1/2` apart. -/
theorem fcol_gap {i j : ℕ} {v v' : ℝ} (hn : 5 ≤ n) (h : FCol n i v) (h' : FCol n j v') (hij : i < j) :
    1 / 2 ≤ v' - v := by
  have h1 := abs_le.1 h.abs
  have h2 := abs_le.1 h'.abs
  rcases Nat.lt_or_ge (i + 1) j with hj | hj
  · have : (i : ℝ) + 2 ≤ j := by exact_mod_cast hj
    linarith [h1.2, h2.1]
  · obtain rfl : j = i + 1 := by omega
    have hc : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
    rcases h with ⟨hb, -⟩ | ⟨-, e⟩
    · rcases h' with ⟨hb', -⟩ | ⟨-, e'⟩
      · exact (not_base_succ hn hb hb').elim
      · rw [e', hc]; linarith [h1.2]
    · have := h2.1
      rw [hc] at this
      rw [e]; linarith

/-- Neighbouring columns of a frame are at most `3/2` apart. -/
theorem fcol_next {i : ℕ} {v v' : ℝ} (hn : 5 ≤ n) (h : FCol n i v) (h' : FCol n (i + 1) v') :
    v' - v ≤ 3 / 2 := by
  have h1 := abs_le.1 h.abs
  have h2 := abs_le.1 h'.abs
  have hc : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
  rw [hc] at h2
  rcases h with ⟨hb, -⟩ | ⟨-, e⟩
  · rcases h' with ⟨hb', -⟩ | ⟨-, e'⟩
    · exact (not_base_succ hn hb hb').elim
    · rw [hc] at e'; linarith [h1.1]
  · linarith [h2.2]

/-- Two columns exactly `1/2` apart: the number of robots is odd, and one of them is the middle one. -/
theorem fcol_half {i j : ℕ} {v v' : ℝ} (hn : 5 ≤ n) (hj : j < n) (h : FCol n i v) (h' : FCol n j v')
    (hij : i < j) (hv : v' - v ≤ 1 / 2) : 2 * i + 1 = n ∨ 2 * j + 1 = n := by
  have h1 := abs_le.1 h.abs
  have h2 := abs_le.1 h'.abs
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain rfl : j = i + 1 := by
    by_contra hne
    have : (i : ℝ) + 2 ≤ j := by exact_mod_cast (show i + 2 ≤ j by omega)
    linarith [h1.2, h2.1]
  have hc : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
  have hi1 : (i : ℝ) + 1 + 1 ≤ n := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  by_cases ho : Odd n
  · have mid : ∀ k : ℕ, Base n ((k : ℝ) - half n) → 2 * k + 1 = n := by
      intro k hk
      unfold Base at hk
      rw [ite_eq_left ho] at hk
      unfold half at hk
      have : (2 * k + 1 : ℝ) = n := by linarith
      exact_mod_cast this
    rcases h with ⟨hb, -⟩ | ⟨-, e⟩
    · exact .inl (mid i hb)
    · rcases h' with ⟨hb', -⟩ | ⟨-, e'⟩
      · exact .inr (mid (i + 1) hb')
      · rw [e, e', hc] at hv; linarith
  · exfalso
    rcases h with ⟨hb, hw⟩ | ⟨-, e⟩
    · rcases h' with ⟨hb', -⟩ | ⟨-, e'⟩
      · exact not_base_succ hn hb hb'
      · unfold Base at hb
        rw [ite_eq_right ho] at hb
        unfold half at hb hw e'
        have hneg : (i : ℝ) - ((n : ℝ) - 1) / 2 < 0 := by rcases hb with hb | hb <;> linarith
        unfold Wide at hw
        rw [ite_eq_right hneg.ne, Real.sign_of_neg hneg] at hw
        rw [hc] at e'
        linarith [hw.1]
    · rcases h' with ⟨hb', hw⟩ | ⟨-, e'⟩
      · unfold Base at hb'
        rw [ite_eq_right ho] at hb'
        unfold half at hb' hw e
        rw [hc] at hb' hw
        have hpos : 0 < (i : ℝ) + 1 - ((n : ℝ) - 1) / 2 := by rcases hb' with hb' | hb' <;> linarith
        unfold Wide at hw
        rw [ite_eq_right hpos.ne', Real.sign_of_pos hpos] at hw
        linarith [hw.1]
      · rw [e, e', hc] at hv; linarith

/-- Somewhere between a place with `Q` and one without, two neighbours differ. -/
theorem exists_change {Q : ℕ → Prop} {a b : ℕ} (hab : a ≤ b) (h : ¬ (Q a ↔ Q b)) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ (Q k ↔ Q (k + 1)) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd Iff.rfl h
  | succ b hb ih =>
    by_cases hq : Q a ↔ Q b
    · exact ⟨b, hb, by omega, fun h' => h (hq.trans h')⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih hq
      exact ⟨k, h1, by omega, h3⟩

theorem unit_sub (a b : ℝ) : (a - c) / α - (b - c) / α = (a - b) / α := by ring

/-- Robots of a frame are at least `α/2` apart. -/
theorem frame_far (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p)) {a b : Fin n} (hab : a ≠ b) :
    α / 2 ≤ |p a 0 - p b 0| := by
  obtain ⟨e, he⟩ := frame_index hn h
  have hα := h.1
  have main : ∀ a b : Fin n, (e a : ℕ) < e b → α / 2 ≤ |p a 0 - p b 0| := by
    intro a b hlt
    have := fcol_gap hn (he a) (he b) hlt
    rw [unit_sub, le_div_iff₀ hα] at this
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  rcases lt_trichotomy (e a : ℕ) (e b) with hl | hl | hl
  · exact main a b hl
  · exact absurd (e.injective (Fin.ext hl)) hab
  · rw [abs_sub_comm]; exact main b a hl

/-- Between a set of robots of a frame and the others there is a gap of at most `3α/2`. -/
theorem frame_close (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p)) (A : Fin n → Prop)
    {a b : Fin n} (ha : A a) (hb : ¬ A b) : ∃ a b, A a ∧ ¬ A b ∧ |p a 0 - p b 0| ≤ 3 / 2 * α := by
  obtain ⟨e, he⟩ := frame_index hn h
  have hα := h.1
  let Q : ℕ → Prop := fun k => ∃ j, (e j : ℕ) = k ∧ A j
  have hQ : ∀ j, Q (e j) ↔ A j := fun j =>
    ⟨fun ⟨j', h1, h2⟩ => (e.injective (Fin.ext h1)) ▸ h2, fun h => ⟨j, rfl, h⟩⟩
  obtain ⟨k, hk, hch⟩ : ∃ k, k + 1 < n ∧ ¬ (Q k ↔ Q (k + 1)) := by
    rcases le_total (e a : ℕ) (e b) with hl | hl
    · obtain ⟨k, -, h2, h3⟩ := exists_change hl (Q := Q) (by rw [hQ, hQ]; exact fun h => hb (h.1 ha))
      exact ⟨k, by have := (e b).isLt; omega, h3⟩
    · obtain ⟨k, -, h2, h3⟩ := exists_change hl (Q := Q) (by rw [hQ, hQ]; exact fun h => hb (h.2 ha))
      exact ⟨k, by have := (e a).isLt; omega, h3⟩
  obtain ⟨u, hu⟩ := e.surjective ⟨k, by omega⟩
  obtain ⟨v, hv⟩ := e.surjective ⟨k + 1, hk⟩
  have hu' : (e u : ℕ) = k := by rw [hu]
  have hv' : (e v : ℕ) = k + 1 := by rw [hv]
  have hd : |p u 0 - p v 0| ≤ 3 / 2 * α := by
    have h1 := he u
    have h2 := he v
    rw [hu'] at h1
    rw [hv'] at h2
    have h3 := fcol_next hn h1 h2
    have h4 := fcol_gap hn h1 h2 (Nat.lt_succ_self k)
    rw [unit_sub, div_le_iff₀ hα] at h3
    rw [unit_sub, le_div_iff₀ hα] at h4
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact h3
  have h1 := hQ u
  have h2 := hQ v
  rw [hu'] at h1
  rw [hv'] at h2
  rw [h1, h2] at hch
  by_cases hA : A u
  · exact ⟨u, v, hA, fun h => hch ⟨fun _ => h, fun _ => hA⟩, hd⟩
  · refine ⟨v, u, ?_, hA, by rwa [abs_sub_comm]⟩
    by_contra h
    exact hch ⟨fun h' => absurd h' hA, fun h' => absurd h' h⟩

/-- Two pairs of robots of a frame at distance `α/2` have a robot in common, the middle one. -/
theorem frame_half_pairs (hn : 5 ≤ n) (h : IsFrame n α c (Finset.univ.image p)) {a b a' b' : Fin n}
    (hab : a ≠ b) (hab' : a' ≠ b') (h1 : |p a 0 - p b 0| ≤ α / 2) (h2 : |p a' 0 - p b' 0| ≤ α / 2) :
    a = a' ∨ a = b' ∨ b = a' ∨ b = b' := by
  obtain ⟨e, he⟩ := frame_index hn h
  have hα := h.1
  have main : ∀ a b : Fin n, a ≠ b → |p a 0 - p b 0| ≤ α / 2 →
      2 * (e a : ℕ) + 1 = n ∨ 2 * (e b : ℕ) + 1 = n := by
    intro a b hab hd
    have hd' := abs_le.1 hd
    rcases lt_trichotomy (e a : ℕ) (e b) with hl | hl | hl
    · refine fcol_half hn (e b).isLt (he a) (he b) hl ?_
      rw [unit_sub, div_le_iff₀ hα]; linarith [hd'.1]
    · exact absurd (e.injective (Fin.ext hl)) hab
    · refine (fcol_half hn (e a).isLt (he b) (he a) hl ?_).symm
      rw [unit_sub, div_le_iff₀ hα]; linarith [hd'.2]
  have same : ∀ a b : Fin n, 2 * (e a : ℕ) + 1 = n → 2 * (e b : ℕ) + 1 = n → a = b :=
    fun a b h1 h2 => e.injective (Fin.ext (by omega))
  rcases main a b hab h1 with k | k <;> rcases main a' b' hab' h2 with k' | k'
  · exact .inl (same _ _ k k')
  · exact .inr (.inl (same _ _ k k'))
  · exact .inr (.inr (.inl (same _ _ k k')))
  · exact .inr (.inr (.inr (same _ _ k k')))

end gaps

/-! ## Before the first row: the invariant -/

/-- The point with the abscissa of `p` and the height of `S`. -/
def flatten {n : ℕ} (S p : Fin n → P) (i : Fin n) : P := pt (p i 0) (S i 1)

/-- **The invariant before the first row**, `S` the start, `p` the places, `g` the targets.  The abscissae
obey rule A (`Columns.Inv`); a robot with a sideways move left has the height of its start; no robot goes down;
nobody goes above the greatest height of the start. -/
structure Pre {n : ℕ} (S p g : Fin n → P) : Prop where
  inv : Columns.Inv S (flatten S p) (flatten S g)
  /-- the higher robot of a starting column goes at most a fifth as far as a lower one already is -/
  fifth : ∀ i j, S i 0 = S j 0 → S i 1 < S j 1 → g j 0 ≠ S j 0 →
    5 * |g j 0 - S j 0| ≤ |p i 0 - S j 0|
  side : ∀ i, g i 0 ≠ p i 0 → p i 1 = S i 1 ∧ g i 1 = S i 1
  low : ∀ i, S i 1 ≤ p i 1
  up : ∀ i, p i 1 ≤ g i 1
  cap : ∀ i, ∃ k, g i 1 ≤ S k 1
  shared : SharedIn p → ∀ i, p i 1 = S i 1 ∧ g i 1 = S i 1

namespace Pre

variable {n : ℕ} {S p g : Fin n → P}

theorem fl0 (S p : Fin n → P) (i : Fin n) : flatten S p i 0 = p i 0 := pt_zero ..
theorem fl1 (S p : Fin n → P) (i : Fin n) : flatten S p i 1 = S i 1 := pt_one ..

theorem start (S : Fin n → P) : Pre S S S where
  inv := by
    have e : flatten S S = S := funext fun i => (eq_pt rfl rfl).symm
    rw [e]; exact Columns.Inv.start S
  fifth _ _ _ _ h := absurd rfl h
  side _ h := absurd rfl h
  low _ := le_rfl
  up _ := le_rfl
  cap i := ⟨i, le_rfl⟩
  shared _ _ := ⟨rfl, rfl⟩

theorem le (h : Pre S p g) (i : Fin n) : |p i 0 - S i 0| ≤ |g i 0 - S i 0| := by
  have := h.inv.le i
  rwa [fl0, fl0] at this

/-- The highest robot of a starting column stands on it. -/
theorem exists_top (h : Pre S p g) (i : Fin n) :
    ∃ k, S k 0 = S i 0 ∧ p k 0 = S i 0 ∧ ∀ j, S j 0 = S i 0 → S j 1 ≤ S k 1 := by
  obtain ⟨k, h1, h2, h3⟩ := h.inv.exists_top i
  rw [fl0] at h2
  exact ⟨k, h1, h2, h3⟩

/-- No two robots are at one place. -/
theorem injective (h : Pre S p g) (hS : Function.Injective S) : Function.Injective p := by
  intro i j e
  by_contra hne
  have hs := h.shared ⟨i, j, hne, by rw [e]⟩
  have hh := h.inv.home hS hne (by rw [fl0, fl0, e])
  exact hne (hS (Columns.plane_ext hh.1 (by rw [← (hs i).1, ← (hs j).1, e])))

/-- **While a sideways move is pending the robots are not on one row.** -/
theorem not_row (h : Pre S p g) {i : Fin n} (hi : g i 0 ≠ p i 0) : ¬ ∀ a b, p a 1 = p b 1 := by
  intro hr
  have hg : g i 0 ≠ S i 0 := by
    intro e
    have := h.inv.target_home (i := i) (by rw [fl0]; exact e)
    rw [fl0] at this
    exact hi (e.trans this.symm)
  obtain ⟨j, -, hlt⟩ := h.inv.top i (by rw [fl0]; exact hg)
  have h1 := (h.side i hi).1
  have h2 := h.low j
  have := hr i j
  linarith

/-- **When the robots are on one row, nobody has a move left.** -/
theorem row_idle (h : Pre S p g) (hr : ∀ a b, p a 1 = p b 1) (i : Fin n) : g i = p i := by
  have h0 : g i 0 = p i 0 := by
    by_contra hne
    exact h.not_row hne hr
  refine Columns.plane_ext h0 (le_antisymm ?_ (h.up i))
  obtain ⟨k, hk⟩ := h.cap i
  have := h.low k
  linarith [hr i k]

/-- **The places are never a frame**, if two robots share an abscissa at the start: not on their bases, and not
with leaders off their bases either.  With two starting columns a robot that left its column is at most a fifth
of the way to the next one; with one starting column the lowest robot is five times as far as all others. -/
theorem not_frame (h : Pre S p g) (hn : 5 ≤ n) (hS : Function.Injective S) (hs : SharedIn S) (α c : ℝ) :
    ¬ IsFrame n α c (Finset.univ.image p) := by
  intro hF
  have hα := hF.1
  obtain ⟨i0, j0, hij, hX⟩ := hs
  obtain ⟨k, hk, hpk, -⟩ := h.exists_top i0
  obtain ⟨i, hik, hi⟩ : ∃ i, i ≠ k ∧ S i 0 = S i0 0 := by
    by_cases e : i0 = k
    · exact ⟨j0, fun e' => hij (e.trans e'.symm), hX.symm⟩
    · exact ⟨i0, e, rfl⟩
  generalize S i0 0 = X at hk hpk hi
  by_cases hall : ∀ j, S j 0 = X
  · -- one starting column
    obtain ⟨a, -, ha⟩ := Finset.univ.exists_min_image (fun j => S j 1) ⟨i, Finset.mem_univ i⟩
    have ha' : ∀ b, b ≠ a → S a 1 < S b 1 := fun b hb =>
      lt_of_le_of_ne (ha b (Finset.mem_univ b)) fun e =>
        hb (hS (Columns.plane_ext ((hall b).trans (hall a).symm) e.symm))
    have h5 : ∀ b, b ≠ a → 5 * |p b 0 - X| ≤ |p a 0 - X| := by
      intro b hb
      have hl := h.le b
      rw [hall b] at hl
      by_cases hg : g b 0 = X
      · rw [hg, sub_self, abs_zero] at hl
        linarith [abs_nonneg (p a 0 - X)]
      · have := h.fifth a b ((hall a).trans (hall b).symm) (ha' b hb) (by rw [hall b]; exact hg)
        rw [hall b] at this
        linarith
    obtain ⟨b, hb⟩ : ∃ b, b ≠ a := by
      by_cases e : i = a
      · exact ⟨k, fun e' => hik (e.trans e'.symm)⟩
      · exact ⟨i, e⟩
    obtain ⟨a', b, rfl, hb, hd⟩ := frame_close hn hF (fun j => j = a) rfl hb
    have h1 := h5 b hb
    have h2 : |p a' 0 - X| ≤ |p a' 0 - p b 0| + |p b 0 - X| := abs_sub_le _ _ _
    obtain ⟨d, hda, hdk⟩ : ∃ d, d ≠ a' ∧ d ≠ k := by
      have : ({a', k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt Finset.card_le_two (by omega)
      obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card this
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact ⟨d, hd.1, hd.2⟩
    have h3 := h5 d hda
    have h4 := frame_far hn hF hdk
    rw [hpk] at h4
    linarith
  · -- at least two starting columns
    push Not at hall
    obtain ⟨j, hj⟩ := hall
    obtain ⟨a, b, ha, hb, hd⟩ := frame_close hn hF (fun j => S j 0 = X) hi hj
    have fifth : ∀ u v, S v 0 ≠ S u 0 → 5 * |p u 0 - S u 0| ≤ |S v 0 - S u 0| := fun u v huv => by
      have h1 := h.inv.inter u v huv
      rw [fl0] at h1
      linarith [h.le u]
    have h1 := fifth a b (by rw [ha]; exact hb)
    have h2 := fifth b a (by rw [ha]; exact Ne.symm hb)
    have h3 := fifth i b (by rw [hi]; exact hb)
    rw [ha] at h1 h2
    rw [hi] at h3
    rw [abs_sub_comm X] at h2
    have h4 := frame_far hn hF hik
    rw [hpk] at h4
    have h5 : |S b 0 - X| ≤ |p b 0 - S b 0| + |p a 0 - p b 0| + |p a 0 - X| := by
      have e1 := abs_sub_le (S b 0) (p b 0) X
      have e2 := abs_sub_le (p b 0) (p a 0) X
      rw [abs_sub_comm (S b 0) (p b 0)] at e1
      rw [abs_sub_comm (p b 0) (p a 0)] at e2
      linarith
    obtain ⟨k', hk', hpk', -⟩ := h.exists_top b
    have hak : a ≠ k := by
      intro e
      have : |p a 0 - X| = 0 := by rw [e, hpk, sub_self, abs_zero]
      linarith
    have hbk : b ≠ k' := by
      intro e
      have : |p b 0 - S b 0| = 0 := by rw [← hpk', ← e, sub_self, abs_zero]
      linarith
    have hne : ∀ {u v}, S u 0 = X → S v 0 = S b 0 → u ≠ v := by
      rintro u v hu hv rfl
      exact hb (hv.symm.trans hu)
    rcases frame_half_pairs hn hF hak hbk (by rw [hpk]; linarith) (by rw [hpk']; linarith) with e | e | e | e
    · exact hne ha rfl e
    · exact hne ha hk' e
    · exact hne hk rfl e
    · exact hne hk hk' e

theorem seg {p g q : P} (hq : q ∈ segment ℝ p g) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ ∀ i, q i = p i + b * (g i - p i) := by
  obtain ⟨a, b, ha, hb, hab, hz⟩ := hq
  refine ⟨b, hb, by linarith, fun i => ?_⟩
  rw [← hz]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show a = 1 - b by linarith]; ring

/-- One robot advances towards its target. -/
theorem move (h : Pre S p g) (hS : Function.Injective S) {i : Fin n} {q : P}
    (hq : q ∈ segment ℝ (p i) (g i)) : Pre S (Function.update p i q) g := by
  obtain ⟨b, b0, b1, hb⟩ := seg hq
  have hq' : pt (q 0) (S i 1) ∈ segment ℝ (flatten S p i) (flatten S g i) := by
    refine ⟨1 - b, b, by linarith, b0, by ring, ?_⟩
    refine Columns.plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fl0, pt_zero]
      rw [hb 0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, fl1, pt_one]
      ring
  have hfl : flatten S (Function.update p i q) =
      Function.update (flatten S p) i (pt (q 0) (S i 1)) := by
    funext j
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; unfold flatten; rw [Function.update_self]
    · rw [Function.update_of_ne hj]; unfold flatten; rw [Function.update_of_ne hj]
  obtain ⟨hI, hle⟩ := h.inv.move hq'
  rw [fl0, pt_zero] at hle
  have at_i : ∀ F : P → Prop, F q → ∀ j, (j ≠ i → F (p j)) → F (Function.update p i q j) :=
    fun F h1 j h2 => Columns.update_ind F (fun _ => h1) h2
  refine ⟨by rw [hfl]; exact hI, fun j k hjk hlt hk => ?_, fun j hj => ?_, fun j => ?_, fun j => ?_,
    h.cap, fun hs j => ?_⟩
  · have := h.fifth j k hjk hlt hk
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, ← hjk]
      rw [← hjk] at this
      exact this.trans hle
    · rwa [Function.update_of_ne hj]
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj ⊢
      have hne : g j 0 ≠ p j 0 := fun e => hj (by rw [hb 0, e]; ring)
      obtain ⟨e1, e2⟩ := h.side j hne
      exact ⟨by rw [hb 1, e1, e2]; ring, e2⟩
    · rw [Function.update_of_ne hji] at hj ⊢
      exact h.side j hj
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hb 1]
      nlinarith [h.low j, h.up j]
    · rw [Function.update_of_ne hj]; exact h.low j
  · by_cases hj : j = i
    · subst hj
      rw [Function.update_self, hb 1]
      nlinarith [h.up j]
    · rw [Function.update_of_ne hj]; exact h.up j
  · -- robots that share an abscissa now shared it before
    obtain ⟨a, b', hab, he⟩ := hs
    have hh := hI.home hS hab (by rw [← hfl, fl0, fl0]; exact he)
    have hh' := hI.home hS hab.symm (by rw [← hfl, fl0, fl0]; exact he.symm)
    rw [← hfl, fl0] at hh hh'
    have back : ∀ u, Function.update p i q u 0 = S u 0 → p u 0 = S u 0 := by
      intro u hu
      by_cases hui : u = i
      · subst hui
        rw [Function.update_self] at hu
        rw [hu, sub_self, abs_zero] at hle
        exact sub_eq_zero.1 (abs_nonpos_iff.1 hle)
      · rwa [Function.update_of_ne hui] at hu
    have old : SharedIn p := ⟨a, b', hab, by rw [back a hh.2, back b' hh'.2, hh.1]⟩
    have := h.shared old
    by_cases hj : j = i
    · subst hj
      obtain ⟨e1, e2⟩ := this j
      rw [Function.update_self]
      exact ⟨by rw [hb 1, e1, e2]; ring, e2⟩
    · rw [Function.update_of_ne hj]; exact this j

/-- A *Look* while two robots share an abscissa: rule A. -/
theorem look_spread (h : Pre S p g) (hS : Function.Injective S) (hs : SharedIn p) {i : Fin n} {z : P}
    (hl : Columns.LowAt p i) (z1 : z 1 = p i 1)
    (hz : ∀ j, p j 0 ≠ p i 0 → 5 * |z 0 - p i 0| ≤ |p j 0 - p i 0|) :
    Pre S p (Function.update g i z) := by
  have hsh := h.shared hs
  have ep : flatten S p = p := funext fun j => (eq_pt rfl (hsh j).1).symm
  have eg : flatten S g = g := funext fun j => (eq_pt rfl (hsh j).2).symm
  have hI := h.inv
  rw [ep, eg] at hI
  have hI' := hI.look hS hl z1 hz
  have hgh : ∀ j, Function.update g i z j 1 = S j 1 := hI'.hg
  have eg' : flatten S (Function.update g i z) = Function.update g i z :=
    funext fun j => (eq_pt rfl (hgh j)).symm
  refine ⟨by rw [ep, eg']; exact hI', fun j k hjk hlt hk => ?_, fun j _ => ⟨(hsh j).1, hgh j⟩, h.low,
    fun j => by rw [hgh j, (hsh j).1], fun j => ⟨j, (hgh j).le⟩, fun _ j => ⟨(hsh j).1, hgh j⟩⟩
  by_cases hki : k = i
  · subst hki
    rw [Function.update_self]
    obtain ⟨⟨a, hak, ha0⟩, hlow⟩ := hl
    have hk0 : p k 0 = S k 0 := (hI.home hS (Ne.symm hak) ha0.symm).2
    have hjk' : j ≠ k := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
    have hne : p j 0 ≠ p k 0 := fun e => by
      have := hlow j hjk' e
      rw [(hsh j).1, (hsh k).1] at this
      exact absurd this hlt.not_gt
    have := hz j hne
    rwa [hk0] at this
  · rw [Function.update_of_ne hki] at hk ⊢
    exact h.fifth j k hjk hlt hk

/-- A *Look* with distinct abscissae and no frame or row: straight up, not above the highest robot. -/
theorem look_rise (h : Pre S p g) (hs : ¬ SharedIn p) {i : Fin n} {z : P} (hi : g i = p i)
    (z0 : z 0 = p i 0) (z1 : p i 1 ≤ z 1) (hz : ∃ j, z 1 ≤ p j 1) :
    Pre S p (Function.update g i z) := by
  have eg : flatten S (Function.update g i z) = flatten S g := by
    funext j
    unfold flatten
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, z0, hi]
    · rw [Function.update_of_ne hj]
  have e0 : ∀ j, Function.update g i z j 0 = g j 0 := fun j => by
    have := congrFun eg j
    simpa [flatten] using congrArg (fun q : P => q 0) this
  refine ⟨by rw [eg]; exact h.inv, fun j k hjk hlt hk => ?_, fun j hj => ?_, h.low, fun j => ?_,
    fun j => ?_, fun h' => absurd h' hs⟩
  · rw [e0] at hk ⊢
    exact h.fifth j k hjk hlt hk
  · by_cases hji : j = i
    · subst hji; rw [Function.update_self] at hj; exact absurd z0 hj
    · rw [Function.update_of_ne hji] at hj ⊢; exact h.side j hj
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]; exact z1
    · rw [Function.update_of_ne hj]; exact h.up j
  · by_cases hj : j = i
    · subst hj; rw [Function.update_self]
      obtain ⟨a, ha⟩ := hz
      obtain ⟨k, hk⟩ := h.cap a
      exact ⟨k, ha.trans ((h.up a).trans hk)⟩
    · rw [Function.update_of_ne hj]; exact h.cap j

end Pre

/-! ## Before the first row: runs -/

section early

variable {n m : ℕ}

/-- **A *Look* with distinct abscissae, no row and no frame**: the robot goes straight up, not above the
highest robot. -/
theorem stopBy_rise {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {p : Fin n → P} {c : Fin n → Fin m} (hn : 5 ≤ n) (hc : ∀ i, ∃ j, j ≠ i ∧ c j = c i)
    (h2 : ∃ i j, c i ≠ c j) (hx : Function.Injective fun i => p i 0)
    (hrow : ¬ ∀ i j, p i 1 = p j 1) (hfr : ¬ ∃ α c, IsFrame n α c (Finset.univ.image p)) (i : Fin n) :
    stopBy program δ adv (fun j => (p j, c j)) i 0 = p i 0 ∧
      p i 1 ≤ stopBy program δ adv (fun j => (p j, c j)) i 1 ∧
      ∃ j, stopBy program δ adv (fun j => (p j, c j)) i 1 ≤ p j 1 := by
  set cfg : Fin n → P × Fin m := fun j => (p j, c j) with hcfg
  have hp : Function.Injective p := fun a b h => hx (congrArg (fun q : P => q 0) h)
  have hK : ¬ (pal (othersOf cfg i)).card ≤ 1 := by
    intro h
    rw [Finset.card_le_one] at h
    have hm : ∀ k, c k ∈ pal (othersOf cfg i) := by
      intro k
      unfold pal
      rw [Finset.mem_image]
      by_cases hk : k = i
      · obtain ⟨j, hj, hjc⟩ := hc i
        exact ⟨cfg j, Columns.mem_othersOf.2 ⟨j, hj, rfl⟩, by rw [hk]; exact hjc⟩
      · exact ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩
    obtain ⟨a, b, hab⟩ := h2
    exact hab (h _ (hm a) _ (hm b))
  have hpos : pos (p i) (othersOf cfg i) = Finset.univ.image p := by
    ext q
    unfold pos
    rw [Finset.mem_insert, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨q', hq', rfl⟩)
      · exact ⟨i, Finset.mem_univ _, rfl⟩
      · obtain ⟨k, -, rfl⟩ := Columns.mem_othersOf.1 hq'
        exact ⟨k, Finset.mem_univ _, rfl⟩
    · rintro ⟨k, -, rfl⟩
      by_cases hk : k = i
      · exact .inl (by rw [hk])
      · exact .inr ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩
  have hcard : (othersOf cfg i).card + 1 = n := by
    have h1 : (pos (p i) (othersOf cfg i)).card = (othersOf cfg i).card + 1 := by
      unfold pos
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
      · intro a ha b hb hab
        obtain ⟨u, -, rfl⟩ := Columns.mem_othersOf.1 (Finset.mem_coe.1 ha)
        obtain ⟨v, -, rfl⟩ := Columns.mem_othersOf.1 (Finset.mem_coe.1 hb)
        rw [hp hab]
      · rw [Finset.mem_image]
        rintro ⟨q, hq, h⟩
        obtain ⟨u, hu, rfl⟩ := Columns.mem_othersOf.1 hq
        exact hu (hp h)
    rw [← h1, hpos, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have hsh : ¬ Shared (p i) (othersOf cfg i) := by
    unfold Shared
    rw [hpos]
    rintro ⟨a, ha, b, hb, hab, h⟩
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hb
    exact hab (by rw [hx h])
  have hr : ¬ AllRow (p i) (othersOf cfg i) := by
    intro h
    have key : ∀ j, p j 1 = p i 1 := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · exact h (cfg j) (Columns.mem_othersOf.2 ⟨j, hj, rfl⟩)
    exact hrow fun a b => (key a).trans (key b).symm
  have hin : ¬ ∃ α c, InFrame ((othersOf cfg i).card + 1) α c (pos (p i) (othersOf cfg i)) := by
    rw [hcard, hpos]
    rintro ⟨α, c, h, -⟩
    exact hfr ⟨α, c, h⟩
  have key : ∀ (σ : ℝ) t, Step σ (p i) (othersOf cfg i) t ↔ Rise (p i) (othersOf cfg i) t := by
    intro σ t
    have h3 : ¬ (othersOf cfg i).card = 3 := by omega
    unfold Step
    simp only [Sel, hK, hsh, hr, h3, hin, false_and, not_false_eq_true, true_and, false_or]
  have hmv : NonRigidMove δ (p i) (worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i))
      (stopBy program δ adv cfg i) := by
    have h := colouredSystem_move_nonRigid (axesAt δ) n m rfl adv cfg i (program.dest m
      (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)))
    rw [program_look δ adv cfg i hF] at h
    exact h
  generalize stopBy program δ adv cfg i = z at hmv ⊢
  obtain ⟨D, hD, hu⟩ := rise_existsUnique (own := p i) (O := othersOf cfg i)
  have hw : worldDest ((adv.frames i).R 0 0) (p i) (othersOf cfg i) = D :=
    only_eq ((key _ _).2 hD) fun t' ht' => hu t' ((key _ _).1 ht')
  rw [hw] at hmv
  obtain ⟨b, b0, b1, hb⟩ := Pre.seg hmv.1
  obtain ⟨d0, ⟨q, hq, d1⟩, hle⟩ := hD
  have h1 := hle (p i) (Finset.mem_insert_self _ _)
  rw [hpos] at hq
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
  refine ⟨by rw [hb 0, d0]; ring, by rw [hb 1]; nlinarith, j, ?_⟩
  rw [← d1, hb 1]; nlinarith

variable {δ : ℝ} {w : SepWorld}

/-- The target of robot `i` at time `t`, for the second revision. -/
def aimAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) (i : Fin w.1.n) : P :=
  aimBy program (r.state t) i

/-- All robots are on one row at time `t`. -/
def RowAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop :=
  ∀ i j, r.posAt t i 1 = r.posAt t j 1

/-- The places at time `t` are a frame, whether the leaders are on their bases or not. -/
def FrameAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop :=
  ∃ α c, IsFrame w.1.n α c (Finset.univ.image (r.posAt t))

/-- The invariant at time `t`. -/
def PreAt (r : SepERun (axesAt δ) program w.1 w.junk) (t : ℕ) : Prop :=
  Pre w.1.start (r.posAt t) (aimAt r t) ∧ Columns.Coloured w.1.col (r.state t)

variable {r : SepERun (axesAt δ) program w.1 w.junk}

theorem preAt_zero (hr : EAdmitted (axesAt δ) w.1 r) : PreAt r 0 := by
  have hp : r.posAt 0 = w.1.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hr.1]; rfl
  have hg : aimAt r 0 = w.1.start := by rw [← hp]; rfl
  refine ⟨?_, fun i => ?_⟩
  · rw [hp, hg]; exact Pre.start _
  · show (r.c₀ i).1.2 = _ ∧ (r.c₀ i).2 = _
    rw [hr.1]; exact ⟨rfl, rfl⟩

/-- **One event before the first row** keeps the invariant. -/
theorem preAt_succ (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (h : PreAt r t)
    (hno : (Function.Injective fun i => r.posAt t i 0) → ¬ RowAt r t ∧ ¬ FrameAt r t) :
    PreAt r (t + 1) := by
  obtain ⟨hc, hcase⟩ := run_casesBy program w.junk (r.state t) h.2 (r.adv t) (r.ev t)
    (r.state (t + 1)) rfl
  change (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
      r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
    (∃ i, (r.state t).phase i = .idle ∧ r.posAt (t + 1) = r.posAt t ∧
      aimAt r (t + 1) = Function.update (aimAt r t) i
        (stopBy program δ (r.adv t) (r.state t).seen i)) at hcase
  refine ⟨?_, hc⟩
  rcases hcase with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, hph, hp, hg⟩
  · rw [hp, hg]; exact h.1
  · rw [hp, hg]; exact h.1.move w.2.2.1 hq
  have hidle : aimAt r t i = r.posAt t i := by
    show aimBy program (r.state t) i = _
    unfold aimBy; rw [hph]; rfl
  have e : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (h.2 j).1
  have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
  rw [hp, hg, e]
  by_cases hs : SharedIn (r.posAt t)
  · have hI := h.1.shared hs
    have hinj : Function.Injective (r.posAt t) := by
      have ep : flatten w.1.start (r.posAt t) = r.posAt t :=
        funext fun j => (eq_pt rfl (hI j).1).symm
      have := h.1.inv.injective w.2.2.1
      rwa [ep] at this
    have es : stopBy program δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i =
        Columns.stopOf δ (r.adv t) (fun j => (r.posAt t j, w.1.col j)) i :=
      congrArg ((colouredSystem (axesAt δ) w.1.n w.1.m).move (r.adv t) _ i)
        (dest_same hF (cfg := fun j => (r.posAt t j, w.1.col j)) hinj hs i)
    rw [es]
    rcases Columns.stopOf_spread hδ hF w.2.2.2 h2 hinj hs i with ⟨e', -⟩ | ⟨hl, e1, -, e5⟩
    · rw [e', ← hidle, Function.update_eq_self]; exact h.1
    · exact h.1.look_spread w.2.2.1 hs hl e1 e5
  · have hx : Function.Injective fun i => r.posAt t i 0 := by
      intro a b hab
      by_contra hne
      exact hs ⟨a, b, hne, hab⟩
    obtain ⟨n1, n2⟩ := hno hx
    obtain ⟨z0, z1, hz⟩ := stopBy_rise hF hn w.2.2.2 h2 hx n1 n2 i
    exact h.1.look_rise hs hidle z0 z1 hz

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
  (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hs : SharedIn w.1.start)

include hδ hr hn h2 hs

/-- The invariant holds up to the first row. -/
theorem preAt_until {t : ℕ}
    (hno : ∀ s < t, (Function.Injective fun i => r.posAt s i 0) → ¬ RowAt r s) : PreAt r t := by
  induction t with
  | zero => exact preAt_zero hr
  | succ t ih =>
    have h := ih fun s hs' => hno s (by omega)
    exact preAt_succ hδ hr hn h2 h fun hx => ⟨hno t (by omega) hx, fun ⟨α, c, hF⟩ =>
      h.1.not_frame hn w.2.2.1 hs α c hF⟩

/-- **No frame before the first row** (the coordinator's first lemma, second half): if two robots share an
abscissa at the start, then up to and including the first moment at which the robots have distinct abscissae and
are on one row, the places are never a frame, leaders off their bases included; also with one starting column. -/
theorem no_frame_before_row {t : ℕ}
    (hno : ∀ s < t, (Function.Injective fun i => r.posAt s i 0) → ¬ RowAt r s) : ¬ FrameAt r t :=
  fun ⟨α, c, hF⟩ => (preAt_until hδ hr hn h2 hs hno).1.not_frame hn w.2.2.1 hs α c hF

/-- **While a sideways move of rule A is pending there is no row and no frame** (the coordinator's first
lemma), up to and including the first row. -/
theorem spread_pending {t : ℕ}
    (hno : ∀ s < t, (Function.Injective fun i => r.posAt s i 0) → ¬ RowAt r s) {i : Fin w.1.n}
    (hi : aimAt r t i 0 ≠ r.posAt t i 0) : ¬ RowAt r t ∧ ¬ FrameAt r t :=
  ⟨(preAt_until hδ hr hn h2 hs hno).1.not_row hi, no_frame_before_row hδ hr hn h2 hs hno⟩

/-- **No collision** up to and including the first row, if two robots share an abscissa at the start. -/
theorem no_collision_before_row {t : ℕ}
    (hno : ∀ s < t, (Function.Injective fun i => r.posAt s i 0) → ¬ RowAt r s) :
    Function.Injective (r.posAt t) :=
  (preAt_until hδ hr hn h2 hs hno).1.injective w.2.2.1

/-- **On the first row nobody has a move left.** -/
theorem first_row_idle {t : ℕ}
    (hno : ∀ s < t, (Function.Injective fun i => r.posAt s i 0) → ¬ RowAt r s) (hrow : RowAt r t)
    (i : Fin w.1.n) : aimAt r t i = r.posAt t i :=
  (preAt_until hδ hr hn h2 hs hno).1.row_idle hrow i

end early

/-! ## The three Props with the target of the second revision: STATED ONLY

Word for word `P2_high`, `P2_break` and `P2_row`, with `aimAt` (the target for `program`) in the place of
`Columns.aimOf` (the target for `Async/Program.lean`).  The coordinator approved them as the statements (24 Dec 2026).  `P2_row_aim` is
false (`Async/SkewRowRefuted.lean`); the other two are not decided. -/

/-- `P2_high` with the target of the second revision, STATED ONLY. -/
def P2_high_aim : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) → ∀ α c,
  InFrame w.1.n α c (Finset.univ.image (r.posAt t)) → ∀ l b, Base w.1.n b →
  Wide ((r.posAt t l 0 - c) / α) b → |(r.posAt t l 0 - c) / α - b| = 1 / 2 →
  (∀ i, Inner w.1.n ((r.posAt t i 0 - c) / α) → r.posAt t i 1 + α / 2 ≤ r.posAt t l 1) →
  ∀ i, Inner w.1.n ((r.posAt t i 0 - c) / α) →
    aimAt r t i 1 + α / 2 ≤ r.posAt t l 1

/-- `P2_break` with the target of the second revision, STATED ONLY. -/
def P2_break_aim : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) →
  (¬ ∀ i j, r.posAt t i 1 = r.posAt t j 1) → ∀ α c,
  IsFrame w.1.n α c (Finset.univ.image (r.posAt t)) →
  Broken w.1.n α c (Finset.univ.image (r.posAt t)) →
  ∀ l, (∀ j, r.posAt t j 1 ≤ r.posAt t l 1) →
    aimAt r t l = r.posAt t l ∧
      ∀ i, aimAt r t i 0 = r.posAt t i 0 ∧
        aimAt r t i 1 ≤ r.posAt t l 1

/-- `P2_row` with the target of the second revision, STATED ONLY. -/
def P2_row_aim : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → 5 ≤ w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ t, Function.Injective (fun i => r.posAt t i 0) →
  (∀ i j, r.posAt t i 1 = r.posAt t j 1) →
  (¬ ∃ α c, Equi w.1.n α c (Finset.univ.image (r.posAt t))) →
  ∀ i p p', (∀ j, r.posAt t p 0 ≤ r.posAt t j 0 ∧ r.posAt t j 0 ≤ r.posAt t p' 0) →
  ∀ z, IsSpot (Finset.univ.image (r.posAt t)) (r.posAt t i) (r.posAt t p) (r.posAt t p') z →
    aimAt r t i 1 = r.posAt t i 1 ∧
      aimAt r t i 0 ∈ Set.uIcc (r.posAt t i 0) z

end

end MobilityMatters.Survey.Separation.Async.Revised.Two
