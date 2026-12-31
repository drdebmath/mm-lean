module

public import MobilityMatters.Survey.MutualVisibility.Models.LightsAsyncTime
public import MobilityMatters.Survey.MutualVisibility.Shared.GenericTargets
public import MobilityMatters.Assemble.Plane.EventCycles

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid: our own 15-colour program with a constant number of epochs

Hub task #1845 (design; prerequisite of #1733).  The row [Sharma2017Logarithmic] Theorem 1.1 p. 2
allows 25 colours and O(log N) epochs.  **This is our own program, not the printed one**: the
source omits its synchronization rules (p. 517) and the rules of Stages 1.3 and 1.5.2
(pp. 519-520), and the printed move of Stage 1.4 makes two robots collide (`Program.lean`).
**NOT COMPUTABLE**: the target function is that of `Shared/GenericTargets.lean` (#7005), chosen
with the axiom of choice; the model sets no computability condition on a program.

## The program (`next`, `rule`, `prog`, `algo`)

All seen robots on one line: `Z` that sees one robot turns `E`; `Z` between two robots, one of them
`E`, turns `L` and leaves the line on the perpendicular; all others stay.  Two robots stay `E`.

Otherwise (levels by `rank`): `Z`, `E`, `L` turn `S1`; `S1`, `S2` go one level up when all robots
seen have reached their level; `S3` then turns `C1` (a corner of its view) or `N1`; `C1`, `N1` go to
`C2`, `N2` in the same way; `C2` turns `CM` and makes one move shorter than a hundredth of a
clearance, off its lines of sight; `CM` turns `C3`; `N2` turns `N3` when it sees no unfinished
corner; `C3` turns `C4` when it sees only `C3`, `C4`, `N3`, `NF`; `N3` that sees a `C4` turns `NF`
and goes to its target.  `C4` and `NF` stay for ever.

## Why it should work (the plan of the open statements)

* (I1) Only the two robots next to an end leave the line, each once.  While one of these moves is
  pending no robot can classify itself.
* (I2) So the classes are read in one configuration at rest; two levels reach every robot, since
  two robots that do not see each other both see a third one.
* (I3) A move below a hundredth of a clearance keeps the orientation of every triple.
* (I4) Two corners can hide from each other behind a robot `m` that is not a corner, so `C3` alone
  certifies nothing.  The robot next to an unfinished corner always sees it and is not `N3`.
* (I5) After the first `C4` all waiting robots read the same anchors.

| source | Lean name | status |
|---|---|---|
| our own program | `next`, `rule`, `prog`, `algo` | DEFINED |
| 15 colours, at most 25 | `prog_c` | PROVED |
| the colours read nothing a frame changes, reflections included | `next_img` | PROVED |
| the rule is permitted in global coordinates, on every view | `rule_allowed` | PROVED |
| every move of the rule exists | `lineTo_exists`, `nudge_exists` | PROVED |
| an admitted event run is an abstract run, with the same epochs | `isRun_abs`, `epoch_abs`, `epochs_exist` | PROVED |
| anchors and targets in general position see each other | `sees_of_targets` | PROVED |
| (I1) to (I5) | `ClassStmt`, `SplitStmt`, `OrientStmt`, `CertStmt`, `SightStmt`, `TargetStmt` | PROVED in Correct.lean (`classStmt`, `split`, `orient`, `certStmt`, `sight`, `target`, accepted with #1733) |
| no collision; the number of epochs | `SafeStmt`, `SettleStmt` | PROVED in Correct.lean (`safe`, `settle`, accepted with #1733) |
| progress | `progress_of` | PROVED (CONDITIONAL: `SafeStmt`, `ClassStmt`, `TargetStmt`, `SettleStmt`) |
| [Sharma2017Logarithmic] Theorem 1.1 at the model, the statement of #1733 | `solver_of_stmts` | PROVED (CONDITIONAL: `SafeStmt`, `ProgressStmt`) |

No survey row is booked here.  `SplitStmt`, `OrientStmt`, `CertStmt` and `SightStmt` are steps
towards `TargetStmt` and `SafeStmt`; the assembly does not use them.

Tests, not a proof: an executable copy with random near targets in place of `τ` was run with exact
rationals, event by event, with stale Looks, stops on alignments and planted corner targets.  The
contract for #1845 (contract v2, 29 Dec 2026) reports 15 starts of 2 to 11 robots, with no safety
failures, and runs cut by the 6000-event budget finishing within 60000 events.  An earlier version
of this paragraph claimed starts of 2 to 13 robots, all runs ended, and the statements (I1) to (I4)
and the sight of (I5) holding at every event.  No final log settling the two accounts is in the
library (the scripts are in `ownscratch/lane7/1845/`, outside the library), so both accounts are
stated here.  Without the step `N3` the certificate fails.  General position of `τ` cannot be
tested; it is `generic`.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Protocol

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Lights.Sharma2016Complete.ProtocolTwo

/-! ## Colours -/

/-- `start`: every robot at the beginning. -/
def Z : Fin 15 := 0
/-- An end of the line: it has seen exactly one robot. -/
def E : Fin 15 := 1
/-- A robot next to an end that leaves the line. -/
def L : Fin 15 := 2
/-- First level of the wait for pending line moves. -/
def S1 : Fin 15 := 3
/-- Second level of that wait. -/
def S2 : Fin 15 := 4
/-- Third level of that wait. -/
def S3 : Fin 15 := 5
/-- A corner, first level. -/
def C1 : Fin 15 := 6
/-- Not a corner, first level. -/
def N1 : Fin 15 := 7
/-- A corner, second level. -/
def C2 : Fin 15 := 8
/-- Not a corner, second level. -/
def N2 : Fin 15 := 9
/-- A corner making its one move. -/
def CM : Fin 15 := 10
/-- A corner that has moved: an anchor. -/
def C3 : Fin 15 := 11
/-- An anchor that certifies that all corners have moved. -/
def C4 : Fin 15 := 12
/-- Not a corner; it has seen no unfinished corner. -/
def N3 : Fin 15 := 13
/-- Not a corner; it goes to its target or stands there. -/
def NF : Fin 15 := 14

/-- The level of a colour in the waits. -/
def rank : Fin 15 → ℕ := ![0, 0, 0, 1, 2, 3, 4, 4, 5, 5, 6, 7, 7, 7, 7]

/-- The colours of corners. -/
def IsC (q : Fin 15) : Prop := q = C1 ∨ q = C2 ∨ q = CM ∨ q = C3 ∨ q = C4

/-- The colours shown only after the first corner has decided its move. -/
def Late (q : Fin 15) : Prop := q = CM ∨ q = C3 ∨ q = C4 ∨ q = NF

/-! ## Views -/

/-- A view with the fifteen colours, own robot included. -/
abbrev CView := Finset (P × Fin 15)

/-- The points of a view. -/
noncomputable def cpts (O : CView) : Finset P := O.image Prod.fst

/-- The colours as the target function reads them: anchor or not. -/
def fl (q : Fin 15) : Fin 5 := if q = C3 ∨ q = C4 then cTwo else cMid

/-- The view as the target function reads it. -/
noncomputable def flat (O : CView) : View := O.image (fun x => (x.1, fl x.2))

/-- A view in global coordinates. -/
noncomputable def imgC (F : Frame) (O : CView) : CView := O.image (fun x => (F.toGlobal x.1, x.2))

theorem pts_flat (O : CView) : pts (flat O) = cpts O := by
  unfold pts flat cpts
  rw [Finset.image_image]
  rfl

theorem cpts_img (F : Frame) (O : CView) : cpts (imgC F O) = imgP F (cpts O) := by
  unfold cpts imgC imgP
  rw [Finset.image_image, Finset.image_image]
  rfl

theorem flat_img (F : Frame) (O : CView) : flat (imgC F O) = imgV F (flat O) := by
  unfold flat imgC imgV
  rw [Finset.image_image, Finset.image_image]
  rfl

/-- Every colour seen has the property `K`. -/
def Only (K : Fin 15 → Prop) (O : CView) : Prop := ∀ x ∈ O, K x.2

/-- Some robot seen shows `q`. -/
def Shows (q : Fin 15) (O : CView) : Prop := ∃ x ∈ O, x.2 = q

theorem only_img (K : Fin 15 → Prop) (F : Frame) (O : CView) : Only K (imgC F O) ↔ Only K O := by
  unfold Only imgC
  exact Finset.forall_mem_image

theorem shows_img (q : Fin 15) (F : Frame) (O : CView) : Shows q (imgC F O) ↔ Shows q O := by
  unfold Shows imgC
  exact Finset.exists_mem_image

/-- The robot at `p` sees exactly one other point. -/
def Lone (p : P) (V : Finset P) : Prop := ∃ a ∈ V, a ≠ p ∧ ∀ b ∈ V, b = p ∨ b = a

/-- The robot at `p` is strictly between two seen points. -/
def Mid (p : P) (V : Finset P) : Prop := ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ p ∈ openSegment ℝ a b

theorem lone_img (F : Frame) (p : P) (V : Finset P) :
    Lone (F.toGlobal p) (imgP F V) ↔ Lone p V := by
  unfold Lone
  rw [exists_imgP]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [forall_imgP, (toGlobal_injective F).ne_iff]
  simp only [(toGlobal_injective F).eq_iff]

theorem mid_img (F : Frame) (p : P) (V : Finset P) :
    Mid (F.toGlobal p) (imgP F V) ↔ Mid p V := by
  unfold Mid
  rw [exists_imgP]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [exists_imgP]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  rw [(toGlobal_injective F).ne_iff]
  exact and_congr_right fun _ => ⟨openSegment_toLocal F, openSegment_toGlobal F⟩

/-- `x` is a target of a **corner** at `p`: off the lines of sight and nearer than a hundredth of a
clearance. -/
def Nudge (p : P) (V : Finset P) (x : P) : Prop :=
  OffLines p V x ∧ ∃ t, Small p V t ∧ 100 * ‖x - p‖ < t

theorem nudge_img (F : Frame) (p : P) (V : Finset P) (x : P) (h : Nudge p V x) :
    Nudge (F.toGlobal p) (imgP F V) (F.toGlobal x) := by
  obtain ⟨h1, t, ht, hx⟩ := h
  refine ⟨offLines_img F p V x h1, _, small_img F p V t ht, ?_⟩
  rw [toGlobal_norm]
  calc 100 * (F.scale⁻¹ * ‖x - p‖) = F.scale⁻¹ * (100 * ‖x - p‖) := by ring
    _ < _ := mul_lt_mul_of_pos_left hx (inv_pos.2 F.scale_pos)

/-- A corner's target is near. -/
theorem nudge_near {p : P} {V : Finset P} {x : P} (h : Nudge p V x) : Near p V x := by
  obtain ⟨h1, t, ht, hx⟩ := h
  exact ⟨h1, t, ht, by linarith [norm_nonneg (x - p)]⟩

/-! ## Every move of the rule exists -/

/-- A finite set of lines through `p` misses a point as near to `p` as one likes: among the
points `p + s (1, m)` with small `s`, a direction off all of them. -/
theorem exists_offLines (p : P) (V : Finset P) {t : ℝ} (ht : 0 < t) :
    ∃ x, OffLines p V x ∧ ‖x - p‖ < t := by
  classical
  -- a slope `m` with `(1, m)` parallel to no `a - p`
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset
    (V.image fun a => (a - p) 1 / (a - p) 0)
  set u : P := WithLp.toLp 2 ![1, m] with hu
  have hu0 : 0 < ‖u‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg (fun v : P => v 0) h
    simp [hu] at this
  have hcr : ∀ a ∈ V, a ≠ p → cross u (a - p) ≠ 0 := by
    intro a ha hap h
    have e : (a - p) 1 = m * (a - p) 0 := by
      simp only [cross, hu, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    by_cases h0 : (a - p) 0 = 0
    · apply hap
      rw [h0, mul_zero] at e
      rw [← sub_eq_zero]
      ext n
      fin_cases n
      · exact h0
      · exact e
    · exact hm (Finset.mem_image.2 ⟨a, ha, by rw [e]; field_simp⟩)
  refine ⟨p + (t / (2 * ‖u‖)) • u, fun a ha hap => ?_, ?_⟩
  · rw [add_sub_cancel_left]
    have := cross_smul (t / (2 * ‖u‖)) 1 u (a - p)
    rw [one_smul] at this
    rw [this]
    exact mul_ne_zero (by positivity) (hcr a ha hap)
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : t / (2 * ‖u‖) * ‖u‖ = t / 2 := by field_simp
    rw [this]
    linarith

/-- **A corner always has a target.** -/
theorem nudge_exists (p : P) (V : Finset P) : ∃ x, Nudge p V x := by
  obtain ⟨t, ht⟩ := exists_small p V
  obtain ⟨x, h1, h2⟩ := exists_offLines p V (t := t / 100) (by linarith [ht.1])
  exact ⟨x, h1, t, ht, by linarith⟩

/-- **A robot between two others can always leave the line.** -/
theorem lineTo_exists {p : P} {V : Finset P} (h : Mid p V) : ∃ x, LineTo p V x := by
  obtain ⟨a, ha, b, hb, hab, hp⟩ := h
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  refine ⟨p + WithLp.toLp 2 ![-(b - a) 1, (b - a) 0], a, ha, b, hb, hab, hp, ?_, ?_⟩
  · intro h
    apply hd
    have h' : (WithLp.toLp 2 ![-(b - a) 1, (b - a) 0] : P) = 0 := by simpa using h
    have h0 := congrArg (fun v : P => v 0) h'
    have h1 := congrArg (fun v : P => v 1) h'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
    ext n
    fin_cases n
    · exact h1
    · exact neg_eq_zero.1 h0
  · rw [add_sub_cancel_left]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    ring

/-! ## The rule -/

open Classical in
/-- **The next colour** of a robot at `p` that shows `q` and sees `O` (own robot included). -/
noncomputable def next (p : P) (q : Fin 15) (O : CView) : Fin 15 :=
  match q with
  | 0 => -- `Z`
    if Planar p (cpts O) then S1 else if Lone p (cpts O) then E
    else if Mid p (cpts O) ∧ Shows E O then L else Z
  | 1 => if Planar p (cpts O) then S1 else E
  | 2 => S1
  | 3 => if Planar p (cpts O) ∧ Only (fun r => 1 ≤ rank r) O then S2 else S1
  | 4 => if Planar p (cpts O) ∧ Only (fun r => 2 ≤ rank r) O then S3 else S2
  | 5 => -- `S3`: the class
    if Planar p (cpts O) ∧ Only (fun r => 3 ≤ rank r) O then
      if IsCorner p (cpts O) then C1 else N1
    else S3
  | 6 => if Planar p (cpts O) ∧ Only (fun r => 4 ≤ rank r) O then C2 else C1
  | 7 => if Planar p (cpts O) ∧ Only (fun r => 4 ≤ rank r) O then N2 else N1
  | 8 => if Planar p (cpts O) ∧ Only (fun r => 5 ≤ rank r) O then CM else C2
  | 9 => -- `N2`: no unfinished corner in sight
    if Planar p (cpts O) ∧
      Only (fun r => r = N1 ∨ r = N2 ∨ r = N3 ∨ r = NF ∨ r = C3 ∨ r = C4) O then N3 else N2
  | 10 => C3
  | 11 => -- `C3`: the certificate
    if Planar p (cpts O) ∧ Only (fun r => r = C3 ∨ r = C4 ∨ r = N3 ∨ r = NF) O then C4 else C3
  | 12 => C4
  | 13 => if Planar p (cpts O) ∧ Shows C4 O then NF else N3
  | 14 => NF

open Classical in
/-- **The rule**: the next colour and the destination, for the target function `τ`.  A robot moves
only when it turns `L`, `CM` or `NF`. -/
noncomputable def rule (τ : Targets) (p : P) (q : Fin 15) (O : CView) : Fin 15 × P :=
  (next p q O,
    if next p q O = L then if h : ∃ x, LineTo p (cpts O) x then h.choose else p
    else if next p q O = CM then if h : ∃ x, Nudge p (cpts O) x then h.choose else p
    else if next p q O = NF ∧ q ≠ NF then τ (flat O) p
    else p)

/-- **What the rule permits**, in global coordinates.  Only the clause of `NF` mentions a frame:
the target is the value of `τ` on the view in the frame the adversary gave. -/
structure Allowed (τ : Targets) (p : P) (q : Fin 15) (O : CView) (out : Fin 15 × P) : Prop where
  /-- the colour does not depend on the frame -/
  colour : out.1 = next p q O
  /-- a robot that turns `L` leaves the line -/
  line : out.1 = L → LineTo p (cpts O) out.2
  /-- a robot that turns `CM` makes a small move off its lines of sight -/
  corner : out.1 = CM → Nudge p (cpts O) out.2
  /-- a robot that turns `NF` goes to its target, which is near -/
  target : out.1 = NF → q ≠ NF → Near p (cpts O) out.2 ∧
    ∃ (F : Frame) (O' : View) (p' : P), imgV F O' = flat O ∧ F.toGlobal p' = p ∧
      out.2 = F.toGlobal (τ O' p')
  /-- every other robot stays -/
  stay : out.1 ≠ L → out.1 ≠ CM → (out.1 = NF → q = NF) → out.2 = p

/-- **The next colour reads nothing a frame can change** (reflections included): no chirality, no
common axis, no common unit. -/
theorem next_img (F : Frame) (p : P) (q : Fin 15) (O : CView) :
    next (F.toGlobal p) q (imgC F O) = next p q O := by
  have eP : Planar (F.toGlobal p) (cpts (imgC F O)) = Planar p (cpts O) := by
    rw [cpts_img]; exact propext (planar_img F p _)
  have eC : IsCorner (F.toGlobal p) (cpts (imgC F O)) = IsCorner p (cpts O) := by
    rw [cpts_img]; exact propext (corner_img F p _)
  have eL : Lone (F.toGlobal p) (cpts (imgC F O)) = Lone p (cpts O) := by
    rw [cpts_img]; exact propext (lone_img F p _)
  have eM : Mid (F.toGlobal p) (cpts (imgC F O)) = Mid p (cpts O) := by
    rw [cpts_img]; exact propext (mid_img F p _)
  have eO : ∀ K, Only K (imgC F O) = Only K O := fun K => propext (only_img K F O)
  have eS : ∀ c, Shows c (imgC F O) = Shows c O := fun c => propext (shows_img c F O)
  fin_cases q <;> dsimp only [next] <;> (try rw [eP]) <;> (try rw [eC]) <;> (try rw [eL]) <;>
    (try rw [eM]) <;> (try rw [eO]) <;> (try rw [eS])

/-- A robot turns `L` only when it stands between two others. -/
theorem next_line {p : P} {q : Fin 15} {O : CView} (h : next p q O = L) : Mid p (cpts O) := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | (rename_i h; exact fun _ => h.1)

/-- A robot that turns `NF` has a planar view and showed `N3`. -/
theorem next_target {p : P} {q : Fin 15} {O : CView} (h : next p q O = NF) (hq : q ≠ NF) :
    q = N3 ∧ Planar p (cpts O) ∧ Shows C4 O := by
  revert h
  fin_cases q <;> dsimp only [next] <;> (try split_ifs) <;>
    first | (intro h; exact absurd h (by decide)) | exact absurd rfl hq |
      (rename_i h; exact fun _ => ⟨rfl, h.1, h.2⟩)

/-- **The rule in a frame is permitted in global coordinates**, on every view. -/
theorem rule_allowed {τ : Targets} (hτ : Good τ) (F : Frame) (p : P) (q : Fin 15) (O : CView) :
    Allowed τ (F.toGlobal p) q (imgC F O) ((rule τ p q O).1, F.toGlobal (rule τ p q O).2) := by
  classical
  refine ⟨?_, fun h => ?_, fun h => ?_, fun h hq => ?_, fun h1 h2 h3 => ?_⟩
  · rw [next_img]; rfl
  · have h' : next p q O = L := h
    have hx := lineTo_exists (next_line h')
    rw [cpts_img, lineTo_img]
    simp only [rule, ite_eq_left h', dite_eq_left hx]
    exact hx.choose_spec
  · have h' : next p q O = CM := h
    have hx := nudge_exists p (cpts O)
    have hL : next p q O ≠ L := by rw [h']; decide
    rw [cpts_img]
    apply nudge_img
    simp only [rule, ite_eq_right hL, ite_eq_left h', dite_eq_left hx]
    exact hx.choose_spec
  · have h' : next p q O = NF := h
    have hL : next p q O ≠ L := by rw [h']; decide
    have hC : next p q O ≠ CM := by rw [h']; decide
    have e : (rule τ p q O).2 = τ (flat O) p := by
      simp only [rule, ite_eq_right hL, ite_eq_right hC, ite_eq_left (And.intro h' hq)]
    have hP := (next_target h' hq).2.1
    refine ⟨?_, F, flat O, p, (flat_img F O).symm, rfl, by rw [e]⟩
    rw [cpts_img, e, ← pts_flat]
    exact near_img F p _ _ (hτ.1 (flat O) p (by rwa [pts_flat]))
  · have h1' : next p q O ≠ L := h1
    have h2' : next p q O ≠ CM := h2
    have h3' : ¬ (next p q O = NF ∧ q ≠ NF) := fun h => h.2 (h3 h.1)
    simp only [rule, ite_eq_right h1', ite_eq_right h2', ite_eq_right h3']

/-! ## The program -/

/-- **The program** for the target function `τ`: fifteen colours, `Z` at the start, no halt. -/
noncomputable def prog (τ : Targets) : PlaneUniformProgram axes_lights_async_time where
  c := 15
  init := fun _ => false
  initLight := Z
  compute := fun _ v => (fun _ => false, rule τ v.own (v.ownLight.getD Z) v.othersLights)

/-- The program as an algorithm of the generated model: deterministic, one program for every robot
and every team. -/
noncomputable def algo (τ : Targets) : model_lights_async_time.Algo :=
  ⟨prog τ, Compose.Parts.uniform_admissible parts_lights_async_time
    axes_lights_async_time goal_lights_async_time rfl (prog τ)⟩

/-- **Fifteen colours**, within the bound 25 of the row. -/
theorem prog_c (τ : Targets) : (prog τ).c = 15 ∧ (prog τ).c ≤ 25 := by
  have h : (prog τ).c = 15 := rfl
  exact ⟨h, by omega⟩

/-! ## The abstract runs -/

/-- The phase of a robot: idle, holding the outcome of its *Look*, or moving to a target. -/
inductive Ph where
  /-- between two cycles -/
  | idle : Ph
  /-- after its *Look*, before its *Compute* -/
  | decided (out : Fin 15 × P) : Ph
  /-- after its *Compute*, on the way to `y` -/
  | moving (y : P) : Ph

/-- The global state: positions, lights, phases. -/
structure GS (k : ℕ) where
  /-- the positions -/
  pos : Fin k → P
  /-- the lights -/
  lt : Fin k → Fin 15
  /-- the phases -/
  ph : Fin k → Ph

open Classical in
/-- What robot `i` sees in global coordinates (own robot included). -/
noncomputable def view {k : ℕ} (c : Config k) (l : Fin k → Fin 15) (i : Fin k) : CView :=
  (Finset.univ.filter (fun j => j = i ∨ SeesOpaque c i j)).image (fun j => (c j, l j))

/-- One event of the abstract run. -/
inductive GStep (τ : Targets) {k : ℕ} (g : GS k) : GS k → Prop
  /-- nothing happens -/
  | stay : GStep τ g g
  /-- a *Look*: the outcome is fixed on the present view -/
  | look (i : Fin k) (out : Fin 15 × P) (h : g.ph i = .idle)
      (ha : Allowed τ (g.pos i) (g.lt i) (view g.pos g.lt i) out) :
      GStep τ g ⟨g.pos, g.lt, Function.update g.ph i (.decided out)⟩
  /-- a *Compute*: the new light is shown -/
  | compute (i : Fin k) (out : Fin 15 × P) (h : g.ph i = .decided out) :
      GStep τ g ⟨g.pos, Function.update g.lt i out.1, Function.update g.ph i (.moving out.2)⟩
  /-- a part of a move -/
  | progress (i : Fin k) (y q : P) (h : g.ph i = .moving y) (hq : q ∈ segment ℝ (g.pos i) y) :
      GStep τ g ⟨Function.update g.pos i q, g.lt, g.ph⟩
  /-- the end of a move -/
  | arrive (i : Fin k) (y : P) (h : g.ph i = .moving y) :
      GStep τ g ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩

/-- **An abstract run** from the points `start`: all robots idle with light `Z`. -/
structure IsRun (τ : Targets) {k : ℕ} (start : Config k) (g : ℕ → GS k) : Prop where
  /-- the initial state -/
  init : g 0 = ⟨start, fun _ => Z, fun _ => .idle⟩
  /-- every step is an event -/
  step : ∀ t, GStep τ (g t) (g (t + 1))

/-- Every robot looks and then ends a cycle within the times `s, …, u - 1`. -/
def GEpoch {k : ℕ} (g : ℕ → GS k) (s u : ℕ) : Prop :=
  s ≤ u ∧ ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ b < u ∧
    ((g a).ph i = .idle ∧ ∃ out, (g (a + 1)).ph i = .decided out) ∧
    ((∃ y, (g b).ph i = .moving y) ∧ (g (b + 1)).ph i = .idle)

/-- The times `s, …, t - 1` contain `m` consecutive epochs. -/
def GEpochs {k : ℕ} (g : ℕ → GS k) : ℕ → ℕ → ℕ → Prop
  | 0, s, t => s ≤ t
  | m + 1, s, t => ∃ u, GEpoch g s u ∧ GEpochs g m u t

theorem GEpochs.later {k : ℕ} {g : ℕ → GS k} : ∀ {m s t t' : ℕ}, GEpochs g m s t → t ≤ t' →
    GEpochs g m s t'
  | 0, _, _, _, h, h' => Nat.le_trans h h'
  | _ + 1, _, _, _, ⟨u, hu, h⟩, h' => ⟨u, hu, GEpochs.later h h'⟩

/-! ## The engine bridge -/

section Bridge

variable {τ : Targets} {k : ℕ} {inst : PlaneInstance k}

/-- The event runs of the program run by `k` robots on the instance `inst`. -/
abbrev Run (τ : Targets) (k : ℕ) (inst : PlaneInstance k) :=
  PlaneEventRun axes_lights_async_time (((prog τ).run k).at inst.pattern)

/-- An event run is **admitted** on the instance `inst`: its initial configuration, any similarity
as frame at every *Look*, no fault, fairness. -/
def RunAdmitted (inst : PlaneInstance k) (r : Run τ k inst) (d : PlaneEventCrash r) : Prop :=
  parts_lights_async_time.eventAdmitted axes_lights_async_time
    (PlaneInstance.initialConf axes_lights_async_time (((prog τ).run k).at inst.pattern)
      rfl inst) r d

/-- The snapshot read in the frame `F`: the engine's view. -/
noncomputable def loc (F : Frame) (cf : Fin k → P × Fin 15) (i : Fin k) : CView :=
  Common.Multiplicity.observe .none ((F.toLocal (cf i).1, (cf i).2) ::ₘ
      sightColoredRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) F (fun j => (cf j).1) (fun j => (cf j).2) i)

theorem loc_image (F : Frame) (cf : Fin k → P × Fin 15) (i : Fin k) :
    imgC F (loc F cf i) = view (fun j => (cf j).1) (fun j => (cf j).2) i := by
  classical
  ext x
  unfold imgC loc view
  rw [Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ⟨i, by simp, by simp only [Frame.toGlobal_toLocal]⟩
    · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hy
      have hj' : j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
          (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i := hj
      simp only [sightRobots, Finset.mem_filter] at hj'
      exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr hj'.2⟩,
        by simp only [Frame.toGlobal_toLocal]⟩
  · rintro ⟨j, hj, rfl⟩
    refine ⟨(F.toLocal (cf j).1, (cf j).2), ?_, by simp only [Frame.toGlobal_toLocal]⟩
    rw [Common.Multiplicity.observe_none_mem, Multiset.mem_cons]
    by_cases hji : j = i
    · left; rw [hji]
    · right
      refine Multiset.mem_map.2 ⟨j, ?_, rfl⟩
      show j ∈ sightRobots MobilityMatters.Plane.Visibility.unlimited
        (fun c i j => SeesOpaque c i j) (fun j => (cf j).1) i
      simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hji, trivial⟩, (Finset.mem_filter.1 hj).2.resolve_left hji⟩

/-- The outcome of a *Look* with frame `F` and snapshot `cf`, in global coordinates. -/
noncomputable def outOf (τ : Targets) (F : Frame) (cf : Fin k → P × Fin 15) (i : Fin k) :
    Fin 15 × P :=
  ((rule τ (F.toLocal (cf i).1) (cf i).2 (loc F cf i)).1,
    F.toGlobal (rule τ (F.toLocal (cf i).1) (cf i).2 (loc F cf i)).2)

theorem outOf_allowed (hτ : Good τ) (F : Frame) (cf : Fin k → P × Fin 15) (i : Fin k) :
    Allowed τ (cf i).1 (cf i).2 (view (fun j => (cf j).1) (fun j => (cf j).2) i)
      (outOf τ F cf i) := by
  have h := rule_allowed hτ F (F.toLocal (cf i).1) (cf i).2 (loc F cf i)
  rw [Frame.toGlobal_toLocal, loc_image] at h
  exact h

/-- The abstract phase of robot `i` at time `t`. -/
noncomputable def absPh (r : Run τ k inst) (t : ℕ) (i : Fin k) : Ph :=
  match (r.state t).phase i with
  | .idle => .idle
  | .looked a cf => .decided (outOf τ ((show PlaneAdv k from a).frames i) cf i)
  | .moving y => .moving y

/-- The lights at time `t`. -/
noncomputable def ltAt (r : Run τ k inst) (t : ℕ) : Fin k → Fin 15 :=
  fun j => ((r.state t).conf j).1.2

/-- The abstract state at time `t`. -/
noncomputable def absS (r : Run τ k inst) (t : ℕ) : GS k := ⟨r.posAt t, ltAt r t, absPh r t⟩

theorem eq_upd {β : Type*} {f f' : Fin k → β} {i : Fin k} {v : β} (h1 : f' i = v)
    (h2 : ∀ j, j ≠ i → f' j = f j) : f' = Function.update f i v := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, h1]
  · rw [Function.update_of_ne hj, h2 j hj]

theorem absPh_congr {r : Run τ k inst} {t : ℕ} {i : Fin k}
    (hp : (r.state (t + 1)).phase i = (r.state t).phase i) : absPh r (t + 1) i = absPh r t i := by
  unfold absPh
  rw [hp]

/-- **Every event of a run is an abstract event.** -/
theorem abs_step (hτ : Good τ) (r : Run τ k inst) (t : ℕ) :
    GStep τ (absS r t) (absS r (t + 1)) := by
  have hst : r.state (t + 1) = (r.state t).run _ _ (r.adv t) (r.ev t) := rfl
  have hsame : r.state (t + 1) = r.state t → GStep τ (absS r t) (absS r (t + 1)) := by
    intro h1
    have : absS r (t + 1) = absS r t := by
      unfold absS PlaneEventRun.posAt Assemble.PlaneEvents.ERun.pos ltAt absPh
      rw [h1]
    rw [this]; exact .stay
  cases hev : r.ev t with
  | idle => exact hsame (by rw [hst, hev]; rfl)
  | look i =>
    cases hph : (r.state t).phase i with
    | idle =>
      have h1 : r.state (t + 1) = { r.state t with
          phase := Function.update (r.state t).phase i (.looked (r.adv t) (r.state t).seen) } := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
      have h2 : absS r (t + 1) = ⟨(absS r t).pos, (absS r t).lt, Function.update (absS r t).ph i
          (.decided (outOf τ ((show PlaneAdv k from r.adv t).frames i) (r.state t).seen i))⟩ := by
        have e3 : absPh r (t + 1) = Function.update (absPh r t) i
            (.decided (outOf τ ((show PlaneAdv k from r.adv t).frames i) (r.state t).seen i)) := by
          refine eq_upd ?_ fun j hj => absPh_congr (by rw [h1]; exact Function.update_of_ne hj _ _)
          unfold absPh
          rw [h1]
          simp only [Function.update_self]
        unfold absS
        rw [e3]
        unfold PlaneEventRun.posAt Assemble.PlaneEvents.ERun.pos ltAt
        rw [h1]
      rw [h2]
      refine .look i _ ?_ ?_
      swap
      · have h3 := outOf_allowed hτ ((show PlaneAdv k from r.adv t).frames i)
          (show Fin k → P × Fin 15 from (r.state t).seen) i
        exact h3
      show absPh r t i = _
      unfold absPh
      rw [hph]
    | looked a cf => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
    | moving y => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
  | compute i =>
    cases hph : (r.state t).phase i with
    | looked a cf =>
      set F := (show PlaneAdv k from a).frames i with hF
      have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact Function.update_of_ne hj _ _
      have hp : ∀ j, j ≠ i → (r.state (t + 1)).phase j = (r.state t).phase j := fun j hj => by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hj]
      have hci : ((r.state (t + 1)).conf i).1 =
          (((r.state t).conf i).1.1, (outOf τ F cf i).1) := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact (congrArg Prod.fst (Function.update_self i _ (r.state t).conf)).trans rfl
      have hpi : (r.state (t + 1)).phase i = .moving (outOf τ F cf i).2 := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph, Function.update_self]; rfl
      have hP : r.posAt (t + 1) = r.posAt t := by
        funext j
        show ((r.state (t + 1)).conf j).1.1 = ((r.state t).conf j).1.1
        by_cases hj : j = i
        · subst hj; rw [hci]
        · rw [hc j hj]
      have hL : ltAt r (t + 1) = Function.update (ltAt r t) i (outOf τ F cf i).1 :=
        eq_upd (congrArg Prod.snd hci) fun j hj => congrArg (fun x => x.1.2) (hc j hj)
      have h2 : absS r (t + 1) = ⟨(absS r t).pos, Function.update (absS r t).lt i (outOf τ F cf i).1,
          Function.update (absS r t).ph i (.moving (outOf τ F cf i).2)⟩ := by
        have e3 : absPh r (t + 1) =
            Function.update (absPh r t) i (.moving (outOf τ F cf i).2) := by
          refine eq_upd ?_ fun j hj => absPh_congr (hp j hj)
          unfold absPh
          rw [hpi]
        unfold absS
        rw [hP, hL, e3]
      rw [h2]
      refine .compute i _ ?_
      show absPh r t i = _
      unfold absPh
      rw [hph]
    | idle => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
    | moving y => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
  | progress i q =>
    cases hph : (r.state t).phase i with
    | moving y =>
      by_cases hq : (show P from q) ∈ segment ℝ (r.posAt t i) (show P from y)
      · have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
            ((q, ((r.state t).conf i).1.2), ((r.state t).conf i).2), (r.state t).phase⟩ := by
          rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
          exact ite_eq_left hq
        have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
          rw [h1]; exact Function.update_of_ne hj _ _
        have hi : ((r.state (t + 1)).conf i).1 = (q, ((r.state t).conf i).1.2) := by
          rw [h1]; exact congrArg Prod.fst (Function.update_self i _ (r.state t).conf)
        have h2 : absS r (t + 1) = ⟨Function.update (absS r t).pos i q, (absS r t).lt,
            (absS r t).ph⟩ := by
          have e1 : r.posAt (t + 1) = Function.update (r.posAt t) i q :=
            eq_upd (congrArg Prod.fst hi) fun j hj => congrArg (fun x => x.1.1) (hc j hj)
          have e2 : ltAt r (t + 1) = ltAt r t := by
            funext j
            by_cases hj : j = i
            · subst hj; have h9 := congrArg Prod.snd hi; exact h9
            · exact congrArg (fun x => x.1.2) (hc j hj)
          have e3 : absPh r (t + 1) = absPh r t := funext fun j => absPh_congr (by rw [h1])
          unfold absS
          rw [e1, e2, e3]
        rw [h2]
        refine .progress i y q ?_ hq
        show absPh r t i = _
        unfold absPh
        rw [hph]
      · refine hsame ?_
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
        exact ite_eq_right hq
    | idle => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
    | looked a cf => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
  | arrive i =>
    cases hph : (r.state t).phase i with
    | moving y =>
      have h1 : r.state (t + 1) = ⟨Function.update (r.state t).conf i
            ((y, ((r.state t).conf i).1.2), ((r.state t).conf i).2),
            Function.update (r.state t).phase i .idle⟩ := by
        rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph]
      have hc : ∀ j, j ≠ i → (r.state (t + 1)).conf j = (r.state t).conf j := fun j hj => by
        rw [h1]; exact Function.update_of_ne hj _ _
      have hi : ((r.state (t + 1)).conf i).1 = (y, ((r.state t).conf i).1.2) := by
        rw [h1]; exact congrArg Prod.fst (Function.update_self i _ (r.state t).conf)
      have h2 : absS r (t + 1) = ⟨Function.update (absS r t).pos i y, (absS r t).lt,
          Function.update (absS r t).ph i .idle⟩ := by
        have e1 : r.posAt (t + 1) = Function.update (r.posAt t) i y :=
          eq_upd (congrArg Prod.fst hi) fun j hj => congrArg (fun x => x.1.1) (hc j hj)
        have e2 : ltAt r (t + 1) = ltAt r t := by
          funext j
          by_cases hj : j = i
          · subst hj; have h9 := congrArg Prod.snd hi; exact h9
          · exact congrArg (fun x => x.1.2) (hc j hj)
        have e3 : absPh r (t + 1) = Function.update (absPh r t) i .idle := by
          refine eq_upd ?_ fun j hj => absPh_congr (by rw [h1]; exact Function.update_of_ne hj _ _)
          unfold absPh
          rw [h1]
          simp only [Function.update_self]
        unfold absS
        rw [e1, e2, e3]
      rw [h2]
      refine .arrive i y ?_
      show absPh r t i = _
      unfold absPh
      rw [hph]
    | idle => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])
    | looked a cf => exact hsame (by rw [hst, hev]; simp only [Assemble.PlaneEvents.EState.run, hph])

/-- The program never halts. -/
theorem not_halts (r : Run τ k inst) (i : Fin k) : ¬ r.Halts i :=
  PlaneEventRun.not_halts (fun _ _ => rfl) r i

/-- No robot of an admitted run crashes. -/
theorem crashed_empty {r : Run τ k inst} {d : PlaneEventCrash r} (hadm : RunAdmitted inst r d) :
    d.crashed = ∅ :=
  (Set.ncard_eq_zero hadm.2.2.1.1).1 (Nat.le_zero.1 hadm.2.2.1.2)

/-- **The bridge**: an admitted event run is an abstract run with the same positions. -/
theorem isRun_abs (hτ : Good τ) {r : Run τ k inst} {d : PlaneEventCrash r}
    (hadm : RunAdmitted inst r d) : IsRun τ inst.start (absS r) := by
  refine ⟨?_, abs_step hτ r⟩
  have h0 : r.c₀ = _ := hadm.1
  show GS.mk (fun i => (r.c₀ i).1.1) (fun i => (r.c₀ i).1.2) _ = _
  rw [h0]
  rfl

/-- The epochs of the engine are epochs of the abstract run. -/
theorem epoch_abs {r : Run τ k inst} {d : PlaneEventCrash r} (hadm : RunAdmitted inst r d) :
    ∀ {m s T : ℕ}, r.EpochsOn d.crashedᶜ m s T → GEpochs (absS r) m s T
  | 0, _, _, h => h
  | m + 1, s, T, ⟨u, ⟨hsu, hu⟩, h⟩ => by
    refine ⟨u, ⟨hsu, fun i => ?_⟩, epoch_abs hadm h⟩
    rcases hu i (by rw [crashed_empty hadm]; exact Set.notMem_empty i) with
      ⟨t, -, ht⟩ | ⟨a, b, h1, h2, h3, ⟨hev, hid⟩, ⟨hev', y, hy⟩⟩
    · exact absurd ⟨t, ht⟩ (not_halts r i)
    · refine ⟨a, b, h1, h2, h3, ⟨?_, outOf τ ((show PlaneAdv k from r.adv a).frames i)
        (r.state a).seen i, ?_⟩, ⟨y, ?_⟩, ?_⟩
      · show absPh r a i = _
        unfold absPh
        rw [hid]
      · show absPh r (a + 1) i = _
        have h1 : (r.state (a + 1)).phase i = .looked (r.adv a) (r.state a).seen := by
          show ((r.state a).run _ _ (r.adv a) (r.ev a)).phase i = _
          rw [hev]; simp only [Assemble.PlaneEvents.EState.run, hid, Function.update_self]
        unfold absPh
        rw [h1]
      · show absPh r b i = _
        unfold absPh
        rw [hy]
      · show absPh r (b + 1) i = _
        have h1 : (r.state (b + 1)).phase i = .idle := by
          show ((r.state b).run _ _ (r.adv b) (r.ev b)).phase i = _
          rw [hev']; simp only [Assemble.PlaneEvents.EState.run, hy, Function.update_self]
        unfold absPh
        rw [h1]

/-- **Epochs exist** in every admitted run. -/
theorem epochs_exist {r : Run τ k inst} {d : PlaneEventCrash r} (hadm : RunAdmitted inst r d) :
    ∀ m s, ∃ T, r.EpochsOn d.crashedᶜ m s T := by
  classical
  intro m
  induction m with
  | zero => exact fun s => ⟨s, le_rfl⟩
  | succ m ih =>
    intro s
    have hc : ∀ i, ∃ a b, s ≤ a ∧ a ≤ b ∧ r.Looks a i ∧ r.Completes b i := fun i =>
      Assemble.PlaneEvents.ERun.cycle_of_completes r
        (hadm.2.2.2.1 i (by rw [crashed_empty hadm]; exact Set.notMem_empty i) (not_halts r i)) s
    choose a b h1 h2 h3 h4 using hc
    have hu : r.EpochOn d.crashedᶜ s (s + Finset.univ.sup b + 1) :=
      ⟨by omega, fun i _ => Or.inr ⟨a i, b i, h1 i, h2 i, by
        have : b i ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ i)
        omega, h3 i, h4 i⟩⟩
    obtain ⟨T, hT⟩ := ih (s + Finset.univ.sup b + 1)
    exact ⟨T, _, hu, hT⟩

end Bridge

/-! ## What the solver still needs: statements on abstract runs -/

/-- Where robot `i` is going: its place when it is idle. -/
def dest {k : ℕ} (g : GS k) (i : Fin k) : P :=
  match g.ph i with
  | .idle => g.pos i
  | .decided out => out.2
  | .moving y => y

/-- Robot `i` has no move to make. -/
def Rest {k : ℕ} (g : GS k) (i : Fin k) : Prop := dest g i = g.pos i

/-- The robots are not on one line, no move is pending and no robot has classified itself. -/
structure Quiet {k : ℕ} (g : GS k) : Prop where
  /-- not on one line -/
  planar : PlanarC g.pos
  /-- nobody has classified itself -/
  low : ∀ j, rank (g.lt j) ≤ 3
  /-- nobody moves -/
  rest : ∀ j, Rest g j

/-- The points of the anchors. -/
noncomputable def anchors {k : ℕ} (g : GS k) : Finset P := anchP g.pos (fun j => fl (g.lt j))

/-- A property of a run `g` of the program, after its quiet time `s`, at time `t`. -/
def AfterQuiet (Q : ∀ (_ : Targets) {k : ℕ} (_ : ℕ → GS k) (_ _ : ℕ), Prop) : Prop :=
  ∀ (τ : Targets), Good τ → ∀ (k : ℕ) (start : Config k), 2 ≤ k → Function.Injective start →
    ∀ g : ℕ → GS k, IsRun τ start g → ∀ s t, s ≤ t → Quiet (g s) → Q τ g s t

/-- **Safety**: no two robots share a point at any time. -/
def SafeStmt : Prop :=
  ∀ (τ : Targets), Good τ → ∀ (k : ℕ) (start : Config k), 2 ≤ k → Function.Injective start →
    ∀ g : ℕ → GS k, IsRun τ start g → ∀ t, Function.Injective (g t).pos

/-- **The line phase (I1)**: before a robot shows a class, all line moves are over. -/
def ClassStmt : Prop :=
  ∀ (τ : Targets), Good τ → ∀ (k : ℕ) (start : Config k), 2 ≤ k → Function.Injective start →
    ∀ g : ℕ → GS k, IsRun τ start g → ∀ t, (∃ i, 4 ≤ rank ((g t).lt i)) → ∃ s ≤ t, Quiet (g s)

/-- **The classes (I2)**: a robot that shows a class shows the right one, and all robots show one
before the first corner moves. -/
def SplitStmt : Prop := AfterQuiet fun _ _ g s t =>
  (∀ j, 4 ≤ rank ((g t).lt j) → (IsC ((g t).lt j) ↔ ExtIn (g s).pos j)) ∧
    ((∃ i, Late ((g t).lt i)) → ∀ j, 4 ≤ rank ((g t).lt j))

/-- **The corner phase (I3)**: until a robot shows `NF`, only corners move, and no triple of robots
changes its orientation. -/
def OrientStmt : Prop := AfterQuiet fun _ _ g s t =>
  (∀ i, (g t).lt i ≠ NF) → (∀ j, ¬ ExtIn (g s).pos j → (g t).pos j = (g s).pos j) ∧
    ∀ i j m, cross ((g s).pos i - (g s).pos m) ((g s).pos j - (g s).pos m) ≠ 0 →
      0 < cross ((g s).pos i - (g s).pos m) ((g s).pos j - (g s).pos m) *
        cross ((g t).pos i - (g t).pos m) ((g t).pos j - (g t).pos m)

/-- **The certificate (I4)**: `C4` shows that every corner has ended its move. -/
def CertStmt : Prop := AfterQuiet fun _ _ g s t =>
  (∃ i, (g t).lt i = C4) →
    ∀ j, ExtIn (g s).pos j → ((g t).lt j = C3 ∨ (g t).lt j = C4) ∧ Rest (g t) j

/-- **The sight of the anchors (I5)**: from the first `C4` on, a robot that still waits sees every
anchor, also while other robots move. -/
def SightStmt : Prop := AfterQuiet fun _ _ g _ t =>
  (∃ i, (g t).lt i = C4) → ∀ i j, (g t).lt j = N3 → ((g t).lt i = C3 ∨ (g t).lt i = C4) →
    SeesOpaque (g t).pos j i

/-- **The targets (I5)**: the anchors are in convex position and every robot that shows `NF` goes
to, or stands at, a target of `τ` for these anchors. -/
def TargetStmt : Prop := AfterQuiet fun τ _ g s t =>
  (∃ i, (g t).lt i = C4 ∨ (g t).lt i = NF) → ConvexPos (anchors (g t)) ∧
    ∀ j, (g t).lt j = NF → Tgt τ (anchors (g t)) ((g s).pos j) (dest (g t) j)

/-- **The epochs**: after a constant number of epochs no robot has a move to make, and with three
robots or more every robot shows `C4` or `NF`.  Counting the levels gives 12. -/
def SettleStmt : Prop :=
  ∃ C : ℕ, ∀ (τ : Targets), Good τ → ∀ (k : ℕ) (start : Config k), 2 ≤ k →
    Function.Injective start → ∀ g : ℕ → GS k, IsRun τ start g → ∀ T, GEpochs g C 0 T →
      (∀ i, Rest (g T) i) ∧ (k = 2 ∨ ∀ i, (g T).lt i = C4 ∨ (g T).lt i = NF)

/-! ## The assembly -/

/-- A step of a state in which no robot has a move to make keeps the positions. -/
theorem rest_step {τ : Targets} {k : ℕ} {g g' : GS k} (h : GStep τ g g') (hR : ∀ i, Rest g i) :
    g'.pos = g.pos := by
  cases h with
  | stay => rfl
  | look i out h ha => rfl
  | compute i out h => rfl
  | progress i y q h hq =>
    have hy : y = g.pos i := by
      have := hR i
      unfold Rest dest at this
      rwa [h] at this
    rw [hy, segment_same, Set.mem_singleton_iff] at hq
    subst hq
    exact Function.update_eq_self i g.pos
  | arrive i y h =>
    have hy : y = g.pos i := by
      have := hR i
      unfold Rest dest at this
      rwa [h] at this
    subst hy
    exact Function.update_eq_self i g.pos

/-- Collinearity of three points does not depend on their order. -/
theorem cross_perm (a b c : P) : cross (a - c) (b - c) = cross (b - a) (c - a) ∧
    cross (a - c) (b - c) = -cross (b - c) (a - c) := by
  constructor <;> simp only [cross, PiLp.sub_apply] <;> ring

/-- **General position gives sight**: if every robot stands on an anchor or on a target of `τ` for
the anchors `A`, all robots see each other. -/
theorem sees_of_targets {τ : Targets} (hτ : Good τ) {k : ℕ} {c b : Config k} {A : Finset P}
    (hc : Function.Injective c) (hb : Function.Injective b) (hA : ConvexPos A)
    (h : ∀ i, c i ∈ A ∨ Tgt τ A (b i) (c i)) (i j : Fin k) (hij : i ≠ j) : SeesOpaque c i j := by
  obtain ⟨g1, g2, g3⟩ := hτ.2 A hA
  intro m hmi hmj hm
  have h0 := cross_openSegment hm
  obtain ⟨p1, p2⟩ := cross_perm (c i) (c j) (c m)
  obtain ⟨p3, p4⟩ := cross_perm (c j) (c m) (c i)
  obtain ⟨p5, p6⟩ := cross_perm (c m) (c i) (c j)
  have nij := hc.ne hij
  have nmi := hc.ne hmi
  have nmj := hc.ne hmj
  rcases h i with hi | hi <;> rcases h j with hj | hj <;> rcases h m with hm' | hm'
  · refine hA.2 _ hm' (segment_subset_convexHull ?_ ?_ (openSegment_subset_segment ℝ _ _ hm))
    · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨nmi.symm, hi⟩)
    · exact Finset.mem_coe.2 (Finset.mem_erase.2 ⟨nmj.symm, hj⟩)
  · exact g1 _ _ hm' _ hi _ hj nij h0
  · exact g1 _ _ hj _ hm' _ hi nmi (by linarith)
  · exact g2 _ _ _ _ hj hm' (hb.ne hmj.symm) _ hi (by linarith)
  · exact g1 _ _ hi _ hj _ hm' nmj.symm (by linarith)
  · exact g2 _ _ _ _ hm' hi (hb.ne hmi) _ hj (by linarith)
  · exact g2 _ _ _ _ hi hj (hb.ne hij) _ hm' h0
  · exact g3 _ _ _ _ _ _ hi hj hm' (hb.ne hij) (hb.ne hmi.symm) (hb.ne hmj.symm) h0

/-- **Progress**: after a constant number of epochs the robots stand still and see each other. -/
def ProgressStmt : Prop :=
  ∃ C : ℕ, ∀ (τ : Targets), Good τ → ∀ (k : ℕ) (start : Config k), 2 ≤ k →
    Function.Injective start → ∀ g : ℕ → GS k, IsRun τ start g → ∀ T, GEpochs g C 0 T →
      (∀ t ≥ T, (g t).pos = (g T).pos) ∧ ∀ i j, i ≠ j → SeesOpaque (g T).pos i j

/-- **Progress from the pieces** (CONDITIONAL: the four named statements). -/
theorem progress_of (hS : SafeStmt) (hC : ClassStmt) (hT : TargetStmt) (hE : SettleStmt) :
    ProgressStmt := by
  classical
  obtain ⟨C, hE⟩ := hE
  refine ⟨C, fun τ hτ k start hk hinj g hg T hep => ⟨fun t ht => ?_, fun i j hij => ?_⟩⟩
  · induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rw [rest_step (hg.step t) (hE τ hτ k start hk hinj g hg t (hep.later ht)).1, ih]
  · obtain ⟨hR, h2 | hF⟩ := hE τ hτ k start hk hinj g hg T hep
    · subst h2
      intro m hmi hmj
      exact absurd hij (by omega)
    · obtain ⟨s, hs, hq⟩ := hC τ hτ k start hk hinj g hg T
        ⟨i, by rcases hF i with h | h <;> rw [h] <;> decide⟩
      obtain ⟨hA, hN⟩ := hT τ hτ k start hk hinj g hg s T hs hq ⟨i, hF i⟩
      refine sees_of_targets hτ (hS τ hτ k start hk hinj g hg T)
        (hS τ hτ k start hk hinj g hg s) hA (fun j => ?_) i j hij
      rcases hF j with h | h
      · left
        unfold anchors anchP
        refine Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr ?_⟩, rfl⟩
        show fl ((g T).lt j) = cTwo
        rw [h]
        decide
      · right
        have := hN j h
        rwa [show dest (g T) j = (g T).pos j from hR j] at this

/-- **The solver from the two statements on abstract runs** (CONDITIONAL: `SafeStmt`,
`ProgressStmt`): exactly the statement of the open stub `Solver.logarithmic_solver_exists` of hub
task #1733.  The time is constant, so it is at most `C * log2 n + C`. -/
theorem solver_of_stmts (hS : SafeStmt) (hP : ProgressStmt) :
    ∃ u : model_lights_async_time.Algo, ∃ C : ℕ, ∀ w : model_lights_async_time.World,
      model_lights_async_time.admits u w →
        model_lights_async_time.coloursAt u w ≤ 25 ∧
        model_lights_async_time.timeBounded u w ∧
        model_lights_async_time.time u w ≤ C * Nat.log2 (model_lights_async_time.size w) + C ∧
        model_lights_async_time.Solves u w := by
  obtain ⟨τ, hτ⟩ := generic
  obtain ⟨C, hP⟩ := hP
  refine ⟨algo τ, C, ?_⟩
  rintro ⟨⟨k, inst⟩, hwf⟩ -
  have hT : TeamOk goal_lights_async_time.team k := hwf.1
  have hk : 2 ≤ k := hT
  have hinj : Function.Injective inst.start := hwf.2.2
  have hev : (parts_lights_async_time.readings axes_lights_async_time
      goal_lights_async_time).events := ⟨rfl, rfl⟩
  have hrun : Compose.uniformRun axes_lights_async_time goal_lights_async_time
      (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
      (parts_lights_async_time.admitsIdle axes_lights_async_time
        goal_lights_async_time rfl) (algo τ) () k =
      ⟨k, (prog τ).run k, (algo τ).2 k hT⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have hsafe : ∀ (r : Run τ k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ t, NoCollisionOn Finset.univ (r.posAt t) := fun r d hadm t i _ j _ hij h =>
    hij (hS τ hτ k inst.start hk hinj _ (isRun_abs hτ hadm) t h)
  have hprog : ∀ (r : Run τ k inst) (d : PlaneEventCrash r), RunAdmitted inst r d →
      ∀ T, r.EpochsOn d.crashedᶜ C 0 T →
        (∀ i, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
          ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t) := by
    intro r d hadm T hTe
    obtain ⟨h1, h2⟩ := hP τ hτ k inst.start hk hinj _ (isRun_abs hτ hadm) T (epoch_abs hadm hTe)
    refine ⟨fun i t ht => congrFun (h1 t ht) i, fun t ht i _ j _ hij => ?_⟩
    have h3 : r.posAt t = r.posAt T := h1 t ht
    rw [h3]
    exact h2 i j hij
  have htb : (parts_lights_async_time.events axes_lights_async_time).timeBound k
      ((prog τ).run k) ⟨k, inst⟩ C := by
    intro h r d hadm T hTe
    obtain ⟨hst, hsee⟩ := hprog r d hadm T hTe
    show (∀ t, NoCollisionOn Finset.univ (r.posAt t)) ∧
      (∀ i ∈ Finset.univ, Survey.MutualVisibility.StoppedFrom r.posAt i T) ∧
        ∀ t ≥ T, SeeEachOtherOn Finset.univ (r.posAt t)
    exact ⟨hsafe r d hadm, fun i _ => hst i, hsee⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).colours
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k).2.1.c ≤ 25
    rw [hrun]
    exact (prog_c τ).2
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).timeBounded
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    exact ⟨C, htb⟩
  · refine le_trans ?_ (Nat.le_add_left C _)
    show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).time
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩ ≤ C
    rw [hrun]
    dsimp only [Compose.modelOf]
    rw [ite_eq_left hev]
    classical
    unfold Compose.leastBound
    have hex : ∃ m, (parts_lights_async_time.readings axes_lights_async_time
        goal_lights_async_time).ev.timeBound k ((prog τ).run k) ⟨k, inst⟩ m := ⟨C, htb⟩
    rw [dite_eq_left hex]
    exact Nat.find_min' _ htb
  · show (Compose.modelOf axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time
          goal_lights_async_time)).Solves
      (Compose.uniformRun axes_lights_async_time goal_lights_async_time
        (parts_lights_async_time.readings axes_lights_async_time goal_lights_async_time)
        (parts_lights_async_time.admitsIdle axes_lights_async_time
          goal_lights_async_time rfl) (algo τ) () k) ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    refine ⟨rfl, ?_⟩
    rw [ite_eq_left hev]
    intro h r d hadm
    obtain ⟨T, hTe⟩ := epochs_exist hadm C 0
    obtain ⟨hst, hsee⟩ := hprog r d hadm T hTe
    show mutualVisibilityHolds .terminating r.posAt
    exact mutualVisibilityHolds_iff.2 ⟨T, hsafe r d hadm, fun i _ => hst i, hsee⟩

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.Sharma2017Logarithmic.Protocol
