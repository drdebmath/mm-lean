module

public import MobilityMatters.Survey.PatternFormation.CompassTwo
public import MobilityMatters.Survey.Gathering.Models.CrashOneAxisOpaque
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

@[expose] public section

/-!
# Gathering with one common axis and crash faults: two robots (TEAM 2)

The variant `gathering/crash-one-axis-opaque` ([Bhagat2016Faulttolerant], Theorem 3) has a
generated model since 5 Nov 2026 (`(Compose.compose axes_crash_one_axis_opaque
    goal_crash_one_axis_opaque parts_crash_one_axis_opaque)`: ASYNC, oblivious, opaque point
robots, one common axis, non-rigid moves, no multiplicity detection, up to `k - 1` crashes).
This file gives a program of **two** robots that solves every admitted instance of its team.

**The program** (the two-robot case of the strategy of [Bhagat2016Faulttolerant] §2, §4: the
robots agree on North, so the topmost point is a common landmark).  A robot

* that sees the other robot strictly to its North goes to it;
* that sees the other robot at another point **of its own horizontal line** goes to the point
  `apex p o = ((p₀ + o₀)/2, p₁ + |p₀ - o₀|)` above the midpoint (the source uses the peak of the
  equilateral triangle; any point above the midpoint at a height proportional to the width
  works, and this one has no square root);
* stays otherwise (the other robot is to its South, or at its own point).

The robots read North and the horizontal lines in their own frames (`Frame.R 0 1 = 0`,
`Frame.R 1 1 = 1`: the frames of the one-axis agreement), and the apex is the same point in
every such frame (`toGlobal_apexL`).

**Why it works** (`run_gathers`).  Three phases:
* **gathered**: both robots at one point; nobody moves again;
* **`a` North of its partner**: the robot `a` never moves (its partner is to its South), and
  the partner, while it moves, moves along the segment towards `a`, so it stays strictly
  South of `a` until it reaches it (`InvB`); a correct partner is activated infinitely often
  and travels at least the minimum step, so it reaches `a` (`follower_arrives_B`);
* **same line, distinct points**: both robots move (if at all) along the segments towards the
  common apex `T`.  If they cover the same fraction of their segments they are again on one
  line, distinct, and their apex is still `T` (`apex_same_fraction`); otherwise one is
  strictly North of the other.  The sum of the distances to `T` never grows and drops by the
  minimum step whenever a correct robot is activated, so the phase ends (`exit_A`).

A crashed robot (at most one of the two: the budget is `k - 1`) moves by the same rule
until it crashes and then stays; the analysis only uses that every robot either stays or
moves towards its destination (`Moves`), and that a correct robot is activated infinitely
often and then moves (`FollowsCorrect`).

**What this is, and is not.**  It is the claim of the variant **at team 2**: `PROVED (TEAM 2)`,
as row 21 of pattern formation.  The survey's result is for every `n ≥ 2`
([Bhagat2016Faulttolerant] Theorem 3), whose algorithm is not formalised here.  Opacity plays no
role with two robots (`Assemble.Plane.sightPositions_two`).  The ASYNC runs of the plane
assembler are round runs whose correct robots follow `step` in every round
(`CrashData.correct`), so stale snapshots are not modelled: the program is proved against the
asynchronous model *of the assembler*, which on these runs is SSYNC with non-rigid moves.
-/

namespace MobilityMatters.Survey.Gathering.OneAxisCrashTwo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Specs
open MobilityMatters.Survey.Gathering.Models
open MobilityMatters.Assemble.Plane.Compose (compose composeT composeT_claim_exact_of_solver)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf algorithmOf memoryOf_access)
open MobilityMatters.Survey.PatternFormation.Scope
open MobilityMatters.Survey.PatternFormation.CompassTwo (seenPoints seen_two moved moved_self
  moved_mem_segment moved_reaches_or_far minStep oth oth_ne oth_oth planeMove_eq_moved
  segment_coord ext_P toLocal_injective)

noncomputable section

/-! ## The frames of the one-axis agreement, in coordinates -/

/-- The orthogonality of a one-axis frame forces `R 1 0 = 0`. -/
theorem R10 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) : F.R 1 0 = 0 := by
  have e01 := congrFun (congrFun F.orthogonal 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h11] at e01
  exact e01

/-- The orthogonality of a one-axis frame forces `R 0 0 ^ 2 = 1`. -/
theorem R00_sq (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) : F.R 0 0 ^ 2 = 1 := by
  have e00 := congrFun (congrFun F.orthogonal 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, R10 F h01 h11] at e00
  nlinarith [e00]

theorem abs_R00 (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) : |F.R 0 0| = 1 := by
  have h := R00_sq F h01 h11
  have : |F.R 0 0| ^ 2 = 1 := by rw [sq_abs]; exact h
  nlinarith [abs_nonneg (F.R 0 0)]

theorem toLocal_x (F : Frame) (h01 : F.R 0 1 = 0) (x : P) :
    F.toLocal x 0 = F.scale * (F.R 0 0 * (x 0 - F.origin 0)) := by
  simp [Frame.toLocal, h01]

theorem toLocal_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (x : P) :
    F.toLocal x 1 = F.scale * (x 1 - F.origin 1) := by
  simp [Frame.toLocal, h11, R10 F h01 h11]

theorem toGlobal_x (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (u : P) :
    F.toGlobal u 0 = F.origin 0 + F.scale⁻¹ * (F.R 0 0 * u 0) := by
  simp [Frame.toGlobal, Matrix.transpose_apply,
    R10 F h01 h11]

theorem toGlobal_y (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (u : P) :
    F.toGlobal u 1 = F.origin 1 + F.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, Matrix.transpose_apply,
    h01, h11]

/-- **The robots agree on the North**: the local heights are ordered as the global ones. -/
theorem toLocal_y_lt (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (a b : P) :
    F.toLocal a 1 < F.toLocal b 1 ↔ a 1 < b 1 := by
  rw [toLocal_y F h01 h11, toLocal_y F h01 h11]
  have hs := F.scale_pos
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem toLocal_y_eq (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (a b : P) :
    F.toLocal a 1 = F.toLocal b 1 ↔ a 1 = b 1 := by
  rw [toLocal_y F h01 h11, toLocal_y F h01 h11]
  have hs := F.scale_pos
  constructor
  · intro h
    have := mul_left_cancel₀ hs.ne' h
    linarith
  · intro h; rw [h]

/-! ## The apex and the destination -/

/-- The **apex** over the midpoint of `p` and `o`, at the height of `p` plus the horizontal
distance of the two points. -/
def apex (p o : P) : P := !₂[(p 0 + o 0) / 2, p 1 + |p 0 - o 0|]

@[simp] theorem apex_x (p o : P) : apex p o 0 = (p 0 + o 0) / 2 := by simp [apex]

@[simp] theorem apex_y (p o : P) : apex p o 1 = p 1 + |p 0 - o 0| := by simp [apex]

/-- **The apex is the same point in every frame of the one-axis agreement.** -/
theorem toGlobal_apexL (F : Frame) (h01 : F.R 0 1 = 0) (h11 : F.R 1 1 = 1) (p o : P) :
    F.toGlobal (apex (F.toLocal p) (F.toLocal o)) = apex p o := by
  have hs := F.scale_pos
  have hsq := R00_sq F h01 h11
  have habs := abs_R00 F h01 h11
  apply ext_P
  · rw [toGlobal_x F h01 h11, apex_x, apex_x, toLocal_x F h01, toLocal_x F h01]
    have e1 : F.scale⁻¹ * F.scale = 1 := inv_mul_cancel₀ hs.ne'
    linear_combination (F.R 0 0 ^ 2 * ((p 0 + o 0 - 2 * F.origin 0) / 2)) * e1 +
      ((p 0 + o 0 - 2 * F.origin 0) / 2) * hsq
  · rw [toGlobal_y F h01 h11, apex_y, apex_y, toLocal_y F h01 h11, toLocal_x F h01,
      toLocal_x F h01]
    have : F.scale * (F.R 0 0 * (p 0 - F.origin 0)) - F.scale * (F.R 0 0 * (o 0 - F.origin 0))
        = F.scale * F.R 0 0 * (p 0 - o 0) := by ring
    rw [this, abs_mul, abs_mul, habs, abs_of_pos hs]
    have e1 : F.scale⁻¹ * F.scale = 1 := inv_mul_cancel₀ hs.ne'
    linear_combination (p 1 - F.origin 1 + |p 0 - o 0|) * e1

open Classical in
/-- The **destination**, in the robot's own coordinates: a point it sees strictly to its
North; otherwise the apex over the midpoint with a point it sees at another place of its own
horizontal line; otherwise its own point. -/
def odest (own : P) (seen : Finset P) : P :=
  if h : ∃ x ∈ seen, own 1 < x 1 then Classical.choose h
  else if h' : ∃ x ∈ seen, x ≠ own ∧ x 1 = own 1 then apex own (Classical.choose h')
  else own

open Classical in
/-- The **global destination** of a robot at `p` whose partner is at `o`. -/
def gd (p o : P) : P :=
  if p 1 < o 1 then o else if o ≠ p ∧ o 1 = p 1 then apex p o else p

theorem gd_self (p : P) : gd p p = p := by
  unfold gd
  simp

theorem gd_north {p o : P} (h : p 1 < o 1) : gd p o = o := by
  unfold gd
  simp [h]

theorem gd_south {p o : P} (h : o 1 < p 1) : gd p o = p := by
  unfold gd
  have h1 : ¬ p 1 < o 1 := by linarith
  have h2 : ¬ o 1 = p 1 := by linarith
  simp [h1, h2]

theorem gd_line {p o : P} (hne : p ≠ o) (hy : p 1 = o 1) : gd p o = apex p o := by
  unfold gd
  have h1 : ¬ p 1 < o 1 := by rw [hy]; exact lt_irrefl _
  simp [Ne.symm hne, hy]

/-- **The destination of the program, read in the global coordinates.** -/
theorem toGlobal_odest (Fr : Frame) (h01 : Fr.R 0 1 = 0) (h11 : Fr.R 1 1 = 1) (p o : P) :
    Fr.toGlobal (odest (Fr.toLocal p) {Fr.toLocal p, Fr.toLocal o}) = gd p o := by
  classical
  unfold odest
  split_ifs with h1 h2
  · -- a point strictly to the North: it is the partner
    have hch := Classical.choose_spec h1
    have hx : Classical.choose h1 = Fr.toLocal o := by
      rcases Finset.mem_insert.1 hch.1 with h | h
      · exact absurd (h ▸ hch.2) (lt_irrefl _)
      · exact Finset.mem_singleton.1 h
    have hlt : p 1 < o 1 := (toLocal_y_lt Fr h01 h11 p o).1 (hx ▸ hch.2)
    rw [hx, Frame.toGlobal_toLocal, gd_north hlt]
  · have hch := Classical.choose_spec h2
    have hx : Classical.choose h2 = Fr.toLocal o := by
      rcases Finset.mem_insert.1 hch.1 with h | h
      · exact absurd h hch.2.1
      · exact Finset.mem_singleton.1 h
    rw [hx] at hch
    have hy : p 1 = o 1 := ((toLocal_y_eq Fr h01 h11 o p).1 hch.2.2).symm
    have hne : p ≠ o := fun h => hch.2.1 (by rw [h])
    rw [hx, toGlobal_apexL Fr h01 h11, gd_line hne hy]
  · rw [Frame.toGlobal_toLocal]
    have hn1 : ¬ p 1 < o 1 := fun h =>
      h1 ⟨Fr.toLocal o, by simp, (toLocal_y_lt Fr h01 h11 p o).2 h⟩
    have hn2 : ¬ (o ≠ p ∧ o 1 = p 1) := by
      rintro ⟨hne, hy⟩
      exact h2 ⟨Fr.toLocal o, by simp, fun h => hne (toLocal_injective Fr h),
        (toLocal_y_eq Fr h01 h11 o p).2 hy⟩
    unfold gd
    simp only [hn1, hn2, ↓reduceIte]

/-- The destination of the program read in the global coordinates, from the view. -/
theorem toGlobal_odest_view (Fr : Frame) (h01 : Fr.R 0 1 = 0) (h11 : Fr.R 1 1 = 1)
    (pos : Fin 2 → P) (i : Fin 2) :
    Fr.toGlobal (odest (Fr.toLocal (pos i))
      (seenPoints .none (Multiplicity.observe .none (visiblePositions .unlimited Fr pos i)))) =
      gd (pos i) (pos (oth i)) := by
  rw [seen_two]
  exact toGlobal_odest Fr h01 h11 _ _

/-! ## The program -/

/-- The program, for every memory: the destination `odest`, the first colour, the constant
state. -/
def oaCompute (m : PlaneMemory) (d : Multiplicity) (v : planeView d m.access 1 2) :
    planeState m × planeLight m.access 1 × P :=
  match m with
  | .oblivious => ((), (), odest v.own (seenPoints d v.seen))
  | .fsta => (fun _ => false, ⟨0, by decide⟩, odest v.own (seenPoints d v.seen))
  | .fcom => (fun _ => false, ⟨0, by decide⟩, odest v.own (seenPoints d v.seen))
  | .lights => (fun _ => false, ⟨0, by decide⟩, odest v.own (seenPoints d v.seen))

/-- **The program of two robots** (it does not read the pattern). -/
def oaProgram (axes : PlaneAxes) : PlaneProgram axes 2 where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun _ v => oaCompute axes.memory axes.multiplicity.level v

/-- The program is **admissible** for every deterministic variant whose team admits two
robots. -/
theorem oaProgram_admissible (axes : PlaneAxes) (goal : PlaneGoal)
    (hdet : axes.algorithm = .deterministic) (hT : TeamOk goal.team 2) :
    (partsOf axes goal).Admissible axes goal (oaProgram axes) := by
  refine ⟨(Compose.Parts.idle_algoAdmissible (partsOf axes goal) (memoryOf_access _) hT).1,
    fun F => ?_, hT⟩
  show (algorithmOf axes.algorithm).holds _
  rw [hdet]
  intro s s' v
  rfl

open Classical in
/-- **One round of the program**: an active robot moves from its point towards its global
destination; an inactive one stays. -/
theorem oa_step_pos (axes : PlaneAxes) (hm : axes.multiplicity = .none)
    (hv : axes.visibility = .unlimited) (F : Multiset P) (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (hR : ∀ i, (adv.frames i).R 0 1 = 0 ∧ (adv.frames i).R 1 1 = 1)
    (c : Configuration (PlaneAlgo.system axes ((oaProgram axes).at F)) (planeState axes.memory))
    (i : Fin 2) :
    (step (PlaneAlgo.system axes ((oaProgram axes).at F))
      (PlaneAlgo.algorithm axes ((oaProgram axes).at F)) A adv c i).1.1 =
      if i ∈ A then moved axes.movement.movement (adv.travel i) (c i).1.1
        (gd (c i).1.1 (c (oth i)).1.1) else (c i).1.1 := by
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    rw [step_active_position _ _ A adv c hi]
    obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
      faults, faultBudget, algorithm, ids, crashAllButOne,
      recorded, cgs, cgsv, atomicAsync, unit, keepLight, terminate, unrecorded, fatBoundarySight⟩ := axes
    simp only at hm hv
    subst hm hv
    have hdest : ((PlaneAlgo.algorithm _ ((oaProgram _).at F)).compute (c i).2
        ((PlaneAlgo.system _ ((oaProgram _).at F)).look adv (fun j => (c j).1) i)).2.2 =
        odest ((adv.frames i).toLocal (c i).1.1)
          (seenPoints .none (Multiplicity.observe .none
            (visiblePositions .unlimited (adv.frames i) (fun j => (c j).1.1) i))) := by
      cases opacity with
      | transparent => cases memory <;> rfl
      | «opaque» =>
        have hsp := sightPositions_routed_two .unlimited body fatBoundarySight (adv.frames i) (fun j => (c j).1.1) i
        cases memory <;>
          exact congrArg (fun S => odest ((adv.frames i).toLocal (c i).1.1)
            (seenPoints .none (Multiplicity.observe .none S))) hsp
    rw [hdest]
    refine (planeMove_eq_moved _ adv (fun j => (c j).1) i _).trans ?_
    congr 1
    exact toGlobal_odest_view (adv.frames i) (hR i).1 (hR i).2 (fun j => (c j).1.1) i
  · simp only [step, hi, ↓reduceIte]


/-! ## The run, read on the positions -/

section Run

variable (mv : Movement) (σ : RoundSchedule (Fin 2)) (τ : ℕ → Fin 2 → ℝ)
  (x : ℕ → Fin 2 → P) (C : Finset (Fin 2))

/-- **Every robot stays or moves towards its destination**: the correct robots, and the
crashed ones before their crash (afterwards they stay). -/
def Moves : Prop :=
  ∀ t i, x (t + 1) i = x t i ∨ x (t + 1) i = moved mv (τ t i) (x t i) (gd (x t i) (x t (oth i)))

/-- **A correct robot that is activated moves towards its destination.** -/
def FollowsCorrect : Prop :=
  ∀ t i, i ∈ C → i ∈ σ t → x (t + 1) i = moved mv (τ t i) (x t i) (gd (x t i) (x t (oth i)))

variable {mv σ τ x C}

theorem next_mem_segment (hM : Moves mv τ x) (t : ℕ) (i : Fin 2) :
    x (t + 1) i ∈ segment ℝ (x t i) (gd (x t i) (x t (oth i))) := by
  rcases hM t i with h | h
  · rw [h]; exact left_mem_segment ℝ _ _
  · rw [h]; exact moved_mem_segment _ _ _ _

theorem oth_zero : oth 0 = 1 := rfl
theorem oth_one : oth 1 = 0 := rfl

/-- A point of the segment from `q` towards a point `N` strictly to its North is `N` or
strictly South of `N`. -/
theorem segment_north {q N z : P} (hq : q 1 < N 1) (hz : z ∈ segment ℝ q N) :
    z = N ∨ z 1 < N 1 := by
  obtain ⟨a, b, ha, -, -, hc⟩ := segment_coord hz
  rcases ha.lt_or_eq with ha | ha
  · right
    have := hc 1
    nlinarith
  · left
    subst ha
    exact ext_P (by have := hc 0; linarith) (by have := hc 1; linarith)

/-! ### A robot North of its partner -/

/-- The robot `a` is at `N`, and its partner is at `N` or strictly South of it. -/
def InvB (a : Fin 2) (N : P) (y : Fin 2 → P) : Prop :=
  y a = N ∧ (y (oth a) = N ∨ y (oth a) 1 < N 1)

theorem gd_follower {a : Fin 2} {N : P} {y : Fin 2 → P} (h : InvB a N y) :
    gd (y (oth a)) (y a) = N := by
  rcases h with ⟨hl, hf | hf⟩
  · rw [hf, hl, gd_self]
  · rw [hl, gd_north hf]

theorem gd_leader {a : Fin 2} {N : P} {y : Fin 2 → P} (h : InvB a N y) :
    gd (y a) (y (oth a)) = N := by
  rcases h with ⟨hl, hf | hf⟩
  · rw [hf, hl, gd_self]
  · rw [hl, gd_south hf]

theorem invB_step (hM : Moves mv τ x) {a : Fin 2} {N : P} {t : ℕ} (h : InvB a N (x t)) :
    InvB a N (x (t + 1)) := by
  have hl := next_mem_segment hM t a
  rw [gd_leader h, h.1, segment_same] at hl
  have hf := next_mem_segment hM t (oth a)
  rw [oth_oth, gd_follower h] at hf
  refine ⟨hl, ?_⟩
  rcases h.2 with h' | h'
  · left
    rw [h', segment_same] at hf
    exact hf
  · exact segment_north h' hf

theorem invB_from (hM : Moves mv τ x) {a : Fin 2} {N : P} {t₀ : ℕ} (h : InvB a N (x t₀)) :
    ∀ t ≥ t₀, InvB a N (x t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact invB_step hM ih

/-- The distance of the partner to `N` never grows, and drops by the minimum step when a
correct partner is activated and does not reach `N`. -/
theorem distB_step (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C) {a : Fin 2} {N : P}
    {t : ℕ} (h : InvB a N (x t)) :
    dist (x (t + 1) (oth a)) N ≤ dist (x t (oth a)) N ∧
      (oth a ∈ C → oth a ∈ σ t → x (t + 1) (oth a) = N ∨
        dist (x (t + 1) (oth a)) N ≤ dist (x t (oth a)) N - minStep mv) := by
  have hf := next_mem_segment hM t (oth a)
  rw [oth_oth, gd_follower h] at hf
  have hsum := dist_add_dist_of_mem_segment hf
  refine ⟨by linarith [dist_nonneg (x := x t (oth a)) (y := x (t + 1) (oth a))],
    fun hc hact => ?_⟩
  have hx := hF t (oth a) hc hact
  rw [oth_oth, gd_follower h] at hx
  rcases moved_reaches_or_far mv (τ t (oth a)) (x t (oth a)) N with h' | h'
  · left; rw [hx, h']
  · right; rw [← hx] at h'; linarith

theorem distB_mono (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C) {a : Fin 2} {N : P}
    {t₀ : ℕ} (h : InvB a N (x t₀)) {t t' : ℕ} (ht : t₀ ≤ t) (htt : t ≤ t') :
    dist (x t' (oth a)) N ≤ dist (x t (oth a)) N := by
  induction t', htt using Nat.le_induction with
  | base => exact le_rfl
  | succ t' htt ih =>
      exact (distB_step hM hF (invB_from hM h t' (ht.trans htt))).1.trans ih

/-- **A correct partner reaches `N`.** -/
theorem follower_arrives_B (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C)
    (hfair : σ.Fair) (hmin : 0 < minStep mv) {a : Fin 2} {N : P} {t₀ : ℕ}
    (h : InvB a N (x t₀)) (hc : oth a ∈ C) : ∃ T ≥ t₀, x T (oth a) = N := by
  have key : ∀ n : ℕ, ∃ t ≥ t₀, x t (oth a) = N ∨
      dist (x t (oth a)) N ≤ dist (x t₀ (oth a)) N - n * minStep mv := by
    intro n
    induction n with
    | zero => exact ⟨t₀, le_rfl, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨t, ht₀, ht⟩ := ih
      rcases ht with ht | ht
      · exact ⟨t, ht₀, Or.inl ht⟩
      · obtain ⟨t', htt', hact⟩ := hfair (oth a) t
        have hmono := distB_mono hM hF h ht₀ htt'
        rcases (distB_step hM hF (invB_from hM h t' (ht₀.trans htt'))).2 hc hact with h' | h'
        · exact ⟨t' + 1, by omega, Or.inl h'⟩
        · refine ⟨t' + 1, by omega, Or.inr ?_⟩
          push_cast
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (x t₀ (oth a)) N / minStep mv)
  obtain ⟨t, ht₀, ht⟩ := key n
  rcases ht with ht | ht
  · exact ⟨t, ht₀, ht⟩
  · exfalso
    have h1 : dist (x t₀ (oth a)) N < n * minStep mv := by
      rwa [div_lt_iff₀ hmin] at hn
    linarith [dist_nonneg (x := x t (oth a)) (y := N)]

/-- **From the phase "`a` North of its partner" the correct robots gather at `N`.** -/
theorem gathers_B (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C)
    (hfair : σ.Fair) (hmin : 0 < minStep mv)
    {a : Fin 2} {N : P} {t₀ : ℕ} (h : InvB a N (x t₀)) :
    ∃ T p, ∀ t ≥ T, ∀ i ∈ C, x t i = p := by
  have hinv := invB_from hM h
  by_cases hc : oth a ∈ C
  · obtain ⟨T, hT₀, hT⟩ := follower_arrives_B hM hF hfair hmin h hc
    refine ⟨T, N, fun t ht i _ => ?_⟩
    by_cases hi : i = a
    · rw [hi]; exact (hinv t (hT₀.trans ht)).1
    · have hio : i = oth a := by fin_cases i <;> fin_cases a <;> simp_all [oth]
      have hd := distB_mono hM hF h hT₀ ht
      rw [hT, dist_self] at hd
      rw [hio]
      exact dist_le_zero.1 hd
  · refine ⟨t₀, N, fun t ht i hi => ?_⟩
    have hia : i = a := by
      by_contra hne
      have : i = oth a := by fin_cases i <;> fin_cases a <;> simp_all [oth]
      rw [this] at hi
      exact hc hi
    rw [hia]
    exact (hinv t ht).1

/-! ### Two robots on one horizontal line -/

theorem apex_comm {p o : P} (hy : p 1 = o 1) : apex o p = apex p o := by
  apply ext_P
  · simp only [apex_x]; ring
  · simp only [apex_y]; rw [hy, abs_sub_comm]

/-- The robots are on one horizontal line, at distinct points, and their apex is `T`. -/
def InvA (T : P) (y : Fin 2 → P) : Prop :=
  y 0 1 = y 1 1 ∧ y 0 ≠ y 1 ∧ apex (y 0) (y 1) = T

theorem invA_width {T : P} {y : Fin 2 → P} (h : InvA T y) : 0 < |y 0 0 - y 1 0| := by
  rcases h with ⟨hy, hne, -⟩
  refine abs_pos.2 (sub_ne_zero.2 fun hx => hne (ext_P hx hy))

theorem invA_height {T : P} {y : Fin 2 → P} (h : InvA T y) (i : Fin 2) :
    T 1 - y i 1 = |y 0 0 - y 1 0| := by
  have hT := congrArg (fun q : P => q 1) h.2.2
  simp only [apex_y] at hT
  fin_cases i
  · show T 1 - y 0 1 = _; linarith
  · show T 1 - y 1 1 = _; rw [← h.1]; linarith

theorem invA_ne_T {T : P} {y : Fin 2 → P} (h : InvA T y) (i : Fin 2) : y i ≠ T := by
  intro he
  have h1 := invA_height h i
  have h2 := invA_width h
  rw [he] at h1
  linarith

theorem gd_invA {T : P} {y : Fin 2 → P} (h : InvA T y) (i : Fin 2) : gd (y i) (y (oth i)) = T := by
  fin_cases i
  · show gd (y 0) (y 1) = T
    rw [gd_line h.2.1 h.1, h.2.2]
  · show gd (y 1) (y 0) = T
    rw [gd_line (Ne.symm h.2.1) h.1.symm, apex_comm h.1, h.2.2]

/-- **One round of the phase "one line"**: the robots stay on one line with the same apex,
or one of them is now North of the other (possibly at its point). -/
theorem invA_step (hM : Moves mv τ x) {T : P} {t : ℕ} (h : InvA T (x t)) :
    InvA T (x (t + 1)) ∨ ∃ a N, InvB a N (x (t + 1)) := by
  have hs0 := next_mem_segment hM t 0
  have hs1 := next_mem_segment hM t 1
  rw [gd_invA h 0] at hs0
  rw [gd_invA h 1] at hs1
  obtain ⟨a0, -, ha0, -, -, hc0⟩ := segment_coord hs0
  obtain ⟨a1, -, ha1, -, -, hc1⟩ := segment_coord hs1
  have hw := invA_width h
  have hh0 := invA_height h 0
  have hh1 := invA_height h 1
  set w := |x t 0 0 - x t 1 0| with hwdef
  have hy0 : x (t + 1) 0 1 = T 1 - a0 * w := by have := hc0 1; nlinarith
  have hy1 : x (t + 1) 1 1 = T 1 - a1 * w := by have := hc1 1; nlinarith
  rcases lt_trichotomy a0 a1 with hlt | heq | hgt
  · right
    refine ⟨0, x (t + 1) 0, rfl, Or.inr ?_⟩
    rw [oth_zero, hy0, hy1]
    nlinarith
  · subst heq
    rcases ha0.lt_or_eq with hpos | hzero
    · left
      have hx0 := hc0 0
      have hx1 := hc1 0
      have hT0 : T 0 = (x t 0 0 + x t 1 0) / 2 := by
        have := congrArg (fun q : P => q 0) h.2.2
        simp only [apex_x] at this
        linarith
      refine ⟨by rw [hy0, hy1], fun he => ?_, ?_⟩
      · have := congrArg (fun q : P => q 0) he
        simp only at this
        have hd : a0 * (x t 0 0 - x t 1 0) = 0 := by linarith
        rcases mul_eq_zero.1 hd with hd | hd
        · linarith
        · rw [hd, abs_zero] at hwdef; linarith
      · apply ext_P
        · rw [apex_x]; linear_combination (hx0 + hx1) / 2 - a0 * hT0
        · rw [apex_y, hy0]
          have hd : x (t + 1) 0 0 - x (t + 1) 1 0 = a0 * (x t 0 0 - x t 1 0) := by linarith
          rw [hd, abs_mul, abs_of_nonneg ha0]
          ring
    · right
      subst hzero
      have hz0 : x (t + 1) 0 = T := ext_P (by have := hc0 0; linarith) (by have := hc0 1; linarith)
      have hz1 : x (t + 1) 1 = T := ext_P (by have := hc1 0; linarith) (by have := hc1 1; linarith)
      exact ⟨0, T, hz0, Or.inl (by rw [oth_zero, hz1])⟩
  · right
    refine ⟨1, x (t + 1) 1, rfl, Or.inr ?_⟩
    rw [oth_one, hy0, hy1]
    nlinarith

/-- The sum of the distances to the apex. -/
def sumDist (T : P) (y : Fin 2 → P) : ℝ := dist (y 0) T + dist (y 1) T

/-- **The sum of the distances to the apex never grows, and it drops by the minimum step when
a correct robot is activated and does not reach the apex.** -/
theorem sumDist_step (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C) {T : P} {t : ℕ}
    (h : InvA T (x t)) :
    sumDist T (x (t + 1)) ≤ sumDist T (x t) ∧
      ∀ i ∈ C, i ∈ σ t → x (t + 1) i = T ∨
        sumDist T (x (t + 1)) ≤ sumDist T (x t) - minStep mv := by
  have hseg : ∀ i, dist (x t i) (x (t + 1) i) + dist (x (t + 1) i) T = dist (x t i) T := by
    intro i
    have := next_mem_segment hM t i
    rw [gd_invA h i] at this
    exact dist_add_dist_of_mem_segment this
  have h0 := hseg 0
  have h1 := hseg 1
  have n0 := dist_nonneg (x := x t 0) (y := x (t + 1) 0)
  have n1 := dist_nonneg (x := x t 1) (y := x (t + 1) 1)
  unfold sumDist
  refine ⟨by linarith, fun i hi hact => ?_⟩
  have hx := hF t i hi hact
  rw [gd_invA h i] at hx
  rcases moved_reaches_or_far mv (τ t i) (x t i) T with h' | h'
  · left; rw [hx, h']
  · right
    rw [← hx] at h'
    have hi01 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi01 with rfl | rfl
    · linarith
    · linarith

/-- **The phase "one line" ends**: if a correct robot exists, the robots reach the phase
"North" (possibly gathered). -/
theorem exit_A (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C) (hfair : σ.Fair)
    (hmin : 0 < minStep mv) {c : Fin 2} (hc : c ∈ C) {T : P} {t₀ : ℕ} (h : InvA T (x t₀)) :
    ∃ t ≥ t₀, ∃ a N, InvB a N (x t) := by
  by_contra hno
  push Not at hno
  have hA : ∀ t ≥ t₀, InvA T (x t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact h
    | succ t ht ih =>
        rcases invA_step hM ih with h' | ⟨a, N, h'⟩
        · exact h'
        · exact absurd h' (hno (t + 1) (by omega) a N)
  have hmono : ∀ t ≥ t₀, ∀ t' ≥ t, sumDist T (x t') ≤ sumDist T (x t) := by
    intro t ht t' htt
    induction t', htt using Nat.le_induction with
    | base => exact le_rfl
    | succ t' htt ih => exact (sumDist_step hM hF (hA t' (ht.trans htt))).1.trans ih
  have key : ∀ n : ℕ, ∃ t ≥ t₀, sumDist T (x t) ≤ sumDist T (x t₀) - n * minStep mv := by
    intro n
    induction n with
    | zero => exact ⟨t₀, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨t, ht₀, ht⟩ := ih
      obtain ⟨t', htt', hact⟩ := hfair c t
      have hm := hmono t ht₀ t' htt'
      rcases (sumDist_step hM hF (hA t' (ht₀.trans htt'))).2 c hc hact with h' | h'
      · exact absurd h' (invA_ne_T (hA (t' + 1) (by omega)) c)
      · refine ⟨t' + 1, by omega, ?_⟩
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (sumDist T (x t₀) / minStep mv)
  obtain ⟨t, -, ht⟩ := key n
  have h1 : sumDist T (x t₀) < n * minStep mv := by rwa [div_lt_iff₀ hmin] at hn
  have h2 : 0 ≤ sumDist T (x t) := add_nonneg dist_nonneg dist_nonneg
  linarith

/-! ### The run -/

/-- **The correct robots gather**: every robot stays or moves towards its destination, a
correct robot is activated infinitely often and then moves, and at least one robot is
correct. -/
theorem run_gathers (hM : Moves mv τ x) (hF : FollowsCorrect mv σ τ x C) (hfair : σ.Fair)
    (hmin : 0 < minStep mv) {c : Fin 2} (hc : c ∈ C) :
    ∃ T p, ∀ t ≥ T, ∀ i ∈ C, x t i = p := by
  have hB : ∀ t₀ a N, InvB a N (x t₀) → ∃ T p, ∀ t ≥ T, ∀ i ∈ C, x t i = p :=
    fun t₀ a N h => gathers_B hM hF hfair hmin h
  by_cases he : x 0 0 = x 0 1
  · exact hB 0 0 (x 0 0) ⟨rfl, Or.inl (by rw [oth_zero, he])⟩
  rcases lt_trichotomy (x 0 0 1) (x 0 1 1) with hlt | heq | hgt
  · exact hB 0 1 (x 0 1) ⟨rfl, Or.inr (by rw [oth_one]; exact hlt)⟩
  · obtain ⟨t, -, a, N, h⟩ := exit_A hM hF hfair hmin hc (T := apex (x 0 0) (x 0 1)) (t₀ := 0)
      ⟨heq, he, rfl⟩
    exact hB t a N h
  · exact hB 0 0 (x 0 0) ⟨rfl, Or.inr (by rw [oth_zero]; exact hgt)⟩

end Run


/-! ## The model of `crash-one-axis-opaque` -/

/-- **At most one of two robots crashes** (the budget `k - 1 = 1`): two crashed robots would
make a set of two. -/
theorem not_both_crashed {F : Set (Fin 2)} (hF : AtMostFaulty 1 F) (i : Fin 2) (hi : i ∈ F) :
    oth i ∉ F := by
  intro ho
  have hsub : ({i, oth i} : Set (Fin 2)) ⊆ F := by
    intro j hj
    rcases hj with rfl | hj
    · exact hi
    · rw [Set.mem_singleton_iff.1 hj]; exact ho
  have h2 := Set.ncard_le_ncard hsub hF.1
  rw [Set.ncard_pair (oth_ne i).symm] at h2
  have := hF.2
  omega

theorem mem_correctRobots {F : Set (Fin 2)} {i : Fin 2} : i ∈ correctRobots F ↔ i ∉ F := by
  classical
  unfold correctRobots
  simp

/-- The program of two robots, as an algorithm of the model read with atomic rounds
(superseded 11 Nov 2026: the generated model runs ASYNC by events). -/
abbrev oaAlgo : (compose { axes_crash_one_axis_opaque with atomicAsync := true }
    goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
    goal_crash_one_axis_opaque)).Algo :=
  ⟨2, oaProgram { axes_crash_one_axis_opaque with atomicAsync := true },
    oaProgram_admissible { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque rfl
      (show 2 ≤ 2 from le_rfl)⟩

/-- **The program of two robots solves every admitted instance of its team** of the model of
`crash-one-axis-opaque`: in every admitted run, for every crash witness of at most `2 - 1`
crashes, the correct robots gather. -/
theorem oa_solves_ssync (w : (compose { axes_crash_one_axis_opaque with atomicAsync := true }
    goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
    goal_crash_one_axis_opaque)).World) (hw : w.1.1 = 2) :
    (compose { axes_crash_one_axis_opaque with atomicAsync := true } goal_crash_one_axis_opaque
        (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque)).Solves oaAlgo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  refine ⟨rfl, ?_⟩
  rw [if_neg (show ¬ ((partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
    goal_crash_one_axis_opaque).readings { axes_crash_one_axis_opaque with atomicAsync := true }
      goal_crash_one_axis_opaque).events from fun h => by cases h.2)]
  intro h e he0 hs hfr' hfl'
  have hfair : e.sched.Fair := hs.1
  have hR : ∀ t i, ((e.adv t).frames i).R 0 1 = 0 ∧ ((e.adv t).frames i).R 1 1 = 1 :=
    fun t i => mem_oneAxisFrames_similarity.1 (hfr' t i)
  show ∀ d : CrashData e,
      AtMostFaulty (Assumptions.Model.Faults.crashBudget
        { axes_crash_one_axis_opaque with atomicAsync := true } 2) d.crashed →
      Survey.Gathering.CorrectGathers (correctRobots d.crashed) (fun t i => (e.conf t i).1.1)
  intro d hd
  have hd1 : AtMostFaulty 1 d.crashed := hd
  let x : ℕ → Fin 2 → P := fun t i => (e.conf t i).1.1
  have hstep : ∀ t i, e.FollowsStep t i →
      x (t + 1) i = if i ∈ e.sched t then moved { axes_crash_one_axis_opaque with atomicAsync :=
          true }.movement.movement
        ((e.adv t).travel i) (x t i) (gd (x t i) (x t (oth i))) else x t i := by
    intro t i hfs
    have h1 := congrArg (fun c => c.1.1) hfs
    simp only at h1
    show (e.conf (t + 1) i).1.1 = _
    rw [h1, oa_step_pos { axes_crash_one_axis_opaque with atomicAsync := true } rfl rfl
        inst.pattern (e.sched t) (e.adv t)
      (hR t) (e.conf t) i]
  have hM : Moves { axes_crash_one_axis_opaque with atomicAsync := true }.movement.movement
      (fun t i => (e.adv t).travel i) x := by
    intro t i
    have hcases : e.FollowsStep t i ∨ x (t + 1) i = x t i := by
      by_cases hi : i ∈ d.crashed
      · obtain ⟨hbefore, hafter⟩ := d.crashes i hi
        by_cases ht : t < d.crashAt i
        · exact Or.inl (hbefore t ht)
        · right
          show (e.conf (t + 1) i).1.1 = (e.conf t i).1.1
          rw [hafter t (not_lt.1 ht)]
      · exact Or.inl (d.correct t i hi)
    rcases hcases with hfs | hst
    · rw [hstep t i hfs]
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · exact Or.inl hst
  have hF : FollowsCorrect { axes_crash_one_axis_opaque with atomicAsync := true
      }.movement.movement e.sched
      (fun t i => (e.adv t).travel i) x (correctRobots d.crashed) := by
    intro t i hi hact
    rw [hstep t i (d.correct t i (mem_correctRobots.1 hi))]
    exact ite_eq_left_of_eq_true _ _ (eq_true hact)
  have hmin : 0 < minStep { axes_crash_one_axis_opaque with atomicAsync := true
      }.movement.movement := by
    norm_num [minStep, axes_crash_one_axis_opaque, PlaneMovement.movement]
  have hcov : ∀ i, i ∉ correctRobots d.crashed → oth i ∈ correctRobots d.crashed := by
    intro i hi
    have hic : i ∈ d.crashed := by
      by_contra hn
      exact hi (mem_correctRobots.2 hn)
    exact mem_correctRobots.2 (not_both_crashed hd1 i hic)
  have hc : ∃ c, c ∈ correctRobots d.crashed := by
    by_cases h0 : (0 : Fin 2) ∈ correctRobots d.crashed
    · exact ⟨0, h0⟩
    · exact ⟨oth 0, hcov 0 h0⟩
  obtain ⟨c, hc⟩ := hc
  exact run_gathers hM hF hfair hmin hc

/-- **Row 88, `crash-one-axis-opaque`, [Bhagat2016Faulttolerant] — superseded 11 Nov 2026.**  Under the **atomic-round** reading of ASYNC
(`{ axes_crash_one_axis_opaque with atomicAsync := true }`); the proof is a round proof (per-step
    invariants and a
distance potential), so the row is STATED ONLY under the event semantics.  The
program of two oblivious robots (no colour) gathers the correct robots in every admitted run of
every instance of its team, despite up to one crash. -/
theorem proof_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_fixed_ssync :
    Claim (compose { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque)) (Bound.finite) (Bound.atMost (fun _ => 0)) (Bound.finite)
        (Bound.finite) :=
  ⟨oaAlgo, trivial, fun _ => le_rfl, trivial, trivial, ⟨⟨⟨2, twoInst⟩, show 2 ≤ 2 from le_rfl,
      trivial, trivial⟩, rfl⟩,
    fun w hw => oa_solves_ssync w hw.symm⟩

/-- **Row 89, `crash-one-axis-opaque`: the colour complexity is `0` — superseded 11 Nov 2026.**  Under the **atomic-round** reading of ASYNC
(`{ axes_crash_one_axis_opaque with atomicAsync := true }`); the proof is a round proof (per-step
    invariants and a
distance potential), so the row is STATED ONLY under the event semantics.  The
upper half is the program of two oblivious robots; the lower half is `0 ≤ c`. -/
theorem proof_optimal_colours_crash_one_axis_opaque_fixed_ssync :
    ColourComplexityIs (compose { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque)) 0 :=
  ⟨⟨oaAlgo, le_rfl, ⟨⟨⟨2, twoInst⟩, show 2 ≤ 2 from le_rfl, trivial, trivial⟩, rfl⟩, fun w hw =>
      oa_solves_ssync w hw.symm⟩,
    fun _ _ => Nat.zero_le _⟩

/-- **Row 88 on the exact-two sub-family of the uniform model** (`(composeT {
  axes_crash_one_axis_opaque with atomicAsync := true } goal_crash_one_axis_opaque (partsOf {
  axes_crash_one_axis_opaque with atomicAsync := true } goal_crash_one_axis_opaque)
  (memoryOf_access _))`
is `assembleT` since 6 Nov 2026): the uniformization of the two-robot program meets the goal on
every instance of team two, with no colour.  A sub-family result, not the all-team row. -/
theorem proof_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_team2_ssync :
    ClaimT (composeT { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque) (memoryOf_access _)) (Bound.exact 2) (Bound.atMost (fun
        _ => 0)) .finite
      .finite :=
  composeT_claim_exact_of_solver _ _ oaAlgo 0 le_rfl
    ⟨⟨⟨2, twoInst⟩, show 2 ≤ 2 from le_rfl, trivial, trivial⟩, rfl⟩
    (fun w hw => oa_solves_ssync w hw.symm)

/-- **Row 89 on the exact-two sub-family**: colour complexity `0`. -/
theorem proof_optimal_colours_crash_one_axis_opaque_team2_ssync :
    ColourComplexityIsT (composeT { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque) (memoryOf_access _)) 0 (Bound.exact 2) :=
  ⟨proof_Bhagat2016Faulttolerant_crash_one_axis_opaque_0_team2_ssync,
    fun _ _ ⟨w, hw⟩ _ => ⟨w, hw, Nat.zero_le _⟩⟩

/-- **The model is not trivial**: the instance of two robots on one horizontal line, at
`(0,0)` and `(1,0)`, is admitted, and in it the robots must move -- the configuration is not
gathered at the start. -/
theorem crash_one_axis_opaque_instance :
    ∃ hwf : (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
        goal_crash_one_axis_opaque).WellFormed { axes_crash_one_axis_opaque with atomicAsync :=
        true } goal_crash_one_axis_opaque
        ⟨2, twoInst⟩,
      (compose { axes_crash_one_axis_opaque with atomicAsync := true } goal_crash_one_axis_opaque
          (partsOf { axes_crash_one_axis_opaque with atomicAsync := true }
          goal_crash_one_axis_opaque)).admits oaAlgo ⟨⟨2, twoInst⟩, hwf⟩ ∧
        twoInst.start 0 ≠ twoInst.start 1 :=
  ⟨⟨show 2 ≤ 2 from le_rfl, trivial, trivial⟩, rfl, twoPoints_ne⟩

end

end MobilityMatters.Survey.Gathering.OneAxisCrashTwo
