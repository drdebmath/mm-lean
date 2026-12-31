module

public import MobilityMatters.Survey.PatternFormation.Scope
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
# Pattern formation: two robots with a common compass, the pattern read as an input

Since the assembler change of 5 Nov 2026 (`Assemble/Plane.lean`, `PlaneProgram`), the
program of a pattern-formation model reads the pattern of the instance, in the robot's own
coordinates.  This file gives the first program of the family that **uses** it: a program
of two robots for the variants with a **common compass** and **patterns that may have a
point of multiplicity** (`opaque-lights-compass`, `opaque-oblivious-compass`, and the
transparent twin `Scope.model_compass_multiset`).

A pattern of two points is either two distinct points or one point taken twice.

* **Two distinct points**: the robots start on two distinct points (the instances of the
  family have injective starts), and any two distinct points are directly similar to any two
  distinct points (`Scope.two_points_direct`); the robots stay where they are.
* **One point taken twice**: the robots must gather and stay.  With a common compass the
  two robots agree on the lexicographic order of the points (`LexLt`, read in a frame whose
  rotation is the identity: `lexLt_toLocal`).  The robot at the smaller point stays; the
  other one moves towards it.  A move ends on the segment towards the target, so the
  order is kept, and a non-rigid move travels at least `δ` or reaches the target, so the
  distance drops by `δ` at every activation of the follower; the schedule is fair, so the
  follower reaches the leader (`follower_arrives`), and from then on both robots see one
  point and stay.

**Event semantics of ASYNC** (11 Nov 2026, section *Event* below): with rigid moves the
program also works in the event runs of `Assemble/PlaneEventModel.lean`, where a robot may move
on a stale snapshot: every target computed from a snapshot of a reachable configuration is the
leader's point (`LInv`, `linv_run`), so the follower's first completed *Move* ends on it
(`ct_solves_event`, `ct_solves_any`).  The round proof `ct_solves` is kept for the atomic-round
reading (`axes.atomicAsync = true`) and non-rigid moves.

What this is **not**: the survey's results for these variants are for every `n`
([Bose2021Opaque]: `n ≥ 1` robots, opaque, with lights; the impossibility for oblivious
opaque robots holds for `n = 3k + 2`, `k > 1`).  The models' claims are per team
(`admits alg w := alg.1 = w.1.1`), and team 2 is degenerate: the only pattern that needs
any move is the point taken twice, i.e. gathering two robots with a common compass.  The
rows are booked `PROVED (TEAM 2)` (row 21) or recorded as a shape refutation (rows 22–24:
the unscoped impossibility `Question` of `opaque-oblivious-compass` is false at team 2,
which says nothing about the survey's teams `3k + 2`).

**Legacy engine (16 Nov 2026, task 90).**  This file no longer imports the legacy assembler
`Assemble/Plane.lean`: its generic statements are stated over the composed model of the parts of
the axes, `compose axes goal (partsOf axes goal)` (the legacy `assemble axes goal`), with the parts'
readings (`partsOf`, `bodyOf`, `framesOf`, …), and the fixed-variant ones over the generated
parts; each changed statement is proved equivalent to its legacy form in
`Assemble/Plane/RestateCheck.lean`.
-/

namespace MobilityMatters.Survey.PatternFormation.CompassTwo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Schedule MobilityMatters.Formalization MobilityMatters.Plane
  MobilityMatters.Specs
open MobilityMatters.Survey.PatternFormation.Models MobilityMatters.Survey.PatternFormation.Scope
open MobilityMatters.Survey.PatternFormation (SimilarToDirect IsDirectSimilarity signedArea
  StoppedFrom)
open MobilityMatters.Assemble.Plane.Compose (compose Parts)
open MobilityMatters.Assemble.Plane.SplitCheck (partsOf framesOf schedulerOf algorithmOf
  memoryOf_access goalOf_patternFormation faultsOf_none)

noncomputable section

/-! ## The lexicographic order, read with a common compass -/

/-- The **lexicographic order** of the points of the plane: first the abscissa, then the
ordinate. -/
def LexLt (a b : P) : Prop := a 0 < b 0 ∨ (a 0 = b 0 ∧ a 1 < b 1)

/-- `LexLt` is irreflexive: no point `a : P` is lexicographically smaller than itself,
since that would require `a 0 < a 0`, or `a 0 = a 0` together with `a 1 < a 1`. -/
theorem lexLt_irrefl (a : P) : ¬ LexLt a a := by
  rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h

/-- `LexLt` is asymmetric: if `a` is lexicographically smaller than `b`, then `b` is
not lexicographically smaller than `a`. -/
theorem lexLt_asymm {a b : P} (h : LexLt a b) : ¬ LexLt b a := by
  rintro (h' | ⟨h1, h2⟩) <;> rcases h with h | ⟨h3, h4⟩ <;> linarith

/-- Two points `a b : P` are equal when their coordinates agree: `a 0 = b 0` and
`a 1 = b 1`. -/
theorem ext_P {a b : P} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- `LexLt` is total on distinct points: for `a b : P` with `a ≠ b`, exactly the
first-coordinate comparison, or, when the first coordinates agree, the
second-coordinate comparison, makes one of them lexicographically smaller. -/
theorem lexLt_total {a b : P} (h : a ≠ b) : LexLt a b ∨ LexLt b a := by
  rcases lt_trichotomy (a 0) (b 0) with h0 | h0 | h0
  · exact Or.inl (Or.inl h0)
  · rcases lt_trichotomy (a 1) (b 1) with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h0, h1⟩)
    · exact absurd (ext_P h0 h1) h
    · exact Or.inr (Or.inr ⟨h0.symm, h1⟩)
  · exact Or.inr (Or.inl h0)

/-- The local coordinates of a point in a frame whose rotation is the identity. -/
theorem toLocal_coord (F : Frame) (hR : F.R = 1) (x : P) (j : Fin 2) :
    F.toLocal x j = F.scale * (x j - F.origin j) := by
  simp [Frame.toLocal, hR, Matrix.one_mulVec]

/-- **With a common compass the robots agree on the lexicographic order**: a frame whose
rotation is the identity translates and scales by a positive factor. -/
theorem lexLt_toLocal (F : Frame) (hR : F.R = 1) (a b : P) :
    LexLt (F.toLocal a) (F.toLocal b) ↔ LexLt a b := by
  have hs := F.scale_pos
  simp only [LexLt, toLocal_coord F hR]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · left; nlinarith
    · right
      refine ⟨?_, by nlinarith⟩
      have := mul_left_cancel₀ hs.ne' h1
      linarith
  · rintro (h | ⟨h1, h2⟩)
    · left; nlinarith
    · right; refine ⟨by rw [h1], by nlinarith⟩

/-! ## The program -/

/-- The pattern is **one point taken twice**. -/
def Doubled (F : Multiset P) : Prop := ∃ q, F = q ::ₘ q ::ₘ 0

/-- The points a robot sees, at every level of multiplicity detection. -/
def seenPoints : (d : Multiplicity) → Multiplicity.View d P → Finset P
  | .none, s => s
  | .weak, s => s.image Prod.fst
  | .strong, s => s.support

open Classical in
/-- The **destination**, in the robot's own coordinates: when the pattern is one point
taken twice and the robot sees a point lexicographically smaller than its own, it goes
there; otherwise it stays. -/
def dest (F : Multiset P) (own : P) (seen : Finset P) : P :=
  if h : Doubled F ∧ ∃ x ∈ seen, LexLt x own then Classical.choose h.2 else own

/-- The program, for every memory: the destination `dest`, the first colour, the constant
state. -/
def ctCompute (m : PlaneMemory) (d : Multiplicity) (F : Multiset P)
    (v : planeView d m.access 1 2) : planeState m × planeLight m.access 1 × P :=
  match m with
  | .oblivious => ((), (), dest F v.own (seenPoints d v.seen))
  | .fsta => (fun _ => false, ⟨0, by decide⟩, dest F v.own (seenPoints d v.seen))
  | .fcom => (fun _ => false, ⟨0, by decide⟩, dest F v.own (seenPoints d v.seen))
  | .lights => (fun _ => false, ⟨0, by decide⟩, dest F v.own (seenPoints d v.seen))

/-- **The program of two robots**, which reads the pattern. -/
def ctProgram (axes : PlaneAxes) : PlaneProgram axes 2 where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun F v => ctCompute axes.memory axes.multiplicity.level F v

/-- The program is **admissible** for every deterministic variant whose team admits two
robots: its system is the one of the idle program, and it does not read the state. -/
theorem ctProgram_admissible (axes : PlaneAxes) (goal : PlaneGoal)
    (hdet : axes.algorithm = .deterministic) (hT : TeamOk goal.team 2) :
    (partsOf axes goal).Admissible axes goal (ctProgram axes) := by
  refine ⟨((partsOf axes goal).idle_algoAdmissible (memoryOf_access _) hT).1, fun F => ?_, hT⟩
  show (algorithmOf axes.algorithm).holds _
  rw [hdet]
  intro s s' v
  rfl

/-! ## One round of the program -/

/-- The move of a robot from `p` towards `D`, under a movement: rigid moves reach `D`. -/
def moved (mv : Movement) (τ : ℝ) (p D : P) : P :=
  match mv with
  | .rigid => D
  | .nonRigid δ => stopPoint p D τ δ

/-- A move from `p` towards the same point `p` stays at `p`, for either movement
`mv : Movement` and any travel parameter `τ`. -/
theorem moved_self (mv : Movement) (τ : ℝ) (p : P) : moved mv τ p p = p := by
  cases mv with
  | rigid => rfl
  | nonRigid δ => exact stopPoint_same p τ δ

/-- A move from `p` towards `D` ends on the segment `segment ℝ p D` between `p` and
`D`, for either movement `mv : Movement` and any travel parameter `τ`. -/
theorem moved_mem_segment (mv : Movement) (τ : ℝ) (p D : P) :
    moved mv τ p D ∈ segment ℝ p D := by
  cases mv with
  | rigid => exact right_mem_segment ℝ p D
  | nonRigid δ => exact stopPoint_mem_segment p D τ δ

/-- The minimum length of a move that does not reach its target. -/
def minStep : Movement → ℝ
  | .rigid => 1
  | .nonRigid δ => δ

/-- A move from `p` towards `D` either reaches `D` or travels at least `minStep mv`:
the minimum length of a move that does not reach its target. -/
theorem moved_reaches_or_far (mv : Movement) (τ : ℝ) (p D : P) :
    moved mv τ p D = D ∨ minStep mv ≤ dist p (moved mv τ p D) := by
  cases mv with
  | rigid => exact Or.inl rfl
  | nonRigid δ => exact stopPoint_reaches_or_far p D τ δ

/-- The global destination of a robot at `p` whose partner is at `o`: the partner's point,
when the pattern is one point taken twice and the partner is lexicographically smaller;
its own point otherwise. -/
def globalDest (F : Multiset P) (p o : P) : P := by
  classical
  exact if Doubled F ∧ LexLt o p then o else p

/-- The other robot. -/
def oth (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

/-- The partner `oth i` of a robot `i : Fin 2` in a team of two is never `i` itself. -/
theorem oth_ne (i : Fin 2) : oth i ≠ i := by
  fin_cases i <;> decide

/-- With unlimited visibility, the robots visible to `i` are exactly the other robot
`oth i`: the set `{oth i}`, for any positions `pos : Fin 2 → P`. -/
theorem visibleRobots_two (pos : Fin 2 → P) (i : Fin 2) :
    visibleRobots .unlimited pos i = {oth i} := by
  ext j
  fin_cases i <;> fin_cases j <;> simp [visibleRobots, Visibility.Sees, SeesUnlimited, oth]

/-- The local-coordinate map `F.toLocal` of a frame `F` is injective: equal local
coordinates come from equal points, since `F.toGlobal` is its inverse. -/
theorem toLocal_injective (F : Frame) : Function.Injective F.toLocal := fun a b h => by
  rw [← F.toGlobal_toLocal a, h, F.toGlobal_toLocal]

/-- The points a robot of two sees, without multiplicity detection and with unlimited
visibility: its own and its partner's. -/
theorem seen_two (F : Frame) (pos : Fin 2 → P) (i : Fin 2) :
    seenPoints .none (Multiplicity.observe .none (visiblePositions .unlimited F pos i)) =
      {F.toLocal (pos i), F.toLocal (pos (oth i))} := by
  ext x
  show x ∈ Multiplicity.observe .none (visiblePositions .unlimited F pos i) ↔ _
  rw [Multiplicity.observe_none_mem]
  simp [visiblePositions, visibleRobots_two]

/-- **The global destination of the program**, in a frame of the common compass. -/
theorem toGlobal_dest (Fr : Frame) (hR : Fr.R = 1) (F : Multiset P) (pos : Fin 2 → P)
    (i : Fin 2) :
    Fr.toGlobal (dest F (Fr.toLocal (pos i))
      (seenPoints .none (Multiplicity.observe .none (visiblePositions .unlimited Fr pos i)))) =
      globalDest F (pos i) (pos (oth i)) := by
  classical
  rw [seen_two]
  have key : ∀ hx : ∃ x ∈ ({Fr.toLocal (pos i), Fr.toLocal (pos (oth i))} : Finset P),
      LexLt x (Fr.toLocal (pos i)), Classical.choose hx = Fr.toLocal (pos (oth i)) := by
    intro hx
    have hch := Classical.choose_spec hx
    rcases Finset.mem_insert.1 hch.1 with h | h
    · have h2 := hch.2
      rw [h] at h2
      exact absurd h2 (lexLt_irrefl _)
    · exact Finset.mem_singleton.1 h
  unfold dest globalDest
  split_ifs with h1 h2 h2
  · rw [key, Frame.toGlobal_toLocal]
  · exfalso
    obtain ⟨x, hx, hxl⟩ := h1.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact lexLt_irrefl _ hxl
    · exact h2 ⟨h1.1, (lexLt_toLocal Fr hR _ _).1 hxl⟩
  · exact absurd ⟨h2.1, ⟨Fr.toLocal (pos (oth i)), by simp, (lexLt_toLocal Fr hR _ _).2 h2.2⟩⟩ h1
  · exact Frame.toGlobal_toLocal _ _

/-- The *Move* phase of the plane, read as `moved`. -/
theorem planeMove_eq_moved {L : Type} (mv : Movement) (adv : PlaneAdv 2) (cfg : Fin 2 → P × L)
    (i : Fin 2) (a : P) :
    planeMove mv adv cfg i a = moved mv (adv.travel i) (cfg i).1 ((adv.frames i).toGlobal a) := by
  cases mv <;> rfl

open Classical in
/-- **One round of the program**: an active robot moves from its point towards its global
destination; an inactive one stays. -/
theorem ct_step_pos (axes : PlaneAxes) (hm : axes.multiplicity = .none)
    (hv : axes.visibility = .unlimited) (F : Multiset P) (A : Set (Fin 2)) (adv : PlaneAdv 2)
    (hR : ∀ i, (adv.frames i).R = 1)
    (c : Configuration (PlaneAlgo.system axes ((ctProgram axes).at F)) (planeState axes.memory))
    (i : Fin 2) :
    (step (PlaneAlgo.system axes ((ctProgram axes).at F))
      (PlaneAlgo.algorithm axes ((ctProgram axes).at F)) A adv c i).1.1 =
      if i ∈ A then moved axes.movement.movement (adv.travel i) (c i).1.1
        (globalDest F (c i).1.1 (c (oth i)).1.1) else (c i).1.1 := by
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]
    rw [step_active_position _ _ A adv c hi]
    obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
      faults, faultBudget, algorithm, ids, crashAllButOne,
      recorded, cgs, cgsv, atomicAsync, unit, keepLight, terminate, unrecorded, fatBoundarySight⟩ := axes
    simp only at hm hv
    subst hm hv
    have hdest : ((PlaneAlgo.algorithm _ ((ctProgram _).at F)).compute (c i).2
        ((PlaneAlgo.system _ ((ctProgram _).at F)).look adv (fun j => (c j).1) i)).2.2 =
        dest F ((adv.frames i).toLocal (c i).1.1)
          (seenPoints .none (Multiplicity.observe .none
            (visiblePositions .unlimited (adv.frames i) (fun j => (c j).1.1) i))) := by
      cases opacity with
      | transparent => cases memory <;> rfl
      | «opaque» =>
        -- two robots never hide each other (`sightPositions_two`)
        have hsp := sightPositions_routed_two .unlimited body fatBoundarySight (adv.frames i) (fun j => (c j).1.1) i
        cases memory <;>
          exact congrArg (fun S => dest F ((adv.frames i).toLocal (c i).1.1)
            (seenPoints .none (Multiplicity.observe .none S))) hsp
    rw [hdest]
    refine (planeMove_eq_moved _ adv (fun j => (c j).1) i _).trans ?_
    congr 1
    exact toGlobal_dest (adv.frames i) (hR i) F (fun j => (c j).1.1) i
  · simp only [step, hi, ↓reduceIte]

/-! ## The run, read on the positions -/

section Run

variable (F : Multiset P) (mv : Movement) (σ : RoundSchedule (Fin 2)) (τ : ℕ → Fin 2 → ℝ)
  (x : ℕ → Fin 2 → P)

open Classical in
/-- The positions of a fault-free run of the program: an active robot moves towards its
global destination, an inactive one stays. -/
def Follows : Prop :=
  ∀ t i, x (t + 1) i = if i ∈ σ t then moved mv (τ t i) (x t i)
    (globalDest F (x t i) (x t (oth i))) else x t i

/-- Taking the partner twice returns the original robot: `oth (oth i) = i` for
`i : Fin 2`. -/
theorem oth_oth (i : Fin 2) : oth (oth i) = i := by
  fin_cases i <;> rfl

/-- A robot at `p` whose partner is also at `p` has global destination `p` for the
pattern `F`: the partner is not lexicographically smaller than the robot itself,
so `globalDest F p p = p`. -/
theorem globalDest_self (p : P) : globalDest F p p = p := by
  unfold globalDest
  split_ifs with h
  · rfl
  · rfl

theorem globalDest_follow (hD : Doubled F) {p o : P} (h : LexLt o p) : globalDest F p o = o := by
  unfold globalDest
  split_ifs with hc
  · rfl
  · exact absurd ⟨hD, h⟩ hc

theorem globalDest_not_doubled (hD : ¬ Doubled F) (p o : P) : globalDest F p o = p := by
  unfold globalDest
  split_ifs with h
  · exact absurd h.1 hD
  · rfl

/-- **When the pattern is two distinct points, nobody moves.** -/
theorem const_of_not_doubled (hf : Follows F mv σ τ x) (hD : ¬ Doubled F) :
    ∀ t, x t = x 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [hf t i, globalDest_not_doubled F hD, moved_self]
    split_ifs <;> rw [ih]

/-- The coordinates of a point of a segment. -/
theorem segment_coord {p D z : P} (hz : z ∈ segment ℝ p D) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ ∀ j, z j - D j = a * (p j - D j) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  refine ⟨a, b, ha, hb, hab, fun j => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have : b = 1 - a := by linarith
  subst this
  ring

/-- **A move towards the leader keeps the order**: it ends at the leader, or still
lexicographically above it. -/
theorem lex_of_segment {l f z : P} (hlf : LexLt l f) (hz : z ∈ segment ℝ f l) :
    z = l ∨ LexLt l z := by
  obtain ⟨a, b, ha, -, -, hcoord⟩ := segment_coord hz
  rcases ha.lt_or_eq with ha | ha
  · right
    have h0 := hcoord 0
    have h1 := hcoord 1
    rcases hlf with h | ⟨he, hl⟩
    · left; nlinarith
    · right
      refine ⟨?_, by nlinarith⟩
      rw [he] at h0; linarith
  · left
    subst ha
    exact ext_P (by have := hcoord 0; linarith) (by have := hcoord 1; linarith)

/-- The leader and the follower. -/
structure Inv (a : Fin 2) (l : P) (y : Fin 2 → P) : Prop where
  leader : y a = l
  follower : y (oth a) = l ∨ LexLt l (y (oth a))

/-- **The invariant is kept by every round**: the leader stays, the follower moves towards
it (or stays) and stays above it. -/
theorem inv_step (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2} {l : P} {t : ℕ}
    (hI : Inv a l (x t)) : Inv a l (x (t + 1)) := by
  obtain ⟨hl, hfo⟩ := hI
  have hleader : globalDest F (x t a) (x t (oth a)) = x t a := by
    unfold globalDest
    split_ifs with h
    · exfalso
      rw [hl] at h
      rcases hfo with h' | h'
      · rw [h'] at h; exact lexLt_irrefl _ h.2
      · exact lexLt_asymm h' h.2
    · rfl
  refine ⟨?_, ?_⟩
  · rw [hf t a, hleader, moved_self]
    split_ifs <;> exact hl
  · rw [hf t (oth a), oth_oth]
    split_ifs with hact
    · rcases hfo with h' | h'
      · left
        rw [h', hl, globalDest_self, moved_self]
      · have hg : globalDest F (x t (oth a)) (x t a) = l := by
          rw [globalDest_follow F hD (by rw [hl]; exact h'), hl]
        rw [hg]
        exact lex_of_segment h' (moved_mem_segment _ _ _ _)
    · exact hfo

/-- The invariant holds in every round. -/
theorem inv_all (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2} {l : P}
    (h0 : Inv a l (x 0)) : ∀ t, Inv a l (x t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact inv_step F mv σ τ x hf hD ih

/-- **The distance of the follower to the leader**: it never grows, and it drops by the
minimum step at every activation of the follower that does not end at the leader. -/
theorem dist_step (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2} {l : P}
    (hinv : ∀ t, Inv a l (x t)) (t : ℕ) :
    dist (x (t + 1) (oth a)) l ≤ dist (x t (oth a)) l ∧
      (oth a ∈ σ t → x (t + 1) (oth a) = l ∨
        dist (x (t + 1) (oth a)) l ≤ dist (x t (oth a)) l - minStep mv) := by
  have hfo := (hinv t).follower
  have hl := (hinv t).leader
  rcases hfo with h' | h'
  · -- the follower is at the leader, and stays there
    have hstay : x (t + 1) (oth a) = l := by
      rcases (inv_step F mv σ τ x hf hD (hinv t)).follower with h | h
      · exact h
      · rw [hf t (oth a), oth_oth, h', hl, globalDest_self, moved_self] at h
        split_ifs at h <;> exact absurd h (lexLt_irrefl _)
    rw [hstay, h']
    exact ⟨le_rfl, fun _ => Or.inl rfl⟩
  · have hg : globalDest F (x t (oth a)) (x t a) = l := by
      rw [globalDest_follow F hD (by rw [hl]; exact h'), hl]
    by_cases hact : oth a ∈ σ t
    · have hx : x (t + 1) (oth a) = moved mv (τ t (oth a)) (x t (oth a)) l := by
        rw [hf t (oth a), oth_oth]
        simp only [hact, ↓reduceIte]
        rw [hg]
      have hseg := moved_mem_segment mv (τ t (oth a)) (x t (oth a)) l
      have hsum := dist_add_dist_of_mem_segment hseg
      rw [← hx] at hsum
      refine ⟨by linarith [dist_nonneg (x := x t (oth a)) (y := x (t + 1) (oth a))], fun _ => ?_⟩
      rcases moved_reaches_or_far mv (τ t (oth a)) (x t (oth a)) l with h | h
      · left; rw [hx, h]
      · right; rw [← hx] at h; linarith
    · have hx : x (t + 1) (oth a) = x t (oth a) := by
        rw [hf t (oth a)]
        simp only [hact, ↓reduceIte]
      rw [hx]
      exact ⟨le_rfl, fun h => absurd h hact⟩

/-- The distance never grows. -/
theorem dist_mono (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2} {l : P}
    (hinv : ∀ t, Inv a l (x t)) {t t' : ℕ} (htt : t ≤ t') :
    dist (x t' (oth a)) l ≤ dist (x t (oth a)) l := by
  induction htt with
  | refl => exact le_rfl
  | step _ ih => exact (dist_step F mv σ τ x hf hD hinv _).1.trans ih

/-- **The follower reaches the leader**, under a fair schedule and a positive minimum
step. -/
theorem follower_arrives (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2} {l : P}
    (hinv : ∀ t, Inv a l (x t)) (hfair : σ.Fair) (hmin : 0 < minStep mv) :
    ∃ T, x T (oth a) = l := by
  have key : ∀ n : ℕ, ∃ t, x t (oth a) = l ∨
      dist (x t (oth a)) l ≤ dist (x 0 (oth a)) l - n * minStep mv := by
    intro n
    induction n with
    | zero => exact ⟨0, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      rcases ht with ht | ht
      · exact ⟨t, Or.inl ht⟩
      · obtain ⟨t', htt', hact⟩ := hfair (oth a) t
        have hmono := dist_mono F mv σ τ x hf hD hinv htt'
        rcases (dist_step F mv σ τ x hf hD hinv t').2 hact with h | h
        · exact ⟨t' + 1, Or.inl h⟩
        · refine ⟨t' + 1, Or.inr ?_⟩
          push_cast
          linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (dist (x 0 (oth a)) l / minStep mv)
  obtain ⟨t, ht⟩ := key n
  rcases ht with ht | ht
  · exact ⟨t, ht⟩
  · exfalso
    have h1 : dist (x 0 (oth a)) l < n * minStep mv := by
      rwa [div_lt_iff₀ hmin] at hn
    linarith [dist_nonneg (x := x t (oth a)) (y := l)]

/-- **The two robots gather and stay**: from some round on both robots are at the
leader's starting point. -/
theorem gathers (hf : Follows F mv σ τ x) (hD : Doubled F) {a : Fin 2}
    (hlt : LexLt (x 0 a) (x 0 (oth a))) (hfair : σ.Fair) (hmin : 0 < minStep mv) :
    ∃ T, ∀ t ≥ T, x t = fun _ => x 0 a := by
  have hinv := inv_all F mv σ τ x hf hD (a := a) (l := x 0 a) ⟨rfl, Or.inr hlt⟩
  obtain ⟨T, hT⟩ := follower_arrives F mv σ τ x hf hD hinv hfair hmin
  refine ⟨T, fun t ht => ?_⟩
  have hd := dist_mono F mv σ τ x hf hD hinv ht
  rw [hT, dist_self] at hd
  have hft : x t (oth a) = x 0 a := dist_le_zero.1 hd
  funext i
  by_cases hi : i = a
  · rw [hi]; exact (hinv t).leader
  · have : i = oth a := by fin_cases i <;> fin_cases a <;> simp_all [oth]
    rw [this]; exact hft

end Run

/-! ## The goal -/

/-- A translation is a direct similarity. -/
theorem translate_isDirect (v : P) : IsDirectSimilarity (fun y => y + v) := by
  refine ⟨1, one_pos, fun a b => by simp, fun a b c => ?_⟩
  simp only [signedArea, PiLp.add_apply]
  ring

/-- **Two robots at one point form the pattern of one point taken twice**, by a
translation. -/
theorem doubled_direct (l q : P) : SimilarToDirect (fun _ => l : Config 2) (q ::ₘ q ::ₘ 0) := by
  refine ⟨fun y => y + (l - q), translate_isDirect _, ?_⟩
  show Finset.univ.val.map (fun _ : Fin 2 => l) = (q ::ₘ q ::ₘ 0).map _
  rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, Fin.univ_val_map]
  simp only [add_sub_cancel]
  rfl

/-- **The goal holds when the configuration is eventually constant and directly similar to
the pattern**, for every deterministic reading of the goal. -/
theorem holdsRun_of_const (axes : PlaneAxes) (goal : PlaneGoal) (hfl : axes.faults = .none)
    (hfam : goal.family = .patternFormation) (hread : goal.reading ≠ .multiplicity)
    (hfatr : goal.reading ≠ .fat) {k : ℕ}
    {alg : PlaneAlgo axes k} (e : PlaneRun axes alg) (F : Multiset P) (c : Config k) (T : ℕ)
    (hc : ∀ t ≥ T, (fun i => (e.conf t i).1.1) = c) (hsim : SimilarToDirect c F) :
    ((partsOf axes goal).readings axes goal).goalRun _ _ e F := by
  have hsim' : SimilarTo c F := by
    obtain ⟨σ', ⟨r, hr, hd, -⟩, hm⟩ := hsim
    exact ⟨σ', ⟨r, hr, hd⟩, hm⟩
  show (partsOf axes goal).goal.holdsRun (partsOf axes goal).faults e F
  rw [show (partsOf axes goal).goal = _ from goalOf_patternFormation hfam,
    show (partsOf axes goal).faults = _ from faultsOf_none hfl]
  show patternFormationHolds goal.reading (fun t i => (e.conf t i).1.1) F
  obtain ⟨family, reading, measure, team, gk, ps⟩ := goal
  cases reading with
  | goal =>
      exact ⟨T, fun t ht => by
        show SimilarTo (fun i => (e.conf t i).1.1) _
        rw [hc t ht]; exact hsim'⟩
  | direct =>
      exact ⟨T, fun t ht => by
        show SimilarToDirect (fun i => (e.conf t i).1.1) _
        rw [hc t ht]; exact hsim⟩
  | terminating =>
      refine ⟨T, fun i t' ht' => ?_, ?_⟩
      · have h1 := congrFun (hc t' ht') i
        have h2 := congrFun (hc T le_rfl) i
        exact h1.trans h2.symm
      · show SimilarTo (fun i => (e.conf T i).1.1) _
        rw [hc T le_rfl]; exact hsim'
  | multiplicity => exact absurd rfl hread
  | fat => exact absurd rfl hfatr

/-- **The program of two robots solves every admitted instance** of every fault-free,
deterministic, asynchronous pattern-formation variant with a common compass, no
multiplicity detection, unlimited visibility and a positive minimum step of the moves,
whose team admits two robots, for the deterministic readings of the goal -- whatever the
pattern: two distinct points (the robots stay), or one point taken twice (they gather). -/
theorem ct_solves (axes : PlaneAxes) (goal : PlaneGoal) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfatr : goal.reading ≠ .fat)
    (hfl : axes.faults = .none)
    (hsch : axes.scheduler = .async) (hfr : axes.frames = .compass)
    (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hmin : 0 < minStep axes.movement.movement) (hdet : axes.algorithm = .deterministic)
    (hT : TeamOk goal.team 2) (w : (compose axes goal (partsOf axes goal)).World) (hw : w.1.1 = 2)
    (hatom : axes.atomicAsync = true) :
    (compose axes goal (partsOf axes goal)).Solves
      ⟨2, ctProgram axes, ctProgram_admissible axes goal hdet hT⟩ w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  obtain ⟨hcard, hinj, -⟩ := pf_of_wellFormed hfam hwf
  refine ⟨rfl, ?_⟩
  -- a round proof: it holds for the atomic-round reading of ASYNC only (11 Nov 2026)
  rw [if_neg (fun h => by have h2 := h.2; rw [hatom] at h2; exact Bool.noConfusion h2)]
  intro h e he0 hs hfr' hfl'
  have hnf : NoFaults e := ((partsOf axes goal).none_holdsRun e (faultsOf_none hfl)).1 hfl'
  have hfair : e.sched.Fair := by
    have hs' : (schedulerOf axes.scheduler).round e := hs
    rw [hsch] at hs'
    exact hs'.1
  have hR : ∀ t i, ((e.adv t).frames i).R = 1 := by
    intro t i
    have this : _ ∈ (framesOf axes.frames).group.frames :=
      (partsOf axes goal).frames_allowed hfr' t i
    rw [hfr] at this
    exact mem_compassFrames_similarity.1 this
  let F := inst.pattern
  let x : ℕ → Fin 2 → P := fun t i => (e.conf t i).1.1
  have hf : Follows F axes.movement.movement e.sched (fun t i => (e.adv t).travel i) x := by
    intro t i
    have h1 := congrArg (fun c => c.1.1) (hnf t i)
    simp only at h1
    show (e.conf (t + 1) i).1.1 = _
    rw [h1, ct_step_pos axes hm hv F (e.sched t) (e.adv t) (hR t) (e.conf t) i]
  have hx0 : ∀ i, x 0 i = inst.start i := by
    intro i
    show (e.conf 0 i).1.1 = _
    rw [he0]
    rfl
  have hne : inst.start 0 ≠ inst.start 1 := fun h' => absurd (hinj h') (by decide)
  by_cases hD : Doubled F
  · obtain ⟨q, hq⟩ := hD
    have hlt : ∃ a : Fin 2, LexLt (x 0 a) (x 0 (oth a)) := by
      rcases lexLt_total hne with h' | h'
      · exact ⟨0, by rw [hx0, hx0]; exact h'⟩
      · exact ⟨1, by rw [hx0, hx0]; exact h'⟩
    obtain ⟨a, ha⟩ := hlt
    obtain ⟨T, hT'⟩ := gathers F _ _ _ x hf ⟨q, hq⟩ ha hfair hmin
    refine holdsRun_of_const axes goal hfl hfam hread hfatr e F (fun _ => x 0 a) T
      (fun t ht => hT' t ht) ?_
    show SimilarToDirect (fun _ => x 0 a : Config 2) inst.pattern
    rw [show inst.pattern = q ::ₘ q ::ₘ 0 from hq]
    exact doubled_direct _ _
  · have hconst := const_of_not_doubled F _ _ _ x hf hD
    obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.1 hcard
    have huv' : u ≠ v := by
      intro h'
      exact hD ⟨u, by show inst.pattern = _; rw [huv, h']; rfl⟩
    refine holdsRun_of_const axes goal hfl hfam hread hfatr e F ![inst.start 0, inst.start 1] 0
      (fun t _ => ?_) ?_
    · funext i
      show x t i = _
      rw [hconst t, hx0]
      fin_cases i <;> rfl
    · show SimilarToDirect (![inst.start 0, inst.start 1] : Config 2) inst.pattern
      rw [huv]
      exact two_points_direct hne huv'


/-! ## The program under the event semantics of ASYNC (11 Nov 2026)

Under the event runs of `Assemble/PlaneEventModel.lean` a robot may move on a stale
snapshot.  The program still works, with rigid moves:

* **two distinct points**: the target of every snapshot is the robot's own point, whatever the
  frame (`ct_target_nd`), so nobody ever moves (`ERun.pos_const`);
* **one point taken twice**: the robot `a` at the lexicographically smaller point `l` is the
  leader.  The invariant `LInv` says: the leader is at `l`, the follower is at `l` or
  lexicographically after it, every snapshot records such a configuration (with frames whose
  rotation is the compass), and **every target is `l`** (`target_l`).  A target computed from a
  stale snapshot is still `l`, so the invariant is kept by every event (`linv_run`); the first
  completed *Move* of the follower ends at `l`, and from then on both robots stay at `l`
  (`stay_run`). -/

section Event

open MobilityMatters.Assemble.PlaneEvents

/-- The target of a snapshot, in the plane: the global form of the program's destination. -/
theorem ct_compute (axes : PlaneAxes) (hm : axes.multiplicity = .none)
    (hv : axes.visibility = .unlimited) (F : Multiset P) (a : PlaneAdv 2)
    (cf : Fin 2 → (PlaneAlgo.system axes ((ctProgram axes).at F)).Pos ×
      (PlaneAlgo.system axes ((ctProgram axes).at F)).Light)
    (st : planeState axes.memory) (i : Fin 2) :
    ((PlaneAlgo.system axes ((ctProgram axes).at F)).move a cf i
      ((PlaneAlgo.algorithm axes ((ctProgram axes).at F)).compute st
        ((PlaneAlgo.system axes ((ctProgram axes).at F)).look a cf i)).2.2 : P) =
      moved axes.movement.movement (a.travel i) (cf i).1
        ((a.frames i).toGlobal (dest F ((a.frames i).toLocal (cf i).1)
          (seenPoints .none (Multiplicity.observe .none
            (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i))))) := by
  obtain ⟨body, scheduler, memory, frames, movement, multiplicity, visibility, opacity,
    faults, faultBudget, algorithm, ids, crashAllButOne, recorded, cgs, cgsv, atomicAsync,
      unit, keepLight, terminate, unrecorded, fatBoundarySight⟩ := axes
  simp only at hm hv
  subst hm hv
  have hdest : ((PlaneAlgo.algorithm _ ((ctProgram _).at F)).compute st
      ((PlaneAlgo.system _ ((ctProgram _).at F)).look a cf i)).2.2 =
      dest F ((a.frames i).toLocal (cf i).1)
        (seenPoints .none (Multiplicity.observe .none
          (visiblePositions .unlimited (a.frames i) (fun j => (cf j).1) i))) := by
    cases opacity with
    | transparent => cases memory <;> rfl
    | «opaque» =>
      have hsp := sightPositions_routed_two .unlimited body fatBoundarySight (a.frames i) (fun j => (cf j).1) i
      cases memory <;>
        exact congrArg (fun S => dest F ((a.frames i).toLocal (cf i).1)
          (seenPoints .none (Multiplicity.observe .none S))) hsp
  show planeMove _ a cf i _ = _
  rw [hdest]
  exact planeMove_eq_moved _ a cf i _

/-- With a frame of the common compass, the target is the move towards the global destination. -/
theorem ct_target (axes : PlaneAxes) (hm : axes.multiplicity = .none)
    (hv : axes.visibility = .unlimited) (F : Multiset P) (a : PlaneAdv 2)
    (cf : Fin 2 → (PlaneAlgo.system axes ((ctProgram axes).at F)).Pos ×
      (PlaneAlgo.system axes ((ctProgram axes).at F)).Light)
    (st : planeState axes.memory) (i : Fin 2) (hR : (a.frames i).R = 1) :
    ((PlaneAlgo.system axes ((ctProgram axes).at F)).move a cf i
      ((PlaneAlgo.algorithm axes ((ctProgram axes).at F)).compute st
        ((PlaneAlgo.system axes ((ctProgram axes).at F)).look a cf i)).2.2 : P) =
      moved axes.movement.movement (a.travel i) (cf i).1
        (globalDest F (cf i).1 (cf (oth i)).1) := by
  rw [ct_compute axes hm hv F a cf st i]
  congr 1
  exact toGlobal_dest (a.frames i) hR F (fun j => (cf j).1) i

/-- **For two distinct points the target is the robot's own point**, whatever the frame. -/
theorem ct_target_nd (axes : PlaneAxes) (hm : axes.multiplicity = .none)
    (hv : axes.visibility = .unlimited) (F : Multiset P) (hD : ¬ Doubled F) (a : PlaneAdv 2)
    (cf : Fin 2 → (PlaneAlgo.system axes ((ctProgram axes).at F)).Pos ×
      (PlaneAlgo.system axes ((ctProgram axes).at F)).Light)
    (i : Fin 2) (st : planeState axes.memory) :
    (PlaneAlgo.system axes ((ctProgram axes).at F)).move a cf i
      ((PlaneAlgo.algorithm axes ((ctProgram axes).at F)).compute st
        ((PlaneAlgo.system axes ((ctProgram axes).at F)).look a cf i)).2.2 = (cf i).1 := by
  rw [ct_compute axes hm hv F a cf st i]
  unfold dest
  rw [dif_neg (fun h => hD h.1)]
  refine (congrArg (moved axes.movement.movement (a.travel i) ((cf i).1 : P))
    (Frame.toGlobal_toLocal (a.frames i) ((cf i).1 : P))).trans ?_
  exact moved_self _ _ _

theorem seg_self {x z : P} (h : z ∈ segment ℝ x x) : z = x := by
  rwa [segment_same, Set.mem_singleton_iff] at h

theorem seg_ll {x y z l : P} (hx : x = l) (hy : y = l) (h : z ∈ segment ℝ x y) : z = l := by
  subst hx hy
  exact seg_self h

/-- The other robot of two is the leader when the robot is not. -/
theorem oth_of_ne {j a : Fin 2} (h : j ≠ a) : oth j = a := by
  fin_cases j <;> fin_cases a <;> simp_all [oth]

theorem globalDest_stay {p o : P} (h : ¬ LexLt o p) : globalDest F p o = p := by
  unfold globalDest
  split_ifs with hc
  · exact absurd hc.2 h
  · rfl

/-- Where robot `j` may stand when `a` is the leader at `l`. -/
def Rpos (a : Fin 2) (l : P) (j : Fin 2) (z : P) : Prop := (j = a → z = l) ∧ (z = l ∨ LexLt l z)

theorem rpos_l (a : Fin 2) (l : P) (j : Fin 2) : Rpos a l j l := ⟨fun _ => rfl, Or.inl rfl⟩

theorem rpos_seg {a : Fin 2} {l : P} {j : Fin 2} {p z : P} (hp : Rpos a l j p)
    (hz : z ∈ segment ℝ p l) : Rpos a l j z := by
  rcases hp.2 with h | h
  · rw [h, segment_same, Set.mem_singleton_iff] at hz
    rw [hz]
    exact rpos_l a l j
  · refine ⟨fun hj => ?_, lex_of_segment h hz⟩
    exfalso
    rw [hp.1 hj] at h
    exact lexLt_irrefl _ h

/-- **Every target is the leader's point**, when the snapshot is a configuration of the
invariant. -/
theorem target_l (hD : Doubled F) {a : Fin 2} {l : P} {cf : Fin 2 → P}
    (h : ∀ i, Rpos a l i (cf i)) (j : Fin 2) : globalDest F (cf j) (cf (oth j)) = l := by
  by_cases hj : j = a
  · subst hj
    have h1 : cf j = l := (h j).1 rfl
    rw [h1]
    rcases (h (oth j)).2 with h2 | h2
    · rw [h2]; exact globalDest_self F l
    · exact globalDest_stay (lexLt_asymm h2)
  · have ho := oth_of_ne hj
    have h1 : cf (oth j) = l := (h (oth j)).1 ho
    rw [h1]
    rcases (h j).2 with h2 | h2
    · rw [h2]; exact globalDest_self F l
    · exact globalDest_follow F hD h2

variable (axes : PlaneAxes) (F : Multiset P)

/-- **The invariant of the event run** when the pattern is one point taken twice: robot `a`,
the leader, is at `l`; every robot stands where `Rpos` allows; every snapshot records such a
configuration, with frames of the compass; every target is `l`. -/
def LInv (a : Fin 2) (l : P)
    (s : EState (PlaneAlgo.system axes ((ctProgram axes).at F)) (planeState axes.memory)) : Prop :=
  ∀ j, Rpos a l j (s.conf j).1.1 ∧
    (∀ adv cf, s.phase j = .looked adv cf →
      (∀ i, Rpos a l i (cf i).1) ∧ ∀ i, ((show PlaneAdv 2 from adv).frames i).R = 1) ∧
    (∀ y, s.phase j = .moving y → y = l)

/-- **Every event keeps the invariant.** -/
theorem linv_run (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hrig : axes.movement.movement = .rigid) (hD : Doubled F) {a : Fin 2} {l : P}
    (s : EState (PlaneAlgo.system axes ((ctProgram axes).at F)) (planeState axes.memory))
    (adv : PlaneAdv 2) (ev : Ev 2 P) (hR : ∀ i, (adv.frames i).R = 1)
    (h : LInv axes F a l s) :
    LInv axes F a l (s.run (PlaneAlgo.algorithm axes ((ctProgram axes).at F))
      (planePaths axes ((ctProgram axes).at F)) adv ev) := by
  intro j
  obtain ⟨hp, hl, hmv⟩ := h j
  refine ⟨?_, ?_⟩
  · rcases s.pos_run adv ev j with h1 | ⟨y, hy, h2 | h2⟩
    · rw [h1]; exact hp
    · have hyl := hmv y hy
      subst hyl
      exact rpos_seg hp h2
    · rw [h2, hmv y hy]; exact rpos_l a l j
  · rcases s.phase_run adv ev j with h1 | h1 | h1 | ⟨a', cf, hph, h1⟩
    · rw [h1]; exact ⟨hl, hmv⟩
    · rw [h1]; exact ⟨fun _ _ hh => (nomatch hh), fun _ hh => (nomatch hh)⟩
    · rw [h1]
      refine ⟨fun a2 cf2 hh => ?_, fun _ hh => (nomatch hh)⟩
      cases hh
      exact ⟨fun i => (h i).1, hR⟩
    · rw [h1]
      refine ⟨fun _ _ hh => (nomatch hh), fun y hh => ?_⟩
      cases hh
      obtain ⟨hcf, hRa⟩ := hl a' cf hph
      rw [ct_target axes hm hv F a' cf _ j (hRa j), hrig]
      exact target_l hD (cf := fun i => (cf i).1) hcf j

/-- **A robot at the leader's point stays there.** -/
theorem stay_run {a : Fin 2} {l : P}
    (s : EState (PlaneAlgo.system axes ((ctProgram axes).at F)) (planeState axes.memory))
    (adv : PlaneAdv 2) (ev : Ev 2 P) (h : LInv axes F a l s) (j : Fin 2)
    (hj : (s.conf j).1.1 = l) :
    ((s.run (PlaneAlgo.algorithm axes ((ctProgram axes).at F))
      (planePaths axes ((ctProgram axes).at F)) adv ev).conf j).1.1 = l := by
  rcases s.pos_run adv ev j with h1 | ⟨y, hy, h2 | h2⟩
  · exact h1.trans hj
  · have hyl := (h j).2.2 y hy
    exact seg_ll hj hyl h2
  · exact h2.trans ((h j).2.2 y hy)

/-- **The event run gathers at the leader's point and stays**, when the pattern is one point
taken twice and the follower completes a cycle. -/
theorem ct_event_doubled (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hrig : axes.movement.movement = .rigid) (hD : Doubled F)
    (r : PlaneEventRun axes ((ctProgram axes).at F))
    (hR : ∀ m i, ((r.adv m).frames i).R = 1) {a : Fin 2} {l : P}
    (h0 : LInv axes F a l (r.state 0)) (hfair : ∃ t, r.Completes t (oth a)) :
    ∃ T, ∀ t ≥ T, r.posAt t = fun _ => l := by
  have hI : ∀ t, LInv axes F a l (r.state t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact linv_run axes F hm hv hrig hD _ (r.adv t) (r.ev t) (hR t) ih
  obtain ⟨t0, hev, y, hy⟩ := hfair
  have hT0 : ((r.state (t0 + 1)).conf (oth a)).1.1 = l := by
    show (((r.state t0).run _ _ (r.adv t0) (r.ev t0)).conf (oth a)).1.1 = l
    rw [hev, EState.pos_arrive _ _ _ hy]
    exact (hI t0 (oth a)).2.2 y hy
  have hF : ∀ t ≥ t0 + 1, ((r.state t).conf (oth a)).1.1 = l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hT0
    | succ t _ ih => exact stay_run axes F _ (r.adv t) (r.ev t) (hI t) _ ih
  refine ⟨t0 + 1, fun t ht => funext fun i => ?_⟩
  by_cases hi : i = a
  · subst hi
    exact (hI t i).1.1 rfl
  · have hia : oth a = i := by rw [← oth_of_ne hi, oth_oth]
    show ((r.state t).conf i).1.1 = l
    rw [← hia]
    exact hF t ht

end Event

/-- **The goal holds when the positions are eventually constant and directly similar to the
pattern**, for every deterministic reading of the goal (positions form). -/
theorem holds_of_const_pos (goal : PlaneGoal) (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfatr : goal.reading ≠ .fat) {k : ℕ}
    (pos : ℕ → Config k) (F : Multiset P) (c : Config k) (T : ℕ)
    (hc : ∀ t ≥ T, pos t = c) (hsim : SimilarToDirect c F) :
    patternFormationHolds goal.reading pos F := by
  have hsim' : SimilarTo c F := by
    obtain ⟨σ', ⟨r, hr, hd, -⟩, hm⟩ := hsim
    exact ⟨σ', ⟨r, hr, hd⟩, hm⟩
  obtain ⟨family, reading, measure, team, gk, ps⟩ := goal
  cases reading with
  | goal => exact ⟨T, fun t ht => by show SimilarTo (pos t) _; rw [hc t ht]; exact hsim'⟩
  | direct => exact ⟨T, fun t ht => by show SimilarToDirect (pos t) _; rw [hc t ht]; exact hsim⟩
  | terminating =>
      refine ⟨T, fun i t' ht' => ?_, ?_⟩
      · have h1 := congrFun (hc t' ht') i
        have h2 := congrFun (hc T le_rfl) i
        exact h1.trans h2.symm
      · show SimilarTo (pos T) _
        rw [hc T le_rfl]; exact hsim'
  | multiplicity => exact absurd rfl hread
  | fat => exact absurd rfl hfatr

/-- **The program of two robots solves every admitted instance under the event semantics of
ASYNC** (11 Nov 2026), for every fault-free deterministic pattern-formation variant with a
common compass, no multiplicity detection, unlimited visibility and **rigid** moves, whose team
admits two robots, for the deterministic readings of the goal. -/
theorem ct_solves_event (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfatr : goal.reading ≠ .fat)
    (hfl : axes.faults = .none) (hev : axes.scheduler = .async ∧ axes.atomicAsync = false)
    (hfr : axes.frames = .compass)
    (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hrig : axes.movement.movement = .rigid) (hdet : axes.algorithm = .deterministic)
    (hT : TeamOk goal.team 2) (w : (compose axes goal (partsOf axes goal)).World)
    (hw : w.1.1 = 2) :
    (compose axes goal (partsOf axes goal)).Solves
      ⟨2, ctProgram axes, ctProgram_admissible axes goal hdet hT⟩ w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  simp only at hw
  subst hw
  obtain ⟨hcard, hinj, -⟩ := pf_of_wellFormed hfam hwf
  have hevs : ((partsOf axes goal).readings axes goal).events := by
    refine ⟨?_, hev.2⟩
    show (schedulerOf axes.scheduler).eventGuard
    rw [hev.1]
    exact rfl
  refine ⟨rfl, ?_⟩
  rw [if_pos hevs]
  intro h r d hadmE
  obtain ⟨h0, hfr', hb, hc, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  have hb' : AtMostFaulty 0 d.crashed := by
    rw [show (partsOf axes goal).faults = _ from faultsOf_none hfl] at hb
    exact hb
  have hcr : d.crashed = ∅ := (Set.ncard_eq_zero hb'.1).1 (Nat.le_zero.1 hb'.2)
  have hfair : r.Fair := fun i T => hc i (by rw [hcr]; exact Set.notMem_empty i)
    (PlaneEventRun.not_halts (fun _ _ => rfl) r i) T
  have hR : ∀ m i, ((r.adv m).frames i).R = 1 := by
    intro m i
    have this : _ ∈ (framesOf axes.frames).group.frames := (PlaneUnit.withUnit.left hfr') m i
    rw [hfr] at this
    exact mem_compassFrames_similarity.1 this
  show (partsOf axes goal).goal.holdsEv (partsOf axes goal).faults r.posAt d.crashed d.crashAt
    inst.pattern
  rw [show (partsOf axes goal).goal = _ from goalOf_patternFormation hfam,
    show (partsOf axes goal).faults = _ from faultsOf_none hfl]
  show patternFormationHolds goal.reading r.posAt inst.pattern
  let F := inst.pattern
  have hx0 : ∀ i, ((r.state 0).conf i).1.1 = inst.start i := by
    intro i
    show (r.c₀ i).1.1 = _
    rw [h0]
    rfl
  have hne : inst.start 0 ≠ inst.start 1 := fun h' => absurd (hinj h') (by decide)
  by_cases hD : Doubled F
  · obtain ⟨q, hq⟩ := hD
    have hlt : ∃ a : Fin 2, LexLt (inst.start a) (inst.start (oth a)) := by
      rcases lexLt_total hne with h' | h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    obtain ⟨a, ha⟩ := hlt
    have hI0 : LInv axes F a (inst.start a) (r.state 0) := by
      intro j
      refine ⟨?_, fun _ _ hh => by simp [Assemble.PlaneEvents.ERun.state] at hh,
        fun _ hh => by simp [Assemble.PlaneEvents.ERun.state] at hh⟩
      rw [hx0]
      by_cases hj : j = a
      · subst hj; exact rpos_l _ _ _
      · have hj' : j = oth a := by rw [← oth_of_ne hj, oth_oth]
        refine ⟨fun h' => absurd h' hj, Or.inr ?_⟩
        rw [hj']
        exact ha
    obtain ⟨t0, -, hct⟩ := hfair (oth a) 0
    obtain ⟨T, hT'⟩ := ct_event_doubled axes F hm hv hrig ⟨q, hq⟩ r hR hI0 ⟨t0, hct⟩
    refine holds_of_const_pos goal hfam hread hfatr r.posAt F (fun _ => inst.start a) T hT' ?_
    show SimilarToDirect (fun _ => inst.start a : Config 2) inst.pattern
    rw [show inst.pattern = q ::ₘ q ::ₘ 0 from hq]
    exact doubled_direct _ _
  · have hconst := r.pos_const (ct_target_nd axes hm hv F hD · · · ·)
      (fun x z hz => seg_self hz)
    obtain ⟨u, v, huv⟩ := Multiset.card_eq_two.1 hcard
    have huv' : u ≠ v := by
      intro h'
      exact hD ⟨u, by show inst.pattern = _; rw [huv, h']; rfl⟩
    refine holds_of_const_pos goal hfam hread hfatr r.posAt F ![inst.start 0, inst.start 1] 0
      (fun t _ => funext fun i => ?_) ?_
    · refine ((hconst t i).1).trans ?_
      show ((r.state 0).conf i).1.1 = _
      rw [hx0]
      fin_cases i <;> rfl
    · show SimilarToDirect (![inst.start 0, inst.start 1] : Config 2) inst.pattern
      rw [huv]
      exact two_points_direct hne huv'

/-- **The program solves every admitted instance under either reading of ASYNC**: the event
runs (rigid moves) and the atomic rounds (positive minimum step). -/
theorem ct_solves_any (axes : PlaneAxes) (goal : PlaneGoal)
    (hfam : goal.family = .patternFormation)
    (hread : goal.reading ≠ .multiplicity) (hfatr : goal.reading ≠ .fat)
    (hfl : axes.faults = .none) (hsch : axes.scheduler = .async) (hfr : axes.frames = .compass)
    (hm : axes.multiplicity = .none) (hv : axes.visibility = .unlimited)
    (hrig : axes.movement.movement = .rigid) (hdet : axes.algorithm = .deterministic)
    (hT : TeamOk goal.team 2) (w : (compose axes goal (partsOf axes goal)).World)
    (hw : w.1.1 = 2) :
    (compose axes goal (partsOf axes goal)).Solves
      ⟨2, ctProgram axes, ctProgram_admissible axes goal hdet hT⟩ w := by
  by_cases hev : axes.scheduler = .async ∧ axes.atomicAsync = false
  · exact ct_solves_event axes goal hfam hread hfatr hfl hev hfr hm hv hrig hdet hT w hw
  · have hatom : axes.atomicAsync = true := by
      cases h : axes.atomicAsync
      · exact absurd ⟨hsch, h⟩ hev
      · rfl
    exact ct_solves axes goal hfam hread hfatr hfl hsch hfr hm hv
      (by rw [hrig]; norm_num [minStep]) hdet hT w hw hatom

end

end MobilityMatters.Survey.PatternFormation.CompassTwo
