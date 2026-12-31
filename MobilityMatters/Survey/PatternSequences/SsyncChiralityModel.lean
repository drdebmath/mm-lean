module

public import MobilityMatters.Assemble.Plane.SequenceNonVacuity
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Formalization.Claims.PatternSequences.SsyncChirality
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.Strong

@[expose] public section

/-!
# `pattern-sequences/ssync-chirality`: the model, and Theorem 1 of [Das2015Sequences] as a statement

Hub task #6841, step S0 (contract in three notes on the task, approved 24 Dec 2026).  This file
binds the model of the variant, checks it, and states both halves of the source theorem.  It does
**not** prove Theorem 1.

**Source.**  [Das2015Sequences] Theorem 1, p. 138: "A set of n anonymous robots starting from
distinct locations in an arbitrary configuration γ, can form a cyclic series of distinct patterns
⟨P1, ..., Pm⟩^∞, each pattern of size n, if and only if ∀ i, j, ρ(Pi) = ρ(Pj) = a·ρ(γ), for some
integer a ≥ 1."  The series is part of the input of the algorithm (p. 133).  To *form* it (p. 134):
in every execution there are times `t1 < t2 < ...` at which the robots occupy the patterns in
order, each up to translation, rotation and scaling.

**Model** (engine of hub task 92, `Assemble/Plane/Sequence.lean`).
* Fair SSYNC, rigid moves, points, unlimited visibility, transparent, no faults, common chirality,
  anonymous, oblivious, deterministic.  Frame and unit may change at each activation (p. 133).
* Strong multiplicity detection (p. 133).  The survey's list of assumptions omits it, so it is
  recorded in `axes.unrecorded`.
* **Programs** (`Uniform`): one program for all teams.  `seqModel` takes a program for one team,
  and then a solver for `n = 3` alone would prove the generated rows.
* **Quantifier order.**  A program reads the series as data (`SeqData`), so one program for all
  series says the same as one program for each series.
* **World** (`Class1`): the class of Theorem 1, that is `SizeN` (patterns pairwise not similar,
  each of `n` points) and `SymOK` (`ρ(Pi) = a·ρ(γ)`, `a ≥ 1`).  `symQ` is the symmetricity `ρ`
  (Def. 2 and Prop. 3, p. 135).
* **Goal** (`GoalSetDirect`): it allows `t1 = 0`, which for a cyclic series is equivalent.

**Measures.**  `team`, `teamAt` and `size` are `n`.  `colours` is the count of the memory part,
`0` because an oblivious robot has no light.  `bits` is `0` because it has no memory.  `agents` is
the usual value `0` where the team comes from the instance; the rows do not bound it.  `time` is
the least number of epochs that suffices, in every admitted run, to form the series once
(`TimeBd`).  The source gives no bound on the time, so there is none to state beside `finite`.

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| row `obligation_Das2015Sequences_ssync_chirality_0` | `row_iff_theorem1If` | STATED ONLY (proved: the row is equivalent to `Theorem1If`) |
| row `obligation_optimal_colours_ssync_chirality` | `colours_iff_theorem1If` | STATED ONLY (proved: the row is equivalent to `Theorem1If`; its lower half is `0 ≤ _`) |
| Theorem 1, "if", p. 138 | `Theorem1If` | STATED ONLY |
| Theorem 1, "only if", p. 138 | `Theorem1OnlyIf` | STATED ONLY |
| the model of the variant | `model_ssync_chirality` | DEFINED |
| the model has the survey's assumptions | `model_ssync_chirality_assumptions` | PROVED |
| every program has an admitted run on every instance with `n > 0` | `syncRun_admitted` | PROVED |
| a solved instance has a run that meets the goal | `meets_of_solves` | PROVED |
| the class is inhabited (`n = 3`, two triangles) | `triWorld_class` | PROVED |
| a solver on that instance, in every admitted run | `apex_solves`, `apex_goal` | PROVED (one instance; no part of Theorem 1) |
| an admitted program that fails there | `idle_fails` | PROVED |

**What the rows carry.**  Over this model both rows say the "if" half of Theorem 1 and **only**
that half.  The "only if" half cannot be said on a world that already contains the condition, so
`Theorem1OnlyIf` is stated beside the rows, on the wider class `SizeN` and for each instance: also
a program written for that start and series fails.  The note of the survey's record, "with distinct
identifiers, any sequence of patterns of size at most n", is Theorem 3 (p. 143, visible
identifiers), not Theorem 1; the robots of this variant are anonymous.

**One pattern.**  `SeqInstance.consecutive` excludes the series of length `m = 1`, because it
compares consecutive patterns cyclically.  So neither statement here covers `m = 1` of Theorem 1:
that case is NOT FORMALISED.

**Gaps in the written proof of the source.**  These are gaps in the proof, each with a proposed
repair that is not yet proved.  They are not errors in Theorem 1.
* G1, Lemma 6(ii), p. 138.  The pivot robot takes the second-largest point of the bounding circle,
  and the bi-circular shape is said to survive because three robots stay on the circle.  Three
  points on a circle need not have it as smallest enclosing circle (unit circle, angles 180, 10,
  -20, 100 degrees, without -20; checked numerically).  Repair: give the pivot robot a point whose
  removal keeps the enclosing circle.
* G2, Lemma 4, p. 137.  The bound `k ≥ 5 + sin⁻¹(π/q)` gives only `k sin(π/q) ≥ 1 + 5 sin(π/q)`,
  not the written `2 + 5 sin(π/q)`.  Repair: a larger stretch.
* G3, Lemma 5.  The moves inside the inner circle are not ordered, so a target may be occupied.
  Repair: an order of the moves, or intermediate points.
* G4.  A robot on the centre gives `ρ = 1` although the other robots may be symmetric (Fig. 1b).
  It must choose its direction from its own frame; an equivariant rule cannot.

**Open steps for the rows.**  S1 the engine's round as an abstract step; S2 `n = 3`; S3 the
symmetricity classes and the leader class; S4 Lemma 6 with G1; S5 Lemmas 4 and 5 with G2 and G3;
S6 the assembly of `Theorem1If`; S7 `Theorem1OnlyIf`.
-/

namespace MobilityMatters.Survey.PatternSequences.SsyncChiralityModel

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity

noncomputable section

/-- The axes of `ssync-chirality`; strong multiplicity detection ([Das2015Sequences] p. 133) is not
in the survey's list, so it is `unrecorded`. -/
def axes : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .chirality
  movement := .rigid
  multiplicity := .strong
  visibility := .unlimited
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unrecorded := ["multiplicity"]

/-- The goal record of the variant (it fixes the assumptions only). -/
def goalRecord : PlaneGoal where
  family := .patternFormation
  reading := .direct
  measure := .rounds
  team := .any

/-- The parts of the variant. -/
def parts : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Ssync.meaning
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.Chirality.meaning
  movement := Model.Movement.Rigid.meaning
  multiplicity := Model.Multiplicity.Strong.meaning
  visibility := Model.Visibility.Unlimited.meaning
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := Family.PatternFormation.Goal.meaning goalRecord

/-- The set of start points. -/
def startSet (w : SeqWorld) : Finset P := Finset.univ.image w.2.2.start

/-- The premise of the theorem without the symmetricity: distinct patterns, each of size `n`. -/
structure SizeN (w : SeqWorld) : Prop where
  distinct : ∀ i j, i ≠ j → ¬ DirectSim (w.2.2.seq i) (w.2.2.seq j)
  size : ∀ i, (w.2.2.seq i).card = w.1

/-- `ρ(P_i) = ρ(P_j) = a · ρ(γ)`, `a ≥ 1`. -/
def SymOK (w : SeqWorld) : Prop :=
  ∃ a, 1 ≤ a ∧ ∀ i, symQ (w.2.2.seq i) = a * symQ (startSet w)

/-- The class of Theorem 1. -/
def Class1 (w : SeqWorld) : Prop := SizeN w ∧ SymOK w

/-- One program, run by any team. -/
def run (u : SeqProgram axes 0) (k : ℕ) : SeqProgram axes k where
  c := u.c
  init := u.init
  initLight := u.initLight
  compute := fun S v => u.compute S (reindexPlaneView v)
  keep := fun S v => u.keep S (reindexPlaneView v)
  halt := fun S v => u.halt S (reindexPlaneView v)

/-- The algorithms of the model: one program, admitted for every team. -/
abbrev Uniform := { u : SeqProgram axes 0 // ∀ k, SeqAdmissible axes parts k (run u k) }

/-- An admitted run of `prog` on `w`. -/
def Adm {k : ℕ} (prog : SeqProgram axes k) (w : SeqWorld) (h : w.1 = k)
    (e : PlaneRun axes (prog.at w.2.2.data)) : Prop :=
  e.conf 0 = PlaneInstance.initialConf axes (prog.at w.2.2.data) h w.2.2.planeInstance ∧
  (parts.readings axes goalRecord).sched k _ e ∧ (parts.readings axes goalRecord).frames k _ e ∧
  (parts.readings axes goalRecord).faults k _ e

/-- The whole sequence has been formed once by round `T`. -/
def FormedOnceBy {k m : ℕ} (c : ℕ → Config k) (S : Fin m → Finset P) (T : ℕ) : Prop :=
  ∃ τ : Fin m → ℕ, StrictMono τ ∧ ∀ i, τ i ≤ T ∧
    DirectSim (S i) (Survey.PatternSequences.points (c (τ i)))

/-- `B` epochs suffice, in every admitted run, to form the sequence once. -/
def TimeBd {k : ℕ} (prog : SeqProgram axes k) (w : SeqWorld) (B : ℕ) : Prop :=
  ∀ h : w.1 = k, ∀ e : PlaneRun axes (prog.at w.2.2.data), Adm prog w h e →
    ∀ T, EpochsBetween e.sched B 0 T → FormedOnceBy (fun t i => (e.conf t i).1.1) w.2.2.seq T

/-- The model, for a class of instances. -/
def modelOn (C : SeqWorld → Prop) : Formalization.Model where
  assumptions := axesToAssumptions axes goalRecord
  World := { w : SeqWorld // C w }
  Algo := Uniform
  goal u w := SeqMeets axes goalRecord parts .direct (run u.1 w.1.1) w.1
  Solves u w := SeqSolves axes goalRecord parts .direct (run u.1 w.1.1) w.1
  team w := w.1.1
  size w := (startSet w.1).card
  edges _ := 0
  degree _ := 0
  agents _ := 0
  teamAt _ w := w.1.1
  colours u := parts.memory.colours u.1.c
  bits _ _ := 0
  time u w := leastBound (TimeBd (run u.1 w.1.1) w.1)
  timeBounded u w := ∃ B, TimeBd (run u.1 w.1.1) w.1 B

/-- The model of the variant: the instances are the class of Theorem 1. -/
def model_ssync_chirality : Formalization.Model := modelOn Class1

/-- The model has the assumptions the survey records. -/
theorem model_ssync_chirality_assumptions : model_ssync_chirality.assumptions = Claims.pattern_sequences.assumptions_ssync_chirality := by
  decide

/-- Theorem 1, "if": one program for all teams, starts and series of the class. -/
def Theorem1If : Prop := ∃ u : Uniform, ∀ w, Class1 w →
  SeqSolves axes goalRecord parts .direct (run u.1 w.1) w

/-- Theorem 1, "only if", per instance: also a program written for this start and series fails. -/
def Theorem1OnlyIf : Prop := ∀ w : SeqWorld, SizeN w → ∀ prog : SeqProgram axes w.1,
  SeqAdmissible axes parts w.1 prog → SeqSolves axes goalRecord parts .direct prog w → SymOK w

/-! ## The admitted runs are not empty -/

/-- The run in which every robot is active in every round, with the global frame and unit. -/
def syncRun {k : ℕ} (alg : PlaneAlgo axes k)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    PlaneRun axes alg where
  conf t := Nat.rec c₀ (fun _ c => step (PlaneAlgo.system axes alg)
    (PlaneAlgo.algorithm axes alg) Set.univ
    (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv k) c) t
  sched _ := Set.univ
  adv _ := (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv k)

/-- Every program has an admitted run on every instance with a robot. -/
theorem syncRun_admitted (w : SeqWorld) (hk : 0 < w.1) (prog : SeqProgram axes w.1) :
    Adm prog w rfl (syncRun (prog.at w.2.2.data)
      (PlaneInstance.initialConf axes (prog.at w.2.2.data) rfl w.2.2.planeInstance)) := by
  refine ⟨rfl, ⟨fun _ => ⟨⟨0, hk⟩, Set.mem_univ _⟩, ?_⟩, ?_, fun _ _ => rfl⟩
  · intro i T
    exact ⟨T, le_rfl, Set.mem_univ i⟩
  · refine Parts.frames_of_one parts ?_ (fun _ _ => rfl)
    intro t i
    show compassFrame.similarity ∈ Common.Plane.chiralityFrames
    exact mem_chiralityFrames_similarity.2 (by simp [compassFrame])

/-- The variant runs in rounds, not in events. -/
theorem no_events : ¬ (parts.readings axes goalRecord).events :=
  fun h => Model.Scheduler.Ssync.eventGuard_iff.mp h.1

/-! ## The class is inhabited -/

open MobilityMatters.Assemble.Plane.Sequence.NonVacuity

/-- Three points without a rotational symmetry of order `2` or `3` have symmetricity `1`. -/
theorem symQ_one_of {V : Finset P} (h3 : V.card = 3)
    (h2 : ¬ IsRotSym V 2) (h3' : ¬ IsRotSym V 3) : symQ V = 1 := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have a := symQ_le_card V
  have b := one_le_symQ hne
  have c := isRotSym_symQ hne
  rw [h3] at a
  interval_cases h : symQ V
  · rfl
  · exact absurd c h2
  · exact absurd c h3'

/-- The triangle `a0 b0 (0,y)`. -/
def tri (y : ℝ) : Finset P := {a0, b0, !₂[0, y]}

theorem setA_eq : setA = tri 3 := rfl
theorem setB_eq : setB = tri 2 := rfl

/-- The triangle has three points. -/
theorem tri_card (y : ℝ) : (tri y).card = 3 := by
  have h1 : (a0 : P) ≠ b0 := fun h => by
    have := congrArg (fun x : P => x 0) h; norm_num at this
  have h2 : (a0 : P) ≠ !₂[0, y] := fun h => by
    have := congrArg (fun x : P => x 0) h; norm_num at this
  have h3 : (b0 : P) ≠ !₂[0, y] := fun h => by
    have := congrArg (fun x : P => x 0) h; norm_num at this
  exact Finset.card_eq_three.2 ⟨_, _, _, h1, h2, h3, rfl⟩

/-- The centroid of the triangle. -/
theorem tri_centroid (y : ℝ) : centroid (tri y) 0 = 0 ∧ centroid (tri y) 1 = y / 3 := by
  have h1 : (a0 : P) ∉ ({b0, !₂[0, y]} : Finset P) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · have := congrArg (fun x : P => x 0) h; norm_num at this
    · have := congrArg (fun x : P => x 0) (Finset.mem_singleton.1 h); norm_num at this
  have h2 : (b0 : P) ∉ ({!₂[0, y]} : Finset P) := by
    intro h
    have := congrArg (fun x : P => x 0) (Finset.mem_singleton.1 h); norm_num at this
  have hs : ∑ x ∈ tri y, x = a0 + (b0 + !₂[0, y]) := by
    unfold tri
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  unfold centroid
  rw [hs, tri_card]
  constructor
  · simp
  · simp; ring

/-- The coordinates of the points of the triangle. -/
theorem mem_tri {y : ℝ} {x : P} (h : x ∈ tri y) :
    (x 0 = -1 ∧ x 1 = 0) ∨ (x 0 = 1 ∧ x 1 = 0) ∨ (x 0 = 0 ∧ x 1 = y) := by
  simp only [tri, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> simp

/-- An isosceles triangle that is not equilateral (`y ^ 2 ≠ 3`) has symmetricity `1`. -/
theorem symQ_tri {y : ℝ} (hy : 0 < y) (h3 : y ^ 2 ≠ 3) : symQ (tri y) = 1 := by
  obtain ⟨c0, c1⟩ := tri_centroid y
  have key : ∀ q : ℕ, IsRotSym (tri y) q →
      rotAbout (centroid (tri y)) (2 * Real.pi / q) !₂[0, y] ∈ tri y := by
    intro q hq
    have := Finset.mem_image_of_mem (rotAbout (centroid (tri y)) (2 * Real.pi / q))
      (show (!₂[0, y] : P) ∈ tri y by simp [tri])
    rwa [show (tri y).image _ = tri y from hq] at this
  refine symQ_one_of (tri_card y) (fun h => ?_) (fun h => ?_)
  · have := mem_tri (key 2 h)
    have e : 2 * Real.pi / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
    rw [e] at this
    simp [rotAbout, c0, c1] at this
    linarith
  · have := mem_tri (key 3 h)
    have e : 2 * Real.pi / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 := by push_cast; ring
    rw [e] at this
    simp only [rotAbout, c0, c1, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
      Real.sin_pi_div_three] at this
    simp at this
    have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hp : 0 < (√3 : ℝ) := Real.sqrt_pos.2 (by norm_num)
    rcases this with h | h | h
    · have h' : √3 * y = 3 := by linarith [h.1]
      apply h3
      have : (√3 * y) ^ 2 = 9 := by rw [h']; norm_num
      nlinarith
    · nlinarith [h.1, mul_pos hp hy]
    · nlinarith [h.1, mul_pos hp hy]

/-- Three robots on the triangle of height `3`; the series is the triangles of heights `3`, `2`. -/
def triInst : SeqInstance 3 2 where
  start := instLA.start
  seq := ![setA, setB]
  length := by norm_num
  nonempty := by
    intro i
    fin_cases i
    · exact ⟨a0, by simp [setA]⟩
    · exact ⟨a0, by simp [setB]⟩
  startDistinct := instLA.startDistinct
  consecutive := by
    intro i
    fin_cases i
    · exact not_sim_AB
    · exact not_sim_BA

/-- The instance on the triangles. -/
def triWorld : SeqWorld := ⟨3, 2, triInst⟩

/-- The robots start on the triangle of height `3`. -/
theorem startSet_tri : startSet triWorld = tri 3 := by
  ext x
  simp only [startSet, triWorld, triInst, instLA, tri, y1,
    Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, -, h⟩
    change Fin 3 at i
    fin_cases i
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (h | h | h)
    · exact ⟨(0 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩
    · exact ⟨(1 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩
    · exact ⟨(2 : Fin 3), Finset.mem_univ (α := Fin 3) _, h.symm⟩

/-- **The class of Theorem 1 is inhabited**: all three symmetricities are `1`. -/
theorem triWorld_class : Class1 triWorld := by
  have hA : symQ setA = 1 := symQ_tri (by norm_num) (by norm_num)
  have hB : symQ setB = 1 := symQ_tri (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, 1, le_rfl, ?_⟩
  · intro i j hij
    change Fin 2 at i j
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact not_sim_AB
    · exact not_sim_BA
    · exact absurd rfl hij
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact tri_card 3
    · exact tri_card 2
  · intro i
    rw [startSet_tri, symQ_tri (y := 3) (by norm_num) (by norm_num)]
    change Fin 2 at i
    fin_cases i
    · exact hA
    · exact hB

/-! ## The generated rows over this model -/

/-- The generated result row is the "if" half of Theorem 1, for one uniform program. -/
theorem row_iff_theorem1If :
    Claims.pattern_sequences.obligation_Das2015Sequences_ssync_chirality_0
      model_ssync_chirality model_ssync_chirality_assumptions ↔ Theorem1If := by
  constructor
  · rintro ⟨u, -, -, -, -, -, h⟩
    exact ⟨u, fun w hw => h ⟨w, hw⟩ trivial⟩
  · rintro ⟨u, h⟩
    exact ⟨u, trivial, fun _ => le_rfl, trivial, trivial, ⟨⟨triWorld, triWorld_class⟩, trivial⟩,
      fun w _ => h w.1 w.2⟩

/-- The colours row is the "if" half too: its lower half is `0 ≤ _`. -/
theorem colours_iff_theorem1If :
    Claims.pattern_sequences.obligation_optimal_colours_ssync_chirality
      model_ssync_chirality model_ssync_chirality_assumptions ↔ Theorem1If := by
  constructor
  · rintro ⟨⟨u, -, -, h⟩, -⟩
    exact ⟨u, fun w hw => h ⟨w, hw⟩ trivial⟩
  · rintro ⟨u, h⟩
    exact ⟨⟨u, le_rfl, ⟨⟨triWorld, triWorld_class⟩, trivial⟩, fun w _ => h w.1 w.2⟩,
      fun _ _ => Nat.zero_le _⟩

/-! ## A solved instance has a run that meets the goal; the idle program fails -/

/-- A solved instance has an admitted run that meets the goal. -/
theorem meets_of_solves (w : SeqWorld) (hk : 0 < w.1) (prog : SeqProgram axes w.1)
    (h : SeqSolves axes goalRecord parts .direct prog w) :
    SeqMeets axes goalRecord parts .direct prog w := by
  have h' := h rfl
  rw [ite_eq_right no_events] at h'
  obtain ⟨h1, h2, h3, h4⟩ := syncRun_admitted w hk prog
  refine ⟨rfl, ?_⟩
  rw [ite_eq_right no_events]
  exact ⟨_, h1, h2, h3, h4, h' _ h1 h2 h3 h4⟩

/-- The idle program. -/
def idleProg : SeqProgram axes 0 where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun _ v => idleCompute axes.memory axes.multiplicity.level v

/-- The idle program is admitted for every team. -/
theorem idle_admissible (k : ℕ) : SeqAdmissible axes parts k (run idleProg k) :=
  ⟨idlePlaneAlgo_lightConstraint axes k,
    fun _ => parts.algorithm.holds_of_stateBlind _ (idlePlaneAlgo_stateBlind axes k)⟩

/-- The idle program as an algorithm of the model. -/
def idleU : Uniform := ⟨idleProg, idle_admissible⟩

/-- Under the idle program no robot moves. -/
theorem idle_pos {k : ℕ} (e : PlaneRun axes (idlePlaneAlgo axes k)) (h : NoFaults e) (t : ℕ)
    (i : Fin k) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      by_cases hi : i ∈ e.sched t
      · rw [h t i, step_active_position _ _ _ _ _ hi]
        exact congrArg Prod.fst
          (Prod.ext (idlePlaneAlgo_stay axes k (e.adv t)
            (fun j => (e.conf t j).1) i (e.conf t i).2) rfl :
            (_, (e.conf t i).1.2) = (e.conf t i).1)
      · rw [e.inactive_unchanged (h t i) hi]

theorem phi_sim {V W : Finset P} (h : DirectSim V W) : Phi V ↔ Phi W := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  exact (phi_image hr V).symm

/-- The idle program is admitted and fails on the triangles. -/
theorem idle_fails : ¬ model_ssync_chirality.Solves idleU ⟨triWorld, triWorld_class⟩ := by
  intro h
  have h' := h rfl
  rw [ite_eq_right no_events] at h'
  have ha := syncRun_admitted triWorld (by show 0 < 3; norm_num) (run idleProg 3)
  obtain ⟨τ, -, hτ⟩ := h' _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  have hc : ∀ t, (fun i => ((syncRun ((run idleProg 3).at triWorld.2.2.data)
      (PlaneInstance.initialConf axes ((run idleProg 3).at triWorld.2.2.data) rfl
        triWorld.2.2.planeInstance)).conf t i).1.1 : Config 3) = instLA.start :=
    fun t => funext fun i => idle_pos _ ha.2.2.2 t i
  have h0 : DirectSim setA (Survey.PatternSequences.points instLA.start) := by
    have := hτ 0; rwa [← hc (τ 0)]
  have h1 : DirectSim setB (Survey.PatternSequences.points instLA.start) := by
    have := hτ 1; rwa [← hc (τ 1)]
  exact not_phi_A ((phi_sim h0).2 ((phi_sim h1).1 phi_B))

/-! ## A solver on the triangles

The apex of the triangle alternates between the heights `3` and `2`.  A robot has no light: it
reads from the shape of the triangle, in its own frame, which of the two sets is formed. -/

/-- The mover rule in local coordinates: own point `o`, occupied points `S`.  A robot that is not
at equal distance from the others stays.  The apex goes a third of the way to the middle `m` of
the base if `10 |o - m|² = 9 |o - x|²` (height `3`), else half of `|o - m|` away from it. -/
def apexCore (o : Pt) (S : Finset Pt) : Pt :=
  open Classical in
  if ∀ x ∈ S, ∀ y ∈ S, x ≠ o → y ≠ o → sqd o x = sqd o y then
    if ∀ x ∈ S, x ≠ o → 10 * sqd o ((1 / 2 : ℝ) • ((∑ z ∈ S, z) - o)) = 9 * sqd o x then
      o + (1 / 3 : ℝ) • ((1 / 2 : ℝ) • ((∑ z ∈ S, z) - o) - o)
    else o + (1 / 2 : ℝ) • (o - (1 / 2 : ℝ) • ((∑ z ∈ S, z) - o))
  else o

/-- The mover rule on the view of an oblivious robot with strong multiplicity detection. -/
def apexView (v : MobilityMatters.Plane.View .strong) : Pt :=
  apexCore v.own v.seen.support

/-- The program of the solver, for every team. -/
def apexProg : SeqProgram axes 0 where
  c := 1
  init := idleState axes.memory
  initLight := idleLight axes.memory
  compute := fun _ v => (idleState axes.memory, idleLight axes.memory, apexView v)

/-- The solver is admitted for every team. -/
theorem apex_admissible (k : ℕ) : SeqAdmissible axes parts k (run apexProg k) :=
  ⟨idlePlaneAlgo_lightConstraint axes k,
    fun _ => parts.algorithm.holds_of_stateBlind _ (by intro s s' v; rfl)⟩

/-- The solver as an algorithm of the model. -/
def apexU : Uniform := ⟨apexProg, apex_admissible⟩

/-- The robots at `a0`, `b0` and `(0, y)`. -/
def triConf (y : ℝ) : Config 3 := ![a0, b0, !₂[0, y]]

theorem triConf_injective (y : ℝ) : Function.Injective (triConf y) := by
  intro j k h
  have h0 := congrArg (fun x : Pt => x 0) h
  fin_cases j <;> fin_cases k <;> simp [triConf] at h0 ⊢ <;> norm_num at h0

/-- The base robots stay, in every frame. -/
theorem apexCore_base (F : MobilityMatters.Plane.Frame) {y : ℝ} (hy : 2 ≤ y) (i : Fin 3)
    (hi : i ≠ 2) :
    apexCore (F.toLocal (triConf y i)) (Finset.univ.image fun j => F.toLocal (triConf y j)) =
      F.toLocal (triConf y i) := by
  have ht : ¬ ∀ j k, triConf y j ≠ triConf y i → triConf y k ≠ triConf y i →
      sqd (triConf y i) (triConf y j) = sqd (triConf y i) (triConf y k) := by
    intro h
    fin_cases i
    · have := h 1 2 ((triConf_injective y).ne (by decide)) ((triConf_injective y).ne (by decide))
      simp [triConf, sqd] at this
      nlinarith
    · have := h 0 2 ((triConf_injective y).ne (by decide)) ((triConf_injective y).ne (by decide))
      simp [triConf, sqd] at this
      nlinarith
    · exact absurd rfl hi
  unfold apexCore
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht ((test_iff F (triConf y) i).1 h)))]

/-- The middle of the base, as the apex computes it in its frame. -/
theorem apex_mid (F : MobilityMatters.Plane.Frame) (y : ℝ) :
    (1 / 2 : ℝ) • ((∑ z ∈ Finset.univ.image (fun j => F.toLocal (triConf y j)), z) -
      F.toLocal (triConf y 2)) = F.toLocal !₂[0, 0] := by
  rw [sum_image3 F (triConf y) (triConf_injective y)]
  apply pt_ext <;> simp [triConf, toLocal_0, toLocal_1] <;> ring

/-- The apex sees the two base robots at equal distance. -/
theorem apex_iso (F : MobilityMatters.Plane.Frame) (y : ℝ) :
    ∀ x ∈ Finset.univ.image (fun j => F.toLocal (triConf y j)),
      ∀ z ∈ Finset.univ.image (fun j => F.toLocal (triConf y j)),
        x ≠ F.toLocal (triConf y 2) → z ≠ F.toLocal (triConf y 2) →
          sqd (F.toLocal (triConf y 2)) x = sqd (F.toLocal (triConf y 2)) z := by
  rw [test_iff F (triConf y) 2]
  intro j k hj hk
  fin_cases j <;> fin_cases k <;> simp [triConf, sqd] at hj hk ⊢

/-- From height `3` the apex goes to height `2`, in every frame. -/
theorem apexCore_three (F : MobilityMatters.Plane.Frame) :
    apexCore (F.toLocal (triConf 3 2)) (Finset.univ.image fun j => F.toLocal (triConf 3 j)) =
      F.toLocal (triConf 2 2) := by
  have ht : ∀ x ∈ Finset.univ.image (fun j => F.toLocal (triConf 3 j)),
      x ≠ F.toLocal (triConf 3 2) →
        10 * sqd (F.toLocal (triConf 3 2)) (F.toLocal !₂[0, 0]) =
          9 * sqd (F.toLocal (triConf 3 2)) x := by
    intro x hx hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [sqd_toLocal, sqd_toLocal]
    fin_cases j
    · simp [triConf, sqd]; ring
    · simp [triConf, sqd]; ring
    · exact absurd rfl hne
  unfold apexCore
  rw [ite_eq_left_of_eq_true _ _ (eq_true (apex_iso F 3)), apex_mid,
    ite_eq_left_of_eq_true _ _ (eq_true ht)]
  apply pt_ext <;> simp [triConf, toLocal_0, toLocal_1] <;> ring

/-- From height `2` the apex goes to height `3`, in every frame. -/
theorem apexCore_two (F : MobilityMatters.Plane.Frame) :
    apexCore (F.toLocal (triConf 2 2)) (Finset.univ.image fun j => F.toLocal (triConf 2 j)) =
      F.toLocal (triConf 3 2) := by
  have ht : ¬ ∀ x ∈ Finset.univ.image (fun j => F.toLocal (triConf 2 j)),
      x ≠ F.toLocal (triConf 2 2) →
        10 * sqd (F.toLocal (triConf 2 2)) (F.toLocal !₂[0, 0]) =
          9 * sqd (F.toLocal (triConf 2 2)) x := by
    intro h
    have h0 := h _ (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
      ((toLocal_injective F).ne ((triConf_injective 2).ne (by decide)))
    rw [sqd_toLocal, sqd_toLocal] at h0
    have hs : 0 < F.scale ^ 2 := pow_pos F.scale_pos 2
    simp [triConf, sqd] at h0
    nlinarith
  unfold apexCore
  rw [ite_eq_left_of_eq_true _ _ (eq_true (apex_iso F 2)), apex_mid,
    ite_eq_right_of_eq_false _ _ (eq_false ht)]
  apply pt_ext <;> simp [triConf, toLocal_0, toLocal_1] <;> ring

/-- The point an active robot reaches: the rule in its frame. -/
theorem apex_move (S : SeqData) (e : PlaneRun axes ((run apexProg 3).at S)) (h : NoFaults e)
    (t : ℕ) (i : Fin 3) (hi : i ∈ e.sched t) (g : Config 3)
    (hg : ∀ j, (e.conf t j).1.1 = g j) :
    (e.conf (t + 1) i).1.1 = ((e.adv t).frames i).toGlobal
      (apexCore (((e.adv t).frames i).toLocal (g i))
        (Finset.univ.image fun j => ((e.adv t).frames i).toLocal (g j))) := by
  have hg' : (fun j => (e.conf t j).1.1) = g := funext hg
  subst hg'
  rw [h t i, step_active_position _ _ _ _ _ hi]
  have hs := (Multiset.toFinsupp_support (MobilityMatters.Plane.visiblePositions .unlimited
    ((e.adv t).frames i) (fun j => (e.conf t j).1.1) i)).trans
      (visible_toFinset ((e.adv t).frames i) (fun j => (e.conf t j).1.1) i)
  exact congrArg (fun A => ((e.adv t).frames i).toGlobal
    (apexCore (((e.adv t).frames i).toLocal (e.conf t i).1.1) A)) hs

/-- The robots form the triangle of height `y` in round `t`. -/
def AtTri {S : SeqData} (e : PlaneRun axes ((run apexProg 3).at S)) (y : ℝ) (t : ℕ) : Prop :=
  ∀ j, (e.conf t j).1.1 = triConf y j

/-- One round: the heights `y`, `y'` swap if the apex is active, else nothing changes. -/
theorem apex_round (S : SeqData) (e : PlaneRun axes ((run apexProg 3).at S)) (h : NoFaults e)
    {y y' : ℝ} (hy : 2 ≤ y)
    (hc : ∀ F : MobilityMatters.Plane.Frame, apexCore (F.toLocal (triConf y 2))
      (Finset.univ.image fun j => F.toLocal (triConf y j)) = F.toLocal (triConf y' 2))
    (t : ℕ) (ht : AtTri e y t) :
    ((2 : Fin 3) ∈ e.sched t → AtTri e y' (t + 1)) ∧
      ((2 : Fin 3) ∉ e.sched t → AtTri e y (t + 1)) := by
  have base : ∀ i : Fin 3, i ≠ 2 → (e.conf (t + 1) i).1.1 = triConf y i := by
    intro i hi
    by_cases ha : i ∈ e.sched t
    · rw [apex_move S e h t i ha _ ht, apexCore_base _ hy i hi,
        MobilityMatters.Plane.Frame.toGlobal_toLocal]
    · rw [e.inactive_unchanged (h t i) ha]; exact ht i
  have same : ∀ i : Fin 3, i ≠ 2 → triConf y i = triConf y' i := by
    intro i hi
    fin_cases i
    · rfl
    · rfl
    · exact absurd rfl hi
  constructor
  · intro ha j
    by_cases hj : j = 2
    · subst hj
      rw [apex_move S e h t 2 ha _ ht, hc, MobilityMatters.Plane.Frame.toGlobal_toLocal]
    · rw [base j hj, same j hj]
  · intro ha j
    by_cases hj : j = 2
    · subst hj
      rw [e.inactive_unchanged (h t 2) ha]; exact ht 2
    · exact base j hj

/-- In a fair run the other height is reached later. -/
theorem apex_next (S : SeqData) (e : PlaneRun axes ((run apexProg 3).at S)) (h : NoFaults e)
    (hf : ∀ T, ∃ t, T ≤ t ∧ (2 : Fin 3) ∈ e.sched t) {y y' : ℝ} (hy : 2 ≤ y)
    (hc : ∀ F : MobilityMatters.Plane.Frame, apexCore (F.toLocal (triConf y 2))
      (Finset.univ.image fun j => F.toLocal (triConf y j)) = F.toLocal (triConf y' 2))
    (s : ℕ) (hs : AtTri e y s) : ∃ t > s, AtTri e y' t := by
  classical
  have hex := hf s
  obtain ⟨h1, h2⟩ := Nat.find_spec hex
  have key : ∀ d, s + d ≤ Nat.find hex → AtTri e y (s + d) := by
    intro d
    induction d with
    | zero => intro _; exact hs
    | succ d ih =>
      intro hd
      exact (apex_round S e h hy hc (s + d) (ih (by omega))).2
        fun ha => Nat.find_min hex (m := s + d) (by omega) ⟨by omega, ha⟩
  have hl := key (Nat.find hex - s) (by omega)
  rw [show s + (Nat.find hex - s) = Nat.find hex by omega] at hl
  exact ⟨Nat.find hex + 1, by omega, (apex_round S e h hy hc _ hl).1 h2⟩

/-- The robots of `triConf y` occupy the triangle of height `y`. -/
theorem points_triConf (y : ℝ) : Survey.PatternSequences.points (triConf y) = tri y := by
  ext x
  simp only [Survey.PatternSequences.points, triConf, tri, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero]
  simp [eq_comm]

/-- **The solver**: on the triangles it forms the series in every admitted run (every fair SSYNC
schedule, every choice of frames and units with the common chirality). -/
theorem apex_solves : model_ssync_chirality.Solves apexU ⟨triWorld, triWorld_class⟩ := by
  intro hk
  rw [ite_eq_right no_events]
  intro e h0 hsched _ hfaults
  have hn : NoFaults e := hfaults
  have hf : ∀ T, ∃ t, T ≤ t ∧ (show Set (Fin 3) from e.sched t) (2 : Fin 3) := fun T => hsched.2 (2 : Fin 3) T
  have hstart : AtTri e 3 0 := by
    intro j
    rw [h0]
    change Fin 3 at j
    fin_cases j <;> rfl
  obtain ⟨τ, hτ, hq⟩ := alt (AtTri e 3) (AtTri e 2) hstart
    (apex_next _ e hn hf (by norm_num) apexCore_three)
    (apex_next _ e hn hf le_rfl apexCore_two)
  refine ⟨τ, hτ, fun i => ?_⟩
  have pts : ∀ y, AtTri e y (τ i) →
      Survey.PatternSequences.points (fun j => (e.conf (τ i) j).1.1) = tri y := by
    intro y hy
    rw [← points_triConf y]
    exact congrArg _ (funext hy)
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi
  · have hx : triWorld.2.2.seq ⟨i % 2, Nat.mod_lt i two_pos⟩ = tri 3 := by
      have : (⟨i % 2, Nat.mod_lt i two_pos⟩ : Fin 2) = 0 := Fin.ext hi
      exact congrArg triInst.seq this
    exact hx ▸ (pts 3 ((hq i).1 hi)).symm ▸ directSim_refl _
  · have hx : triWorld.2.2.seq ⟨i % 2, Nat.mod_lt i two_pos⟩ = tri 2 := by
      have : (⟨i % 2, Nat.mod_lt i two_pos⟩ : Fin 2) = 1 := Fin.ext hi
      exact congrArg triInst.seq this
    exact hx ▸ (pts 2 ((hq i).2 hi)).symm ▸ directSim_refl _

/-- The solver meets the goal in some admitted run: `Solves` is not vacuous here. -/
theorem apex_goal : model_ssync_chirality.goal apexU ⟨triWorld, triWorld_class⟩ :=
  meets_of_solves triWorld (by show 0 < 3; norm_num) _ apex_solves

end
end MobilityMatters.Survey.PatternSequences.SsyncChiralityModel
