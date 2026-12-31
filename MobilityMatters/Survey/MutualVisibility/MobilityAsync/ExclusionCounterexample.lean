module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsyncModel
public import MobilityMatters.Formalization.Claims.MutualVisibility.MobilityAsync

@[expose] public section

/-!
# The excluded runs of `mobility_async` do not make the row provable: two counterexamples

Hub task 6891 (coordinator ruling of 24 Dec 2026).  Source: [Pramanick2026Mutual], publisher PDF,
pp. 470-486; Theorem 1, p. 486: "Apart from the impossibility configurations, our algorithm achieves
mutual visibility of N − f non-faulty robots without collisions in O(N) epochs under ASYNC using
O(1) colors, where f (< N) robots may experience mobility faults".

Until 24 Dec 2026 the model `model_mobility_async` left out the runs of the filter of #872 D-b.  The
model has been repaired since (#6902: `MobilityExcluded` now asks that the named robot never moves,
and has the half-turn symmetric starts E0).  This file keeps a copy of the former filter,
`FrozenExcluded`, and of the model over it, `frozenModel`.  Everything here is about the copy; nothing
here refutes the row over the repaired model, where it is STATED ONLY.

**The two counterexamples.**  In both, no program solves the start, with any number of colours and
in any time.
* **(A) is a fault of our filter, not of the paper.**  Three collinear robots, the middle one faulty
  from event time 1, before its first Look (`worldA`).  This is the paper's own impossible
  configuration E1 (p. 471), and faults may happen "at arbitrary times" (p. 472).  The filter asks
  for the fault at time 0, so it lets this run through.
* **(B) holds for the list that the paper names.**  The rhombus (±1,0), (0,±2) with a faulty centre
  (0,0), fault at time 0 (`worldB`).  It is none of E1, E2, E3 (`rhombus_not_excluded`).
  **Theorem 1 of the paper is false only if that list is meant to be complete.**  The paper does not
  say that it is; its argument for E1 (mirrored local coordinate systems, p. 471) also applies to (B).

**The list, with the page of each reading.**
* E1, p. 471: "with three collinear disoriented robots, if the middle one becomes faulty, breaking
  the collinearity is impossible".
* E2, pp. 471-472: "a configuration where a faulty robot is placed at the center of a regular polygon
  formed by the remaining N − 1 (possibly non-faulty) robots".  The rhombus is not regular.
* E3, p. 486: "the innermost layer is linear and there are odd number of robots present on that layer
  such that the central robot is equidistant from both of its neighbouring robots on that layer",
  with "a faulty central robot".  The innermost layer of (B) is the centre alone: it has no
  neighbours on that layer.

**The argument** (`halfTurn_fails`).  The start is symmetric under the half-turn about robot `b`; the
other robots are paired by an involution `σ`; `b` is the only faulty robot and is immobile from an
event time `τ ≤ 4`, before any move can end.  Paired robots get frames a half-turn apart, the same
for the whole run, and look, compute and arrive together.  The pairing holds for ever, so `b` stays
the midpoint of each pair and hides its two robots from each other.

| source | Lean name | status |
|---|---|---|
| pp. 471-472, 486, the list E1, E2, E3 as read in #872 D-b (fault at time 0) | `FrozenExcluded` (`FrozenE1`, `FrozenE2`, `FrozenE3`), `frozenModel` | DEFINITION (copy of the filter of 24 Dec 2026) |
| p. 471, the mirrored-frames argument, for every half-turn symmetric start | `halfTurn_fails` | PROVED (hypotheses: `2 ≤ k`; `σ` an involution fixing `b`; frame signs `ε` opposite on each pair; start symmetric about the origin; `τ ≤ 4`; the run is not excluded) |
| (A) is let through by the filter | `lineA_not_excluded` | PROVED |
| (A) no program solves E1 with the fault at time 1 | `worldA_not_solves` | PROVED (over `frozenModel`) |
| (B) is none of E1, E2, E3 | `rhombus_not_excluded` | PROVED |
| (B) no program solves the rhombus with a faulty centre | `worldB_not_solves` | PROVED (over `frozenModel`) |
| p. 486 Theorem 1, the survey row, from (A) alone and from (B) alone | `frozen_row_false_A`, `frozen_row_false_B` | REFUTED over `frozenModel` |

**Not formalised.**  Findings R1 to R4 of #6891 (the algorithm as printed stops on some starts outside
the list) are simulation in exact arithmetic, not Lean.  Nothing here says that the row is true for
some other list of excluded runs.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models

noncomputable section

open Classical

/-! ## The exclusion filter of 24 Dec 2026, copied, and the model over a filter -/

/-- **E1**, p. 471, as read in #872 D-b: a team of three robots on a line, the middle one faulty from
time 0 (copy of the former `MobilityExclE1`). -/
def FrozenE1 {k : ℕ} (s : Config k) (d : MobilityData k) : Prop :=
  k = 3 ∧ ∃ a b c : Fin k, b ∈ d.faulty ∧ d.faultAt b = 0 ∧ Sbtw ℝ (s a) (s b) (s c)

/-- Vertex `j` of the regular polygon with `m` vertices, centre `o`, radius `ρ` and phase `θ` (copy
of `polygonVertex`). -/
def frozenVertex (o : P) (ρ θ : ℝ) (m : ℕ) (j : ℕ) : P :=
  o + ρ • (!₂[Real.cos (θ + 2 * Real.pi * (j : ℝ) / (m : ℝ)),
    Real.sin (θ + 2 * Real.pi * (j : ℝ) / (m : ℝ))] : P)

/-- **E2**, pp. 471-472, as read in #872 D-b: a robot faulty from time 0 at the centre of a regular
polygon formed by the other robots (copy of the former `MobilityExclE2`). -/
def FrozenE2 {k : ℕ} (s : Config k) (d : MobilityData k) : Prop :=
  4 ≤ k ∧ ∃ b : Fin k, b ∈ d.faulty ∧ d.faultAt b = 0 ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ,
    {p : P | ∃ i, i ≠ b ∧ s i = p} =
      Set.range (fun j : Fin (k - 1) => frozenVertex (s b) ρ θ (k - 1) (j : ℕ))

/-- The outer convex layer of a finite set of points (copy of `hullLayer`). -/
def frozenLayer (T : Finset P) : Finset P :=
  T.filter (fun p => p ∈ frontier (convexHull ℝ (T : Set P)))

/-- Remove the outer convex layer (copy of `peelLayer`). -/
def frozenPeel (T : Finset P) : Finset P := T \ frozenLayer T

/-- **E3**, p. 486, as read in #872 D-b: the innermost convex layer `T` is a segment with an odd
number of robots, its central robot is faulty from time 0 and equidistant from its two neighbours on
the layer (copy of the former `MobilityExclE3`). -/
def FrozenE3 {k : ℕ} (s : Config k) (d : MobilityData k) : Prop :=
  ∃ T : Finset P,
    (∃ j : ℕ, frozenPeel^[j] (Finset.univ.image s) = T ∧ T.Nonempty ∧ frozenPeel T = ∅) ∧
    Collinear ℝ (T : Set P) ∧
    Odd T.card ∧ ∃ a b c : Fin k, b ∈ d.faulty ∧ d.faultAt b = 0 ∧
      s a ∈ T ∧ s b ∈ T ∧ s c ∈ T ∧ Sbtw ℝ (s a) (s b) (s c) ∧
      (∀ p ∈ T, ¬ Sbtw ℝ (s a) p (s b)) ∧ (∀ p ∈ T, ¬ Sbtw ℝ (s b) p (s c)) ∧
      dist (s a) (s b) = dist (s b) (s c) ∧
      (T.filter (fun p => Wbtw ℝ (s b) (s a) p)).card =
        (T.filter (fun p => Wbtw ℝ (s b) (s c) p)).card

/-- **The filter of 24 Dec 2026** (copy of the former `MobilityExcluded`). -/
def FrozenExcluded (k : ℕ) (s : Config k) (d : MobilityData k) : Prop :=
  FrozenE1 s d ∨ FrozenE2 s d ∨ FrozenE3 s d

/-- A filter: which starts, with which fault data, are left out. -/
abbrev RunFilter : Type := ∀ k : ℕ, Config k → MobilityData k → Prop

/-- A mobility run is admitted from `c₀` under the filter `Excl` (`MobilityAdmitted` with the filter
as a parameter). -/
def AdmittedUnder (Excl : RunFilter) {k : ℕ} {alg : PlaneAlgo axes_mobility_async k}
    (c₀ : Configuration (PlaneAlgo.system axes_mobility_async alg)
      (planeState axes_mobility_async.memory))
    (r : PlaneMobilityRun axes_mobility_async alg) : Prop :=
  r.c₀ = c₀ ∧ parts_mobility_async.framesOkRun axes_mobility_async alg r.adv ∧
    r.data.faulty.ncard < k ∧ ¬ Excl k (r.posAt 0) r.data ∧ MRun.Fair r

/-- The event branch of the variant under the filter `Excl` (`mobilityEvents` with the filter as a
parameter). -/
def eventsUnder (Excl : RunFilter) : Compose.EventReadings axes_mobility_async where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneMobilityRun axes_mobility_async (prog.at w.2.pattern),
      AdmittedUnder Excl
        (PlaneInstance.initialConf axes_mobility_async (prog.at w.2.pattern) h w.2) r ∧
      ∃ T, MobilityGoalFrom r T
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes_mobility_async (prog.at w.2.pattern),
      AdmittedUnder Excl
        (PlaneInstance.initialConf axes_mobility_async (prog.at w.2.pattern) h w.2) r →
      ∃ T, MobilityGoalFrom r T
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes_mobility_async (prog.at w.2.pattern),
      AdmittedUnder Excl
        (PlaneInstance.initialConf axes_mobility_async (prog.at w.2.pattern) h w.2) r →
      ∀ T, PlaneMobilityRun.EpochsOn r Set.univ m 0 T → MobilityGoalFrom r T

/-- The readings of the variant under the filter `Excl`. -/
def readingsUnder (Excl : RunFilter) : Compose.Readings axes_mobility_async :=
  { parts_mobility_async.readings axes_mobility_async goal_mobility_async with
    ev := eventsUnder Excl }

/-- The variant is read on its event runs, whatever the filter. -/
theorem readingsUnder_events (Excl : RunFilter) : (readingsUnder Excl).events := ⟨rfl, rfl⟩

/-- The model of the variant under the filter `Excl`. -/
def modelUnder (Excl : RunFilter) : Model :=
  { Compose.modelOfT axes_mobility_async goal_mobility_async (readingsUnder Excl)
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) with
    assumptions := mobilityAsyncAssumptions }

/-- **The model of the variant with the filter of 24 Dec 2026.** -/
def frozenModel : Model := modelUnder FrozenExcluded

/-! ## One block of six events -/

section Block

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The six events of a block: robots `i`, `i'` look, compute and arrive together. -/
def blockEv {Q : Type*} (i i' : Fin n) : ℕ → Ev n Q
  | 0 => .look i
  | 1 => .look i'
  | 2 => .compute i
  | 3 => .compute i'
  | 4 => .arrive i
  | _ => .arrive i'

/-- What robot `j` becomes after a full cycle from the state `s`. -/
def cycleOut (alg : Algorithm sys S) (paths : Paths sys) (a : sys.Adv) (s : EState sys S)
    (j : Fin n) : (sys.Pos × sys.Light) × S :=
  ((sys.move a s.seen j (alg.compute (s.conf j).2 (sys.look a s.seen j)).2.2,
    paths.write (sys.look a s.seen j) (s.conf j).1.2
      (alg.compute (s.conf j).2 (sys.look a s.seen j)).2.1),
    (alg.compute (s.conf j).2 (sys.look a s.seen j)).1)

/-- A block of two different robots that both may move: each completes a full cycle from the common
state at the start of the block, and nobody else changes. -/
theorem block_pair (r : MRun sys alg paths) (a : sys.Adv) (t : ℕ) {i i' : Fin n} (hne : i ≠ i')
    (hid : ∀ j, (r.state t).phase j = .idle) (hadv : ∀ u, r.adv u = a)
    (hev : ∀ q < 6, r.ev (t + q) = blockEv i i' q)
    (h4 : ¬ r.data.Immobile (t + 4) i) (h5 : ¬ r.data.Immobile (t + 5) i') :
    (∀ j, (r.state (t + 6)).phase j = .idle) ∧
    ((r.state (t + 6)).conf i = cycleOut alg paths a (r.state t) i ∧
      (r.state (t + 6)).conf i' = cycleOut alg paths a (r.state t) i' ∧
      ∀ j, j ≠ i → j ≠ i' → (r.state (t + 6)).conf j = (r.state t).conf j) ∧
    r.Completes (t + 4) i ∧ r.Completes (t + 5) i' := by
  have hne' := hne.symm
  have e0 := hev 0 (by omega)
  have e1 := hev 1 (by omega)
  have e2 := hev 2 (by omega)
  have e3 := hev 3 (by omega)
  have e4 := hev 4 (by omega)
  have e5 := hev 5 (by omega)
  simp only [blockEv, Nat.add_zero] at e0 e1 e2 e3 e4 e5
  set s := r.state t with hs
  have s1 : r.state (t + 1) =
      ⟨s.conf, Function.update s.phase i (.looked a s.seen)⟩ := by
    show EState.mrun alg paths r.data (r.adv t) t (r.state t) (r.ev t) = _
    rw [e0, hadv, ← hs]; simp [EState.mrun, EState.run, hid]
  have s2 : r.state (t + 2) = ⟨s.conf, Function.update (Function.update s.phase i
      (.looked a s.seen)) i' (.looked a s.seen)⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+1)) (t+1) (r.state (t+1)) (r.ev (t+1)) = _
    rw [e1, hadv, s1]
    simp only [EState.mrun, EState.run, Function.update_of_ne hne', hid]
    rfl
  have s3 : r.state (t + 3) = ⟨Function.update s.conf i
      (((s.conf i).1.1, (cycleOut alg paths a s i).1.2), (cycleOut alg paths a s i).2),
      Function.update (Function.update (Function.update s.phase i
      (.looked a s.seen)) i' (.looked a s.seen)) i (.moving (cycleOut alg paths a s i).1.1)⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+2)) (t+2) (r.state (t+2)) (r.ev (t+2)) = _
    rw [e2, hadv, s2]
    simp only [EState.mrun, EState.run, Function.update_of_ne hne, Function.update_self]
    rfl
  have s4 : r.state (t + 4) = ⟨Function.update (Function.update s.conf i
      (((s.conf i).1.1, (cycleOut alg paths a s i).1.2), (cycleOut alg paths a s i).2)) i'
      (((s.conf i').1.1, (cycleOut alg paths a s i').1.2), (cycleOut alg paths a s i').2),
      Function.update (Function.update (Function.update (Function.update s.phase i
      (.looked a s.seen)) i' (.looked a s.seen)) i (.moving (cycleOut alg paths a s i).1.1)) i'
      (.moving (cycleOut alg paths a s i').1.1)⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+3)) (t+3) (r.state (t+3)) (r.ev (t+3)) = _
    rw [e3, hadv, s3]
    simp only [EState.mrun, EState.run, Function.update_of_ne hne', Function.update_self, conf_update_ne hne']
    rfl
  have p4 : (r.state (t + 4)).phase i = .moving (cycleOut alg paths a s i).1.1 := by
    rw [s4]; simp [Function.update_of_ne hne]
  have s5 : r.state (t + 5) = ⟨Function.update (r.state (t+4)).conf i
      (cycleOut alg paths a s i), Function.update (r.state (t+4)).phase i .idle⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+4)) (t+4) (r.state (t+4)) (r.ev (t+4)) = _
    rw [e4]
    simp only [EState.mrun, h4, ite_false, EState.run, p4]
    rw [s4]
    simp only [Function.update_of_ne hne,
      conf_update_self]
  have p5 : (r.state (t + 5)).phase i' = .moving (cycleOut alg paths a s i').1.1 := by
    rw [s5]; simp only [Function.update_of_ne hne']; rw [s4]; simp [Function.update_self]
  have s6 : r.state (t + 6) = ⟨Function.update (r.state (t+5)).conf i'
      (cycleOut alg paths a s i'), Function.update (r.state (t+5)).phase i' .idle⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+5)) (t+5) (r.state (t+5)) (r.ev (t+5)) = _
    rw [e5]
    simp only [EState.mrun, h5, ite_false, EState.run, p5]
    rw [s5, s4]
    simp only [Function.update_of_ne hne', Function.update_self]
  refine ⟨fun j => ?_, ?_, ⟨e4, _, p4⟩, ⟨e5, _, p5⟩⟩
  · rw [s6, s5, s4]
    by_cases h' : j = i'
    · subst h'; simp
    · by_cases h : j = i
      · subst h; simp [Function.update_of_ne h']
      · simp [Function.update_of_ne h', Function.update_of_ne h, hid]
  · rw [s6, s5, s4]
    refine ⟨?_, ?_, fun j h h' => ?_⟩
    · simp [Function.update, hne]
    · simp
    · simp [Function.update, h', h]

/-- A block of one immobile robot `b`: it completes a cycle and stays where it is, and nobody else
changes. -/
theorem block_self (r : MRun sys alg paths) (t : ℕ) {b : Fin n}
    (hid : ∀ j, (r.state t).phase j = .idle)
    (hev : ∀ q < 6, r.ev (t + q) = blockEv b b q)
    (h4 : r.data.Immobile (t + 4) b) :
    (∀ j, (r.state (t + 6)).phase j = .idle) ∧
    (∀ j ≠ b, (r.state (t + 6)).conf j = (r.state t).conf j) ∧
    ((r.state (t + 6)).conf b).1.1 = ((r.state t).conf b).1.1 ∧
    r.Completes (t + 4) b := by
  have e0 := hev 0 (by omega)
  have e1 := hev 1 (by omega)
  have e2 := hev 2 (by omega)
  have e3 := hev 3 (by omega)
  have e4 := hev 4 (by omega)
  have e5 := hev 5 (by omega)
  simp only [blockEv, Nat.add_zero] at e0 e1 e2 e3 e4 e5
  set s := r.state t with hs
  obtain ⟨c1, s1⟩ : ∃ c, r.state (t + 1) =
      ⟨s.conf, Function.update s.phase b (.looked (r.adv t) c)⟩ := by
    refine ⟨s.seen, ?_⟩
    show EState.mrun alg paths r.data (r.adv t) t (r.state t) (r.ev t) = _
    rw [e0, ← hs]; simp [EState.mrun, EState.run, hid]
  have s2 : r.state (t + 2) = r.state (t + 1) := by
    show EState.mrun alg paths r.data (r.adv (t+1)) (t+1) (r.state (t+1)) (r.ev (t+1)) = _
    rw [e1, s1]; simp [EState.mrun, EState.run]
  obtain ⟨l, x, y, s3⟩ : ∃ l x y, r.state (t + 3) =
      ⟨Function.update s.conf b (((s.conf b).1.1, l), x),
       Function.update (Function.update s.phase b (.looked (r.adv t) c1)) b (.moving y)⟩ := by
    refine ⟨paths.write (sys.look (r.adv t) c1 b) (s.conf b).1.2
        (alg.compute (s.conf b).2 (sys.look (r.adv t) c1 b)).2.1,
      (alg.compute (s.conf b).2 (sys.look (r.adv t) c1 b)).1,
      sys.move (r.adv t) c1 b (alg.compute (s.conf b).2 (sys.look (r.adv t) c1 b)).2.2, ?_⟩
    · show EState.mrun alg paths r.data (r.adv (t+2)) (t+2) (r.state (t+2)) (r.ev (t+2)) = _
      rw [e2, s2, s1]; simp only [EState.mrun, EState.run, Function.update_self]
  have s4 : r.state (t + 4) = r.state (t + 3) := by
    show EState.mrun alg paths r.data (r.adv (t+3)) (t+3) (r.state (t+3)) (r.ev (t+3)) = _
    rw [e3, s3]; simp [EState.mrun, EState.run]
  have p4 : (r.state (t + 4)).phase b = .moving y := by rw [s4, s3]; simp
  have s5 : r.state (t + 5) = ⟨(r.state (t+4)).conf,
      Function.update (r.state (t+4)).phase b .idle⟩ := by
    show EState.mrun alg paths r.data (r.adv (t+4)) (t+4) (r.state (t+4)) (r.ev (t+4)) = _
    rw [e4]; simp only [EState.mrun, h4, ite_true, p4]
  have h5 : r.data.Immobile (t + 5) b := ⟨h4.1, h4.2.trans (by omega)⟩
  have s6 : r.state (t + 6) = r.state (t + 5) := by
    show EState.mrun alg paths r.data (r.adv (t+5)) (t+5) (r.state (t+5)) (r.ev (t+5)) = _
    rw [e5, s5]; simp [EState.mrun, h5]
  refine ⟨fun j => ?_, fun j hj => ?_, ?_, ⟨e4, _, p4⟩⟩
  · rw [s6, s5, s4, s3]
    by_cases h : j = b
    · subst h; simp
    · simp [Function.update_of_ne h, hid]
  · rw [s6, s5, s4, s3]; simp [conf_update_ne hj]
  · rw [s6, s5, s4, s3]; simp [conf_update_self]

end Block

/-! ## Frames a half-turn apart, and equal views -/

/-- The frame with origin `0`, unit `1`, and the identity (`true`) or the half-turn (`false`). -/
def sgnFrame (e : Bool) : Frame where
  origin := 0
  scale := 1
  scale_pos := one_pos
  R := if e then 1 else -1
  orthogonal := by cases e <;> simp

/-- Opposite points have equal local coordinates in frames a half-turn apart. -/
theorem sgnFrame_toLocal (e : Bool) (x : P) :
    (sgnFrame (!e)).toLocal (-x) = (sgnFrame e).toLocal x := by
  cases e <;> simp [sgnFrame, Frame.toLocal, Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Equal local targets are opposite points in frames a half-turn apart. -/
theorem sgnFrame_toGlobal (e : Bool) (u : P) :
    (sgnFrame (!e)).toGlobal u = -(sgnFrame e).toGlobal u := by
  cases e <;> simp [sgnFrame, Frame.toGlobal, Matrix.neg_mulVec]

/-- A half-turn symmetric configuration about `0`, paired by the involution `σ`. -/
def HalfTurn {k : ℕ} (σ : Fin k → Fin k) (c : Config k) : Prop := ∀ i, c (σ i) = -c i

/-- The half-turn preserves opaque sight. -/
theorem HalfTurn.sees {k : ℕ} {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i) {c : Config k}
    (hc : HalfTurn σ c) {i j : Fin k} (h : SeesOpaque c i j) : SeesOpaque c (σ i) (σ j) := by
  intro l hi hj hl
  refine h (σ l) (fun e => hi ?_) (fun e => hj ?_) ?_
  · rw [← e, hσ]
  · rw [← e, hσ]
  · rw [hc i, hc j] at hl
    rw [hc l]
    obtain ⟨x, y, hx, hy, hxy, he⟩ := hl
    exact ⟨x, y, hx, hy, hxy, by rw [← he]; module⟩

variable {k : ℕ}

/-- The robots seen by the partner `σ i` are the partners of the robots seen by `i`. -/
theorem sightRobots_halfTurn {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i) {c : Config k}
    (hc : HalfTurn σ c) (i : Fin k) :
    sightRobots .unlimited (fun c i j => axes_mobility_async.sight c i j) c (σ i) =
      (sightRobots .unlimited (fun c i j => axes_mobility_async.sight c i j) c i).map
        (Function.Involutive.toPerm σ hσ).toEmbedding := by
  ext j
  have hs : ∀ i j, axes_mobility_async.sight c i j ↔ SeesOpaque c i j := fun _ _ => Iff.rfl
  have hv : ∀ i j, Visibility.Sees .unlimited c i j := fun _ _ => trivial
  simp only [sightRobots, visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and, hs, hv,
    and_true, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨σ j, ⟨fun e => h1 (by rw [← e, hσ]), ?_⟩, hσ j⟩
    have := hc.sees hσ h2
    rwa [hσ] at this
  · rintro ⟨l, ⟨h1, h2⟩, rfl⟩
    refine ⟨fun e => h1 ?_, hc.sees hσ h2⟩
    have e' : σ l = σ i := e
    rw [← hσ l, e', hσ]

/-- The adversary's choice: robot `i` uses the frame of the sign `ε i`, at every time. -/
def sgnAdv (ε : Fin k → Bool) : PlaneAdv k := ⟨fun i => sgnFrame (ε i), fun _ => 1⟩

/-- **Paired robots have equal views.** -/
theorem view_halfTurn (alg : PlaneAlgo axes_mobility_async k) {σ : Fin k → Fin k}
    (hσ : ∀ i, σ (σ i) = i) (ε : Fin k → Bool) (cf : Fin k → P × Fin alg.c)
    (hc : HalfTurn σ (fun j => (cf j).1)) (hl : ∀ j, (cf (σ j)).2 = (cf j).2)
    {i : Fin k} (hi : ε (σ i) = !ε i) :
    planeSnapshot.view .both
        ((PlaneAlgo.system axes_mobility_async alg).look (sgnAdv ε) cf (σ i)) =
      planeSnapshot.view .both
        ((PlaneAlgo.system axes_mobility_async alg).look (sgnAdv ε) cf i) := by
  have hp : ∀ j, (sgnFrame (!ε i)).toLocal (cf (σ j)).1 = (sgnFrame (ε i)).toLocal (cf j).1 := by
    intro j
    have : (cf (σ j)).1 = -(cf j).1 := hc j
    rw [this, sgnFrame_toLocal]
  have hpos : sightPositions .unlimited (fun c i j => axes_mobility_async.sight c i j)
      (sgnFrame (!ε i)) (fun j => (cf j).1) (σ i) =
      sightPositions .unlimited (fun c i j => axes_mobility_async.sight c i j)
      (sgnFrame (ε i)) (fun j => (cf j).1) i := by
    simp only [sightPositions, sightRobots_halfTurn hσ hc, Finset.map_val, Multiset.map_map]
    rw [hp]
    congr 1
    exact Multiset.map_congr rfl fun j _ => hp j
  have hcol : sightColoredRobots .unlimited (fun c i j => axes_mobility_async.sight c i j)
      (sgnFrame (!ε i)) (fun j => (cf j).1) (fun j => (cf j).2) (σ i) =
      sightColoredRobots .unlimited (fun c i j => axes_mobility_async.sight c i j)
      (sgnFrame (ε i)) (fun j => (cf j).1) (fun j => (cf j).2) i := by
    simp only [sightColoredRobots, sightRobots_halfTurn hσ hc, Finset.map_val, Multiset.map_map]
    refine Multiset.map_congr rfl fun j _ => ?_
    show ((sgnFrame (!ε i)).toLocal (cf (σ j)).1, (cf (σ j)).2) = _
    rw [hp, hl]
  show (⟨_, _, _, _⟩ : LightView _ (Fin alg.c) k) = ⟨_, _, _, _⟩
  have hf : (sgnAdv ε).frames (σ i) = sgnFrame (!ε i) := by simp [sgnAdv, hi]
  have hf' : (sgnAdv ε).frames i = sgnFrame (ε i) := rfl
  congr 1
  · show ((sgnAdv ε).frames (σ i)).toLocal (cf (σ i)).1 = ((sgnAdv ε).frames i).toLocal (cf i).1
    rw [hf, hf', hp]
  · refine congrArg (Multiplicity.observe axes_mobility_async.multiplicity.level)
      (a₁ := sightPositions .unlimited (fun c i j => axes_mobility_async.sight c i j)
        ((sgnAdv ε).frames (σ i)) (fun j => (cf j).1) (σ i))
      (a₂ := sightPositions .unlimited (fun c i j => axes_mobility_async.sight c i j)
        ((sgnAdv ε).frames i) (fun j => (cf j).1) i) ?_
    rw [hf, hf']; exact hpos
  · show some (cf (σ i)).2 = some (cf i).2
    rw [hl]
  · refine congrArg (Multiplicity.observe axes_mobility_async.multiplicity.level)
      (a₁ := (((sgnAdv ε).frames (σ i)).toLocal (cf (σ i)).1, (cf (σ i)).2) ::ₘ
        sightColoredRobots .unlimited (fun c i j => axes_mobility_async.sight c i j)
        ((sgnAdv ε).frames (σ i)) (fun j => (cf j).1) (fun j => (cf j).2) (σ i))
      (a₂ := (((sgnAdv ε).frames i).toLocal (cf i).1, (cf i).2) ::ₘ
        sightColoredRobots .unlimited (fun c i j => axes_mobility_async.sight c i j)
        ((sgnAdv ε).frames i) (fun j => (cf j).1) (fun j => (cf j).2) i) ?_
    rw [hf, hf', hp, hl, hcol]

/-! ## The run -/

/-- Being opposite is symmetric. -/
theorem eq_neg_of_eq_neg' {x y : P} (h : x = -y) : y = -x := by rw [h, neg_neg]

/-- Two points are opposite with respect to the origin. -/
def Opp (x y : P) : Prop := x = -y

variable (alg : PlaneAlgo axes_mobility_async k)

/-- The adversary's run: in block `m` the robot `i = m mod k` and its partner `σ i` look, compute
and arrive together; robot `b` is immobile from time `τ`. -/
def pairRun (hk : 0 < k) (w : PlaneInstance k) (σ : Fin k → Fin k) (ε : Fin k → Bool) (b : Fin k)
    (τ : ℕ) : PlaneMobilityRun axes_mobility_async alg where
  c₀ := PlaneInstance.initialConf axes_mobility_async alg rfl w
  ev := fun t => blockEv ⟨t / 6 % k, Nat.mod_lt _ hk⟩ (σ ⟨t / 6 % k, Nat.mod_lt _ hk⟩) (t % 6)
  adv := fun _ => sgnAdv ε
  data := ⟨{b}, fun _ => τ⟩

/-- All robots wait, and the configuration (positions, colours, states) is paired. -/
def PairInv (σ : Fin k → Fin k)
    (s : EState (PlaneAlgo.system axes_mobility_async alg) (planeState axes_mobility_async.memory)) :
    Prop :=
  (∀ j, s.phase j = .idle) ∧ (∀ j, Opp (s.conf (σ j)).1.1 (s.conf j).1.1) ∧
    (∀ j, (s.conf (σ j)).1.2 = (s.conf j).1.2) ∧ ∀ j, (s.conf (σ j)).2 = (s.conf j).2

/-- After a common cycle from a paired state, the two robots of a pair are again opposite, with equal
colours and states. -/
theorem cycleOut_halfTurn {σ : Fin k → Fin k} (hσ : ∀ i, σ (σ i) = i) (ε : Fin k → Bool)
    {s : EState (PlaneAlgo.system axes_mobility_async alg) (planeState axes_mobility_async.memory)}
    (hs : PairInv alg σ s) {i : Fin k} (hi : ε (σ i) = !ε i) :
    Opp (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s (σ i)).1.1
      (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s i).1.1 ∧
    (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s (σ i)).1.2 =
      (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s i).1.2 ∧
    (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s (σ i)).2 =
      (cycleOut (PlaneAlgo.algorithm axes_mobility_async alg) (planePaths axes_mobility_async alg)
        (sgnAdv ε) s i).2 := by
  have hv := view_halfTurn alg hσ ε s.seen hs.2.1 hs.2.2.1 hi
  have hc : ∀ x y, (PlaneAlgo.algorithm axes_mobility_async alg).compute x
        ((PlaneAlgo.system axes_mobility_async alg).look (sgnAdv ε) s.seen (σ i)) =
      (PlaneAlgo.algorithm axes_mobility_async alg).compute y
        ((PlaneAlgo.system axes_mobility_async alg).look (sgnAdv ε) s.seen i) :=
    fun _ _ => congrArg alg.compute hv
  have hw := planePaths_plain (alg.noKeep_of_axes (axes := axes_mobility_async) rfl)
  refine ⟨?_, ?_, ?_⟩
  · simp only [cycleOut]
    rw [hc _ (s.conf i).2]
    show ((sgnAdv ε).frames (σ i)).toGlobal _ = -((sgnAdv ε).frames i).toGlobal _
    simp only [sgnAdv, hi]
    exact sgnFrame_toGlobal _ _
  · simp only [cycleOut]
    rw [hw, hw, hc _ (s.conf i).2]
  · simp only [cycleOut]
    rw [hc _ (s.conf i).2]

/-- **The pairing is kept for ever** (at the block boundaries), and in block `m` robot
`m mod k` completes a cycle. -/
theorem pairRun_inv (hk : 0 < k) (w : PlaneInstance k) {σ : Fin k → Fin k}
    (hσ : ∀ i, σ (σ i) = i) {ε : Fin k → Bool} {b : Fin k} (hb : σ b = b)
    (hε : ∀ i ≠ b, ε (σ i) = !ε i) (hw : HalfTurn σ w.start) {τ : ℕ} (hτ : τ ≤ 4) (m : ℕ) :
    PairInv alg σ ((pairRun alg hk w σ ε b τ).state (6 * m)) ∧
    (pairRun alg hk w σ ε b τ).Completes (6 * m + 4) ⟨m % k, Nat.mod_lt _ hk⟩ := by
  set r := pairRun alg hk w σ ε b τ with hr
  have key : ∀ m, PairInv alg σ (r.state (6 * m)) →
      PairInv alg σ (r.state (6 * (m + 1))) ∧
        r.Completes (6 * m + 4) ⟨m % k, Nat.mod_lt _ hk⟩ := by
    intro m hinv
    set i : Fin k := ⟨m % k, Nat.mod_lt _ hk⟩ with hi
    have hev : ∀ q < 6, r.ev (6 * m + q) = blockEv i (σ i) q := by
      intro q hq
      have h1 : (6 * m + q) / 6 = m := by omega
      have h2 : (6 * m + q) % 6 = q := by omega
      simp only [hr, pairRun, h1, h2, hi]
    have hsix : 6 * (m + 1) = 6 * m + 6 := by ring
    rw [hsix]
    by_cases hib : i = b
    · rw [hib, hb] at hev
      have him : r.data.Immobile (6 * m + 4) b := ⟨rfl, show τ ≤ _ by omega⟩
      obtain ⟨h1, h2, h3, h4⟩ := block_self r (6 * m) hinv.1 hev him
      have hσb : ∀ j, j ≠ b → σ j ≠ b := fun j hj e => hj (by rw [← hσ j, e, hb])
      rw [hib]
      refine ⟨⟨h1, fun j => ?_, fun j => ?_, fun j => ?_⟩, h4⟩
      · by_cases hj : j = b
        · subst hj
          have := hinv.2.1 j
          rw [hb] at this ⊢
          rw [h3]; exact this
        · rw [h2 _ (hσb j hj), h2 j hj]; exact hinv.2.1 j
      · by_cases hj : j = b
        · subst hj; rw [hb]
        · rw [h2 _ (hσb j hj), h2 j hj]; exact hinv.2.2.1 j
      · by_cases hj : j = b
        · subst hj; rw [hb]
        · rw [h2 _ (hσb j hj), h2 j hj]; exact hinv.2.2.2 j
    · have hne : i ≠ σ i := fun e => by
        have := hε i hib
        rw [← e] at this
        cases h : ε i <;> simp [h] at this
      have hσib : σ i ≠ b := fun e => hib (by rw [← hσ i, e, hb])
      obtain ⟨h1, ⟨c1, c2, c3⟩, h3, -⟩ := block_pair r (sgnAdv ε) (6 * m) hne hinv.1 (fun _ => rfl) hev
        (fun h => hib h.1) (fun h => hσib h.1)
      have hco := cycleOut_halfTurn alg hσ ε hinv (hε i hib)
      have hco' : ∀ j, Opp ((r.state (6 * m + 6)).conf (σ j)).1.1 ((r.state (6 * m + 6)).conf j).1.1
          ∧ ((r.state (6 * m + 6)).conf (σ j)).1.2 = ((r.state (6 * m + 6)).conf j).1.2
          ∧ ((r.state (6 * m + 6)).conf (σ j)).2 = ((r.state (6 * m + 6)).conf j).2 := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [c1, c2]
          exact hco
        · by_cases hj' : j = σ i
          · subst hj'
            rw [hσ, c1, c2]
            exact ⟨eq_neg_of_eq_neg' hco.1, hco.2.1.symm, hco.2.2.symm⟩
          · have g1 : σ j ≠ i := fun e => hj' (by rw [← e, hσ])
            have g2 : σ j ≠ σ i := fun e => hj (by rw [← hσ j, e, hσ])
            rw [c3 _ g1 g2, c3 _ hj hj']
            exact ⟨hinv.2.1 j, hinv.2.2.1 j, hinv.2.2.2 j⟩
      exact ⟨⟨h1, fun j => (hco' j).1, fun j => (hco' j).2.1, fun j => (hco' j).2.2⟩, h3⟩
  have hinv : ∀ m, PairInv alg σ (r.state (6 * m)) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ => rfl, fun j => hw j, fun _ => rfl, fun _ => rfl⟩
    | succ m ih => exact (key m ih).1
  exact ⟨hinv m, (key m (hinv m)).2⟩

/-- **No program solves a half-turn symmetric start whose central robot never moves**: for every
algorithm, and every filter `Excl` that does not exclude the run, there is an admitted run in which
the goal never holds. -/
theorem halfTurn_fails (Excl : RunFilter) (hk : 2 ≤ k) (w : PlaneInstance k) {σ : Fin k → Fin k}
    (hσ : ∀ i, σ (σ i) = i) {ε : Fin k → Bool} {b : Fin k} (hb : σ b = b)
    (hε : ∀ i ≠ b, ε (σ i) = !ε i) (hw : HalfTurn σ w.start) {τ : ℕ} (hτ : τ ≤ 4)
    (hex : ¬ Excl k w.start ⟨{b}, fun _ => τ⟩) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg,
      AdmittedUnder Excl
        (PlaneInstance.initialConf axes_mobility_async alg rfl w) r ∧
      ∀ T, ¬ MobilityGoalFrom r T := by
  have hk0 : 0 < k := by omega
  refine ⟨pairRun alg hk0 w σ ε b τ, ⟨rfl, ?_, ?_, hex, ?_⟩, ?_⟩
  · intro _ _; trivial
  · show ({b} : Set (Fin k)).ncard < k
    rw [Set.ncard_singleton]; omega
  · intro i T
    refine ⟨6 * (k * T + i) + 4, ?_, ?_⟩
    · nlinarith
    · have := (pairRun_inv alg hk0 w hσ hb hε hw hτ (k * T + i)).2
      have e : (k * T + (i : ℕ)) % k = i := by
        rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.2
      simpa only [e] using this
  · rintro T ⟨-, -, hsee⟩
    obtain ⟨a, ha⟩ : ∃ a : Fin k, a ≠ b := by
      have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
      exact exists_ne b
    have hσab : σ a ≠ b := fun e => ha (by rw [← hσ a, e, hb])
    have hne : a ≠ σ a := fun e => by
      have := hε a ha
      rw [← e] at this
      cases h : ε a <;> simp [h] at this
    have hinv := (pairRun_inv alg hk0 w hσ hb hε hw hτ T).1
    have mem : ∀ j, j ≠ b → j ∈ correctSet (pairRun alg hk0 w σ ε b τ).data := fun j hj => by
      simpa [correctSet, pairRun] using hj
    refine hsee (6 * T) (by omega) a (mem a ha) (σ a) (mem _ hσab) hne b ha.symm hσab.symm ?_
    have h1 : (pairRun alg hk0 w σ ε b τ).posAt (6 * T) (σ a) =
        -(pairRun alg hk0 w σ ε b τ).posAt (6 * T) a := hinv.2.1 a
    have h2 : (pairRun alg hk0 w σ ε b τ).posAt (6 * T) b =
        -(pairRun alg hk0 w σ ε b τ).posAt (6 * T) b := by
      have := hinv.2.1 b
      rw [hb] at this; exact this
    have h3 : (pairRun alg hk0 w σ ε b τ).posAt (6 * T) b = 0 := by
      ext j
      have h := congrArg (fun p : P => p j) h2
      simp only [PiLp.neg_apply] at h
      simp only [PiLp.zero_apply]
      linarith
    rw [h1, h3]
    exact ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩

/-! ## Transfer to the model -/

/-- If every program of the team of `w` has an admitted run that never reaches the goal, then no
uniform program solves `w`. -/
theorem not_solves_of_fails (Excl : RunFilter) (u : (modelUnder Excl).Algo)
    (w : (modelUnder Excl).World)
    (h : ∀ alg : PlaneAlgo axes_mobility_async w.1.1,
      ∃ r : PlaneMobilityRun axes_mobility_async alg,
        AdmittedUnder Excl
          (PlaneInstance.initialConf axes_mobility_async alg rfl w.1.2) r ∧
        ∀ T, ¬ MobilityGoalFrom r T) :
    (modelUnder Excl).admits u w ∧ ¬ (modelUnder Excl).Solves u w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hT : TeamOk goal_mobility_async.team k := hwf.1
  have hrun : Compose.uniformRun axes_mobility_async goal_mobility_async (readingsUnder Excl)
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k =
      ⟨k, u.1.run k, u.2 k hT⟩ := by
    simp [Compose.uniformRun, hT]
    rfl
  constructor
  · show (Compose.modelOf axes_mobility_async goal_mobility_async (readingsUnder Excl)).admits
      (Compose.uniformRun axes_mobility_async goal_mobility_async (readingsUnder Excl)
        (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k)
      ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]; rfl
  · show ¬ (Compose.modelOf axes_mobility_async goal_mobility_async (readingsUnder Excl)).Solves
      (Compose.uniformRun axes_mobility_async goal_mobility_async (readingsUnder Excl)
        (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) u () k)
      ⟨⟨k, inst⟩, hwf⟩
    rw [hrun]
    rintro ⟨-, hs⟩
    simp only [readingsUnder_events, ↓reduceIte] at hs
    obtain ⟨r, hadm, hno⟩ := h ((u.1.run k).at inst.pattern)
    obtain ⟨T, hT⟩ := hs rfl r hadm
    exact hno T hT

/-- One world that no program solves refutes the survey row of [Pramanick2026Mutual] Theorem 1. -/
theorem row_false_of_world (Excl : RunFilter) (w : (modelUnder Excl).World)
    (h : ∀ u : (modelUnder Excl).Algo, (modelUnder Excl).admits u w ∧
      ¬ (modelUnder Excl).Solves u w) :
    ¬ Claims.mutual_visibility.obligation_Pramanick2026Mutual_mobility_async_0
      (modelUnder Excl) rfl := by
  rintro ⟨u, C, -, -, -, -, hs⟩
  exact (h u).2 (hs w ⟨(h u).1, trivial⟩)

/-! ## Start A: three collinear robots, the middle one faulty from time 1 -/

/-- `(-1,0), (1,0), (0,0)`; robot `2` is the middle one. -/
def lineA : Config 3 := ![!₂[-1, 0], !₂[1, 0], 0]
/-- Robots `0` and `1` are paired. -/
def σA : Fin 3 → Fin 3 := ![1, 0, 2]

/-- The three robots of `lineA` stand on distinct points. -/
theorem lineA_injective : Function.Injective lineA := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [lineA] at h0)

/-- The world of `lineA`. -/
def worldA : frozenModel.World :=
  ⟨⟨3, ⟨lineA, 0⟩⟩, ⟨show 2 ≤ 3 by decide, trivial, lineA_injective, lineA_injective⟩⟩

/-- `lineA` is symmetric under the half-turn about its middle robot. -/
theorem lineA_halfTurn : HalfTurn σA lineA := by
  intro i
  fin_cases i <;> ext j <;> fin_cases j <;> simp [lineA, σA]

/-- **The time-0 filter lets E1 through**: the middle robot is faulty from event time `1`, not `0`. -/
theorem lineA_not_excluded : ¬ FrozenExcluded 3 lineA ⟨{2}, fun _ => 1⟩ := by
  rintro (⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩) <;>
    exact absurd h one_ne_zero

/-- **(A), a fault of our filter**: with the middle robot faulty from event time `1`, before its first
Look, no program solves the three collinear robots (E1, p. 471; faults "at arbitrary times",
p. 472). -/
theorem worldA_not_solves (u : frozenModel.Algo) :
    frozenModel.admits u worldA ∧ ¬ frozenModel.Solves u worldA := by
  refine not_solves_of_fails FrozenExcluded u worldA fun alg => ?_
  exact halfTurn_fails (k := 3) alg FrozenExcluded (by omega) ⟨lineA, 0⟩ (σ := σA)
    (ε := ![true, false, true]) (b := 2) (τ := 1) (fun i => by fin_cases i <;> rfl) rfl
    (fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi) lineA_halfTurn (by omega)
    lineA_not_excluded

/-! ## Start B: a rhombus with a faulty centre (fault at time 0) -/

/-- `(1,0), (-1,0), (0,2), (0,-2), (0,0)`; robot `4` is the centre. -/
def rhombus : Config 5 := ![!₂[1, 0], !₂[-1, 0], !₂[0, 2], !₂[0, -2], 0]
/-- Opposite vertices are paired. -/
def σB : Fin 5 → Fin 5 := ![1, 0, 3, 2, 4]

/-- The five robots of `rhombus` stand on distinct points. -/
theorem rhombus_injective : Function.Injective rhombus := by
  intro i j h
  have h0 := congrArg (fun x : P => x 0) h
  have h1 := congrArg (fun x : P => x 1) h
  fin_cases i <;> fin_cases j <;> first | rfl |
    (exfalso; norm_num [rhombus] at h0; done) | (exfalso; norm_num [rhombus] at h1)

/-- The world of the rhombus. -/
def worldB : frozenModel.World :=
  ⟨⟨5, ⟨rhombus, 0⟩⟩, ⟨show 2 ≤ 5 by decide, trivial, rhombus_injective, rhombus_injective⟩⟩

/-- `rhombus` is symmetric under the half-turn about its centre. -/
theorem rhombus_halfTurn : HalfTurn σB rhombus := by
  intro i
  fin_cases i <;> ext j <;> fin_cases j <;> simp [rhombus, σB]

/-- A point of `A` at which a nonzero linear form attains its maximum on `A` is on the outer convex
layer of `A`. -/
theorem mem_frozenLayer_of_max {A : Finset P} {p v : P} (hp : p ∈ A) (hv : v ≠ 0)
    (hmax : ∀ q ∈ A, inner ℝ v q ≤ inner ℝ v p) : p ∈ frozenLayer A := by
  refine Finset.mem_filter.2 ⟨hp, ?_⟩
  refine ⟨subset_closure (subset_convexHull ℝ _ hp), fun hint => ?_⟩
  have hsub : convexHull ℝ (A : Set P) ⊆ {q | inner ℝ v q ≤ inner ℝ v p} := by
    refine convexHull_min (fun q hq => hmax q hq) ?_
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right] at *
    have e : (a + b) * inner ℝ v p = inner ℝ v p := by rw [hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hint
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : p + (δ / (2 * ‖v‖)) • v ∈ Metric.ball p δ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (by positivity)]
    field_simp; linarith
  have := hsub (interior_subset (hball hmem))
  simp only [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    at this
  have : 0 < δ / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
  linarith

/-- Removing the outer convex layer of the rhombus leaves at most its centre. -/
theorem peel_rhombus : frozenPeel (Finset.univ.image rhombus) ⊆ {0} := by
  intro p hp
  obtain ⟨hA, hn⟩ := Finset.mem_sdiff.1 hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hA
  have key : ∀ v : P, v ≠ 0 → (∀ j, inner ℝ v (rhombus j) ≤ inner ℝ v (rhombus i)) → False :=
    fun v hv h => hn (mem_frozenLayer_of_max hA hv (by
      intro q hq; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq; exact h j))
  have inn : ∀ x y : P, inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
    intro x y; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have ne : ∀ i : Fin 5, i ≠ 4 → rhombus i ≠ 0 := fun i hi h =>
    hi (rhombus_injective (h.trans (by simp [rhombus])))
  by_cases hi : i = 4
  · subst hi; simp [rhombus]
  · refine (key (rhombus i) (ne i hi) fun j => ?_).elim
    fin_cases i <;> first | exact absurd rfl hi | skip
    all_goals rw [inn, inn]; fin_cases j <;> norm_num [rhombus]

/-- **The rhombus with a centre faulty from time 0 is none of E1, E2, E3.** -/
theorem rhombus_not_excluded : ¬ FrozenExcluded 5 rhombus ⟨{4}, fun _ => 0⟩ := by
  rintro (h | ⟨-, b, hb, -, ρ, hρ, θ, hset⟩ | ⟨T, ⟨j, hj, hne, hlast⟩, hcol, hodd, a, b, c, hb, -,
    haT, hbT, hcT, hS, -⟩)
  · exact absurd h.1 (by decide)
  · have hb4 : b = 4 := hb
    subst hb4
    have hc : rhombus 4 = 0 := by simp [rhombus]
    have hn : ∀ i : Fin 5, i ≠ 4 → rhombus i 0 ^ 2 + rhombus i 1 ^ 2 = ρ ^ 2 := by
      intro i hi
      have : rhombus i ∈ {p : P | ∃ i, i ≠ 4 ∧ rhombus i = p} := ⟨i, hi, rfl⟩
      rw [hset] at this
      obtain ⟨l, hl⟩ := this
      rw [← hl, hc]
      simp only [frozenVertex, zero_add, PiLp.smul_apply, smul_eq_mul]
      simp
      nlinarith [Real.cos_sq_add_sin_sq (θ + 2 * Real.pi * ((l : ℕ) : ℝ) / 4)]
    have h0 := hn 0 (by decide)
    have h2 := hn 2 (by decide)
    simp [rhombus] at h0 h2
    linarith
  · cases j with
    | zero =>
      -- the whole start is not collinear
      simp only [Function.iterate_zero, id] at hj
      subst hj
      have hsub : ({rhombus 0, rhombus 4, rhombus 2} : Set P) ⊆
          ((Finset.univ.image rhombus : Finset P) : Set P) := by
        intro p hp
        rcases hp with rfl | rfl | rfl <;> simp
      have h3 := hcol.subset hsub
      rw [collinear_iff_of_mem (p₀ := rhombus 4) (by simp)] at h3
      obtain ⟨v, hv⟩ := h3
      obtain ⟨x, hx⟩ := hv (rhombus 0) (by simp)
      obtain ⟨y, hy⟩ := hv (rhombus 2) (by simp)
      have hx0 := congrArg (fun p : P => p 0) hx
      have hx1 := congrArg (fun p : P => p 1) hx
      have hy0 := congrArg (fun p : P => p 0) hy
      have hy1 := congrArg (fun p : P => p 1) hy
      simp [rhombus] at hx0 hx1 hy0 hy1
      rcases hx1 with h | h
      · rw [h] at hx0; norm_num at hx0
      · rw [h] at hy1; norm_num at hy1
    | succ j =>
      have hT : T ⊆ {0} := by
        rw [← hj, Function.iterate_succ_apply]
        have : ∀ j (B : Finset P), frozenPeel^[j] B ⊆ B := by
          intro j
          induction j with
          | zero => intro B; exact subset_rfl
          | succ j ih =>
            intro B; rw [Function.iterate_succ_apply]
            exact (ih _).trans Finset.sdiff_subset
        exact (this j _).trans peel_rhombus
      have h1 := Finset.mem_singleton.1 (hT haT)
      have h2 := Finset.mem_singleton.1 (hT hbT)
      exact hS.ne_left (h2.trans h1.symm)

/-- **(B), for the list E1-E3 that the paper names (pp. 471-472, 486)**: with
the fault at time `0`, no program solves the rhombus with a faulty centre. -/
theorem worldB_not_solves (u : frozenModel.Algo) :
    frozenModel.admits u worldB ∧ ¬ frozenModel.Solves u worldB := by
  refine not_solves_of_fails FrozenExcluded u worldB fun alg => ?_
  exact halfTurn_fails (k := 5) alg FrozenExcluded (by omega) ⟨rhombus, 0⟩ (σ := σB)
    (ε := ![true, false, true, false, true]) (b := 4)
    (τ := 0) (fun i => by fin_cases i <;> rfl) rfl
    (fun i hi => by fin_cases i <;> first | rfl | exact absurd rfl hi) rhombus_halfTurn (by omega)
    rhombus_not_excluded

/-! ## The row -/

/-- The row of [Pramanick2026Mutual] Theorem 1 is false over `frozenModel`, by (A) alone. -/
theorem frozen_row_false_A :
    ¬ Claims.mutual_visibility.obligation_Pramanick2026Mutual_mobility_async_0 frozenModel rfl :=
  row_false_of_world FrozenExcluded worldA worldA_not_solves

/-- The row of [Pramanick2026Mutual] Theorem 1 is false over `frozenModel`, by (B) alone. -/
theorem frozen_row_false_B :
    ¬ Claims.mutual_visibility.obligation_Pramanick2026Mutual_mobility_async_0 frozenModel rfl :=
  row_false_of_world FrozenExcluded worldB worldB_not_solves

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync
