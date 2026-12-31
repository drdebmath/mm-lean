module

public import Mathlib.Analysis.Convex.Between
public import MobilityMatters.Survey.MutualVisibility.Shared.MrunStayinvCrashOneAxis
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import MobilityMatters.Assemble.Plane.Core
public import MobilityMatters.Assemble.Plane.Compose
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.MobilityFault
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous
public import MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal

@[expose] public section

/-!
# The model of the variant `mobility_async` of the family `mutual-visibility`

Hand-written leaf module of hub task 828 (accepted LEAF-ONLY, 10 Dec 2026: `Models/` holds
generator output only). The routing of the value `mobility` of the axis `faults` is the generator
patch posted on #828; at the coordinator's step 2b the generator emits the variant's model from this
text.

**Source.** [Pramanick2026Mutual] Theorem 1, p. 486: "Apart from the impossibility
configurations, our algorithm achieves mutual visibility of N − f non-faulty robots without
collisions in O(N) epochs under ASYNC using O(1) colors, where f (< N) robots may experience
mobility faults"; 35 colours, §1 p. 472.  Quantifiers: ∃ one program (uniform in N and f)
∀ N ∀ f < N ∀ fault set and fault times ∀ ASYNC schedule ∀ frames ∀ admissible start.
The model reads the approved contract of the source audit #872 (coordinator ruling of
9 Dec 2026, decisions D-a … D-d).

**The model** (`model_mobility_async`): the readings of the fault-free lights/ASYNC/rigid parts
(the same value files as `lights-async-time`, without termination), whose **event branch** is
replaced by the mobility-fault event runs of `Assemble/Plane/MobilityFault.lean` (#350,
`PlaneMobilityRun`, effect `EState.mrun`).  The plane assembler has no value `mobility` for the
axis `faults` (`PlaneFaults`), so the assumptions of the model are set to the survey's list
(`model_mobility_async_assumptions_list`); the fault-free value files carry no fault reading,
and the round branch is never read (`readings_mobility_async_events`).

| source | Lean name | status |
|---|---|---|
| p. 472 "placed at distinct positions" (D-c) | `parts_mobility_async.startCondition = .distinct` | DEFINITION (routed field) |
| p. 474 mobility faults, f < N, f and N unknown, at any time; lights keep working | `MobilityAdmitted` (budget `ncard < k`, fault data in the run) | DEFINITION |
| p. 474 ASYNC, every robot (faulty included) completes infinitely many cycles | `MobilityAdmitted` (`MRun.Fair`) | DEFINITION |
| p. 474 epoch: every robot completes a full cycle | `mobilityEvents.timeBound` (`PlaneMobilityRun.EpochsOn Set.univ`) | DEFINITION |
| p. 472 goal: non-faulty robots pairwise visible, collision-free (D-a) | `MobilityGoalFrom` (`mutualVisibilityFromScoped .all .terminating`) | DEFINITION |
| (ours) the named robot is faulty and never moves in the run | `NeverMoves`; `neverMoves_iff`, `neverMoves_of_zero` | DEFINITION (OURS: the source does not say when the robot must be faulty); lemmas PROVED (hypothesis of the second: faulty with fault time 0) |
| p. 471 E1, three collinear robots (the whole team, N = 3), the middle one faulty, "the two non-faulty robots" | `MobilityExclE1`, `mobilityExclE1_team` | DEFINITION; lemma PROVED (hypothesis: E1) |
| pp. 471-472 E2, faulty robot at the centre of a regular polygon formed by the other N − 1 "(possibly non-faulty)" robots | `MobilityExclE2` | DEFINITION, as printed, N − 1 odd included |
| (ours) E0, the start is symmetric under the half-turn about the named robot, which hides two non-faulty robots from each other | `HalfTurnAbout`, `MobilityExclE0` | DEFINITION (OURS, not in the source) |
| p. 486 E3, innermost layer a segment, odd, central robot faulty and equidistant from its neighbours | `MobilityExclE3` | DEFINITION (limit of the printed algorithm, not an impossibility) |
| the excluded runs | `MobilityExcluded` | DEFINITION (completeness NOT proved) |
| E2 with N − 1 even is half-turn symmetric | `halfTurn_of_even_polygon` | PROVED (hypotheses: `4 ≤ k`, `k − 1` even, the other robots form the polygon) |
| a half-turn symmetric team is odd | `halfTurn_odd` | PROVED (hypothesis: distinct positions) |
| #6891 (A), the middle robot of three never moves, any fault time | `A_excluded` | PROVED (hypotheses: the start; robot 2 never moves) |
| #6891 (B), the rhombus whose centre never moves, any fault time | `B_excluded` | PROVED (hypotheses: the start; robot 4 never moves) |
| a fault-free run is not excluded | `faultFree_admitted` | PROVED (hypothesis: no faulty robot) |
| an admitted run with a fault: three collinear robots, an end robot faulty from any time, any program | `end_faulty_admitted` | PROVED (no hypothesis) |
| sanity: an admitted world of team 2 and of team 3 | `mobility_async_pairWorld`, `mobility_async_lineWorld` | PROVED |
| sanity: the idle program solves every admitted world of team 2, whatever the faults | `mobility_async_idle_two_solves` | PROVED |
| sanity: the idle program fails on three collinear robots (fault-free admitted run) | `mobility_async_idle_three_not_solves`, `mobility_async_not_all_solve` | PROVED |
| sanity: some program solves an admitted world (the idle program, team 2) | `mobility_async_some_solves` | PROVED |

**Readings and their limits.**
* Goal (D-a): eventually and for ever the non-faulty robots stand still (quiescence: p. 472 asks
  no termination, `terminate := false`) and see each other, every robot (faulty or not) being an
  obstacle (`SeesOpaque` through `SeeEachOtherOn`); at every time no non-faulty robot shares a
  point with any robot (#725 scope `.all`).  Limit: a collision of two faulty robots before their
  faults is not read (the #725 scope).
* Exclusions (#872 D-b, repaired by #6902, coordinator ruling of 24 Dec 2026).  A run is excluded
  when some robot `b` is faulty and never moves in the run (`NeverMoves`) and the start has the shape
  E1, E2, E0 or E3 about `b`.  The former filter asked for a fault at time 0 and had no E0; under it
  no program solves the variant (`MobilityAsync/ExclusionCounterexample.lean`, #6891).
  - **`NeverMoves` and E0 are ours.**  The source says that faults happen "at arbitrary times"
    (p. 472) and does not say when the named robot must be faulty.  E0 is the general form of the
    source's mirrored-frames argument (p. 471); that no program solves such a start is proved in the
    counterexample file (`halfTurn_fails`) when `b` is the only faulty robot, and not for further
    faulty robots.
  - E1 and E0 ask that `b` hides two non-faulty robots from each other.  E1 is the three-robot
    configuration of p. 471 (`k = 3`), so it drops no start of a team of four or more robots.  It asks
    for no equal distances; for unequal distances the impossibility is the source's claim, not Lean.
  - E2 is the source's wording: N − 1 odd is included, and the other robots may be faulty.  For N − 1
    odd the polygon's robots already see each other past the centre, so the start meets the goal
    (argued, not in Lean): there the exclusion is the paper's wording and not an impossibility.  It is
    kept because Theorem 1 is claimed only "apart from the impossibility configurations".  At least
    three polygon vertices (N ≥ 4).
  - E3 is what "our algorithm cannot solve" (p. 486), a limit of the printed algorithm; whether the
    start is solvable is an open question of the survey.  Convex layers are read by peeling the points
    on the frontier of the convex hull (`hullLayer`, `peelLayer`); a collinear set is one layer.
  - **Completeness of the exclusions is NOT proved**: other starts, or configurations reached later in
    a run, may be unsolvable.
* Frames: re-chosen at every activation (`framePersistence` default, engine finding
  PE-frames-per-activation); the source keeps one frame per robot, so an upper row over this model
  is stronger than the source (#872 D1).
* Measure: `size` counts distinct start points, which is the team under distinct starts (D-c).

**Rows** (claims file `Formalization/Claims/MutualVisibility/MobilityAsync.lean`):
`obligation_Pramanick2026Mutual_mobility_async_0` over this repaired model STATED ONLY (Theorem 1 has
no proof in the source; at best PROVED (CONDITIONAL: exclusion reading));
`obligation_lb_DiLuna2017Mutual_mobility_async_0`
NOT STATED (#872 D-d, #293 F1: the bound needs irrevocable termination, which the source does not
ask; generator patch `RESULT_NOT_STATED`); the two optimality records and the three open questions
are text only.
-/

namespace MobilityMatters.Survey.MutualVisibility.Models

open MobilityMatters.Formalization
open MobilityMatters.Assemble
open MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule

noncomputable section

open Classical

/-- The **axes** of the variant "Lights, mobility faults, ASYNC, rigid" of the family
`mutual-visibility`: `body = point`, `memory = lights`, `movement = rigid`,
`visibility = unlimited`, ASYNC, no agreement on axes.  The value `faults = mobility` has no
constructor in the assembler: the faults of the model are those of the mobility event runs
(`MobilityAdmitted`), and the axes keep `faults := .none`, `faultBudget := 0`, which no reading of
the model uses.  No termination (p. 472 asks none). -/
def axes_mobility_async : PlaneAxes where
  body := .point
  scheduler := .async
  memory := .lights
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .unlimited
  opacity := .opaque
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0

/-- The **goal record** of the variant: mutual visibility, any team (`N ≥ 2`). -/
def goal_mobility_async : PlaneGoal where
  family := .mutualVisibility
  reading := .goal
  measure := .rounds
  team := .any
  gatheringKind := .correct
  visibilityReading := .terminating

/-- The **meanings of the assumptions** of the variant, with the routed distinct start
(p. 472 "placed at distinct positions", #872 D-c). -/
noncomputable def parts_mobility_async : Assemble.Plane.Compose.Parts where
  body := MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point.meaning
  scheduler := MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Async.meaning
  memory := MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Lights.meaning
  frames := MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None.meaning
  movement := MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid.meaning
  multiplicity := MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None.meaning
  visibility := MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Unlimited.meaning
  opacity := MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Opaque.meaning
  faults := MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None.meaning
  algorithm := MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic.meaning
  ids := MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous.meaning
  goal := MobilityMatters.Assemble.Plane.Assumptions.Family.MutualVisibility.Goal.meaning
    goal_mobility_async
  startCondition := .distinct

/-! ## The excluded runs (#872 D-b, repaired by #6902) -/

/-- Robot `b` **never moves in the run** `pos`: it is faulty and stays at its start position.  OURS:
the source ([Pramanick2026Mutual] pp. 472, 474) lets faults happen at arbitrary times and does not
say when the named robot of an excluded configuration must be faulty. -/
def NeverMoves {k : ℕ} (pos : ℕ → Config k) (d : PlaneEvents.MobilityData k) (b : Fin k) : Prop :=
  b ∈ d.faulty ∧ ∀ t, pos t b = pos 0 b

/-- In a mobility run, a robot never moves exactly when it is faulty and has not moved up to its
fault. -/
theorem neverMoves_iff {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (b : Fin k) :
    NeverMoves r.posAt r.data b ↔
      b ∈ r.data.faulty ∧ ∀ t ≤ r.data.faultAt b, r.posAt t b = r.posAt 0 b := by
  refine and_congr_right fun hb => ⟨fun h t _ => h t, fun h t => ?_⟩
  rcases le_total t (r.data.faultAt b) with ht | ht
  · exact h t ht
  · have h1 : r.posAt t b = r.posAt (r.data.faultAt b) b := PlaneEvents.MRun.immobile hb t ht
    rw [h1, h _ le_rfl]

/-- A robot faulty from time 0 never moves. -/
theorem neverMoves_of_zero {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (b : Fin k) (hb : b ∈ r.data.faulty)
    (h0 : r.data.faultAt b = 0) : NeverMoves r.posAt r.data b :=
  (neverMoves_iff r b).2 ⟨hb, fun t ht => by
    have : t = 0 := by omega
    rw [this]⟩

/-- **E1** ([Pramanick2026Mutual] p. 471: "with three collinear disoriented robots, if the middle
one becomes faulty"): the team has exactly three robots, `b` is between the other two, and these are
"the two non-faulty robots".  No equidistance (the source states none). -/
def MobilityExclE1 {k : ℕ} (s : Config k) (d : PlaneEvents.MobilityData k) (b : Fin k) : Prop :=
  k = 3 ∧ ∃ a c : Fin k, a ∉ d.faulty ∧ c ∉ d.faulty ∧ Sbtw ℝ (s a) (s b) (s c)

/-- E1 concerns teams of three robots only: it excludes no start of a team of `N ≥ 4`. -/
theorem mobilityExclE1_team {k : ℕ} {s : Config k} {d : PlaneEvents.MobilityData k} {b : Fin k}
    (h : MobilityExclE1 s d b) : k = 3 := h.1

/-- The vertex `j` of the regular polygon with `m` vertices, centre `o`, radius `ρ` and phase
`θ`. -/
def polygonVertex (o : P) (ρ θ : ℝ) (m : ℕ) (j : ℕ) : P :=
  o + ρ • (!₂[Real.cos (θ + 2 * Real.pi * (j : ℝ) / (m : ℝ)),
    Real.sin (θ + 2 * Real.pi * (j : ℝ) / (m : ℝ))] : P)

/-- **E2** ([Pramanick2026Mutual] pp. 471-472, citing their [12]: "a faulty robot is placed at the
center of a regular polygon formed by the remaining N − 1 (possibly non-faulty) robots"): `b` is at
the centre of a regular polygon (at least three vertices) formed by the other robots, faulty or not.
For `N − 1` odd this is the paper's wording and not an impossibility (module docstring). -/
def MobilityExclE2 {k : ℕ} (s : Config k) (b : Fin k) : Prop :=
  4 ≤ k ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ θ : ℝ,
    {p : P | ∃ i, i ≠ b ∧ s i = p} =
      Set.range (fun j : Fin (k - 1) => polygonVertex (s b) ρ θ (k - 1) (j : ℕ))

/-- The configuration is **symmetric under the half-turn about robot `b`**. -/
def HalfTurnAbout {k : ℕ} (s : Config k) (b : Fin k) : Prop :=
  ∀ i, ∃ j, s j = Equiv.pointReflection (s b) (s i)

/-- **E0** (OURS, not in the source; #6891 (B)): the start is symmetric under the half-turn about
`b`, and `b` is the midpoint of two non-faulty robots, which it hides from each other. -/
def MobilityExclE0 {k : ℕ} (s : Config k) (d : PlaneEvents.MobilityData k) (b : Fin k) : Prop :=
  HalfTurnAbout s b ∧ ∃ a c : Fin k, a ≠ b ∧ a ∉ d.faulty ∧ c ∉ d.faulty ∧
    s c = Equiv.pointReflection (s b) (s a)

/-- The half-turn about `x` in coordinates. -/
theorem pointReflection_eq (x y : P) : Equiv.pointReflection x y = x + x - y := by
  simp [Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add]; abel

/-- A team at distinct points that is symmetric under the half-turn about one of its robots is odd:
E0 excludes no run of an even team. -/
theorem halfTurn_odd {k : ℕ} {s : Config k} (hs : Function.Injective s) {b : Fin k}
    (h : HalfTurnAbout s b) : Odd k := by
  choose σ hσ using h
  have inv : Function.Involutive σ := fun i =>
    hs (by rw [hσ, hσ, pointReflection_eq, pointReflection_eq]; abel)
  have fix : ∀ i, σ i = i ↔ i = b := by
    intro i
    constructor
    · intro e
      have h1 := hσ i
      rw [e, pointReflection_eq] at h1
      apply hs
      ext j
      have := congrArg (fun p : P => p j) h1
      simp at this
      linarith
    · rintro rfl; exact hs (by rw [hσ]; simp)
  have hc := Equiv.Perm.card_fixedPoints_modEq (f := (σ : Function.End (Fin k)))
    (p := 2) (n := 1) (by funext i; exact inv i)
  have hfp : Fintype.card (Function.fixedPoints σ) = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨b, (fix b).2 rfl⟩, fun x => Subtype.ext ((fix x.1).1 x.2)⟩
  have hc' : k ≡ Fintype.card (Function.fixedPoints σ) [MOD 2] := by
    rw [Fintype.card_fin] at hc; convert hc
  rw [hfp] at hc'
  exact Nat.odd_iff.2 hc'

/-- **E2 with `N − 1` even is a half-turn symmetric start**: opposite vertices of the polygon are
paired. -/
theorem halfTurn_of_even_polygon {k : ℕ} {s : Config k} {b : Fin k} (hk : 4 ≤ k)
    (hev : Even (k - 1)) {ρ θ : ℝ}
    (h : {p : P | ∃ i, i ≠ b ∧ s i = p} =
      Set.range (fun j : Fin (k - 1) => polygonVertex (s b) ρ θ (k - 1) (j : ℕ))) :
    HalfTurnAbout s b := by
  intro i
  by_cases hi : i = b
  · subst hi; exact ⟨i, by simp⟩
  obtain ⟨n, hn⟩ := hev
  have hn0 : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨j, hj⟩ : s i ∈ Set.range (fun j : Fin (k - 1) =>
      polygonVertex (s b) ρ θ (k - 1) (j : ℕ)) := h ▸ ⟨i, hi, rfl⟩
  have key : ∀ l m : ℕ, (l = m + n ∨ m = l + n) →
      polygonVertex (s b) ρ θ (k - 1) l =
        Equiv.pointReflection (s b) (polygonVertex (s b) ρ θ (k - 1) m) := by
    have base : ∀ m : ℕ, θ + 2 * Real.pi * ((m + n : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ) =
        θ + 2 * Real.pi * (m : ℝ) / ((k - 1 : ℕ) : ℝ) + Real.pi := by
      intro m; rw [hn]; push_cast; field_simp; ring
    rintro l m (rfl | rfl) <;> rw [pointReflection_eq] <;> unfold polygonVertex <;> rw [base] <;>
      ext x <;> fin_cases x <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring
  obtain ⟨l, hl⟩ : ∃ l : Fin (k - 1), ((l : ℕ) = j + n ∨ (j : ℕ) = l + n) := by
    by_cases hjn : (j : ℕ) < n
    · exact ⟨⟨j + n, by omega⟩, Or.inl rfl⟩
    · exact ⟨⟨j - n, by omega⟩, Or.inr (by simp; omega)⟩
  obtain ⟨i', -, hi'⟩ : polygonVertex (s b) ρ θ (k - 1) l ∈ {p : P | ∃ i, i ≠ b ∧ s i = p} :=
    h ▸ ⟨l, rfl⟩
  exact ⟨i', by rw [hi', key l j hl, ← hj]⟩

/-- The **outer convex layer** of a finite set of points: its points on the frontier of its
convex hull (for a collinear set, all of them). -/
def hullLayer (T : Finset P) : Finset P :=
  T.filter (fun p => p ∈ frontier (convexHull ℝ (T : Set P)))

/-- Remove the outer convex layer. -/
def peelLayer (T : Finset P) : Finset P := T \ hullLayer T

/-- `T` is the **innermost convex layer** of `A`: what remains of `A` after some peelings, a
nonempty set that is one layer. -/
def IsInnermostLayer (A T : Finset P) : Prop :=
  ∃ j : ℕ, peelLayer^[j] A = T ∧ T.Nonempty ∧ peelLayer T = ∅

/-- **E3** ([Pramanick2026Mutual] p. 486), a **limit of the printed algorithm** and not an
impossibility: the innermost convex layer of the start is a segment with an odd number of robots, and
`b` is its central robot, equidistant from its two neighbours on the layer. -/
def MobilityExclE3 {k : ℕ} (s : Config k) (b : Fin k) : Prop :=
  ∃ T : Finset P, IsInnermostLayer (Finset.univ.image s) T ∧ Collinear ℝ (T : Set P) ∧
    Odd T.card ∧ ∃ a c : Fin k,
      s a ∈ T ∧ s b ∈ T ∧ s c ∈ T ∧ Sbtw ℝ (s a) (s b) (s c) ∧
      (∀ p ∈ T, ¬ Sbtw ℝ (s a) p (s b)) ∧ (∀ p ∈ T, ¬ Sbtw ℝ (s b) p (s c)) ∧
      dist (s a) (s b) = dist (s b) (s c) ∧
      (T.filter (fun p => Wbtw ℝ (s b) (s a) p)).card =
        (T.filter (fun p => Wbtw ℝ (s b) (s c) p)).card

/-- The **excluded runs**: some robot `b` is faulty and never moves in the run, and the start has the
shape E1, E2, E0 or E3 about `b`.  Completeness of the list is not proved. -/
def MobilityExcluded {k : ℕ} (pos : ℕ → Config k) (d : PlaneEvents.MobilityData k) : Prop :=
  ∃ b, NeverMoves pos d b ∧
    (MobilityExclE1 (pos 0) d b ∨ MobilityExclE2 (pos 0) b ∨ MobilityExclE0 (pos 0) d b ∨
      MobilityExclE3 (pos 0) b)

/-- **A fault-free run is never excluded.** -/
theorem faultFree_admitted {k : ℕ} (pos : ℕ → Config k) (d : PlaneEvents.MobilityData k)
    (h : d.faulty = ∅) : ¬ MobilityExcluded pos d := by
  rintro ⟨b, ⟨hb, -⟩, -⟩
  simp [h] at hb

/-! ## The mobility event runs: admission, goal, time -/

/-- The **non-faulty robots** of the fault data. -/
def correctSet {k : ℕ} (d : PlaneEvents.MobilityData k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => i ∉ d.faulty)

/-- A **mobility run is admitted** from `c₀`: it starts there, its frames meet the frames
meaning, fewer robots than the team are faulty (`f < N`, any such `f`), it is not
an excluded run, and every robot (faulty ones included) completes infinitely many cycles. -/
def MobilityAdmitted (X : Compose.Parts) (axes : PlaneAxes) {k : ℕ} {alg : PlaneAlgo axes k}
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory))
    (r : PlaneMobilityRun axes alg) : Prop :=
  r.c₀ = c₀ ∧ X.framesOkRun axes alg r.adv ∧ r.data.faulty.ncard < k ∧
    ¬ MobilityExcluded r.posAt r.data ∧ PlaneEvents.MRun.Fair r

/-- The **goal from time `T`** (#872 D-a): no non-faulty robot ever shares a point with any
robot, and from `T` on the non-faulty robots stand still and see each other, every robot being
an obstacle. -/
def MobilityGoalFrom {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneMobilityRun axes alg) (T : ℕ) : Prop :=
  mutualVisibilityFromScoped .all .terminating (correctSet r.data) r.posAt T

/-- The **event branch** over the mobility runs: the goal in some / every admitted mobility run,
and the uniform bounds in epochs of all robots. -/
def mobilityEvents (X : Compose.Parts) (axes : PlaneAxes) : Compose.EventReadings axes where
  meets k prog w :=
    ∃ h : w.1 = k, ∃ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      MobilityAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r ∧
      ∃ T, MobilityGoalFrom r T
  solves k prog w :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      MobilityAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      ∃ T, MobilityGoalFrom r T
  timeBound k prog w m :=
    ∀ h : w.1 = k, ∀ r : PlaneMobilityRun axes (prog.at w.2.pattern),
      MobilityAdmitted X axes (PlaneInstance.initialConf axes (prog.at w.2.pattern) h w.2) r →
      ∀ T, PlaneMobilityRun.EpochsOn r Set.univ m 0 T → MobilityGoalFrom r T

/-- The **readings** of the variant: those of the parts, with the mobility event branch. -/
noncomputable def readings_mobility_async : Compose.Readings axes_mobility_async :=
  { parts_mobility_async.readings axes_mobility_async goal_mobility_async with
    ev := mobilityEvents parts_mobility_async axes_mobility_async }

/-- The variant is read on its event runs. -/
theorem readings_mobility_async_events : readings_mobility_async.events := ⟨rfl, rfl⟩

/-- The survey's assumptions of the variant. -/
def mobilityAsyncAssumptions : Assumptions :=
  [("body", "point"), ("faults", "mobility"), ("memory", "lights"), ("movement", "rigid"),
    ("visibility", "unlimited")]

/-- The **model** of the variant "Lights, mobility faults, ASYNC, rigid" of the family
`mutual-visibility` (see the module docstring for its readings and their limits).  The team is
supplied by the instance, and the program is uniform across teams. -/
noncomputable def model_mobility_async : Model :=
  { Compose.modelOfT axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl) with
    assumptions := mobilityAsyncAssumptions }

/-- The assumptions of the model, as a list. -/
theorem model_mobility_async_assumptions_list :
    model_mobility_async.assumptions = mobilityAsyncAssumptions := rfl

/-- The team belongs to the instance. -/
theorem model_mobility_async_teamAt (u : model_mobility_async.Algo)
    (w : model_mobility_async.World) :
    model_mobility_async.teamAt u w = model_mobility_async.team w := rfl

/-! ## Sanity facts -/

section Sanity

/-- **A program that targets its own position never moves in a mobility run**: if every
*Compute* moves the robot to where it is (`hstay`) and a path from a point to itself stays at the
point (`hpath`), then at every time `t` the stay invariant holds with every robot at its time-0
position, whatever the events (including the immobile branches of `EState.mrun`). -/
theorem mrun_stayInv {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : PlaneEvents.Paths sys} (r : PlaneEvents.MRun sys alg paths)
    (hstay : ∀ a cf i st, sys.move a cf i (alg.compute st (sys.look a cf i)).2.2 = (cf i).1)
    (hpath : ∀ x z, paths.on x x z → z = x) :
    ∀ t, PlaneEvents.StayInv (r.state t) (fun i => ((r.state 0).conf i).1.1) :=
  Shared.mrun_stayInv r hstay hpath

/-- **The idle program never moves in a mobility run.** -/
theorem idle_mrun_pos {k : ℕ} (r : PlaneMobilityRun axes_mobility_async
      (idlePlaneAlgo axes_mobility_async k)) (t : ℕ) (i : Fin k) :
    r.posAt t i = r.posAt 0 i := by
  show ((r.pos t i : P)) = (r.pos 0 i : P)
  exact congrArg (fun x => (x : P))
    ((mrun_stayInv r (Compose.idlePlaneAlgo_stay axes_mobility_async k)
      (Compose.planePaths_self axes_mobility_async _) t i).1)

/-- The point `(0, 0)` of the plane, the first start point of the sanity worlds. -/
def mvP : P := !₂[0, 0]
/-- The point `(2, 0)` of the plane, on the same horizontal line as `mvP`, at distance 2 from it;
the second start point of the sanity worlds. -/
def mvQ : P := !₂[2, 0]

/-- The two sanity points are distinct: their first coordinates are `0` and `2`. -/
theorem mvP_ne_mvQ : mvP ≠ mvQ := by
  intro h
  have := congrArg (fun x : P => x 0) h
  simp [mvP, mvQ] at this

/-- Three collinear robots, robot `2` at the midpoint of the other two. -/
def lineStart : Config 3 := ![mvP, mvQ, _root_.midpoint ℝ mvP mvQ]

/-- The three robots of `lineStart` stand on distinct points: the midpoint of two distinct points
differs from both (the distinct start of #872 D-c, and the goal's start condition). -/
theorem lineStart_injective : Function.Injective lineStart := by
  intro i j hij
  have h1 : mvP ≠ _root_.midpoint ℝ mvP mvQ :=
    fun h => mvP_ne_mvQ ((left_eq_midpoint_iff ℝ).mp h)
  have h2 : mvQ ≠ _root_.midpoint ℝ mvP mvQ :=
    fun h => mvP_ne_mvQ ((right_eq_midpoint_iff ℝ).mp h)
  fin_cases i <;> fin_cases j <;> simp_all [lineStart, mvP_ne_mvQ, mvP_ne_mvQ.symm]

/-- Two robots at distinct points. -/
def pairStart : Config 2 := ![mvP, mvQ]

/-- The two robots of `pairStart` stand on distinct points (`mvP_ne_mvQ`). -/
theorem pairStart_injective : Function.Injective pairStart := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pairStart, mvP_ne_mvQ, mvP_ne_mvQ.symm]

/-- **An admitted world of team 3**: three collinear robots at distinct points. -/
def mobility_async_lineWorld : model_mobility_async.World :=
  ⟨⟨3, ⟨lineStart, 0⟩⟩, ⟨show 2 ≤ 3 by decide, trivial, lineStart_injective, lineStart_injective⟩⟩

/-- **An admitted world of team 2.** -/
def mobility_async_pairWorld : model_mobility_async.World :=
  ⟨⟨2, ⟨pairStart, 0⟩⟩, ⟨show 2 ≤ 2 from le_rfl, trivial, pairStart_injective,
    pairStart_injective⟩⟩

/-- The idle program of `k` robots, made uniform. -/
def idleUniform (k : ℕ) : model_mobility_async.Algo :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_mobility_async k)),
    parts_mobility_async.uniform_admissible axes_mobility_async goal_mobility_async rfl _⟩

/-- The run of the uniform idle program of `k` robots on its own team. -/
theorem uniformRun_idle (k : ℕ) (hk : TeamOk goal_mobility_async.team k) :
    Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      (idleUniform k) () k =
      ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_mobility_async k),
        parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl k hk⟩ := by
  simp [Compose.uniformRun, hk, idleUniform]
  rfl

/-- **The idle program of two robots solves every admitted world of team 2**, whatever the
mobility faults: two robots at distinct points see each other and never collide. -/
theorem mobility_async_idle_two_solves (w : model_mobility_async.World)
    (hw : model_mobility_async.team w = 2) :
    model_mobility_async.Solves (idleUniform 2) w := by
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  change k = 2 at hw
  subst hw
  have hT : TeamOk goal_mobility_async.team 2 := show 2 ≤ 2 from le_rfl
  show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).Solves
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      (idleUniform 2) () 2) ⟨⟨2, inst⟩, hwf⟩
  rw [uniformRun_idle 2 hT]
  refine ⟨rfl, ?_⟩
  simp only [readings_mobility_async_events, ↓reduceIte]
  intro h r hadm
  have hinj : Function.Injective inst.start := hwf.2.2.1
  have hpos : ∀ t i, r.posAt t i = inst.start i := by
    intro t i
    refine (idle_mrun_pos r t i).trans ?_
    show ((r.c₀ i).1.1 : P) = _
    rw [hadm.1]
    rfl
  refine ⟨0, fun t i _ j hij => ?_, fun i _ t' _ => ?_, fun t _ i _ j _ hij => ?_⟩
  · rw [hpos, hpos]; exact fun h' => hij (hinj h')
  · rw [hpos, hpos]
  · intro l hli hlj
    exfalso
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp_all

/-- The synchronous configurations of a program of three robots (every robot active in every
round, compass frames). -/
def syncConf3 {axes : PlaneAxes} (alg : PlaneAlgo axes 3)
    (c₀ : Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)) :
    ℕ → Configuration (PlaneAlgo.system axes alg) (planeState axes.memory)
  | 0 => c₀
  | t + 1 => step (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg)
      Set.univ (Compose.compassAdv 3) (syncConf3 alg c₀ t)

/-- The kind of a phase: waiting, holding a snapshot, or moving. -/
def phaseKind {n : ℕ} {sys : System (Fin n)} : PlaneEvents.Phase sys → ℕ
  | .idle => 0
  | .looked _ _ => 1
  | .moving _ => 2

/-- An event changes the kinds of the phases in the same way in any two states with the same kinds. -/
theorem run_phaseKind {n : ℕ} {sys : System (Fin n)} {S : Type*} (alg : Algorithm sys S)
    (paths : PlaneEvents.Paths sys) (a : sys.Adv) {s s' : PlaneEvents.EState sys S}
    (h : ∀ j, phaseKind (s.phase j) = phaseKind (s'.phase j)) (e : PlaneEvents.Ev n sys.Pos)
    (j : Fin n) :
    phaseKind ((s.run alg paths a e).phase j) = phaseKind ((s'.run alg paths a e).phase j) := by
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact h j
  all_goals
    have hi := h i
    have hj := h j
    cases hp : s.phase i <;> cases hp' : s'.phase i <;>
      simp only [hp, hp', phaseKind] at hi <;> first
      | omega
      | (simp only [PlaneEvents.EState.run, hp, hp']
         first
         | exact hj
         | (by_cases hji : j = i
            · subst hji; simp [phaseKind]
            · simpa [Function.update_of_ne hji] using hj)
         | (split_ifs <;> exact hj))

/-- Mobility faults do not change the kinds of the phases: a faulty robot completes its cycles at the
same events. -/
theorem mrun_phaseKind {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S}
    {paths : PlaneEvents.Paths sys} (r : PlaneEvents.MRun sys alg paths) :
    ∀ t j, phaseKind ((r.state t).phase j) = phaseKind ((r.toERun.state t).phase j) := by
  intro t
  induction t with
  | zero => intro j; rfl
  | succ t ih =>
    intro j
    show phaseKind (((r.state t).mrun alg paths r.data (r.adv t) t (r.ev t)).phase j) =
      phaseKind (((r.toERun.state t).run alg paths (r.adv t) (r.ev t)).phase j)
    rw [PlaneEvents.EState.mrun_phase]
    exact run_phaseKind alg paths (r.adv t) ih (r.ev t) j

/-- **A fair mobility run exists for every program of three robots, start and fault data**: the events
of the synchronous rounds, with the given faults. -/
theorem exists_syncRun3 (alg : PlaneAlgo axes_mobility_async 3) (w : PlaneInstance 3)
    (d : PlaneEvents.MobilityData 3) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg,
      r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w ∧
      parts_mobility_async.framesOkRun axes_mobility_async alg r.adv ∧ r.data = d ∧
      PlaneEvents.MRun.Fair r := by
  let axes := axes_mobility_async
  let c₀ := PlaneInstance.initialConf axes alg rfl w
  let ex : Execution (PlaneAlgo.system axes alg) (PlaneAlgo.algorithm axes alg) :=
    { conf := syncConf3 alg c₀, sched := fun _ => Set.univ,
      adv := fun _ => Compose.compassAdv 3, step_eq := fun _ => rfl }
  let wex := ex.toW (Assemble.PlaneEvents.planePaths_plain (alg.noKeep_of_axes rfl))
  have hfair : ex.sched.Fair := fun i t => ⟨t, le_rfl, Set.mem_univ i⟩
  have hframes : parts_mobility_async.framesOkRun axes alg ex.adv :=
    fun _ _ => Compose.framesOf_compassFrame_mem axes.frames
  obtain ⟨hc0, hfr, -, hfairE, -⟩ := parts_mobility_async.eventAdmitted_wrun (axes := axes)
    (by decide : 0 < 3) rfl (alg.noHalt_of_axes rfl) (c₀ := c₀) wex rfl hfair hframes
  let r : PlaneMobilityRun axes alg := { toERun := wex.run, data := d }
  refine ⟨r, hc0, hfr, rfl, fun i T => ?_⟩
  have hnh : ¬ PlaneEventRun.Halts wex.run i := by
    rintro ⟨t, h, -⟩
    exact absurd h (by decide)
  obtain ⟨t, ht, he, y, hy⟩ := hfairE i (Set.notMem_empty i) hnh T
  refine ⟨t, ht, he, ?_⟩
  have hk : phaseKind ((r.state t).phase i) = 2 := by
    rw [mrun_phaseKind r t i]
    exact (congrArg phaseKind hy).trans rfl
  cases hp : (r.state t).phase i with
  | idle => rw [hp] at hk; simp [phaseKind] at hk
  | looked a cf => rw [hp] at hk; simp [phaseKind] at hk
  | moving z => exact ⟨z, rfl⟩

/-- **The idle program of three robots fails on three collinear robots**: in the fault-free,
fair, admitted mobility run built from the synchronous rounds, the middle robot hides the outer
two from each other for ever. -/
theorem mobility_async_idle_three_not_solves :
    ¬ model_mobility_async.Solves (idleUniform 3) mobility_async_lineWorld := by
  have hT : TeamOk goal_mobility_async.team 3 := show 2 ≤ 3 by decide
  show ¬ (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).Solves
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      (idleUniform 3) () 3) mobility_async_lineWorld
  rw [uniformRun_idle 3 hT]
  rintro ⟨-, hs⟩
  simp only [readings_mobility_async_events, ↓reduceIte] at hs
  obtain ⟨r, hc0, hfr, hd, hfairM⟩ := exists_syncRun3 (idlePlaneAlgo axes_mobility_async 3)
    ⟨lineStart, 0⟩ ⟨∅, fun _ => 0⟩
  have hempty : r.data.faulty = ∅ := by rw [hd]
  have hpos : ∀ t i, r.posAt t i = lineStart i := by
    intro t i
    refine (idle_mrun_pos r t i).trans ?_
    show ((r.c₀ i).1.1 : P) = _
    rw [hc0]
    rfl
  obtain ⟨T, -, -, hsee⟩ := hs rfl r
    ⟨hc0, hfr, by rw [hempty]; simp, faultFree_admitted _ _ hempty, hfairM⟩
  have hmem : ∀ i, i ∈ correctSet r.data := fun i => by simp [correctSet, hempty]
  have hmid : (r.posAt T 2 : P) ∈ openSegment ℝ (r.posAt T 0 : P) (r.posAt T 1 : P) := by
    rw [hpos T 0, hpos T 1, hpos T 2]
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    show (1/2 : ℝ) • mvP + (1/2 : ℝ) • mvQ = _root_.midpoint ℝ mvP mvQ
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  exact hsee T le_rfl 0 (hmem 0) 1 (hmem 1) (by simp) 2 (by simp) (by simp) hmid

/-- **An admitted run with a fault**, for every program: three collinear robots, an end robot faulty
from any time `τ`.  The exclusions do not empty the faulty runs of a start that is excluded when its
middle robot never moves. -/
theorem end_faulty_admitted (alg : PlaneAlgo axes_mobility_async 3) (τ : ℕ) :
    ∃ r : PlaneMobilityRun axes_mobility_async alg, r.data = ⟨{0}, fun _ => τ⟩ ∧
      MobilityAdmitted parts_mobility_async axes_mobility_async
        (PlaneInstance.initialConf axes_mobility_async alg rfl (⟨lineStart, 0⟩ : PlaneInstance 3))
        r := by
  obtain ⟨r, hc0, hfr, hd, hfair⟩ := exists_syncRun3 alg ⟨lineStart, 0⟩ ⟨{0}, fun _ => τ⟩
  have h0 : r.posAt 0 = lineStart := by
    funext i
    show ((r.c₀ i).1.1 : P) = _
    rw [hc0]
    rfl
  have x : ∀ i : Fin 3, (lineStart i) 0 = ![0, 2, 1] i := by
    intro i; fin_cases i <;> simp [lineStart, mvP, mvQ, midpoint_eq_smul_add]
  have nb : ∀ a c : Fin 3, ¬ Sbtw ℝ (lineStart a) (lineStart 0) (lineStart c) := by
    rintro a c ⟨⟨t, ⟨h1, h2⟩, e⟩, ha, hc⟩
    have e0 := congrArg (fun p : P => p 0) e
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, x] at e0
    fin_cases a <;> fin_cases c <;> simp at e0 ha hc <;> nlinarith
  refine ⟨r, hd, hc0, hfr, by rw [hd]; simp, ?_, hfair⟩
  rw [hd]
  rintro ⟨b, ⟨hb, -⟩, h⟩
  obtain rfl : b = 0 := hb
  rw [h0] at h
  rcases h with ⟨-, a, c, -, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨T, -, -, -, a, c, -, -, -, h, -⟩
  · exact nb a c h
  · omega
  · obtain ⟨j, hj⟩ := h 1
    have e0 := congrArg (fun p : P => p 0) hj
    rw [pointReflection_eq] at e0
    simp only [PiLp.add_apply, PiLp.sub_apply, x] at e0
    fin_cases j <;> norm_num at e0
  · exact nb a c h

/-- **(A) of #6891 is excluded**, by E1: the start `(-1,0), (1,0), (0,0)` (`lineA` of the
counterexample file) with the middle robot faulty from any time `τ`, when it never moves. -/
theorem A_excluded (pos : ℕ → Config 3) (h0 : pos 0 = ![!₂[-1, 0], !₂[1, 0], 0]) (τ : ℕ)
    (h : ∀ t, pos t 2 = pos 0 2) : MobilityExcluded pos ⟨{2}, fun _ => τ⟩ := by
  refine ⟨2, ⟨rfl, h⟩, Or.inl ⟨rfl, 0, 1, by simp, by simp, ?_⟩⟩
  rw [h0]
  refine ⟨⟨1/2, ⟨by norm_num, by norm_num⟩, ?_⟩, fun e => ?_, fun e => ?_⟩
  · ext j
    fin_cases j <;> simp [AffineMap.lineMap_apply]
    norm_num
  · have := congrArg (fun p : P => p 0) e
    simp at this
  · have := congrArg (fun p : P => p 0) e
    simp at this

/-- **(B) of #6891 is excluded**, by E0: the rhombus `(1,0), (-1,0), (0,2), (0,-2)` with its centre
(`rhombus` of the counterexample file), the centre faulty from any time `τ`, when it never moves. -/
theorem B_excluded (pos : ℕ → Config 5)
    (h0 : pos 0 = ![!₂[1, 0], !₂[-1, 0], !₂[0, 2], !₂[0, -2], 0]) (τ : ℕ)
    (h : ∀ t, pos t 4 = pos 0 4) : MobilityExcluded pos ⟨{4}, fun _ => τ⟩ := by
  refine ⟨4, ⟨rfl, h⟩, Or.inr (Or.inr (Or.inl ⟨?_, 0, 1, by decide, by simp, by simp, ?_⟩))⟩
  · rw [h0]
    intro i
    refine ⟨![1, 0, 3, 2, 4] i, ?_⟩
    rw [pointReflection_eq]
    ext j
    fin_cases i <;> fin_cases j <;> simp
  · rw [h0, pointReflection_eq]
    ext j
    fin_cases j <;> simp

/-- **Not every program solves the variant**: the uniform idle program is admitted on the
collinear world of team 3 and does not solve it. -/
theorem mobility_async_not_all_solve :
    ∃ u : model_mobility_async.Algo, ∃ w : model_mobility_async.World,
      model_mobility_async.admits u w ∧ ¬ model_mobility_async.Solves u w := by
  refine ⟨idleUniform 3, mobility_async_lineWorld, ?_, mobility_async_idle_three_not_solves⟩
  have hT : TeamOk goal_mobility_async.team 3 := show 2 ≤ 3 by decide
  show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).admits
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      (idleUniform 3) () 3) mobility_async_lineWorld
  rw [uniformRun_idle 3 hT]
  rfl

/-- **Some program solves an admitted world** (non-vacuity of the solver side): the idle
program on the world of team 2. -/
theorem mobility_async_some_solves :
    ∃ u : model_mobility_async.Algo, ∃ w : model_mobility_async.World,
      model_mobility_async.admits u w ∧ model_mobility_async.Solves u w := by
  refine ⟨idleUniform 2, mobility_async_pairWorld, ?_,
    mobility_async_idle_two_solves _ rfl⟩
  have hT : TeamOk goal_mobility_async.team 2 := show 2 ≤ 2 from le_rfl
  show (Compose.modelOf axes_mobility_async goal_mobility_async readings_mobility_async).admits
    (Compose.uniformRun axes_mobility_async goal_mobility_async readings_mobility_async
      (parts_mobility_async.admitsIdle axes_mobility_async goal_mobility_async rfl)
      (idleUniform 2) () 2) mobility_async_pairWorld
  rw [uniformRun_idle 2 hT]
  rfl

end Sanity

end

end MobilityMatters.Survey.MutualVisibility.Models
