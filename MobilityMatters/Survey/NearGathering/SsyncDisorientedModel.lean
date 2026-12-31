module

public import MobilityMatters.Assemble.Plane.Assumptions.Family.NearGathering.Goal
public import MobilityMatters.Assemble.Plane.InitialDiameter
public import MobilityMatters.Formalization.Claims.NearGathering.SsyncDisoriented
public import MobilityMatters.Formalization.Framework.InitialDiameter
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Body.Point
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Scheduler.Ssync
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Memory.Oblivious
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Frames.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Movement.Rigid
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Multiplicity.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Visibility.Limited
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Opacity.Transparent
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Faults.None
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Algorithm.Deterministic
public import MobilityMatters.Assemble.Plane.Assumptions.Model.Ids.Anonymous

@[expose] public section

/-!
# Near-gathering, SSYNC, disoriented robots: the model, and [Castenow2022Unifying] Theorem 18

Hub task 6827 (contract approved by the coordinator on 23 Dec 2026).  This file holds the leaf
model of the variant `near-gathering/ssync-disoriented`, its sanity theorems, the statement of
Theorem 18 with its time bound, and two implications between the statements.  **Neither survey row
is proved here.**

## Source

[Castenow2022Unifying] Theorem 18, p. 23:13, in its precise form on p. 23:42: "Let `2/3 V ≥ τ > 0` and
`0.5 > ε > 0`.  For every λ-contracting gathering protocol `P` there exists the protocol
`P^cl(P, τ, ε)`", which is collisionless and λ'-contracting, has viewing range `V + τ`, and
"results in a near-gathering with diameter `≤ τ` of all robots in `32 π Δ² / (λ'² τ) ∈ O(Δ²)`
epochs", if `UBG_V(0)` is connected.  The survey's row asks for one program, so one protocol `P`
is enough: Go-to-the-centre (GtC), which is λ-contracting by Theorems 13 and 14, p. 23:12.
(The step-1 contract gave p. 23:12 for Theorem 18; the page is 23:13.)

| source | Lean name | status |
|---|---|---|
| the model, for a surplus `τ` | `axesAt`, `partsAt`, `modelAt` | DEFINED |
| the variant's model, `τ = 1/2` | `model_ssync_disoriented` | DEFINED |
| the survey's assumptions of the variant | `model_ssync_disoriented_assumptions` | PROVED |
| Theorem 18 with the time `O(Δ₀²)`, one `τ` | `Theorem18At` | PROVED in `Rows/SsyncDisoriented.lean` (`theorem18`) |
| row `obligation_Castenow2022Unifying_ssync_disoriented_0` | the claims file | PROVED in `Rows/SsyncDisoriented.lean` |
| row `obligation_optimal_colours_ssync_disoriented` | the claims file | PROVED in `Rows/SsyncDisoriented.lean` |
| `Theorem18At (1/2)` implies the result row | `row_of_theorem18` | PROVED (the implication) |
| the result row implies the colours row | `colours_of_row` | PROVED (the implication) |
| Theorem 18 for a class of protocols, diameter `≤ τ` | none | NOT STATED (plan below) |
| the survey's lower bound `Ω(Δ₀²)` (audit #295, record 6) | none | NOT STATED |
| sanity: every program has an admitted run | `syncRun_admitted` | PROVED |
| sanity: an admitted instance and a solver on it | `idle_solves_pair` | PROVED |
| sanity: a failing program | `idle_fails_line` | PROVED |
| sanity: exactly the starts the idle program solves | `idle_solves_iff` | PROVED |
| sanity: `Δ₀` is unbounded on the admitted instances | `modelDelta0_unbounded` | PROVED |
| Lemma 19, p. 23:16 (local and global diameter) | `local_diameter` | PROVED |
| the midpoint inequality of the plan (not in the paper) | `midpoint_in_smaller_disc` | PROVED |

## The model

* **Radii.**  The paper has two, and the model uses both.  The viewing range is `V + τ`
  (`visibility = limited (1 + τ)`); the connectivity range `V` is the radius of the start and of
  the goal, scaled to `V = 1` (`nearRadius = 1`, hub task 723).  The closed model takes
  `τ = 1/2`, which Theorem 18 allows; `Theorem18At τ` is to be proved for every `0 < τ ≤ 2/3`.
* **Start.**  Distinct points with a connected `UBG_1` (p. 23:6), `NearStart.connected`.
  Assumption 1 of [Pagli2015Near] belongs to the other variant.
* **Rigid moves** (p. 23:3).  The survey's list for this variant does not record the movement, so
  the axes carry `unrecorded := ["movement"]`.  The protocol controls the end points of the moves
  only, so nothing is claimed for non-rigid moves.
* **Unit of distance known**: `V` and `τ` are constants of the protocol.
* **Disorientation.**  No common frame, and the frames may change at every activation: the paper's
  "variable" disorientation (p. 23:2).
* Fair SSYNC, oblivious robots, points, transparent, no multiplicity detection, no faults.  Teams
  have `n ≥ 2` robots; one robot is not an instance of the engine.
* **Goal and termination.**  `GoalTerminating 1`: no collision at any time, and from some time on
  all distances are at most `1` and nobody moves.  The simultaneous termination of p. 23:7 has no
  field in the engine; by `local_diameter` the local stop test "my view has diameter `≤ τ`" has the
  same answer for all robots.
* `goalRecord.family` is only a label (`PlaneFamily` has no value for near-gathering); the goal is
  the field `goal` of `partsAt`.
* **Time** is the least number of epochs that suffices in every admitted run (p. 23:3).

## Plan of the proof (S1 to S5, not in this file)

* **S1.** GtC is contracting.  The centre of the smallest enclosing disc is a convex combination of
  at most three contact points, hence the midpoint of a segment of the hull at least half as long as
  the diameter.  GtC keeps every edge of `UBG_1`, also when only one end is active.
* **S2.** The protocol `P_τ` for the viewing range `1 + τ` (Algorithm 3; Lemmas 33 to 35).
* **S3.** The collisionless protocol `P^cl` (Algorithms 1 and 2; Lemmas 36 to 40), with inactive
  robots.
* **S4.** Time.  This replaces Lemmas 20, 22 and 41 by `midpoint_in_smaller_disc`: while the
  diameter exceeds `τ`, every active robot lands in a concentric disc whose squared radius is
  smaller by a constant `c(λ, τ)`, and a robot in the smaller disc does not leave it; so `O(Δ₀²)`
  epochs suffice.
* **S5.** Equivariance under the frames, and the assembly over the engine: `Theorem18At τ`.

**Approved deviation.**  The general theorem will be stated for λ-contracting protocols that also
satisfy the two edge bounds of the first remark below, not for every λ-contracting protocol.  GtC
satisfies them, so the rows are not affected.

## Remarks on the source text (no counterexample is claimed)

1. Lemma 43 (p. 23:42) uses, for an edge `r_i r_k` of `UBG_V`, that the two targets are within `V`,
   and that the target of `r_i` is within `V` of an inactive `r_k`.  Definition 2 (p. 23:8) asks
   only that the graph stays connected, and the two bounds are not derived from it.
2. Near-gathering is defined with a diameter `≤ c V`, `c ≤ 1/2` (p. 23:7), while Theorem 18 gives a
   diameter `≤ τ` with `τ` up to `2/3 V`.  The two agree for `τ ≤ V/2`, as in the closed model.
3. Line 4 of Algorithm 2 tests `p_k ∈ collvec_k`, which always holds; the text (p. 23:14) and
   Lemma 39 mean `collvec_i`.
4. Algorithms 1 to 3 have no stop test; stopping is described on pp. 23:5-6.  The plan: a robot
   whose view has diameter `≤ τ` stays.
5. If a robot's own target under `P_τ` is its position, line 3 of Algorithm 1 takes a minimum over
   an empty set.  The plan: the robot stays.
6. "Collapsing" (Definition 3) is not used in the proof of near-gathering.
-/

namespace MobilityMatters.Survey.NearGathering.SsyncDisorientedModel

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions

noncomputable section

/-- The axes, for the surplus `τ` of the viewing range over the connectivity range `1`. -/
def axesAt (τ : ℝ) : PlaneAxes where
  body := .point
  scheduler := .ssync
  memory := .oblivious
  frames := .none
  movement := .rigid
  multiplicity := .none
  visibility := .limited (1 + τ)
  opacity := .transparent
  faults := .none
  algorithm := .deterministic
  ids := .anonymous
  faultBudget := 0
  unit := .known
  unrecorded := ["movement"]

/-- The goal record; the family's goal is the field `goal` of `partsAt`. -/
def goalRecord : PlaneGoal where
  family := .convergence
  reading := .goal
  measure := .rounds
  team := .any
  nearRadius := 1
  nearSigma := none

/-- The meanings of the assumptions, and the family's goal at radius `1`, connected start. -/
def partsAt (τ : ℝ) : Compose.Parts where
  body := Model.Body.Point.meaning
  scheduler := Model.Scheduler.Ssync.meaning
  memory := Model.Memory.Oblivious.meaning
  frames := Model.Frames.None.meaning
  movement := Model.Movement.Rigid.meaning
  multiplicity := Model.Multiplicity.None.meaning
  visibility := Model.Visibility.Limited.meaning (1 + τ)
  opacity := Model.Opacity.Transparent.meaning
  faults := Model.Faults.None.meaning
  algorithm := Model.Algorithm.Deterministic.meaning
  ids := Model.Ids.Anonymous.meaning
  goal := Family.NearGathering.Goal.meaning goalRecord

theorem partsAt_fits (τ : ℝ) : (partsAt τ).Fits (axesAt τ) where
  access := rfl
  state := rfl
  level := rfl
  visibility := rfl
  movement := rfl
  opacity := rfl
  sight := fun _ _ _ => rfl

/-- The model for the surplus `τ`. -/
def modelAt (τ : ℝ) : Formalization.Model :=
  Compose.composeT (axesAt τ) goalRecord (partsAt τ) rfl

/-- The model of the variant: `τ = 1/2`. -/
def model_ssync_disoriented : Formalization.Model := modelAt (1 / 2)

/-- The model has exactly the assumptions of the survey's variant. -/
theorem model_ssync_disoriented_assumptions : model_ssync_disoriented.assumptions = Claims.near_gathering.assumptions_ssync_disoriented := by
  decide

/-- The model with the initial diameter. -/
def modelDelta0 (τ : ℝ) : ModelWithDelta0 :=
  { modelAt τ with delta0 := fun w => worldDelta0 w.1 }

/-- **[Castenow2022Unifying] Theorem 18 (p. 23:13) with its time bound**, for one `τ`: one program
without colours near-gathers from every admitted start, in `O(Δ₀²)` epochs (`Δ₀` rounded up).
STATED ONLY; to be proved for every `0 < τ ≤ 2/3`. -/
def Theorem18At (τ : ℝ) : Prop :=
  Claim (modelAt τ) Bound.finite (Bound.atMost fun _ => 0) Bound.finite
    (Bound.bigO fun w => (modelDelta0 τ).D w ^ 2)

/-- The time statement is the survey's result row (restated with this bound on 27 Dec 2026; the implication only). -/
theorem row_of_theorem18 (h : Theorem18At (1 / 2)) :
    Claims.near_gathering.obligation_Castenow2022Unifying_ssync_disoriented_0
      model_ssync_disoriented model_ssync_disoriented_assumptions (modelDelta0 (1 / 2)).D := h

/-- The result row implies the colours row (the implication only). -/
theorem colours_of_row
    (h : Claims.near_gathering.obligation_Castenow2022Unifying_ssync_disoriented_0
      model_ssync_disoriented model_ssync_disoriented_assumptions (modelDelta0 (1 / 2)).D) :
    Claims.near_gathering.obligation_optimal_colours_ssync_disoriented
      model_ssync_disoriented model_ssync_disoriented_assumptions := by
  obtain ⟨a, -, h2, -, -, h5, h6⟩ := h
  exact ⟨⟨a, h2 h5.choose, h5, h6⟩, fun _ _ => Nat.zero_le _⟩

/-! ## The idle program -/

variable (τ : ℝ)

/-- The idle program: every robot stays. -/
def idleU : (modelAt τ).Algo :=
  (⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt τ) 0)),
    Parts.uniform_admissible (partsAt τ) (axesAt τ) goalRecord rfl _⟩ :
    UniformAlgo ((partsAt τ).readings (axesAt τ) goalRecord) goalRecord)

/-- In a failure-free run of the idle program no robot moves. -/
theorem idle_round_pos {k : ℕ} (e : PlaneRun (axesAt τ) (idlePlaneAlgo (axesAt τ) k))
    (h : NoFaults e) (t : ℕ) (i : Fin k) : (e.conf t i).1.1 = (e.conf 0 i).1.1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [← ih]
      by_cases hi : i ∈ e.sched t
      · rw [h t i, step_active_position _ _ _ _ _ hi]
        exact congrArg Prod.fst
          (Prod.ext (idlePlaneAlgo_stay (axesAt τ) k (e.adv t)
            (fun j => (e.conf t j).1) i (e.conf t i).2) rfl :
            (_, (e.conf t i).1.2) = (e.conf t i).1)
      · rw [e.inactive_unchanged (h t i) hi]

/-- The run from `c₀` in which every robot is active in every round, in the global frames. -/
def syncRun {k : ℕ} (alg : PlaneAlgo (axesAt τ) k)
    (c₀ : Configuration (PlaneAlgo.system (axesAt τ) alg)
      (planeState (axesAt τ).memory)) : PlaneRun (axesAt τ) alg where
  conf t := Nat.rec c₀ (fun _ c => step (PlaneAlgo.system (axesAt τ) alg)
    (PlaneAlgo.algorithm (axesAt τ) alg) Set.univ
    (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv k) c) t
  sched _ := Set.univ
  adv _ := (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv k)

/-- Every program has an admitted run on every instance. -/
theorem syncRun_admitted {k : ℕ} (hk : 0 < k) (prog : PlaneProgram (axesAt τ) k)
    (w : PlaneInstance k) :
    Admitted ((partsAt τ).readings (axesAt τ) goalRecord) prog rfl w
      (syncRun τ (prog.at w.pattern)
        (PlaneInstance.initialConf (axesAt τ) (prog.at w.pattern) rfl w)) := by
  refine ⟨rfl, ⟨fun _ => ⟨⟨0, hk⟩, Set.mem_univ _⟩, ?_⟩, ?_, fun _ _ => rfl⟩
  · intro i T
    exact ⟨T, le_rfl, Set.mem_univ i⟩
  · refine Parts.frames_of_one (partsAt τ) ?_ (fun _ _ => rfl)
    intro t i
    exact Subgroup.mem_top _

/-- The idle program on a team the goal allows. -/
theorem idle_uniformRun (k : ℕ) (hk : TeamOk goalRecord.team k) :
    uniformRun (axesAt τ) goalRecord ((partsAt τ).readings (axesAt τ) goalRecord)
      ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) (idleU τ) () k =
    ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt τ) k),
      (partsAt τ).admitsIdle (axesAt τ) goalRecord rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- The idle program solves exactly the instances of diameter at most `1`. -/
theorem idle_solves_iff (w : (modelAt τ).World) :
    (modelAt τ).Solves (idleU τ) w ↔ ∀ i j, dist (w.1.2.start i) (w.1.2.start j) ≤ 1 := by
  change (compose (axesAt τ) goalRecord (partsAt τ)).Solves
    (uniformRun (axesAt τ) goalRecord ((partsAt τ).readings (axesAt τ) goalRecord)
      ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) (idleU τ) () w.1.1) w ↔ _
  rw [idle_uniformRun _ _ w.2.1]
  have hne : ¬ ((partsAt τ).readings (axesAt τ) goalRecord).events :=
    fun h => Model.Scheduler.Ssync.eventGuard_iff.mp h.1
  refine (solves_iff_runs _ hne _ w).trans ?_
  have hpos : ∀ e : PlaneRun (axesAt τ) (idlePlaneAlgo (axesAt τ) w.1.1),
      Admitted ((partsAt τ).readings (axesAt τ) goalRecord)
        (PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt τ) w.1.1)) rfl w.1.2 e →
      (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1) = fun _ => w.1.2.start := by
    intro e he
    funext t i
    exact (idle_round_pos τ e he.2.2.2 t i).trans (congrArg (fun c => (c i).1.1) he.1)
  constructor
  · rintro ⟨-, hs⟩
    have he := syncRun_admitted τ (lt_of_lt_of_le Nat.two_pos w.2.1)
      (PlaneProgram.ofAlgo (idlePlaneAlgo (axesAt τ) w.1.1)) w.1.2
    have hg : GoalTerminating 1 (fun t i => ((syncRun τ _ _).conf t i).1.1 : ℕ → Config w.1.1) :=
      hs rfl _ he
    rw [hpos _ he] at hg
    exact hg.2.choose_spec.1
  · intro hg
    refine ⟨rfl, fun _ e he => ?_⟩
    change GoalTerminating 1 (fun t i => (e.conf t i).1.1 : ℕ → Config w.1.1)
    rw [hpos e he]
    exact ⟨fun _ => w.2.2.2.1, 0, hg, fun _ _ => rfl⟩

/-! ## Sanity -/

/-- Every program admits every instance of the model. -/
theorem admits_all (u : (modelAt τ).Algo) (w : (modelAt τ).World) : (modelAt τ).admits u w :=
by
  classical
  change (uniformRun (axesAt τ) goalRecord ((partsAt τ).readings (axesAt τ) goalRecord)
    ((partsAt τ).admitsIdle (axesAt τ) goalRecord rfl) u () w.1.1).1 = w.1.1
  simp [uniformRun, w.2.1]

/-- Two robots at distance `1`. -/
def pairWorld : (modelAt τ).World :=
  ⟨Family.NearGathering.Goal.twoRobotsWorld,
    ⟨by change 2 ≤ 2; exact le_rfl, trivial, row_injective, twoRobots_connected 1 le_rfl⟩⟩

/-- Three robots in a row at distances `1`. -/
def lineWorld : (modelAt τ).World :=
  ⟨Family.NearGathering.Goal.threeInARowWorld,
    ⟨by change 2 ≤ 3; norm_num, trivial, row_injective, threeRobots_connected 1 le_rfl⟩⟩

/-- An admitted instance and a solver on it: the idle program, two robots at distance `1`. -/
theorem idle_solves_pair :
    (modelAt τ).admits (idleU τ) (pairWorld τ) ∧ (modelAt τ).Solves (idleU τ) (pairWorld τ) :=
  ⟨admits_all _ _ _, (idle_solves_iff _ _).2 goal_of_twoRobots.2.choose_spec⟩

/-- A failing program: the idle program does not solve three robots in a row. -/
theorem idle_fails_line :
    (modelAt τ).admits (idleU τ) (lineWorld τ) ∧ ¬ (modelAt τ).Solves (idleU τ) (lineWorld τ) :=
  ⟨admits_all _ _ _, fun h => not_goal_of_threeInARow
    ⟨fun _ => row_injective, 0, (idle_solves_iff _ _).1 h⟩⟩

/-- A row of `m + 1` robots at distances `1` is connected. -/
theorem row_connected (m : ℕ) : (VisibilityGraph 1 (row : Config (m + 1))).Connected := by
  have h0 : ∀ i : Fin (m + 1), (VisibilityGraph 1 (row : Config (m + 1))).Reachable 0 i := by
    intro i
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl 0
    | succ i ih =>
        refine ih.trans (SimpleGraph.Adj.reachable (row_adj_one 1 le_rfl ?_ ?_))
        · exact (Fin.castSucc_lt_succ (i := i)).ne
        · simp
  exact { preconnected := fun i j => (h0 i).symm.trans (h0 j), nonempty := ⟨0⟩ }

/-- `Δ₀` is unbounded on the instances every program admits, so the bound `O(Δ₀²)` of
`Theorem18At` is not a bound by a constant in disguise. -/
theorem modelDelta0_unbounded : (modelDelta0 τ).Delta0Unbounded := by
  intro u N
  obtain ⟨m, hm⟩ := exists_nat_ge N
  let w : (modelAt τ).World := ⟨⟨m + 1 + 1, ⟨row, 0⟩⟩,
    ⟨by change 2 ≤ m + 1 + 1; omega, trivial, row_injective, row_connected (m + 1)⟩⟩
  refine ⟨w, admits_all τ u w, ?_⟩
  have h := dist_le_configDelta0 (row : Config (m + 1 + 1)) (Fin.last (m + 1)) 0
  rw [dist_row] at h
  have h2 : (m : ℝ) + 1 ≤ configDelta0 (row : Config (m + 1 + 1)) := by
    refine le_trans ?_ h
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    simp
  change N ≤ configDelta0 (row : Config (m + 1 + 1))
  linarith

/-! ## Two facts of the proof plan -/

/-- Lemma 19 (p. 23:16): a robot whose neighbourhood in the viewing range `1 + τ` has diameter at
most `τ` sees the whole team, and the team has diameter at most `τ`. -/
theorem local_diameter {n : ℕ} {c : Config n} (hc : (VisibilityGraph 1 c).Connected) {τ : ℝ}
    (hτ : 0 ≤ τ) (i : Fin n)
    (h : ∀ j k, dist (c i) (c j) ≤ 1 + τ → dist (c i) (c k) ≤ 1 + τ → dist (c j) (c k) ≤ τ) :
    ∀ j k, dist (c j) (c k) ≤ τ := by
  have hall : ∀ j, dist (c i) (c j) ≤ 1 + τ := by
    intro j
    have hr := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hc.preconnected i j)
    induction hr with
    | refl => rw [dist_self]; linarith
    | @tail b d _ hbd ih =>
        have h1 := h i b (by rw [dist_self]; linarith) ih
        have h2 := ((visibilityGraph_adj (c := c) 1 b d).1 hbd).2
        linarith [dist_triangle (c i) (c b) (c d)]
  exact fun j k => h j k (hall j) (hall k)

/-- The step that replaces Lemmas 22 and 41: the midpoint of a segment in the disc of radius `R`
about `o` lies in the disc of radius `√(R² - ℓ²/4)`, `ℓ` the length of the segment. -/
theorem midpoint_in_smaller_disc {a b o : P} {R : ℝ} (ha : dist a o ≤ R) (hb : dist b o ≤ R) :
    dist (midpoint ℝ a b) o ^ 2 ≤ R ^ 2 - dist a b ^ 2 / 4 := by
  have hm : midpoint ℝ a b - o = (1 / 2 : ℝ) • ((a - o) + (b - o)) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hp := parallelogram_law_with_norm ℝ (a - o) (b - o)
  rw [show a - o - (b - o) = a - b by abel] at hp
  rw [dist_eq_norm, hm, norm_smul, dist_eq_norm, mul_pow]
  rw [dist_eq_norm] at ha hb
  norm_num
  nlinarith [norm_nonneg (a - o), norm_nonneg (b - o), mul_self_nonneg (R - ‖a - o‖),
    mul_self_le_mul_self (norm_nonneg _) ha, mul_self_le_mul_self (norm_nonneg _) hb]

end

end MobilityMatters.Survey.NearGathering.SsyncDisorientedModel
