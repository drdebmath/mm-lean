module

public import MobilityMatters.Survey.Convergence.Models.Async
public import MobilityMatters.Survey.Convergence.Models.Assumptions.Async
public import MobilityMatters.Assemble.Plane.ComposeFacts
public import MobilityMatters.Assemble.Plane.EventRunExists

@[expose] public section

/-!
# Sanity facts of the model of the variant `async` of the family `convergence`

Hub task 123 (17 Nov 2026), brief item 3.  The model is `model_async`
(`Survey/Convergence/Models/Async.lean`, generated): [Cohen2005Gravitational], full ASYNC
event runs, oblivious point robots, unlimited visibility, strong multiplicity detection (fixed by
the source, not recorded by the survey), non-rigid moves, the plane only.

**The team.**  The family's team is "any `n`", read as `Problems.GatherAny n`, that is `2 ≤ n`
(as Theorem 2.9 of [Cohen2005Gravitational], `N ≥ 2`).  So the model has **no one-robot
instance** (`two_le_team`): the "trivial team of one robot" of the brief is not a world of the
model.  The trivial instance that the model does have is a team whose robots all start on one
point, and on it the idle program converges (`idle_solves`). If two robots start at distinct
points, an admitted event run witnesses failure of the idle program (`idle_fails_of_distinct`).
In particular, an admitted two-robot instance witnesses this failure (`idle_fails`, hub task 372).

**Colours.**  The robots are oblivious, so every program has `0` colours, both in the declared
measure `colours` and in the per-instance measure `coloursAt` of the team-from-instance model.
The lower half of `obligation_optimal_colours_async` holds for every algorithm; the row is
therefore equivalent to the existence of an algorithm that solves every instance
(`obligation_optimal_colours_async_iff`), the main row [Cohen2005Gravitational] Theorem 2.9,
which stays STATED ONLY.

| source / brief item | Lean name | status |
|---|---|---|
| the model admits an instance, for every team `n ≥ 2` | `worldAt`, `team_worldAt`, `admits_all` | PROVED |
| the team is at least two robots (`GatherAny`) | `two_le_team` | PROVED |
| a team on one point converges under the idle program | `idle_solves` | PROVED |
| Hub audit #189 PE6: the idle program fails from distinct start points | `idle_fails_of_distinct`, `idle_fails` | PROVED |
| one robot converges | — | NOT A WORLD OF THE MODEL (`two_le_team`) |
| colours of every algorithm are `0` | `colours_eq_zero`, `coloursAt_eq_zero` | PROVED |
| lower half of `obligation_optimal_colours_async` | `optimal_colours_lower` | PROVED |
| `obligation_optimal_colours_async` iff some algorithm solves every instance | `obligation_optimal_colours_async_iff` | PROVED |
| [Cohen2005Gravitational] Theorem 2.9 (`obligation_Cohen2005Gravitational_async_0`) | — | STATED ONLY |
-/

namespace MobilityMatters.Survey.Convergence.AsyncSanity

open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Survey.Convergence.Models

noncomputable section

/-- **The instance of `n ≥ 2` robots, all at the origin**: a world of the model. -/
def worldAt (n : ℕ) (hn : 2 ≤ n) : model_async.World :=
  ⟨⟨n, ⟨fun _ => 0, 0⟩⟩, ⟨hn, trivial, trivial⟩⟩

/-- The instance `worldAt n` has `n` robots. -/
theorem team_worldAt (n : ℕ) (hn : 2 ≤ n) : model_async.team (worldAt n hn) = n := rfl

/-- **Every instance has at least two robots** (the team "any `n`" is `GatherAny n`). -/
theorem two_le_team (w : model_async.World) : 2 ≤ model_async.team w := w.2.1

/-- **The idle program**: every robot stays where it is. -/
def idleU : UniformAlgo (parts_async.readings axes_async goal_async) goal_async :=
  ⟨PlaneUniformProgram.ofProgram (PlaneProgram.ofAlgo (idlePlaneAlgo axes_async 0)),
    Parts.uniform_admissible parts_async axes_async goal_async rfl _⟩

/-- The idle program run by `k` robots is the idle algorithm of `k` robots. -/
theorem idleU_run (k : ℕ) :
    idleU.1.run k = PlaneProgram.ofAlgo (idlePlaneAlgo axes_async k) := rfl

private theorem idleUniformRun (k : ℕ) (hk : TeamOk goal_async.team k) :
    uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) idleU () k =
    ⟨k, PlaneProgram.ofAlgo (idlePlaneAlgo axes_async k),
      parts_async.admitsIdle axes_async goal_async rfl k hk⟩ := by
  classical
  unfold uniformRun
  exact @dite_eq_left _ (Classical.propDecidable _) hk _ _ _

/-- **A team on one point converges**: the idle program solves every instance whose robots all
start on one point (in every admitted event run the robots never move). -/
theorem idle_solves (w : model_async.World) (hw : ∃ p, ∀ i, w.1.2.start i = p) :
    model_async.Solves (idleU : model_async.Algo) w := by
  obtain ⟨p, hp⟩ := hw
  change (compose axes_async goal_async parts_async).Solves
    (uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) idleU () w.1.1) w
  rw [idleUniformRun _ w.2.1]
  refine ⟨rfl, ?_⟩
  have hev : (parts_async.readings axes_async goal_async).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true]
  intro h r d hadmE
  obtain ⟨hr0, -⟩ := MobilityMatters.Assemble.Plane.Compose.Parts.eventAdmitted.core hadmE
  change Specs.Converges r.posAt
  refine ⟨p, fun ε hε => ⟨0, fun t _ i => ?_⟩⟩
  have h1 : r.posAt t i = r.posAt 0 i := idle_event_pos axes_async (k := w.1.1) r t i
  have h2 : r.posAt 0 i = p := by
    change (r.c₀ i).1.1 = p
    rw [hr0]
    exact hp _
  rw [h1, h2, dist_self]
  exact hε

/-- Two distinct start points rule out convergence of the idle program in the generated
full ASYNC model. -/
theorem idle_fails_of_distinct (w : model_async.World) {i j : Fin w.1.1}
    (hij : w.1.2.start i ≠ w.1.2.start j) : ¬ model_async.Solves idleU w := by
  change ¬ (compose axes_async goal_async parts_async).Solves
    (uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) idleU () w.1.1) w
  rw [idleUniformRun _ w.2.1]
  rintro ⟨-, hs⟩
  have hev : (parts_async.readings axes_async goal_async).events := ⟨rfl, rfl⟩
  simp only [hev, ite_true] at hs
  let c₀ := PlaneInstance.initialConf axes_async (idlePlaneAlgo axes_async w.1.1) rfl w.1.2
  obtain ⟨r, d, ha, -⟩ := exists_admitted_eventRun parts_async c₀
  have hc : Specs.Converges r.posAt := hs rfl r d ha
  have hpos (t : ℕ) (q : Fin w.1.1) : r.posAt t q = w.1.2.start q := by
    rw [idle_event_pos axes_async r t q]
    change (r.c₀ q).1.1 = _
    rw [ha.1]
    rfl
  obtain ⟨p, hp⟩ := hc
  have hdist : 0 < dist (w.1.2.start i) (w.1.2.start j) := dist_pos.mpr hij
  obtain ⟨T, hT⟩ := hp _ (half_pos hdist)
  have hi := hT T le_rfl i
  have hj := hT T le_rfl j
  rw [hpos T i] at hi
  rw [hpos T j, dist_comm (w.1.2.start j) p] at hj
  have htriangle := dist_triangle (w.1.2.start i) p (w.1.2.start j)
  linarith

/-- **Every algorithm has `0` colours** (the declared measure of the model). -/
theorem colours_eq_zero (u : model_async.Algo) : model_async.colours u = 0 := rfl

/-- **Every algorithm has `0` colours on every instance** (the oblivious memory). -/
theorem coloursAt_eq_zero (u : model_async.Algo) (w : model_async.World) :
    model_async.coloursAt u w = 0 := rfl

/-- Every algorithm admits every instance (the team comes from the instance). -/
theorem admits_all (u : model_async.Algo) (w : model_async.World) : model_async.admits u w :=
  composeT_admits parts_async rfl u w

/-- The idle program fails on an admitted instance of two robots on distinct points. -/
theorem idle_fails :
    ∃ w, model_async.admits idleU w ∧ ¬ model_async.Solves idleU w := by
  let w : model_async.World := ⟨⟨2, ⟨spreadConfig, 0⟩⟩, ⟨le_rfl, trivial, trivial⟩⟩
  refine ⟨w, admits_all idleU w, idle_fails_of_distinct w (i := 0) (j := 1) ?_⟩
  exact fun h => (by decide : (0 : Fin 2) ≠ 1) (spreadConfig_injective h)

/-- **The lower half of `obligation_optimal_colours_async`**: an algorithm that solves every
instance it admits has at least `0` colours. -/
theorem optimal_colours_lower (u : model_async.Algo) :
    (∀ w, model_async.admits u w → model_async.Solves u w) → 0 ≤ model_async.colours u :=
  fun _ => Nat.zero_le _

/-- `ColourComplexityIs model_async 0` holds exactly when some algorithm solves every instance it
admits and admits one. -/
theorem optimal_colours_iff :
    ColourComplexityIs model_async 0 ↔
      ∃ u : model_async.Algo, (∃ w, model_async.admits u w) ∧
        ∀ w, model_async.admits u w → model_async.Solves u w := by
  constructor
  · rintro ⟨⟨u, -, hw, hs⟩, -⟩
    exact ⟨u, hw, hs⟩
  · rintro ⟨u, hw, hs⟩
    exact ⟨⟨u, (colours_eq_zero u).le, hw, hs⟩, fun v _ => Nat.zero_le (model_async.colours v)⟩

/-- **`obligation_optimal_colours_async` reduces to solvability**: the colour row of the variant
holds over its model exactly when some algorithm admits an instance and solves every instance it
admits. -/
theorem obligation_optimal_colours_async_iff :
    Claims.convergence.obligation_optimal_colours_async model_async model_async_assumptions ↔
      ∃ u : model_async.Algo, (∃ w, model_async.admits u w) ∧
        ∀ w, model_async.admits u w → model_async.Solves u w :=
  optimal_colours_iff

end

end MobilityMatters.Survey.Convergence.AsyncSanity
