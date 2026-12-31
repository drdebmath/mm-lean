# The team from the instance (option A): a design plan

5 November 2026. A design note only: no Lean file was edited and nothing was committed. The
concurrent lane that adds the inhabitation guard to `Claim` (`Formalization/Framework.lean`,
`Claims.lean`) is assumed to land **first**. Everything below is written to apply on top of it.

## 0. Summary

**The problem.** Today, in the assemblers that model families whose team is chosen by the
adversary, an algorithm is a program for exactly `k` robots. Examples are `GraphAgents`
(`Algo ∋ program.agents`), `Plane` (`Σ k, PlaneProgram axes k`) and `Matter`
(`MatterProgram.particles`). `admits alg w` pins `team w = agents alg`. So:

* the robots effectively know `k`, whatever the knowledge axis says;
* a survey claim "for every `n`" becomes "for each `k` there is a program". These are the
  `(TEAM k)` rows.
* a single small team gives a witness that discharges a claim degenerately. These are the
  `DEGENERATE (TEAM 2)` rows: the idle program of two robots.
* the constant of an `Ω(g(team))` bound can depend on `k`, so the bound holds for every
  measure (`FixedTeamShape.needsOmega_of_fixed_team`).

**Option A, as designed here.** The algorithm is one program, with no `k`. The instance
supplies the team and the start. The agent slot of a claim is read as a **team class**: a
precondition on the team of the instance. Combined with the inhabitation guard, this one
reading covers both kinds of family:

* **input-team families** (dispersion, gathering, uniform circle formation, mutual visibility,
  pattern formation, amoebots, …). `admits` does not depend on any team of the algorithm, so
  the claim says: *one program solves every admitted instance whose team is in the class*.
* **resource-team families** (luminous and oblivious exploration, black-hole search). The
  algorithm still chooses its team, and `admits` pins it. With the guard, "the team of the
  admitted instances is in the class" is then equivalent to today's `agents alg ≤ k`, so
  these models need **no migration**.

**What the robots know.** Knowledge of `k` or `n` is expressed by what the program receives,
using one generic construction, `Model.teamFromInstance` with a `Knowledge` record. This
generalises the existing `withBoundFixed` and follows `Assemble/CollisionFree.lean`, which
already works this way (`act : Know → …`, `team w := w.1.k`).

**Order of work.**

1. F0, Framework, additive: new shapes next to the old ones, plus transfer lemmas.
2. CollisionFree (small).
3. Matter (small).
4. Plane (medium).
5. GraphAgents (large; two lanes).
6. ObliviousGraphGathering (medium).
7. RingDeployment within GraphRobots (small).
8. F-final: unify `Claim` with `ClaimT`.

The resource assemblers and the known-`k` assemblers (Luminous\*, BlackHole, the exploration
part of GraphRobots, ObliviousGridFull, Search, MovingTarget) are left as they are.

**Expected gains.**

* About 12 collaborative-exploration rows lose the `(TEAM k)` qualifier.
* About 10 booked dispersion time rows become non-degenerate statements, and
  `FixedTeamShape` retires.
* 3 dispersion `k = n` rows become statable, and 10 dispersion memory rows become statable
  (they stay blocked by the identifier convention).
* 8 uniform-circle-formation rows and the mutual-visibility rows with `DEGENERATE (TEAM 2)`
  witnesses become faithful `STATED ONLY` rows.
* The 6 pattern-formation rows and 4 leader-election-amoebots rows marked `PROVED (TEAM 2)`
  become explicit team-class sub-family statements (`Bound.exact 2`). Their status is kept,
  and the full rows become faithful.
* The gathering "`k ≥ 3`" / "`k ≥ 5`" preconditions become statable as team classes.

No row is proved by the migration alone. The gain is fidelity: every surviving `PROVED` then
means what the survey says.

---

## 1. The Framework change

### 1.1 Principle

The team of a run is a property of the **instance**. Whether the **algorithm** chooses it
(the resource reading) or the **adversary** does (the input reading) is said by `admits`, not
by the shapes:

* **resource model**: `admits alg w → M.team w = (team chosen by alg)`;
* **input model**: `admits alg w` does not mention a team of `alg`.

The shapes read the agent bound as a filter on `M.teamAt alg w`, which is the team of the run
of `alg` on `w`. They relativise every other bound to the instances the claim covers.

### 1.2 New fields of `Model` (defaults keep every existing model unchanged)

```lean
structure Model where
  …                                   -- unchanged fields
  agents : Algo → ℕ                   -- kept for now: the team the algorithm *declares*
                                      --   (resource models); 0 in input models
  /-- **the team of the run of `alg` on `w`** (option A).  Resource models leave the
  default; input models set it to `team w`. -/
  teamAt : Algo → World → ℕ := fun alg _ => agents alg
  /-- the colours the program uses on `w`: equal to `colours` unless the robots are told
  `n` or `k` and the palette depends on it -/
  coloursAt : Algo → World → ℕ := fun alg _ => colours alg
```

`team : World → ℕ` keeps its meaning (the team of the instance). In an input model,
`teamAt alg w = team w`, and `agents` is junk (`0`), as `team` is junk today in the resource
models.

### 1.3 Bounds relative to a class, and the team class

```lean
/-- The team `k` of the instance `w` is in the class the bound describes; `C` is the
constant of an `O`, chosen once for the claim. -/
def Bound.teamIn {W : Type _} : Bound W → ℕ → W → ℕ → Prop
  | .atMost f,  _, w, k => k ≤ f w
  | .atLeast f, _, w, k => f w ≤ k
  | .bigO f,    C, w, k => k ≤ C * f w + C
  | .exact n,   _, _, k => k = n
  | .finite,    _, _, _ => True
  | .impossible,_, _, _ => False

/-- A bound on the instances of a class `S` only. -/
def Bound.holdsOn {W : Type _} (S : W → Prop) : Bound W → (W → ℕ) → Prop
  | .atMost f,  g => ∀ w, S w → g w ≤ f w
  | .atLeast f, g => ∀ w, S w → f w ≤ g w
  | .bigO f,    g => ∃ C, ∀ w, S w → g w ≤ C * f w + C
  | .exact n,   g => ∀ w, S w → g w = n
  | .finite,    _ => True
  | .impossible,_ => False

theorem Bound.holds.holdsOn {W} {S : W → Prop} {b : Bound W} {g : W → ℕ}
    (h : Bound.holds b g) : Bound.holdsOn S b g          -- old proofs transfer

/-- The instances a claim with the team bound `a` (constant `C`) covers for `alg`. -/
def Covers (M : Model) (a : Bound M.World) (C : ℕ) (alg : M.Algo) (w : M.World) : Prop :=
  M.admits alg w ∧ a.teamIn C w (M.teamAt alg w)

def TimeHoldsOn (M : Model) (S : M.World → Prop) (t : Bound M.World) (alg : M.Algo) : Prop :=
  match t with
  | .finite => True
  | t => Bound.holdsOn S t (fun w => M.time alg w) ∧ ∀ w, S w → M.timeBounded alg w
```

`RBound.holdsOn` is defined the same way.

### 1.4 `Claim`, `RClaim`, `Question`, `QuestionOn`

During the migration these live **beside** the old shapes, under the suffix `T` (§3). At
F-final they replace them.

```lean
/-- **A claim** (option A): one algorithm, one `O`-constant for the team class; the class is
inhabited (the guard); on every covered instance the measures meet their bounds and the
goal is met. -/
def ClaimT (M : Model) (a c b t : Bound M.World) : Prop :=
  ∃ alg : M.Algo, ∃ C : ℕ,
    (∃ w, Covers M a C alg w) ∧
    Bound.holdsOn (Covers M a C alg) c (fun w => M.coloursAt alg w) ∧
    Bound.holdsOn (Covers M a C alg) b (fun w => M.bits alg w) ∧
    TimeHoldsOn M (Covers M a C alg) t alg ∧
    ∀ w, Covers M a C alg w → M.Solves alg w

def RClaimT (M : Model) (a c b : Bound M.World) (r : RBound M.World) : Prop := …  -- same, `cost`

def QuestionT (M : Model) (a c b t : Bound M.World) : Prop := ¬ ClaimT M a c b t

/-- The impossibility on a class `P` of instances (unchanged idea; the team class is now the
slot `a`, and `P` is for the other preconditions: the size, the start, `k < n`). -/
def QuestionOnT (M : Model) (P : M.World → Prop) (a c b t : Bound M.World) : Prop :=
  ¬ ∃ alg : M.Algo, ∃ C : ℕ,
    (∃ w, Covers M a C alg w ∧ P w) ∧
    Bound.holdsOn (fun w => Covers M a C alg w ∧ P w) c (fun w => M.coloursAt alg w) ∧
    Bound.holdsOn (fun w => Covers M a C alg w ∧ P w) b (fun w => M.bits alg w) ∧
    TimeHoldsOn M (fun w => Covers M a C alg w ∧ P w) t alg ∧
    ∀ w, Covers M a C alg w → P w → M.Solves alg w
```

**Agreement with the old shapes on resource models** (the lemma that makes those models need
no migration):

```lean
/-- In a model whose admitted instances have the algorithm's own team
(`teamAt = agents`, the default), an old claim with the guard is a new claim, for every
bound but `bigO` on the team (which the old shape read degenerately: a constant team is
`O(anything)`). -/
theorem ClaimT_iff_Claim_of_fixed {M : Model} (hfix : ∀ alg w, M.teamAt alg w = M.agents alg)
    {a c b t} (ha : a.notBigO) : ClaimT M a c b t ↔ Claim M a c b t      -- Claim with the guard
```

### 1.5 Agent lower bounds and agent optimality

"At least `k` robots are needed" is read **team by team**. For no team `j < k` does an
algorithm meet the goal on every covered instance of team `j`:

```lean
def NeedsAgents (M : Model) (k : ℕ) (c b t : Bound M.World)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ j < k, QuestionOnT M P (Bound.exact j) c b t

/-- Non-vacuity, by the rule of the library: the smaller teams exist on the class, and the
goal is met with `k`. -/
def NeedsAgents.Met (M : Model) (k : ℕ) (P : M.World → Prop) : Prop :=
  (∀ j < k, ∃ alg w, M.admits alg w ∧ M.teamAt alg w = j ∧ P w) ∧
  ∃ alg w, M.admits alg w ∧ M.teamAt alg w = k ∧ P w ∧ M.Solves alg w

def AgentComplexityIsT (M : Model) (k : ℕ) : Prop :=
  ClaimT M (Bound.exact k) .finite .finite .finite ∧ NeedsAgents M k .finite .finite .finite
```

Why "team by team" and not `QuestionOnT M P (Bound.atMost (k-1)) …`: in an input model the
latter only says that no *single* program handles all teams below `k` at once, which is
weaker than the survey's statement. In a resource model the two agree, because an algorithm
pins one team (`NeedsAgents_iff_atMost_of_fixed`).

The per-instance `Needs`, `NeedsWith` and `NeedsOmegaEach` keep their text. Only the measure
`fun alg _ => M.agents alg` becomes `fun alg w => M.teamAt alg w`.

### 1.6 Colour complexity, with uniformity across teams

```lean
def ColourComplexityIsT (M : Model) (c : ℕ) (a : Bound M.World := .finite) : Prop :=
  ClaimT M a (Bound.atMost (fun _ => c)) .finite .finite ∧
  ∀ alg : M.Algo, ∀ C, (∃ w, Covers M a C alg w) → (∀ w, Covers M a C alg w → M.Solves alg w) →
    ∃ w, Covers M a C alg w ∧ c ≤ M.coloursAt alg w
```

In an input model with `a = .finite`, this says: one program, with one palette for every
team, uses `c` colours, and none uses fewer. That is the survey's reading. A per-team colour
result is the same shape with `a := Bound.exact k`.

### 1.7 `Ω` and `Θ`: the growth clause

In option A the algorithm no longer fixes the team, so the degeneracy of
`needsOmega_of_fixed_team` disappears. A **new** degeneracy appears instead: for
`f = g ∘ team`, the witness may take a team of `1`, and `f w ≤ c · μ + c` then holds
trivially. Hence the witness must make the bound's own argument large:

```lean
def NeedsOmegaT (M : Model) (μ : M.Algo → M.World → ℕ) (f : M.World → ℕ)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → P w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, ∃ w, M.admits alg w ∧ P w ∧ N ≤ f w ∧
      f w ≤ c * μ alg w + c
```

* `NeedsOmegaTimeT` is the same with `¬ M.timeBounded alg w ∨ …`.
* `ThetaBoundT := ClaimT ∧ NeedsOmegaT`; `ThetaBoundTimeT` likewise.
* `NeedsOmegaOften` already quantifies over witnesses with an `∃ alg` clause. It only needs
  `teamAt`.
* `P` carries preconditions such as "`k = n`" (`fun w => M.team w = M.size w`): the three
  dispersion rows of `dispersion-shape-2026-11-05.md` §3.
* `NeedsOmegaT.of_size` (lemma): when `f ≥ size` (or `f` is monotone and unbounded in the
  size), the old witness `size w ≥ N'` gives `N ≤ f w` for a suitable `N'`. Old size-indexed
  proofs therefore transfer with one line. For `f = log₂ size`, take `N' = 2^N`.

### 1.8 Option A as a construction, and the knowledge axis

New file `Formalization/TeamFromInstance.lean`, a generalisation of `BoundedKnowledge.lean`.
An assembler need not rewrite its engine. It supplies `run`, which runs a team-free program
with a team of `k` robots told `x`:

```lean
/-- What the robots are told before they start (the knowledge axis). -/
structure Knowledge (W : Type) where
  K : Type
  told : W → K

def Knowledge.nothing (W) : Knowledge W := ⟨Unit, fun _ => ()⟩
def Knowledge.team (M : Model) : Knowledge M.World := ⟨ℕ, M.team⟩
def Knowledge.size (M : Model) : Knowledge M.World := ⟨ℕ, M.size⟩
def Knowledge.both (M : Model) : Knowledge M.World := ⟨ℕ × ℕ, fun w => (M.size w, M.team w)⟩
-- `bound-n` stays `withBoundFixed`, composed on the result

/-- **The model with the team in the instance**, from a model whose algorithms are written for
one team.  `U` is the type of team-free programs; `run u x k` is `u` run by `k` robots told
`x`.  The soundness obligation of an assembler is that `run` does not let `u` see `k`
except through `x` (§2: the view is collapsed to an index-free one). -/
def Model.teamFromInstance (M : Model) (U : Type) (κ : Knowledge M.World)
    (run : U → κ.K → ℕ → M.Algo) : Model where
  assumptions := M.assumptions
  World := M.World
  Algo := U
  goal u w := M.goal (run u (κ.told w) (M.team w)) w
  Solves u w := M.Solves (run u (κ.told w) (M.team w)) w
  team := M.team
  size := M.size
  edges := M.edges
  degree := M.degree
  agents _ := 0
  teamAt _ w := M.team w
  colours u := 0                                         -- junk; the shapes read coloursAt
  coloursAt u w := M.colours (run u (κ.told w) (M.team w))
  bits u w := M.bits (run u (κ.told w) (M.team w)) w
  time u w := M.time (run u (κ.told w) (M.team w)) w
  cost u w := M.cost (run u (κ.told w) (M.team w)) w
  admits u w := M.admits (run u (κ.told w) (M.team w)) w
  timeBounded u w := M.timeBounded (run u (κ.told w) (M.team w)) w

/-- The robots know `k` exactly when the program may depend on it: a family `k ↦ u_k`. -/
-- κ := Knowledge.team M, U := ℕ → U₀, run f k k' := run₀ (f k) () k'
```

**Transfer lemmas.** These are the reason old proofs survive.

```lean
-- upper bounds: a per-team family that *is* the run of one program lifts
theorem teamFromInstance_claimT_of_runs (hrun : ∀ k, prog k = run u () k) …
    (h : ∀ k, a-class k → per-team claim of `prog k` in M) : ClaimT (M.teamFromInstance …) a c b t
-- lower bounds: knowledge `nothing` or `team` (the lifted programs are per-team programs)
theorem teamFromInstance_questionOnT_of_fixed
    (h : ∀ alg : M.Algo, M.agents alg = j → (∃ w, M.admits alg w ∧ P w) →
           ∃ w, M.admits alg w ∧ P w ∧ ¬ M.Solves alg w) :
    QuestionOnT (M.teamFromInstance U κ run) P (Bound.exact j) .finite .finite .finite
theorem teamFromInstance_needsOmegaT_of_uniform      -- `NeedsOmegaUniform` + growth ⇒ NeedsOmegaT
/-- the shape fact the generator checks per model: admission ignores any team of the algorithm -/
theorem teamFromInstance_teamAt : (M.teamFromInstance U κ run).teamAt u w = M.team w := rfl
```

The knowledge `size` (or `both`) does not get the lower-bound transfer for free. A program
told `n` corresponds to a per-`(n, k)` algorithm, which must be paired with the instances of
size `n` (compose with a size-indexed restriction, as `withBoundFixed` does). This is noted
as a risk (§5).

### 1.9 Toy models (non-vacuity, in `Framework.lean` or the new file)

* `uniformTeamModel`: input team, a solver for every team. `ClaimT … .finite` holds.
* `teamModel` and `degenerateModel`, ported. The point to check is that the degenerate
  witness of `teamModel_not_question` (the team of one) **no longer** refutes the input-team
  impossibility.
* `needsOmegaT_team_model`: `Ω(k)` holds with the growth clause and fails without it.

---

## 2. Census of the assemblers

Counts. "Models" is the number of generated `model_*` definitions in
`Survey/<Family>/Models.lean`. "Refs" is the number of distinct `Claims.<family>.obligation*`
names that proofs in the library refer to (booked and diagnostic). The "team mentions" are
lines in `Survey/<Family>/*.lean` that mention `.agents`, `team`, `program.agents`,
`alg.1.k`, `alg.robots` or `particles`. "Role" is the survey's reading of the team.

| assembler | how it represents the team today | role | families (models) | refs / team mentions | migration |
|---|---|---|---|---|---|
| `GraphAgents` (4217 l.) | world `w.team`; algorithm `program.agents`; `admits := w.team = program.agents ∧ InstanceOk`; **the view `AgentSnap (Fin agents) …` (`others : Fin k → Option Mem`) puts `k` in the type of `compute`** | input (dispersion, collaborative exploration, gathering on graphs, decontamination, dynamic exploration, MIS/MST/MDS/BFS/subgraph counting, leader election); fixed by the goal (rendezvous `task_two`, single-agent exploration and treasure hunt) | Dispersion 25, Exploration 18, CollabExpl 11, Rendezvous 10, TreasureHunt 6, GatheringGraphs 5, Decont 3, DynExpl 3, MIS 3, LEAgents 2, MST 2, Subgraph 2, BFS 1, MDS 1 = **92** | dispersion 26 refs / 84 mentions, rendezvous 5/71, exploration 7/70, collab 11/23, decont 4/26, treasure 8/12, gathering-graphs –/19 | **large**: a team-free `UniformGraphProgram` (with `others : Multiset Mem`), `run u x k : GraphAgentProgram` with `agents := k` that collapses `others` to a multiset, the lemma that `run`'s compute factors through the collapse, and then `teamFromInstance`. The engine is untouched. |
| `Plane` (3470 l.) | `Algo := Σ k, {prog : PlaneProgram axes k // Admissible}`; `team w := w.1.1`; `admits := alg.1 = w.1.1`. The view `planeView d a c k` is **index-free** (`LightView`'s fields do not use `k`) | input | Gathering 28, MutualVis 12, PatternForm 12, UCF 6, Scattering 6 = **64** | gathering 30/19, MV 24/18, UCF 17/10, scattering 17/5, PF 9/11 | **medium**: `PlaneProgramU` over a fixed `LightView d L 0`; `run u k` re-indexes the view (a field copy). `Admissible` must be shown for every `k`. |
| `Matter` (2243 l.) | `Algo := Σ k q, MatterProgram k q`, where `k` counts **states**; the team is the separate field `particles`; `admits := w.n = particles ∧ shape ∧ valid`. `compute` is already team-free. A second model (l. 1477) has `agents _ := 1`, `admits := True` | input | LEAmoebots 13, ShapeForm 4, Scattering 2, Coating 2, CentrTransf 2, Hybrid 2, and 1 each for Alignment, Bridging, Compression, ConvexHull, EnergyDist, Separation = **31** | LEA 5/114, shape formation –/62, … (most mentions are `particles` in the model files) | **small**: `run u k := {u with particles := k}`. The catch is the time: `bound` is a declared constant (§5, R6). |
| `CollisionFree` (550 l.) | **already option A**: `team w := w.1.k`, `agents _ := 0`; `CFAlgo.act : Know → List View → CFAction` with `Know` filled from the knowledge axis | input | CollisionFreeExpl **10** | 9 / 5 | **small**: set `teamAt alg w := w.1.k`. This is the pilot. |
| `ObliviousGraphGathering` (411 l.) | `team _ := 0`; `agents := alg.robots`; `admits := ringAdmits` | input (gathering on rings: "`k ≥ 3`", "any `k`") | GatheringObliviousGraphs **4** | 2 / 63 | **medium**: check whether the ring view depends on `robots`; the instance must carry the team; impossibilities lift by `…_questionOnT_of_fixed`. |
| `GraphRobots` (4307 l.) | `team _ := 0`; `agents := alg.1.team`; `admits := axes.start.ok (w.start alg.1.team)` (designated start per team); `restrictModel` with `P (agents) (size)` | resource for exploration; **input for ring deployment** | ExplLuminous (ring/grid part), ObliviousExpl 5, RingDeployment 1 | luminous 62, oblivious 20, ring deployment 1 | **none** for exploration (`teamAt` keeps its default). **Small** for `RingDeployment`: a team-carrying world and `teamFromInstance`. |
| `LuminousGrid`, `…GridPerpetual`, `…GridVariants`, `LuminousRing`, `…RingAsync`, `…RingPhi2`, `LuminousTorus`, `…TorusPhi1` | `team _ := 0`; `agents := alg.robots`; `admits` = sides large enough for the team | resource | ExplorationLuminous **32** in total (with GraphRobots) | 62 refs / 92 mentions; `Theorems/GridTwoRobots*` (≈ 200 mentions) | **none**. |
| `BlackHole` (510 l.) | `team _ := 0`; `agents := team axes alg` | resource | BlackHoleSearch **9** | 21 / 10 | **none**. |
| `ObliviousGridFull` (160 l.) | wraps `fullGridModel` | resource | in ObliviousExploration | – | **none**. |
| `Search` (2865 l.) | `team w := w.1.k`; `agents := alg.1.k`; `admits := w.1.k = alg.1.k`; strategies are `k` trajectories | known `k` (the papers' model: evacuation, linear search, patrolling, chauffeuring) | Evacuation 43, LinearSearch 7, Patrolling 4, Chauffeuring 3 = **57** | evacuation 54, linear 9, patrolling 4 | **none**: the fixed team is faithful, since the robots know `k`. Optional: record the knowledge in the assumptions (this changes the model theorems, so not now). The `∀ k ≥ 2, RClaim M (Bound.exact k)` rows (`SECTOR_TEAM_UPPER_TABLE`) stay. |
| `MovingTarget` (508 l.) | the same as `Search` | known `k` | MovingTargetSearch **28** | 36 | **none**. |

**Sizes of the generated claims.** `Claims.lean` has 1089 obligations. 170 of them have a
non-`finite` agent slot: 108 in exploration-luminous, 21 in black-hole search, 18 in
oblivious exploration, 7 in broadcast, 5 in dynamic exploration, 4 in evacuation (`exact k`),
3 in decontamination, 2 in collision-free exploration, and 1 each in gathering and gathering
on oblivious graphs. 112 obligations mention `M.team` in a bound or a precondition: 76 in
dispersion, 13 in uniform deployment, 6 in gathering, 4 in collaborative exploration, 3 in
mutual visibility, … There are 32 `AgentComplexityIs`, 68 `ColourComplexityIs`, 17 `Needs`,
86 `QuestionOn`, 27 `NeedsOmega`, 58 `NeedsOmegaTime` and 49 `ThetaBound*`.

**Interpretation.** The agent-slot rows sit almost entirely in resource families, which do not
migrate. The `M.team` rows sit in input families, which do. The two sets barely overlap, so
the change is mostly *additive* in practice.

**Tracker rows with team qualifiers** (`verify/survey/*.md`):

* `DEGENERATE (TEAM 2)`, 25 mentions: uniform circle formation (8 rows) and mutual
  visibility.
* `PROVED (TEAM 2)`, 17 mentions: pattern formation (rows 9–12 and 21) and leader election
  amoebots (rows 1–4).
* `PROVED (TEAM k, every k ≥ 1; GENERATOR LOST THE TIME BOUND)`, 13 mentions: collaborative
  exploration (about 12 rows).
* `SUB-FAMILY: team two`: 4 gathering rows.
* moving-target search mentions `(TEAM k)` once.
* dispersion: the restrictions in `dispersion-shape-2026-11-05.md` §§2–3, which are 10 memory
  rows and 3 `k = n` rows, plus about 10 time rows that are booked but lean on the uniform
  constant.

---

## 3. Migration order

The rules for every lane:

* `lake build MobilityMatters` stays green;
* no booked row loses its status;
* the shapes for option A live as `…T` beside the old ones, and the generator switches a
  family to them only in that family's lane (a per-family `TEAM_ROLE`, §4);
* the old `Claim` is never changed during the lanes;
* one assembler per lane, each with its tracker update and its non-vacuity witnesses
  (`…Met` / admitted and solved).

| # | lane | contents | rows upgraded (estimate) | effort |
|---|---|---|---|---|
| F0 | Framework | `teamAt`, `coloursAt`, `Bound.teamIn`/`holdsOn`, `Covers`, `TimeHoldsOn`, `ClaimT`, `RClaimT`, `QuestionT`, `QuestionOnT`, `NeedsAgents(+Met)`, `AgentComplexityIsT`, `ColourComplexityIsT`, `NeedsOmegaT`, `NeedsOmegaTimeT`, `ThetaBound(Time)T`; `TeamFromInstance.lean` with `Knowledge`, `teamFromInstance` and the transfer lemmas; the toy models; `ClaimT_iff_Claim_of_fixed`. **No existing statement changes**, because the field defaults keep every model as it is. Land after the guard lane. | 0 (infrastructure) | medium |
| L1 | CollisionFree (pilot) | `teamAt := w.1.k`; switch the family's generator to the `…T` shapes; re-discharge its 9 referenced rows (the old proofs transfer through `holds.holdsOn`) | 0 status change; it validates the pipeline | small |
| L2 | Matter | `UniformMatterProgram` = `MatterProgram` without `particles`; `run`; `teamFromInstance` (knowledge `nothing`); the second amoebot model is unchanged | LEA rows 1–4: `PROVED (TEAM 2)` becomes `PROVED (SUB-FAMILY: team 2)` as `ClaimT M (Bound.exact 2) …` (`twoProgram` is run with `k = 2`); the full rows become faithful `STATED ONLY`. The shape-formation, coating and other rows become faithful (the uniform algorithm is now required). **Prerequisite:** a measured time, or a per-instance declared bound (R6) | small (+ R6) |
| L3 | Plane | `PlaneProgramU`, `run` (re-indexing the view), admissibility for every `k`, `teamFromInstance`; the families gathering, mutual visibility, pattern formation, uniform circle formation, scattering | UCF: 8 `DEGENERATE (TEAM 2)` witnesses stop type-checking against the uniform rows, which become faithful `STATED ONLY`. MV: the same for its degenerate rows (rows 1, 6, …). PF: rows 9–12 and 21, `PROVED (TEAM 2)`, are kept as `exact 2` team-class claims. Gathering: the 4 `SUB-FAMILY: team two` rows become explicit `exact 2`; impossibilities "for `k ≥ …`" become `QuestionOnT M P (Bound.atLeast …)`, lifted from the per-team proofs by `…_questionOnT_of_fixed`. `PLANE_PATTERN_TEAMS` (fat lights, `n ≥ 3`) becomes the team class `atLeast 3` | medium |
| L4a | GraphAgents engine | `UniformGraphProgram` (`others : Multiset (Option Mem)` or a `List` of co-located memories), `run`, the factorisation lemma, `teamFromInstance` per knowledge value (`none` ↦ `nothing`, `bound-n` ↦ `withBoundFixed ∘ …`); `assembleT` | 0 | large |
| L4b | GraphAgents families | dispersion: switch to `…T`; re-prove the time lower bounds through `teamFromInstance_needsOmegaT_of_uniform` (the `c = 2` proofs of `RingTimeLower`, `GridTimeLower`, `AsyncTimeLower`, `RingTimeLowerGlobal` already fix `c` first); retire `FixedTeamShape` as a diagnostic; state the `k = n` rows with `P := team = size`. Collaborative exploration: `cnTeamProgram k = run cnUniform () k`. Rendezvous and single-agent exploration: team class `exact 2` / `exact 1`, faithful as is | dispersion: about 10 booked `Ω(k)`/`Ω(√k)` time rows keep `PROVED` and become non-degenerate. 3 `k = n` rows become statable `STATED ONLY`; the scratch refutations disappear. 10 memory rows move from degenerate to statable but stay blocked by the identifier convention (`dispersion-shape` §2.3). Collaborative exploration: about 12 rows go from `PROVED (TEAM k, every k ≥ 1; GENERATOR LOST THE TIME BOUND)` to `PROVED (GENERATOR LOST THE TIME BOUND)` | large (L4a) + medium (L4b) |
| L5 | ObliviousGraphGathering | a world with the team; `run`; lift the impossibilities | gathering-oblivious-graphs: 1 `PROVED` and 2 `SUB-FAMILY` rows kept; the "`k ≥ 3`" precondition becomes the team class | medium |
| L6 | RingDeployment | the team in the world; `teamFromInstance` | 3 rows become faithful | small |
| F-final | Framework | `Claim := ClaimT` and likewise for every shape (rename); delete the old ones; regenerate; mechanical edits to the booked proofs over the non-migrated resource models via `ClaimT_iff_Claim_of_fixed` (the resource families' rows go through this one lemma) | 0 | medium |

L1 → L2 → L3 is the low-risk path that proves the design. L4a can run in parallel with L2
and L3, since it touches only `GraphAgents.lean` plus a new file. L4b follows L4a.

---

## 4. Generator changes

### `scripts/formalize.py`

1. **`TEAM_ROLE` table**, per family (with a per-variant override):
   * `resource`: luminous and oblivious exploration, black-hole search, broadcast, dynamic
     exploration, decontamination (to be checked);
   * `input`: dispersion, gathering\*, uniform circle formation, mutual visibility, pattern
     formation, scattering, the amoebot families, collision-free exploration, ring deployment,
     collaborative exploration, MIS/MST/BFS/…;
   * `known`: evacuation, linear search, patrolling, chauffeuring, moving-target search.

   A family switches to the `…T` shapes when its lane lands, through a set
   `TEAM_FROM_INSTANCE_FAMILIES`, with a final check that equals the set of lanes landed.
2. **`MU["agents"]`** becomes `(fun alg w => M.teamAt alg w)`, and
   **`agent_restriction`** emits `M.teamAt alg w` / `M.team w` instead of `M.agents alg`.
   The hand-written shapes of the degree-indexed claims (BHS, broadcast,
   `M.agents alg ≤ (d + 1)`), of `approx_claim`, and the `was` entries, are rewritten to read
   the team on the covered instance. These are only needed at F-final for resource families.
3. **The agent slot for input families.** The survey's team precondition becomes the team
   class:
   * "`n ≥ 5`" becomes `Bound.atLeast (fun _ => 5)`;
   * "`k = n`" becomes `P := fun w => M.team w = M.size w`, because it is not a constant;
   * "any `n`" becomes `.finite`;
   * a result's "agents: `k`" in an input family is **not** an upper bound on the team: it
     becomes the team class `exact k` only when the source restricts to `k`, and is otherwise
     dropped with a note.

   `bound_lean`'s `exact → atMost` rule for agents stays for resource families.
4. **Lower bounds on agents** in input families: `NeedsAgents M k …` (team by team) instead
   of `QuestionOn M P (Bound.atMost (k-1))`. `AgentComplexityIs` is emitted only for resource
   families.
5. **`Ω` shapes**: emit `NeedsOmegaT` / `NeedsOmegaTimeT` / `ThetaBound(Time)T` with the
   growth clause, and with `P` for the "`k = n`" and "`k ≤ f(n)`" preconditions.
6. **`ColourComplexityIsT M c a`**, with the team class `a` taken from the row.
7. Retire `PLANE_PATTERN_TEAMS` and the `team` axis of the generated `PlaneAxes`/`gathering`
   (`.two`, `.threePlus`) **in favour of the team class**, keeping the axis value in the
   assumptions so that the theorems about the assumptions stand.

### `scripts/generate_models.py`

1. For an input family, emit `model_X := (assembleT axes goal)`, built with
   `teamFromInstance`. The `Knowledge` value comes from the variant's `knowledge` axis: `none`
   ↦ `nothing`, `k-known` ↦ `team`, `n-known` ↦ `size`, `bound-n` ↦ `withBoundFixed`. Emit
   next to it the generated theorem
   `model_X_teamAt : ∀ u w, model_X.teamAt u w = model_X.team w` (the shape fact the audits
   check), beside `model_X_assumptions`.
2. `GRAPHROBOT_PRECONDITIONS` / `restrictModel`'s `P (agents) (size)` becomes
   `P (teamAt alg w) (size w)` for ring deployment only.
3. `00-models.md`: one column for the team role and one for the knowledge given to the
   program.
4. `build_status_summary.py` and the trackers: the qualifiers `(TEAM k)` and
   `DEGENERATE (TEAM 2)` become `SUB-FAMILY: team class …`, keyed by obligation name. The
   names are unchanged.

---

## 5. Risks

* **R1. Uniform upper bounds are much harder.** Every input-family `PROVED (TEAM k)` that is
  not the run of one program (`twoProgram` of leader election amoebots, the team-2 pattern
  formation witnesses) is downgraded to a sub-family statement. The count of fully proved
  rows does not fall, because these were never full rows. The tracker counts of
  "proved (restricted)" shift into the sub-family category.
* **R2. Lower bounds that quantified over a fixed team.** Proofs destructure `⟨k, prog⟩` and
  use `admits → team w = k`. With the knowledge `nothing` or `team` they transfer through
  `teamFromInstance_questionOnT_of_fixed` / `_needsOmegaT_of_uniform` with no rewriting.
  With the knowledge `size` (or `both`) a program told `n` is a per-`(n, k)` algorithm, and
  the transfer needs a size-indexed restriction. Each such row must be checked by hand.
* **R3. The per-instance `Needs` audit of 24 October** (`verify/ranking-notes.md`).
  * The per-instance texts are unchanged (`teamAt`).
  * But `Needs.questionOn_agents` yields `QuestionOnT … (atMost (k-1))`, which in an input
    model is the *weaker* "no single program for all small teams". Every row that the audit
    moved from `Needs` to the uniform reading on agents must be moved to `NeedsAgents` (team
    by team): the `was` entries of `formalize.py` l. 1636–1830 and 2311–2331 (gathering
    `1 < agents`, BHS `Needs 2`, `5 ≤ agents`, …). Those in resource families are unaffected
    (`NeedsAgents_iff_atMost_of_fixed`).
* **R4. The uniformity of colours across teams.** In input models a program has one palette
  for every team.
  * Upper bounds get stronger.
  * Lower halves of `ColourComplexityIs` get weaker, since they are about uniform programs.
    A per-team colour lower bound must be stated with `a := exact k`.
  * When the robots are told `n`/`k`, the palette may grow with it; `coloursAt` carries that,
    so `colours` must not be used in the input shapes.
  * Lifting needs either that the palette does not depend on `k`, or the shapes reading
    `coloursAt` only (as designed).
* **R5. The growth clause of `Ω`.**
  * `N ≤ f w` replaces nothing. It is added, and old proofs give it through
    `NeedsOmegaT.of_size`.
  * Without it, option A makes every `Ω(g(team))` trivially true (the witness takes a team of
    one), which is the mirror image of today's degeneracy.
  * For `f` bounded in some family, `NeedsOmegaT` is false, as it should be.
* **R6. Declared time in `Matter`.** `MatterProgram.bound` is a constant. One program for
  every `n` then claims one time bound for every `n`, which is false for `O(n)` algorithms.
  Before L2, move to a measured time, or to a declared `bound : ℕ → ℕ` of the team or size.
  Leader-election rows 1–4 already note that the goal does not read it.
* **R7. Interaction with the inhabitation guard.**
  * The guard must be on `Covers` (admitted **and** in the team class), not only on
    `admits`. Otherwise a resource algorithm with `agents = 7` and an `atMost 3` filter would
    meet the guard and then cover nothing.
  * `ClaimT` is written that way.
  * The guard lane's `(∃ w, M.admits alg w)` is the special case `a = .finite`.
* **R8. Admission that depends on the algorithm** in input models (`Plane`: `alg.1 = w.1.1`;
  `GraphAgents`: `w.team = agents`).
  * This disappears in the lifted model, by construction.
  * Any lemma that read it (for example `assemble_admits_the_instances_of_its_own_team` in
    rendezvous, and `FixedTeamShape.assemble_team`) is re-proved for `run`, or kept as a fact
    about the base model.
* **R9. Agent indices in the `GraphAgents` view.**
  * `others : Fin k → Option Mem` exposes indices.
  * The collapse to a multiset is the faithful view, since the survey's agents are told
    their labels and not their indices.
  * Proofs of the base engine that pick agents by index are unaffected, because the engine is
    unchanged. Only programs written as `UniformGraphProgram` lose access to the indices.
  * If a booked upper bound uses indices, it stays a sub-family row until it is rewritten
    with labels.
* **R10. Churn in `Claims.lean`.**
  * Regeneration changes the statements of the migrated families.
  * Obligation names are stable, so the status scripts keep working.
  * The `was` records must log the old statements.
  * A row whose old proof is degenerate must not be re-booked through a transfer lemma that
    hides the degeneracy. The `DEGENERATE` witnesses should fail to type-check against the
    new rows, and that is the test.
* **R11. `bigO` agent bounds in resource families** (for example the oblivious-exploration
  `Bound.bigO (log₂ size)` rows). Today a constant team satisfies them trivially. `ClaimT`
  reads them correctly, but a resource algorithm has one team, so "`O(log n)` robots for
  every ring" needs an algorithm that chooses its team per instance (`admits` pins
  `team w = alg.teamFor (size w)`). Until that exists, those rows read "one team works for
  every ring", which is stronger. Flag them in the oblivious-exploration tracker.

---

## 6. What this note does not settle

* Which families are `resource` and which are `input` is fixed per family in §4, but
  decontamination, dynamic exploration and broadcast need a look at their sources: the team
  may be part of the input in some variants.
* Whether collaborative exploration assumes known `k` in the recorded algorithms. If so, the
  family is `input, knowledge team` and `cnUniform` is still valid, since it ignores `k`.
* The identifier convention for dispersion memory (`dispersion-shape` §2.3) is independent of
  this plan, and still blocks the 10 memory rows.
