module

public import MobilityMatters.Assemble.ObliviousGraphGatheringNVT

@[expose] public section

/-!
# Gathering by oblivious robots on the infinite grid, round robin (16 Nov 2026)

Task #51, step 2a (APPROVAL #51 (2/3), 15 Nov 2026).  The network `infinite-grid` of the family
`gathering-oblivious-graphs` ([Cicerone2025Gathering] §6), assembled by a new engine, additive to
`Assemble/ObliviousGraphGathering.lean`; it shares `axesToAssumptionsNet`, `Initial.okAt`,
`startSpread` and `gatherRoundOf` with `Assemble/ObliviousGraphGatheringNVT.lean`.

* **Graph**: the square tessellation `ℤ × ℤ`, two nodes adjacent when they differ by one in one
  coordinate (`gridGraph`; [Cicerone2025Gathering] §6.1, `G_S`).  Its distance is the `L¹`
  distance (`gridGraph_dist`).
* **Instance**: a team `k ≥ 1` and the adversary's start `Fin k → ℤ × ℤ`, a finite placement,
  towers allowed (§3: the start may contain multiplicities).
* **Snapshot** (§2: disoriented, no multiplicity detection): the robot at `p` sees the grid
  through `z ↦ p + g z`, with `g` one of the **8 symmetries** of the grid fixing the origin
  (`gsym`: a swap of the axes and two sign changes), chosen by the adversary at every
  activation.  The view at `z` is the number of robots at `p + g z`, capped by the multiplicity
  axis (`cap`).
* **Rule**: stay or one of the four unit steps of the frame, a function of the view.
* **Scheduler, time**: as in the NVT engine (round robin; epochs to a final configuration).
* **`startDistance`**: `startSpread gridGraph` of the start, the largest graph distance between
  two occupied start nodes (`∆(C)`, p.4).
* **The class `U_ST`** (§6.2, p.20): the `(1×2)`-configuration (the occupied nodes are two
  adjacent nodes) and the `(2×2)`-configuration with three occupied nodes (three nodes of a
  unit square).  `notUST` is the class of the starts not in `U_ST` (Theorem 5, p.21).

## What is proved here
* `gridGraph_dist`: the graph distance is the `L¹` distance;
* `grid_startDistance_pos`: `startDistance > 0` on a start that is not gathered;
* `grid_startDistance_unbounded`: `startDistance` is unbounded on the admitted starts of
  `notUST` (two robots `N + 2` apart on a row);
* `grid_admitted_exists`: an admitted start of `notUST` that is not gathered exists.
-/

namespace MobilityMatters.Assemble.ObliviousGraphGathering

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The grid and its distance -/

/-- The `L¹` distance of two nodes of `ℤ × ℤ`. -/
def manhattan (p q : ℤ × ℤ) : ℕ := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- **The infinite grid** (square tessellation): adjacent nodes are at `L¹` distance `1`. -/
def gridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := manhattan p q = 1
  symm := ⟨by
    intro p q h
    simp only [manhattan] at h ⊢
    omega⟩
  loopless := ⟨by
    intro p h
    simp [manhattan] at h⟩

theorem gridGraph_adj {p q : ℤ × ℤ} : gridGraph.Adj p q ↔ manhattan p q = 1 := Iff.rfl

/-- A walk of length `manhattan p q` from `p` to `q`. -/
theorem gridGraph_walk : ∀ (n : ℕ) (p q : ℤ × ℤ), manhattan p q = n →
    ∃ w : gridGraph.Walk p q, w.length = n
  | 0, p, q, h => by
    have : p = q := by
      simp only [manhattan] at h
      ext <;> omega
    subst this
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | n + 1, p, q, h => by
    -- one step towards `q`, first along the first coordinate
    let p' : ℤ × ℤ :=
      if p.1 < q.1 then (p.1 + 1, p.2) else if q.1 < p.1 then (p.1 - 1, p.2)
      else if p.2 < q.2 then (p.1, p.2 + 1) else (p.1, p.2 - 1)
    have hstep : manhattan p p' = 1 ∧ manhattan p' q = n := by
      simp only [manhattan] at h ⊢
      simp only [p']
      split_ifs <;> simp <;> omega
    obtain ⟨w, hw⟩ := gridGraph_walk n p' q hstep.2
    exact ⟨SimpleGraph.Walk.cons (gridGraph_adj.mpr hstep.1) w, by simp [hw]⟩

theorem gridGraph_reachable (p q : ℤ × ℤ) : gridGraph.Reachable p q :=
  let ⟨w, _⟩ := gridGraph_walk _ p q rfl; ⟨w⟩

theorem gridGraph_connected : gridGraph.Connected :=
  { preconnected := gridGraph_reachable }

/-- **The distance of the grid is the `L¹` distance.** -/
theorem gridGraph_dist (p q : ℤ × ℤ) : gridGraph.dist p q = manhattan p q := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := gridGraph_walk _ p q rfl
    exact hw ▸ SimpleGraph.dist_le w
  · have h := dist_ge_of_lipschitz (G := gridGraph) (fun x => (manhattan x q : ℤ)) (by
      intro u v huv
      simp only [gridGraph_adj, manhattan] at huv ⊢
      rw [abs_le]; constructor <;> omega) (gridGraph_reachable p q)
    simp only [manhattan, sub_self, Int.natAbs_zero, add_zero, Nat.cast_zero, sub_zero] at h
    have : ((manhattan p q : ℕ) : ℤ) ≤ (gridGraph.dist p q : ℤ) := by
      simp only [manhattan]; rw [abs_of_nonneg (by positivity)] at h; exact_mod_cast h
    exact_mod_cast this

/-! ## The engine -/

/-- The **8 symmetries** of the grid fixing the origin: swap the axes or not, then change the
sign of each coordinate or not. -/
def gsym (g : Bool × Bool × Bool) (z : ℤ × ℤ) : ℤ × ℤ :=
  let a := if g.1 then (z.2, z.1) else z
  ((if g.2.1 then -a.1 else a.1), (if g.2.2 then -a.2 else a.2))

/-- A move, in the robot's frame: stay or one unit step. -/
inductive GMove where
  | stay
  | east
  | west
  | north
  | south
  deriving DecidableEq, Repr

/-- The displacement of a move, in the robot's frame. -/
def GMove.delta : GMove → ℤ × ℤ
  | .stay => (0, 0)
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)

/-- An **instance** on the infinite grid: a team `k ≥ 1` and the adversary's start. -/
structure GInstance where
  k : ℕ
  one_le : 1 ≤ k
  start : Fin k → ℤ × ℤ

/-- A **rule**: the move in the frame, from the view. -/
structure GRule where
  move : ((ℤ × ℤ) → ℕ) → GMove

/-- The number of robots at the node `x`. -/
def gcount {k : ℕ} (c : Fin k → ℤ × ℤ) (x : ℤ × ℤ) : ℕ :=
  (Finset.univ.filter (fun j => c j = x)).card

/-- The **view** of a robot at `p` through the symmetry `g`. -/
def gview (μ : Common.Multiplicity) {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ)
    (g : Bool × Bool × Bool) : (ℤ × ℤ) → ℕ :=
  fun z => cap μ (gcount c (p + gsym g z))

/-- The node a robot at `p` moves to. -/
def gdest (μ : Common.Multiplicity) (u : GRule) {k : ℕ} (c : Fin k → ℤ × ℤ) (p : ℤ × ℤ)
    (g : Bool × Bool × Bool) : ℤ × ℤ :=
  p + gsym g (u.move (gview μ c p g)).delta

/-- An **execution** of the rule on the instance under the axes. -/
structure GExecution (axes : GatherAxes) (w : GInstance) (u : GRule) where
  pos : ℕ → Fin w.k → ℤ × ℤ
  active : RoundSchedule (Fin w.k)
  frame : ℕ → Fin w.k → Bool × Bool × Bool
  start : pos 0 = w.start
  step_active : ∀ t j, j ∈ active t →
    pos (t + 1) j = gdest axes.multiplicity u (pos t) (pos t j) (frame t j)
  step_idle : ∀ t j, j ∉ active t → pos (t + 1) j = pos t j
  sched : axes.scheduler.allows axes.order active

/-- The rule **solves** the instance. -/
def gSolves (axes : GatherAxes) (u : GRule) (w : GInstance) : Prop :=
  axes.initial.okAt w.start ∧ ∀ e : GExecution axes w u, Gathers e.pos

/-- The epochs an execution takes to gather. -/
noncomputable def gEpochTime {axes : GatherAxes} {w : GInstance} {u : GRule}
    (e : GExecution axes w u) : ℕ :=
  epochsWithin e.active (gatherRoundOf e.pos)

/-- Every admitted execution gathers within `B` epochs, for some `B`. -/
def gTimeBounded (axes : GatherAxes) (u : GRule) (w : GInstance) : Prop :=
  ∃ B, ∀ e : GExecution axes w u, Gathers e.pos ∧ gEpochTime e ≤ B

/-- The **time**: the least uniform bound on the epochs. -/
noncomputable def gTime (axes : GatherAxes) (u : GRule) (w : GInstance) : ℕ :=
  sInf {B | ∀ e : GExecution axes w u, Gathers e.pos ∧ gEpochTime e ≤ B}

/-- **The assembled model of a variant on the infinite grid.**  The grid is infinite: `size`,
`edges` and `diameter` keep the junk value `0` (never read for this network); the degree is `4`. -/
noncomputable def assembleInfiniteGrid (axes : GatherAxes) (goal : GatherGoal) : Model where
  assumptions := axesToAssumptionsNet "infinite-grid" axes goal
  World := GInstance
  Algo := GRule
  goal u w := gSolves axes u w
  Solves u w := gSolves axes u w
  team w := w.k
  size _ := 0
  edges _ := 0
  degree _ := 4
  startDistance w := startSpread gridGraph w.start
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time u w := gTime axes u w
  admits _ w := axes.initial.okAt w.start
  timeBounded u w := gTimeBounded axes u w
  teamAt _ w := w.k

/-- The axes of the variant `infinite-grid-rr` (the network is the engine's). -/
def infiniteGridRrAxes : GatherAxes where
  direction := .undirected
  dynamics := .static
  faults := .none
  initial := .arbitrary
  multiplicity := .none
  network := .ring
  order := .roundRobin
  scheduler := .sequential

@[simp] theorem assembleInfiniteGrid_assumptions (axes : GatherAxes) (goal : GatherGoal) :
    (assembleInfiniteGrid axes goal).assumptions =
      axesToAssumptionsNet "infinite-grid" axes goal := rfl

theorem assembleInfiniteGrid_teamAt (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleInfiniteGrid axes goal).Algo) (w : (assembleInfiniteGrid axes goal).World) :
    (assembleInfiniteGrid axes goal).teamAt u w = (assembleInfiniteGrid axes goal).team w := rfl

theorem assembleInfiniteGrid_startDistance (axes : GatherAxes) (goal : GatherGoal)
    (w : (assembleInfiniteGrid axes goal).World) :
    (assembleInfiniteGrid axes goal).startDistance w = startSpread gridGraph w.start := rfl

/-! ## The class `U_ST` -/

/-- The occupied nodes of a start. -/
def occupied {k : ℕ} (s : Fin k → ℤ × ℤ) : Finset (ℤ × ℤ) := Finset.univ.image s

/-- **`U_ST`** ([Cicerone2025Gathering] §6.2, p.20): the `(1×2)`-configuration (two adjacent
occupied nodes) or the `(2×2)`-configuration with three occupied nodes. -/
def IsUST {k : ℕ} (s : Fin k → ℤ × ℤ) : Prop :=
  (∃ p q : ℤ × ℤ, gridGraph.Adj p q ∧ occupied s = {p, q}) ∨
  (∃ x y : ℤ, (occupied s).card = 3 ∧
    occupied s ⊆ {(x, y), (x + 1, y), (x, y + 1), (x + 1, y + 1)})

/-- **The class of Theorem 5** ([Cicerone2025Gathering] p.21): the starts not in `U_ST`. -/
def notUST (w : GInstance) : Prop := ¬ IsUST w.start

/-! ## Non-vacuity of `startDistance` -/

/-- **Fact 1**: on a start that is not gathered, `startDistance > 0`. -/
theorem grid_startDistance_pos (axes : GatherAxes) (goal : GatherGoal) (w : GInstance)
    (h : ¬ Gathered w.start) : 0 < (assembleInfiniteGrid axes goal).startDistance w :=
  startSpread_pos gridGraph_connected h

/-- Two robots `m + 2` apart on a row. -/
def rowInstance (m : ℕ) : GInstance where
  k := 2
  one_le := by norm_num
  start := ![(0, 0), ((m : ℤ) + 2, 0)]

theorem rowInstance_admitted (axes : GatherAxes) (m : ℕ) :
    axes.initial.okAt (rowInstance m).start := by
  cases h : axes.initial with
  | arbitrary => trivial
  | dispersed =>
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [rowInstance] <;> omega

theorem rowInstance_occupied (m : ℕ) :
    occupied (rowInstance m).start = {(0, 0), ((m : ℤ) + 2, 0)} := by
  ext x
  simp only [occupied, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, -, hi⟩
    subst hi
    fin_cases i <;> simp [rowInstance]
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), Finset.mem_univ _, rfl⟩
    · exact ⟨(1 : Fin 2), Finset.mem_univ _, rfl⟩

theorem rowInstance_notUST (m : ℕ) : notUST (rowInstance m) := by
  rintro (⟨p, q, hpq, hocc⟩ | ⟨x, y, hc, -⟩)
  · rw [rowInstance_occupied] at hocc
    have hp : p ∈ ({(0, 0), ((m : ℤ) + 2, 0)} : Finset (ℤ × ℤ)) := by
      rw [hocc]; simp
    have hq : q ∈ ({(0, 0), ((m : ℤ) + 2, 0)} : Finset (ℤ × ℤ)) := by
      rw [hocc]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rw [gridGraph_adj] at hpq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> simp [manhattan] at hpq <;> omega
  · rw [rowInstance_occupied] at hc
    have : ((0, 0) : ℤ × ℤ) ≠ ((m : ℤ) + 2, 0) := by
      intro h; simp only [Prod.mk.injEq] at h; omega
    rw [Finset.card_pair this] at hc
    omega

theorem rowInstance_startDistance (m : ℕ) :
    m + 2 ≤ startSpread gridGraph (rowInstance m).start := by
  have h := dist_le_startSpread gridGraph (rowInstance m).start (0 : Fin 2) (1 : Fin 2)
  rw [gridGraph_dist] at h
  simp only [rowInstance, Matrix.cons_val_zero, Matrix.cons_val_one, manhattan] at h
  show m + 2 ≤ startSpread gridGraph ![((0 : ℤ), (0 : ℤ)), ((m : ℤ) + 2, 0)]
  omega

/-- **Fact 2**: `startDistance` is unbounded on the admitted starts of `notUST`. -/
theorem grid_startDistance_unbounded (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleInfiniteGrid axes goal).Algo) (N : ℕ) :
    ∃ w, (assembleInfiniteGrid axes goal).admits u w ∧ notUST w ∧
      N ≤ (assembleInfiniteGrid axes goal).startDistance w := by
  refine ⟨rowInstance N, rowInstance_admitted axes N, rowInstance_notUST N, ?_⟩
  have := rowInstance_startDistance N
  show N ≤ startSpread gridGraph (rowInstance N).start
  omega

/-- **Fact 3**: an admitted start of `notUST` that is not gathered exists. -/
theorem grid_admitted_exists (axes : GatherAxes) (goal : GatherGoal)
    (u : (assembleInfiniteGrid axes goal).Algo) :
    ∃ w, (assembleInfiniteGrid axes goal).admits u w ∧ notUST w ∧ ¬ Gathered w.start := by
  refine ⟨rowInstance 0, rowInstance_admitted axes 0, rowInstance_notUST 0, fun h => ?_⟩
  have := h (0 : Fin 2) (1 : Fin 2)
  simp [rowInstance] at this

end MobilityMatters.Assemble.ObliviousGraphGathering
