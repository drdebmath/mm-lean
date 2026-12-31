module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

set_option linter.unusedVariables false

/-!
# The assembler of the infinite-grid variants of `exploration-luminous`

Engine change C1 of audit #2492 (engine finding GR-inf: the graph-robot engine cannot state
"every node is eventually visited" on an infinite grid), task #3291.  The model of
Babicky2026Infinite (§2, pp. 4-6; Lemma 1, pp. 9-10; Theorems 1, 4, 5), which Das2025Infinite
(p. 2) shares (read opaque, as Babicky does; the wording of the Das rows is the coordinator's
change C6).  The six variants `inftri-*` / `infhex-*`: the infinite triangular and hexagonal
grids, goal `visit` (every node eventually visited, no collision), FSYNC, luminous robots with
`k` colours (or oblivious: one colour), visibility `Φ`.

## The model (contract of #3291, approved 11 Dec 2026)

* **Nodes** (`Node`, `IsNode`). One lattice `ℤ × ℤ` in the paper's `(x, y)△` coordinates
  (p. 5): the triangular grid is all of `ℤ²`, with neighbour offsets `(±1,0), (0,±1), ±(1,1)`
  (`triDir`); the hexagonal grid is the set `{p | (p.1 + p.2) % 3 ≠ 1}` with the same adjacency,
  restricted.  `hexCoord` maps the paper's `(x, y, z)⎔` (p. 6) to `(2x+y+z, x+2y+z)` and is a
  bijection onto the hexagonal nodes (`hexCoord_bijective`): `z = 0` (left-facing) is class `0`,
  `z = 1` (right-facing) is class `2`.
* **IT** (`IT`, `act`, `inv`). The 12 isometries fixing the origin, `rot^k ∘ refl^b` with
  `rot (x, y) = (x − y, x)` (angle `π/3`) and `refl (x, y) = (−x + y, y)` (the vertical axis),
  as `Fin 6 × Bool` (`IT_card : Fintype.card IT = 12`); `act_inv_act`, `act_act_inv`.
* **Distance** (`Reach`): walks in the grid, so on the hexagonal grid the distance is the
  honeycomb's, not the lattice's.
* **Configuration**: robots indexed by `Fin r`, a state is a node and a colour.  The paper's
  configuration is a set of states; up to the first dangerous configuration the positions stay
  distinct (the start is injective and a non-dangerous configuration has no collision among
  its possible moves), so indexed runs and the paper's executions coincide up to that point,
  and `Solves` (which fails as soon as one run reaches a dangerous configuration) is the paper's
  infinite-grid exploration (IGE).
* **View** (`view`, p. 4): the states at grid distance `≤ Φ`, translated by `−v`, as
  `Node → Option (Fin k)`; empty, hidden and out-of-range offsets all read `none` (the paper's
  view is a subset of the configuration).  Opacity (`Between`): an offset is hidden iff an
  occupied offset lies strictly between it and the origin on a line.  For `Φ ≤ 2` (triangular)
  and `Φ ≤ 3` (hexagonal) this is "immediately behind", so both readings of "directly behind"
  agree on the six variants.
* **Algorithm** (`InfGridAlgo`, p. 4): `(X, I, T)` with `r ≥ 1` robots, `k ≥ 1` colours, an
  initial configuration on nodes with distinct positions, and the rule
  `T : (Node → Option (Fin k)) → Node × Fin k`; a move outside `N` reads as a stay.
* **Successor** (`move`, p. 4): `(v, c) ↦ (v + f⁻¹ m, c')` where `(m, c') = T (f · V_C(v))`,
  for an **admissible** `f` (`Adm`): `f` maps the neighbour offsets of `v` onto `N0`, the
  neighbours of the origin.  **Reading D-hex (a reading, not paper text; ruling Q1 of
  11 Dec 2026):** on the triangular grid all 12 are admissible (`tri_adm_all`); on the
  hexagonal grid `N0 = {(1,1), (−1,0), (0,−1)}` (the left-facing `(0,0,0)⎔`), so 6 maps per
  node.  The literal text admits all 12 at every node, which gives a right-facing robot no
  successor at all and would let an algorithm with no execution solve vacuously; the reading
  matches "the rules apply to both types" (p. 6) and the adversary of Lemma 1 (p. 10).
* **FSYNC run** (`run`): a schedule `σ : ℕ → Fin r → IT`, admissible at every step
  (`SchedAdm`); every robot moves at every round.
* **Dangerous** (`Dangerous`, p. 5): two robots have possible moves (over all admissible
  frames) to the same node, or that swap their nodes.
* **Solves**: for every admissible schedule every node is eventually occupied, and no
  configuration of the run is dangerous.
* **Model** (`paperModel asm g Φ obl`): `World := Unit`, `admits := True` (ruling Q3); an
  oblivious variant restricts the algorithms to one colour as a subtype (`AlgoOf`, ruling Q2);
  `agents = r`, `colours = k`; `bits = time = 0` (NOT STATED: no row bounds them);
  `size = edges = team = 0` (junk: the grid is infinite); `degree` 6 or 3.
* **Reading V1/V4 (a reading, not survey text):** the variants without a `phi` suffix have
  `Φ = 1`, from the paper's title, until change C5 records the visibility in the survey data.

Routing (emitted by the generator, change 2b of #2492):
`inftri-fsync-visit` → `paperModel asm .tri 1 false`, `inftri-fsync-visit-phi2` → `.tri 2 false`,
`inftri-oblivious-fsync-visit-phi2` → `.tri 2 true`, `infhex-fsync-visit` → `.hex 1 false`,
`infhex-fsync-visit-phi2` → `.hex 2 false`, `infhex-oblivious-fsync-visit-phi3` → `.hex 3 true`.

## Table

| source | Lean | status |
|---|---|---|
| Babicky2026Infinite §2 p. 4-6 (grids, IT, view, successor, dangerous, IGE) | `paperModel` and the definitions above | DEFINED |
| Babicky2026Infinite p. 6 (hexagonal coordinates) | `hexCoord_bijective` | PROVED |
| IT is a group of 12 elements | `IT_card`, `act_inv_act`, `act_act_inv` | PROVED |
| triangular grid: every element of IT is admissible | `tri_adm_all` | PROVED |
| non-vacuity N1: every robot on a node has an admissible frame; every algorithm has an admissible schedule | `adm_nonempty`, `exists_admissible_schedule` | PROVED |
| non-vacuity N2: a robot that always stays does not explore | `stay_fails`, `paperModel_not_trivial` | PROVED |
| non-vacuity N3: one robot is never in a dangerous configuration | `single_robot_safe` | PROVED |
| some algorithm solves (Theorems 4, 5) | — | NOT STATED here: the rows R1 of the variants; Theorem 1 forbids any witness with fewer than 5 robots |
-/

namespace MobilityMatters.Assemble.LuminousInfGrid

open MobilityMatters.Formalization

/-! ## The grids -/

/-- A node of the lattice, in the paper's `(x, y)△` coordinates. -/
abbrev Node := ℤ × ℤ

/-- The two grids. -/
inductive GridKind
  | tri
  | hex
  deriving DecidableEq

/-- The nodes of the grid: all of `ℤ²` (triangular), the classes `≠ 1 mod 3` (hexagonal). -/
def IsNode : GridKind → Node → Prop
  | .tri, _ => True
  | .hex, p => (p.1 + p.2) % 3 ≠ 1

/-- The six unit offsets of the triangular lattice. -/
def triDir (d : Node) : Prop :=
  (d.1 = 1 ∧ d.2 = 0) ∨ (d.1 = -1 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2 = 1) ∨
    (d.1 = 0 ∧ d.2 = -1) ∨ (d.1 = 1 ∧ d.2 = 1) ∨ (d.1 = -1 ∧ d.2 = -1)

/-- The offsets of the neighbours of the origin node `(0, 0)`, the paper's `N` (`N0`): all six
on the triangular grid, the three of the left-facing node `(0,0,0)⎔` on the hexagonal grid. -/
def N0 : GridKind → Node → Prop
  | .tri, d => triDir d
  | .hex, d => (d.1 = 1 ∧ d.2 = 1) ∨ (d.1 = -1 ∧ d.2 = 0) ∨ (d.1 = 0 ∧ d.2 = -1)

/-- `d` is the offset of a neighbour of the node `v`. -/
def NbrOff (g : GridKind) (v d : Node) : Prop :=
  IsNode g v ∧ IsNode g (v + d) ∧ triDir d

/-- Adjacency in the grid. -/
def Adj (g : GridKind) (p q : Node) : Prop := NbrOff g p (q - p)

/-- `Reach g n v u`: a walk of length at most `n` from `v` to `u` in the grid. -/
inductive Reach (g : GridKind) : ℕ → Node → Node → Prop
  | here {n : ℕ} {v : Node} : Reach g n v v
  | step {n : ℕ} {v w u : Node} : Adj g v w → Reach g n w u → Reach g (n + 1) v u

/-- The paper's hexagonal coordinates `(x, y, z)⎔` (p. 6) in the lattice. -/
def hexCoord (q : ℤ × ℤ × Bool) : Node :=
  (2 * q.1 + q.2.1 + (if q.2.2 then 1 else 0), q.1 + 2 * q.2.1 + (if q.2.2 then 1 else 0))

/-- Every image of `hexCoord` is a node of the hexagonal grid: for any `(x, y, z)` the lattice point `(2x+y+z, x+2y+z)` has coordinate sum `≢ 1 (mod 3)`. -/
theorem hexCoord_isNode (q : ℤ × ℤ × Bool) : IsNode .hex (hexCoord q) := by
  rcases q with ⟨x, y, _ | _⟩ <;> simp [hexCoord, IsNode] <;> omega

/-- The hexagonal coordinates are a bijection onto the hexagonal nodes. -/
theorem hexCoord_bijective :
    Function.Bijective
      (fun q => (⟨hexCoord q, hexCoord_isNode q⟩ : {p : Node // IsNode .hex p})) := by
  constructor
  · rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
    simp only [Subtype.mk.injEq, hexCoord, Prod.mk.injEq] at h
    cases z <;> cases z' <;> simp at h ⊢ <;> omega
  · rintro ⟨⟨a, b⟩, h⟩
    simp only [IsNode] at h
    by_cases hz : (a + b) % 3 = 0
    · refine ⟨((2 * a - b) / 3, (2 * b - a) / 3, false), ?_⟩
      apply Subtype.ext
      simp only [hexCoord, Prod.mk.injEq]
      constructor <;> simp <;> omega
    · refine ⟨((2 * a - b - 1) / 3, (2 * b - a - 1) / 3, true), ?_⟩
      apply Subtype.ext
      simp only [hexCoord, Prod.mk.injEq]
      constructor <;> simp <;> omega

/-! ## The isometries `IT` -/

/-- The rotation by `π/3`. -/
def rot (p : Node) : Node := (p.1 - p.2, p.1)

/-- The reflection in the vertical axis. -/
def refl (p : Node) : Node := (-p.1 + p.2, p.2)

/-- `rot^n`. -/
def rotPow : ℕ → Node → Node
  | 0, p => p
  | n + 1, p => rot (rotPow n p)

/-- The 12 isometries of the grid fixing the origin: `rot^k ∘ refl^b`. -/
abbrev IT := Fin 6 × Bool

/-- The group `IT = Fin 6 × Bool` has exactly 12 elements (6 rotations, with or without the reflection), by `decide`. -/
theorem IT_card : Fintype.card IT = 12 := by decide

/-- The action of an isometry on offsets. -/
def act (f : IT) (p : Node) : Node := rotPow f.1.val (if f.2 then refl p else p)

/-- The inverse isometry. -/
def inv (f : IT) : IT :=
  if f.2 then f else (⟨(6 - f.1.val) % 6, Nat.mod_lt _ (by norm_num)⟩, false)

/-- `inv f` undoes `f`: for every isometry `f` and offset `p`, `act (inv f) (act f p) = p`. Checked by cases on the 12 elements of `IT`. -/
theorem act_inv_act (f : IT) (p : Node) : act (inv f) (act f p) = p := by
  obtain ⟨k, b⟩ := f
  obtain ⟨x, y⟩ := p
  fin_cases k <;> cases b <;> simp [act, inv, rotPow, rot, refl]

/-- `f` undoes `inv f`: for every isometry `f` and offset `p`, `act f (act (inv f) p) = p`. Checked by cases on the 12 elements of `IT`. -/
theorem act_act_inv (f : IT) (p : Node) : act f (act (inv f) p) = p := by
  obtain ⟨k, b⟩ := f
  obtain ⟨x, y⟩ := p
  fin_cases k <;> cases b <;> simp [act, inv, rotPow, rot, refl]

/-- `f` is admissible at `v`: it maps the neighbour offsets of `v` onto `N0` (reading D-hex). -/
def Adm (g : GridKind) (v : Node) (f : IT) : Prop :=
  ∀ d, NbrOff g v d ↔ N0 g (act f d)

/-- Every isometry maps the six unit offsets to unit offsets. -/
theorem triDir_act (f : IT) (d : Node) (h : triDir d) : triDir (act f d) := by
  obtain ⟨k, b⟩ := f
  obtain ⟨a, c⟩ := d
  simp only [triDir] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases k <;> cases b <;> simp [triDir, act, rotPow, rot, refl]

/-- On the triangular grid every isometry is admissible at every node. -/
theorem tri_adm_all (v : Node) (f : IT) : Adm .tri v f := by
  intro d
  simp only [NbrOff, IsNode, N0, true_and]
  refine ⟨triDir_act f d, fun h => ?_⟩
  have := triDir_act (inv f) _ h
  rwa [act_inv_act] at this

/-- **N1**: a robot on a node always has an admissible frame. -/
theorem adm_nonempty (g : GridKind) (v : Node) (hv : IsNode g v) : ∃ f, Adm g v f := by
  cases g with
  | tri => exact ⟨(0, false), tri_adm_all v _⟩
  | hex =>
    obtain ⟨x, y⟩ := v
    simp only [IsNode] at hv
    by_cases h0 : (x + y) % 3 = 0
    · refine ⟨(0, false), ?_⟩
      rintro ⟨a, c⟩
      simp only [NbrOff, IsNode, N0, triDir, act, rotPow, Prod.mk_add_mk, Bool.false_eq_true,
        ↓reduceIte]
      constructor
      · intro h; omega
      · intro h; omega
    · refine ⟨(0, true), ?_⟩
      rintro ⟨a, c⟩
      simp only [NbrOff, IsNode, N0, triDir, act, rotPow, refl, Prod.mk_add_mk, ↓reduceIte]
      constructor
      · intro h; omega
      · intro h; omega

/-! ## Algorithms, views and runs -/

/-- An algorithm `(X, I, T)` of the paper (p. 4), with its initial configuration. -/
structure InfGridAlgo (g : GridKind) where
  /-- the number of robots `r ≥ 1` -/
  robots : ℕ
  /-- the number of colours `k ≥ 1` -/
  colours : ℕ
  robots_pos : 0 < robots
  colours_pos : 0 < colours
  /-- the initial configuration `I` -/
  start : Fin robots → Node × Fin colours
  start_node : ∀ i, IsNode g (start i).1
  start_inj : Function.Injective (fun i => (start i).1)
  /-- the rule `T`: from a view to a local move and a colour -/
  rule : (Node → Option (Fin colours)) → Node × Fin colours

/-- The offset `w` lies strictly between the origin and `u` on a line. -/
def Between (w u : Node) : Prop :=
  w ≠ 0 ∧ w ≠ u ∧ w.1 * u.2 = w.2 * u.1 ∧ 0 ≤ w.1 * u.1 ∧ 0 ≤ w.2 * u.2 ∧
    |w.1| ≤ |u.1| ∧ |w.2| ≤ |u.2|

open Classical in
/-- The view `V_C(v)` (p. 4), translated by `−v`: the colour at a visible occupied offset at
distance `≤ Φ`, and `none` elsewhere (empty, hidden and out of range read alike). -/
noncomputable def view (g : GridKind) (Φ : ℕ) {r k : ℕ} (C : Fin r → Node × Fin k)
    (v u : Node) : Option (Fin k) :=
  if h : ∃ j, (C j).1 = v + u ∧ Reach g Φ v (v + u) ∧ ¬ ∃ j', Between ((C j').1 - v) u then
    some (C (Classical.choose h)).2
  else none

variable {g : GridKind}

/-- The output of the rule for robot `i` of `C` under the frame `f`: `T (f · V_C(v))`. -/
noncomputable def out (Φ : ℕ) (alg : InfGridAlgo g) (C : Fin alg.robots → Node × Fin alg.colours)
    (i : Fin alg.robots) (f : IT) : Node × Fin alg.colours :=
  alg.rule (fun u => view g Φ C (C i).1 (act (inv f) u))

open Classical in
/-- The successor state of robot `i` under the frame `f` (p. 4); a move outside `N` is a stay. -/
noncomputable def move (Φ : ℕ) (alg : InfGridAlgo g)
    (C : Fin alg.robots → Node × Fin alg.colours) (i : Fin alg.robots) (f : IT) :
    Node × Fin alg.colours :=
  ((C i).1 + (if N0 g (out Φ alg C i f).1 then act (inv f) (out Φ alg C i f).1 else 0),
    (out Φ alg C i f).2)

/-- The FSYNC run of `alg` under the schedule of frames `σ`. -/
noncomputable def run (Φ : ℕ) (alg : InfGridAlgo g) (σ : ℕ → Fin alg.robots → IT) :
    ℕ → Fin alg.robots → Node × Fin alg.colours
  | 0 => alg.start
  | t + 1 => fun i => move Φ alg (run Φ alg σ t) i (σ t i)

/-- The schedule is admissible: every frame is admissible where it is used. -/
def SchedAdm (Φ : ℕ) (alg : InfGridAlgo g) (σ : ℕ → Fin alg.robots → IT) : Prop :=
  ∀ t i, Adm g (run Φ alg σ t i).1 (σ t i)

/-- A dangerous configuration (p. 5): two robots have possible moves to one node, or
possible moves that swap their nodes. -/
def Dangerous (Φ : ℕ) (alg : InfGridAlgo g) (C : Fin alg.robots → Node × Fin alg.colours) :
    Prop :=
  ∃ i j, i ≠ j ∧ ∃ f f', Adm g (C i).1 f ∧ Adm g (C j).1 f' ∧
    ((move Φ alg C i f).1 = (move Φ alg C j f').1 ∨
      ((move Φ alg C i f).1 = (C j).1 ∧ (move Φ alg C j f').1 = (C i).1))

/-- Infinite-grid exploration: under every admissible schedule every node is eventually
occupied, and no configuration of the run is dangerous. -/
def Solves (Φ : ℕ) (alg : InfGridAlgo g) : Prop :=
  (∀ σ, SchedAdm Φ alg σ → ∀ v, IsNode g v → ∃ t i, (run Φ alg σ t i).1 = v) ∧
    (∀ σ, SchedAdm Φ alg σ → ∀ t, ¬ Dangerous Φ alg (run Φ alg σ t))

/-! ## Non-vacuity -/

/-- A move from a node under an admissible frame lands on a node: if robot `i` of `C` is on a node of `g` and `f` is admissible at it, then the successor position `(move Φ alg C i f).1` is a node. A move outside `N0` is a stay (node by hypothesis); otherwise the target is a neighbour offset, hence a node. -/
theorem move_isNode (Φ : ℕ) (alg : InfGridAlgo g) (C : Fin alg.robots → Node × Fin alg.colours)
    (i : Fin alg.robots) (f : IT) (hv : IsNode g (C i).1) (hf : Adm g (C i).1 f) :
    IsNode g (move Φ alg C i f).1 := by
  unfold move
  split_ifs with h
  · exact ((hf _).2 (by rwa [act_act_inv])).2.1
  · simpa using hv

open Classical in
/-- A canonical admissible frame at each node. -/
noncomputable def canonFrame (g : GridKind) (v : Node) : IT :=
  if h : ∃ f, Adm g v f then Classical.choose h else (0, false)

/-- The canonical frame is admissible: for every node `v` of `g`, `canonFrame g v` is admissible at `v`, by `adm_nonempty` (N1). -/
theorem canonFrame_adm (v : Node) (hv : IsNode g v) : Adm g v (canonFrame g v) := by
  unfold canonFrame
  split_ifs with h
  · exact Classical.choose_spec h
  · exact absurd (adm_nonempty g v hv) h

/-- The run in which every robot uses the canonical frame of its node. -/
noncomputable def runCanon (Φ : ℕ) (alg : InfGridAlgo g) :
    ℕ → Fin alg.robots → Node × Fin alg.colours
  | 0 => alg.start
  | t + 1 => fun i => move Φ alg (runCanon Φ alg t) i (canonFrame g (runCanon Φ alg t i).1)

/-- The FSYNC run under the canonical-frame schedule `fun t i => canonFrame g (runCanon Φ alg t i).1` equals `runCanon Φ alg`, at every round `t`. Induction on `t`. -/
theorem run_canon (Φ : ℕ) (alg : InfGridAlgo g) (t : ℕ) :
    run Φ alg (fun t i => canonFrame g (runCanon Φ alg t i).1) t = runCanon Φ alg t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [run, runCanon, ih]

/-- Every robot of `runCanon Φ alg` is on a node of `g` at every round, by induction using `move_isNode` and `canonFrame_adm`. -/
theorem runCanon_isNode (Φ : ℕ) (alg : InfGridAlgo g) (t : ℕ) (i : Fin alg.robots) :
    IsNode g (runCanon Φ alg t i).1 := by
  induction t generalizing i with
  | zero => exact alg.start_node i
  | succ t ih => exact move_isNode Φ alg _ i _ (ih i) (canonFrame_adm _ (ih i))

/-- **N1**: every algorithm has an admissible schedule, so the `∀ σ` of `Solves` is never
vacuous. -/
theorem exists_admissible_schedule (Φ : ℕ) (alg : InfGridAlgo g) : ∃ σ, SchedAdm Φ alg σ := by
  refine ⟨fun t i => canonFrame g (runCanon Φ alg t i).1, fun t i => ?_⟩
  rw [run_canon]
  exact canonFrame_adm _ (runCanon_isNode Φ alg t i)

/-- One robot, one colour, starting at the origin, always staying. -/
def stayAlg (g : GridKind) : InfGridAlgo g where
  robots := 1
  colours := 1
  robots_pos := Nat.one_pos
  colours_pos := Nat.one_pos
  start := fun _ => ((0, 0), 0)
  start_node := by intro i; cases g <;> simp [IsNode]
  start_inj := by intro i j _; exact Subsingleton.elim i j
  rule := fun _ => ((0, 0), 0)

/-- The zero offset is not a neighbour offset: `¬ N0 g (0, 0)` on both grids, so a rule output of `(0, 0)` is a stay. -/
theorem not_N0_zero (g : GridKind) : ¬ N0 g ((0, 0) : Node) := by
  cases g <;> simp [N0, triDir]

/-- **N2**: the robot that always stays never reaches the node `(−1, 0)`, so it does not
explore. -/
theorem stay_fails (g : GridKind) (Φ : ℕ) : ¬ Solves Φ (stayAlg g) := by
  intro h
  obtain ⟨σ, hσ⟩ := exists_admissible_schedule Φ (stayAlg g)
  have hstay : ∀ t i, (run Φ (stayAlg g) σ t i).1 = (0, 0) := by
    intro t
    induction t with
    | zero => intro i; rfl
    | succ t ih =>
      intro i
      have hn := not_N0_zero g
      classical
      show (run Φ (stayAlg g) σ t i).1 +
          (if N0 g ((0, 0) : Node) then act (inv (σ t i)) ((0, 0) : Node) else 0) = (0, 0)
      simp [hn, ih i]
  obtain ⟨t, i, ht⟩ := h.1 σ hσ (-1, 0) (by cases g <;> simp [IsNode])
  rw [hstay t i] at ht
  simp at ht

/-- **N3**: a single robot is never in a dangerous configuration. -/
theorem single_robot_safe (Φ : ℕ) (alg : InfGridAlgo g) (h : alg.robots = 1)
    (C : Fin alg.robots → Node × Fin alg.colours) : ¬ Dangerous Φ alg C := by
  rintro ⟨i, j, hij, -⟩
  apply hij
  ext
  have := i.isLt
  have := j.isLt
  omega

/-! ## The model -/

/-- The algorithms of a variant: all of them, or (oblivious) those with one colour. -/
def AlgoOf (g : GridKind) : Bool → Type
  | true => {alg : InfGridAlgo g // alg.colours = 1}
  | false => InfGridAlgo g

/-- The algorithm underlying an element of `AlgoOf`. -/
def toAlgo (g : GridKind) : (obl : Bool) → AlgoOf g obl → InfGridAlgo g
  | true, a => a.1
  | false, a => a

/-- **The model of Babicky2026Infinite** on the grid `g`, with visibility `Φ`, oblivious iff
`obl`, with the assumptions `asm` of a variant. -/
noncomputable def paperModel (asm : Assumptions) (g : GridKind) (Φ : ℕ) (obl : Bool) :
    Model where
  assumptions := asm
  World := Unit
  Algo := AlgoOf g obl
  goal a _ := Solves Φ (toAlgo g obl a)
  Solves a _ := Solves Φ (toAlgo g obl a)
  team _ := 0
  size _ := 0
  edges _ := 0
  degree _ := match g with
    | .tri => 6
    | .hex => 3
  agents a := (toAlgo g obl a).robots
  colours a := (toAlgo g obl a).colours
  bits _ _ := 0
  time _ _ := 0

/-- **N2 in the model**: in every variant some algorithm does not solve. -/
theorem paperModel_not_trivial (asm : Assumptions) (g : GridKind) (Φ : ℕ) (obl : Bool) :
    ∃ a, ¬ (paperModel asm g Φ obl).Solves a () := by
  cases obl
  · exact ⟨(stayAlg g : InfGridAlgo g), stay_fails g Φ⟩
  · exact ⟨(⟨stayAlg g, rfl⟩ : {alg : InfGridAlgo g // alg.colours = 1}), stay_fails g Φ⟩

end MobilityMatters.Assemble.LuminousInfGrid
