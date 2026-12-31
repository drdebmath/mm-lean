module

public import MobilityMatters.Assemble.Matter.Silbot
public import MobilityMatters.Formalization.Claims.BlackHoleSearchAmoebots.Proximity
public import MobilityMatters.Formalization.Claims.BlackHoleSearchAmoebots.Exact
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Black hole search by three oblivious particles: the model of the variants `proximity` and `exact`

HAND-WRITTEN (hub task #6801; Step-1 contract and coordinator ruling of 23 Dec 2026).
Source: [DiLuna2026Proximity] (arXiv 2611.12170v1; pages are PDF pages). The two variants share the
worlds, the algorithms and the dynamics; only the goal differs (`Goal`).

## Source clauses and their Lean reading

| Source | Lean | Status |
|---|---|---|
| finite convex area of the triangular grid, at least 3 particles fit along each side (§II, p. 3) | `Area`, `Area.Proper` | DEFINED |
| black hole `b ∈ A`; a particle that moves to `b` "is destroyed and disappears ... without leaving any trace" (§III.A, p. 4) | `World.hole`, `State.step` (`alive`), `look` (`b` reads `empty`) | DEFINED |
| initial configuration: connected, all CONTRACTED, all of colour B (Def. 1, p. 4) | `World.Admitted`, `initial` | DEFINED |
| two-hop view; EMPTY, CONTRACTED, EXPANDED or BOUNDARY; colours of the *other* particles; the target of an expanded particle only if it is in range (§II, p. 3) | `Cell`, `View`, `look` | DEFINED |
| oblivious, deterministic; the algorithm dictates only CONTRACTED particles (commitment, pp. 3-4) | `Algo.rule`, `decision` | DEFINED |
| chirality only (p. 3) | `Admissible` (`CommonChirality`) | DEFINED |
| expansion, forced contraction, conflicts decided by the adversary (pp. 3-4) | `Silbot.moveShape`, reused on the living particles | DEFINED |
| non-atomic, fair asynchronous scheduler (p. 4) | `Silbot.Event`, `Silbot.Run`, `Silbot.Fair`, `Phased` | DEFINED; `exists_admissible` PROVED |
| epochs (p. 4) | `Epoch`, `Silbot.Rounds` | DEFINED |
| proximity goal (Def. 2, p. 4) | `GoalAt .proximity`, `SolvedFrom` | DEFINED, with the deviations below |
| exact goal (§III.A, p. 4) | `GoalAt .exact`, `SolvedFrom` | DEFINED, with the deviations below |
| an admitted instance | `near_admitted`, `far_admitted` | PROVED |
| a solver of one instance, both goals (it is fitted to that instance) | `fitted_solves` | PROVED |
| failing algorithms, for each goal | `still_fails_proximity`, `still_fails_exact` | PROVED |

The rows of the survey are in `Lower.lean`.

## The measures

* `size`: the number of nodes of the area. `edges`, `degree`: those of the graph induced on it.
* `team = agents = 3`: fixed (ruling R1). `colours`: the size of the palette, the start colour B
  included. `bits = 0`: the particles are oblivious, a state holds nothing but shape and colour.
* `time`: the least number of epochs within which every admissible run has reached its final,
  quiescent configuration. If there is no such number, `timeBounded` is false and `time` is the junk
  value `0`.

## Declared restrictions and deviations

1. **Three particles only** (R1). Theorem 1 and the first half of Corollary 2 are out of scope.
2. **No Δ start** (R2): three mutually adjacent particles are not admitted. This is our restriction.
   The source excludes Δ only "when all the particles have no visibility of the boundary"
   (Theorem 2, p. 5). Δ starts near the boundary are NOT FORMALISED.
3. **Exact = every survivor names `b`** (R3). The classical wording (p. 4) is that "at least one agent
   survives and eventually knows"; "in some variants all the surviving particles have to know". A
   lower bound at this model is for the stronger goal.
4. "Size-minimal" in Def. 2 is not formalised. The bound on a candidate set is `S_p ⊆ N₂(p) ∩ S`.
5. For the exact goal the output is any finite set of relative positions, not only positions in
   `N₂(p)`. This admits more algorithms.
6. A particle may leave its colour as it is (`none` in the rule), although it cannot see it. Its view
   also tells it whether it is itself expanded, and toward which direction (`View.own`); only the
   output rule can use this, because the algorithm does not act on expanded particles.
7. The area is cut out by lattice lines of the three orientations, so its sides are lattice lines.
   Every node outside the area reads BOUNDARY when it is in range. An expansion toward such a node is
   not executed ("a BOUNDARY vertex cannot be occupied by particles", p. 3).
8. If an expansion fails because the edge is taken, the colour change of that activation still
   happens. The source does not say which.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-! ## The area and the worlds -/

/-- Six lattice lines: bounds on the two coordinates and on their sum. -/
structure Area where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  s0 : ℤ
  s1 : ℤ

/-- The node lies in the area. -/
def Area.Has (A : Area) (v : Node) : Prop :=
  (A.x0 ≤ v.1 ∧ v.1 ≤ A.x1) ∧ (A.y0 ≤ v.2 ∧ v.2 ≤ A.y1) ∧ A.s0 ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ A.s1

instance (A : Area) : DecidablePred A.Has := fun _ => by unfold Area.Has; infer_instance

/-- The nodes of the area. -/
def Area.nodes (A : Area) : Finset Node :=
  (Finset.Icc A.x0 A.x1 ×ˢ Finset.Icc A.y0 A.y1).filter A.Has

theorem Area.mem_nodes {A : Area} {v : Node} : v ∈ A.nodes ↔ A.Has v := by
  simp only [Area.nodes, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.1, h.2.1⟩, h⟩⟩

/-- A bounding line meets the area in a side with at least three nodes, or in one corner. -/
def SideOK (S : Finset Node) : Prop := S.card = 1 ∨ 3 ≤ S.card

instance (S : Finset Node) : Decidable (SideOK S) := by unfold SideOK; infer_instance

/-- **The operating area is a proper convex polygon** ([DiLuna2026Proximity] §II, p. 3): it is not
contained in a line, all six bounds are tight, and "at least 3 particles can be placed along each
internal side". A bound that touches the area in one node is a corner, not a side. -/
def Area.Proper (A : Area) : Prop :=
  (A.x0 < A.x1 ∧ A.y0 < A.y1 ∧ A.s0 < A.s1) ∧
  (SideOK (A.nodes.filter fun v => v.1 = A.x0) ∧ SideOK (A.nodes.filter fun v => v.1 = A.x1)) ∧
  (SideOK (A.nodes.filter fun v => v.2 = A.y0) ∧ SideOK (A.nodes.filter fun v => v.2 = A.y1)) ∧
  SideOK (A.nodes.filter fun v => v.1 + v.2 = A.s0) ∧
  SideOK (A.nodes.filter fun v => v.1 + v.2 = A.s1)

instance (A : Area) : Decidable A.Proper := by unfold Area.Proper; infer_instance

/-- An instance: the area, the black hole and the start nodes of the three particles. -/
structure World where
  area : Area
  hole : Node
  start : Fin 3 → Node

/-- A Δ-configuration (p. 3): the three particles are mutually adjacent. -/
def IsDelta (p : Fin 3 → Node) : Prop := ∀ i j, i ≠ j → lattice.Adj (p i) (p j)

/-- **The admitted instances**: a proper area, the black hole in it, and an initial configuration
(Def. 1, p. 4) on three nodes of the area other than the black hole, which is not a Δ (ruling R2). -/
structure World.Admitted (w : World) : Prop where
  proper : w.area.Proper
  hole_mem : w.area.Has w.hole
  start_mem : ∀ i, w.area.Has (w.start i)
  start_safe : ∀ i, w.start i ≠ w.hole
  distinct : Function.Injective w.start
  connected : ConnectedShape (Set.range w.start)
  not_delta : ¬ IsDelta w.start

/-! ## Configurations and views -/

/-- A configuration: the node and target of each particle, its colour, and whether it is alive. -/
structure Config (c : ℕ) where
  shape : Fin 3 → Silbot.Shape
  colour : Fin 3 → Fin c
  alive : Fin 3 → Bool

/-- What a particle reads at a node. `self` is its own node, so it never reads its own colour. -/
inductive Cell (c : ℕ) where
  | self
  | boundary
  | empty
  | contracted (k : Fin c)
  | expanded (k : Fin c) (toward : Option (ZMod 6))
  deriving DecidableEq

/-- The two-hop view, in the particle's own labels: the neighbours, the neighbours of the
neighbours, and the particle's own expansion. -/
structure View (c : ℕ) where
  near : ZMod 6 → Cell c
  far : ZMod 6 → ZMod 6 → Cell c
  own : Option (ZMod 6)

/-- The six local directions. -/
def dirs : List (ZMod 6) := [0, 1, 2, 3, 4, 5]

/-- The local label of the direction from `x` to its neighbour `y`. -/
def dirTo (o : LocalOrientation) (x y : Node) : Option (ZMod 6) :=
  dirs.find? fun d => decide (y = x + dirVec (o.toGlobal d))

/-- `x ∈ N₂(u)`: the 18 nodes within two hops of `u`, other than `u` (p. 3). -/
def InN2 (u x : Node) : Prop :=
  x ≠ u ∧ ∃ d, x = u + dirVec d ∨ ∃ e, x = u + dirVec d + dirVec e

instance (u x : Node) : Decidable (InN2 u x) := by unfold InN2; infer_instance

variable {c : ℕ}

/-- The living particle at `x`, if there is one. -/
def Config.at (s : Config c) (x : Node) : Option (Fin 3) :=
  [0, 1, 2].find? fun j => s.alive j && decide ((s.shape j).head = x)

/-- What the particle at `u` with labels `o` reads at `x`. The black hole reads `empty`. -/
def cell (A : Area) (s : Config c) (u : Node) (o : LocalOrientation) (x : Node) : Cell c :=
  if ¬ A.Has x then .boundary
  else if x = u then .self
  else match s.at x with
    | none => .empty
    | some j => match (s.shape j).tail with
      | none => .contracted (s.colour j)
      | some y => .expanded (s.colour j) (if y = u ∨ InN2 u y then dirTo o x y else none)

/-- The view of particle `i`. It depends on the area, but not on the black hole. -/
def look (A : Area) (s : Config c) (i : Fin 3) (o : LocalOrientation) : View c :=
  let u := (s.shape i).head
  { near := fun d => cell A s u o (u + dirVec (o.toGlobal d))
    far := fun d e => cell A s u o (u + dirVec (o.toGlobal d) + dirVec (o.toGlobal e))
    own := (s.shape i).tail.bind (dirTo o u) }

/-! ## Algorithms and runs -/

/-- **An algorithm**: a palette of `extra + 1` colours (colour `0` is the start colour B), a rule for
contracted particles (a new colour, or `none` to keep the colour; and stay or expand), and an output
rule, which names a finite set of positions as paths in the particle's own labels. Both rules read
only the current view: the particles are oblivious. -/
structure Algo where
  extra : ℕ
  rule : View (extra + 1) → Option (Fin (extra + 1)) × Silbot.Action
  out : View (extra + 1) → Finset (List (ZMod 6))

/-- The number of colours of the palette. -/
def Algo.colours (P : Algo) : ℕ := P.extra + 1

/-- A decided action: the new colour, and the target of the expansion. -/
abbrev Decided (c : ℕ) := Option (Fin c) × Silbot.Decision

/-- A global state: the configuration and the decisions taken but not yet executed. -/
structure State (c : ℕ) where
  cfg : Config c
  pending : Fin 3 → Option (Decided c)

/-- An expansion toward a node outside the area is not executed. -/
def resolve (A : Area) (s : Silbot.Shape) (o : LocalOrientation) : Silbot.Action → Silbot.Decision
  | .stay => .stay
  | .expand d => if A.Has (s.head + dirVec (o.toGlobal d))
      then .toward (s.head + dirVec (o.toGlobal d)) else .stay

/-- The decision taken at a look. An expanded particle is committed: the algorithm has no say. -/
def decision (P : Algo) (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) :
    Decided (P.extra + 1) :=
  if (s.shape i).tail = none then
    ((P.rule (look A s i o)).1, resolve A (s.shape i) o (P.rule (look A s i o)).2)
  else (none, .stay)

/-- The shapes of the living particles: a destroyed particle occupies no node and no edge. -/
def Config.living (s : Config c) : {j // s.alive j = true} → Silbot.Shape := fun j => s.shape j

/-- Execute a decision of the living particle `i`: the colour changes, the shape moves as in SILBOT,
and the particle is destroyed if it is now on the black hole. -/
noncomputable def Config.act (s : Config c) (hole : Node) (i : Fin 3) (h : s.alive i = true)
    (a : Decided c) : Config c :=
  let new := Silbot.moveShape s.living ⟨i, h⟩ a.2
  { shape := Function.update s.shape i new
    colour := Function.update s.colour i (a.1.getD (s.colour i))
    alive := Function.update s.alive i (decide (new.head ≠ hole)) }

/-- One event. Looking and moving are separate events, so a decision can be stale when it is
executed. An event of a destroyed particle does nothing. -/
noncomputable def State.step (P : Algo) (w : World) (o : Fin 3 → LocalOrientation)
    (s : State (P.extra + 1)) : Silbot.Event (Fin 3) → State (P.extra + 1)
  | .idle => s
  | .look i =>
    if s.cfg.alive i = true ∧ s.pending i = none then
      { s with pending := Function.update s.pending i (some (decision P w.area s.cfg i (o i))) }
    else s
  | .move i =>
    if h : s.cfg.alive i = true then
      match s.pending i with
      | none => s
      | some a => ⟨s.cfg.act w.hole i h a, Function.update s.pending i none⟩
    else s

/-! ### The four cases of a step -/

section Step
variable (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) {s : State (P.extra + 1)} {i : Fin 3}

theorem step_look (ha : s.cfg.alive i = true) (hp : s.pending i = none) :
    s.step P w o (.look i) =
      ⟨s.cfg, Function.update s.pending i (some (decision P w.area s.cfg i (o i)))⟩ := by
  simp [State.step, ha, hp]

theorem step_look_idle (h : ¬ (s.cfg.alive i = true ∧ s.pending i = none)) :
    s.step P w o (.look i) = s := by
  simp only [State.step, h, ↓reduceIte]

theorem step_move {a : Decided (P.extra + 1)} (ha : s.cfg.alive i = true)
    (hp : s.pending i = some a) :
    s.step P w o (.move i) = ⟨s.cfg.act w.hole i ha a, Function.update s.pending i none⟩ := by
  simp [State.step, ha, hp]

theorem step_move_idle (h : s.cfg.alive i = false ∨ s.pending i = none) :
    s.step P w o (.move i) = s := by
  rcases h with h | h
  · simp [State.step, h]
  · simp [State.step, h]

end Step

/-- All particles contracted, alive and of the start colour. -/
def initial (P : Algo) (w : World) : State (P.extra + 1) :=
  ⟨⟨fun i => ⟨w.start i, none⟩, fun _ => 0, fun _ => true⟩, fun _ => none⟩

/-- The states of a run. -/
noncomputable def states (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) : ℕ → State (P.extra + 1)
  | 0 => initial P w
  | t + 1 => (states P w r t).step P w r.orient (r.ev t)

/-- A living particle alternates between looking and moving. -/
def Phased (r : Silbot.Run (Fin 3)) (s : ℕ → State c) : Prop :=
  ∀ t i, (s t).cfg.alive i = true →
    (r.ev t = .look i → (s t).pending i = none) ∧ (r.ev t = .move i → (s t).pending i ≠ none)

/-- **The admissible runs**: common chirality with rotations chosen by the adversary, the phase
discipline, and fairness. Fairness also schedules destroyed particles; their events do nothing. -/
def Admissible (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) : Prop :=
  CommonChirality r.orient ∧ Phased r (states P w r) ∧ Silbot.Fair r

/-- An epoch: every particle completes an activation in `[a, b)`, or is destroyed before `b`. -/
def Epoch (r : Silbot.Run (Fin 3)) (s : ℕ → State c) (a b : ℕ) : Prop :=
  a < b ∧ ∀ i, (s b).cfg.alive i = false ∨
    ∃ l ≥ a, ∃ m > l, m < b ∧ r.ev l = .look i ∧ r.ev m = .move i

/-! ## The two goals -/

/-- The two goals of the family. -/
inductive Goal where
  | proximity
  | exact

/-- The node at the end of a path given in local labels. -/
def walk (o : LocalOrientation) (u : Node) (l : List (ZMod 6)) : Node :=
  l.foldl (fun x d => x + dirVec (o.toGlobal d)) u

/-- The candidate set `S_p` of particle `i`. -/
def candidates (P : Algo) (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) :
    Finset Node :=
  (P.out (look A s i o)).image (walk o (s.shape i).head)

/-- The requirement on the candidate set of the survivor `i`.
* `proximity` (Def. 2, p. 4): `b ∈ S_p ⊆ N₂(p) ∩ S`, with `S` the nodes at distance 1 from a survivor.
* `exact`: `S_p = {b}`. -/
def GoalAt (P : Algo) (w : World) (s : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) :
    Goal → Prop
  | .proximity => w.hole ∈ candidates P w.area s i o ∧ ∀ x ∈ candidates P w.area s i o,
      InN2 (s.shape i).head x ∧ ∃ j, s.alive j = true ∧ lattice.Adj (s.shape j).head x
  | .exact => candidates P w.area s i o = {w.hole}

/-- **The problem is solved from time `t` on** (Def. 2, p. 4): some particle is alive, nothing moves,
changes colour or dies from `t` on, and every survivor meets the goal. -/
def SolvedFrom (g : Goal) (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) : Prop :=
  (∃ i, (states P w r t).cfg.alive i = true) ∧
  (∀ u ≥ t, (states P w r u).cfg = (states P w r t).cfg) ∧
  ∀ i, (states P w r t).cfg.alive i = true → GoalAt P w (states P w r t).cfg i (r.orient i) g

/-- **The algorithm solves the instance**: every admissible run is solved from some time on. There is
always an admissible run (`exists_admissible`). -/
def Solves (g : Goal) (P : Algo) (w : World) : Prop :=
  ∀ r, Admissible P w r → ∃ t, SolvedFrom g P w r t

/-- Every admissible run is solved after at most `b` epochs. -/
def UniformBound (g : Goal) (P : Algo) (w : World) (b : ℕ) : Prop :=
  ∀ r, Admissible P w r → ∃ t, SolvedFrom g P w r t ∧
    (t = 0 ∨ ∃ k ≤ b, ∃ u ≥ t, Silbot.Rounds (Epoch r (states P w r)) k u)

open scoped Classical in
/-- The model of a goal: everything but the goal and the recorded assumptions is shared. -/
noncomputable def particleModel (asm : Assumptions) (g : Goal) : Model where
  assumptions := asm
  World := World
  Algo := Algo
  goal P w := ∃ r, Admissible P w r ∧ ∃ t, SolvedFrom g P w r t
  Solves := Solves g
  admits _ w := w.Admitted
  team _ := 3
  size w := w.area.nodes.card
  edges w := Specs.edgeCount w.area.nodes
  degree w := w.area.nodes.sup fun v => (w.area.nodes.filter fun x => lattice.Adj v x).card
  agents _ := 3
  colours P := P.colours
  bits _ _ := 0
  time P w := if h : ∃ b, UniformBound g P w b then Nat.find h else 0
  timeBounded P w := ∃ b, UniformBound g P w b

/-- **The model of the variant `proximity`.** -/
noncomputable def model_proximity : Model := particleModel
  [("goal", "proximity"), ("lights", "external"), ("memory", "oblivious"),
    ("orientation", "chirality"), ("scheduler", "weak")] .proximity

/-- **The model of the variant `exact`.** -/
noncomputable def model_exact : Model := particleModel
  [("goal", "exact"), ("lights", "external"), ("memory", "oblivious"),
    ("orientation", "chirality"), ("scheduler", "weak")] .exact

/-- The model has the assumptions the survey records for the variant `proximity`. -/
theorem model_proximity_assumptions : model_proximity.assumptions = Claims.black_hole_search_amoebots.assumptions_proximity := rfl

/-- The model has the assumptions the survey records for the variant `exact`. -/
theorem model_exact_assumptions : model_exact.assumptions = Claims.black_hole_search_amoebots.assumptions_exact := rfl

/-! ## Every instance has an admissible run -/

/-- The particle whose turn it is in the round-robin schedule. -/
def turn (t : ℕ) : Fin 3 := ⟨t / 2 % 3, Nat.mod_lt _ (by decide)⟩

/-- The round-robin schedule: each particle in turn looks and moves at once. -/
def roundRobin : Silbot.Run (Fin 3) :=
  ⟨fun t => if t % 2 = 0 then .look (turn t) else .move (turn t), fun _ => ⟨0, false⟩⟩

theorem roundRobin_fair : Silbot.Fair roundRobin := by
  intro i t
  have hi := i.isLt
  refine ⟨⟨6 * t + 2 * i, by omega, ?_⟩, ⟨6 * t + 2 * i + 1, by omega, ?_⟩⟩
  · have h : turn (6 * t + 2 * i) = i := Fin.ext (by simp only [turn]; omega)
    simp only [roundRobin, h]
    rw [ite_eq_left (by omega)]
  · have h : turn (6 * t + 2 * i + 1) = i := Fin.ext (by simp only [turn]; omega)
    simp only [roundRobin, h]
    rw [ite_eq_right (by omega)]

/-- In the round-robin run exactly the particle that has just looked has a pending decision. -/
theorem roundRobin_pending (P : Algo) (w : World) (t : ℕ) (i : Fin 3)
    (ha : (states P w roundRobin t).cfg.alive i = true) :
    (states P w roundRobin t).pending i ≠ none ↔ (t % 2 = 1 ∧ turn t = i) := by
  induction t with
  | zero => simp [states, initial]
  | succ t ih =>
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · have hev : roundRobin.ev t = .look (turn t) := by simp [roundRobin, ht]
      have hturn : turn (t + 1) = turn t := Fin.ext (by simp only [turn]; omega)
      have hodd : (t + 1) % 2 = 1 := by omega
      rw [hturn]
      simp only [states, hev, State.step] at ha ⊢
      split_ifs at ha ⊢ with hc
      · have := ih ha
        by_cases hi : i = turn t
        · subst hi; simp [hodd]
        · simp only [Function.update_of_ne hi]
          rw [this]; simp [ht, Ne.symm hi]
      · have := ih ha
        have hn : (states P w roundRobin t).pending i = none := by
          by_contra h; have := (this.1 h).1; omega
        have hi : turn t ≠ i := by rintro rfl; exact hc ⟨ha, hn⟩
        simp [hn, hi]
    · have hev : roundRobin.ev t = .move (turn t) := by simp [roundRobin, ht]
      have heven : ¬ (t + 1) % 2 = 1 := by omega
      simp only [heven, false_and, iff_false, not_not]
      simp only [states, hev, State.step] at ha ⊢
      split_ifs at ha ⊢ with hc
      · cases hp : (states P w roundRobin t).pending (turn t) with
        | none =>
          simp only [hp] at ha ⊢
          by_contra h
          have := ((ih ha).1 h).2
          rw [← this] at h
          exact h hp
        | some a =>
          simp only [hp, Config.act] at ha ⊢
          by_cases hi : i = turn t
          · subst hi; simp
          · simp only [Function.update_of_ne hi] at ha ⊢
            by_contra h
            exact hi ((ih ha).1 h).2.symm
      · by_contra h
        have := ((ih ha).1 h).2
        rw [this] at hc
        exact hc ha

/-- **Every algorithm has an admissible run on every world**, so `Solves` is never vacuous. -/
theorem exists_admissible (P : Algo) (w : World) : Admissible P w roundRobin := by
  refine ⟨fun _ => rfl, fun t i ha => ⟨fun he => ?_, fun he => ?_⟩, roundRobin_fair⟩
  · by_contra h
    have := ((roundRobin_pending P w t i ha).1 h).1
    simp [roundRobin, this] at he
  · refine (roundRobin_pending P w t i ha).2 ?_
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht
    · simp [roundRobin, ht] at he
    · refine ⟨ht, ?_⟩
      simpa [roundRobin, ht] using he

/-! ## Two admitted worlds -/

/-- The rhombus of side 5: 25 nodes, with sides on `x = 0`, `x = 4`, `y = -2` and `y = 2`. -/
def rhombus : Area := ⟨0, 4, -2, 2, -2, 6⟩

/-- The bent start: `p = (0,0)`, `q = (1,0)`, `r = (1,1)`; `p` and `r` are at distance 2. -/
def bent : Fin 3 → Node := ![(0, 0), (1, 0), (1, 1)]

/-- The black hole is next to `q`, at `(2,0)`. -/
def near : World := ⟨rhombus, (2, 0), bent⟩

/-- The same start with the black hole in the far corner `(4,2)`. -/
def far : World := ⟨rhombus, (4, 2), bent⟩

theorem rhombus_proper : rhombus.Proper := by decide +kernel

theorem bent_connected : ConnectedShape (Set.range bent) := by
  have h0 : bent 0 ∈ Set.range bent := ⟨0, rfl⟩
  have h1 : bent 1 ∈ Set.range bent := ⟨1, rfl⟩
  have h2 : bent 2 ∈ Set.range bent := ⟨2, rfl⟩
  have a0 : (induced (Set.range bent)).Adj ⟨_, h1⟩ ⟨_, h0⟩ :=
    show lattice.Adj (bent 1) (bent 0) from ⟨3, by decide⟩
  have a2 : (induced (Set.range bent)).Adj ⟨_, h1⟩ ⟨_, h2⟩ :=
    show lattice.Adj (bent 1) (bent 2) from ⟨1, by decide⟩
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, h1⟩, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩⟩
  fin_cases i
  · exact a0.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem bent_not_delta : ¬ IsDelta bent := by
  intro h
  obtain ⟨d, hd⟩ := h 0 2 (by decide)
  revert d
  decide

theorem near_admitted : near.Admitted :=
  ⟨rhombus_proper, by decide, by decide, by decide, by decide, bent_connected, bent_not_delta⟩

theorem far_admitted : far.Admitted :=
  ⟨rhombus_proper, by decide, by decide, by decide, by decide, bent_connected, bent_not_delta⟩

/-! ## A solver of one instance -/

/-- The rule of the solver: a particle that sees two contracted neighbours 120° apart expands away
from them, in the direction before the first; every other particle stays. -/
def fittedRule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match dirs.find? fun d => decide (v.near d = .contracted 0 ∧ v.near (d + 2) = .contracted 0) with
  | some d => (none, .expand (d + 5))
  | none => (none, .stay)

/-- The output of the solver: a particle that sees another one at `d`, `d + 1` names the node at
`d, d` if it is next to the boundary, and its neighbour at `d + 2` otherwise. -/
def fittedOut (v : View 1) : Finset (List (ZMod 6)) :=
  match dirs.find? fun d => decide (v.far d (d + 1) = .contracted 0) with
  | some d => if ∃ e, v.near e = .boundary then {[d, d]} else {[d + 2]}
  | none => ∅

/-- **A one-colour algorithm fitted to the world `near`.** It is no algorithm for the problem. -/
abbrev fitted : Algo := ⟨0, fittedRule, fittedOut⟩

/-- The configurations of its run: at the start, with `q` expanded, and with `q` destroyed. -/
def cfgStart : Config 1 := ⟨![⟨(0, 0), none⟩, ⟨(1, 0), none⟩, ⟨(1, 1), none⟩], ![0, 0, 0], ![true, true, true]⟩
/-- `q` is expanded toward the black hole. -/
def cfgOut : Config 1 := ⟨![⟨(0, 0), none⟩, ⟨(1, 0), some (2, 0)⟩, ⟨(1, 1), none⟩], ![0, 0, 0], ![true, true, true]⟩
/-- `q` has been destroyed. -/
def cfgDead : Config 1 := ⟨![⟨(0, 0), none⟩, ⟨(2, 0), none⟩, ⟨(1, 1), none⟩], ![0, 0, 0], ![true, false, true]⟩

/-- The five phases of the run: `q` is idle, has decided, is expanded, is expanded with its
activation pending, is destroyed. -/
def phaseCfg : Fin 5 → Config 1 := ![cfgStart, cfgStart, cfgOut, cfgOut, cfgDead]

/-- What `q` has pending in each phase (nothing is claimed after its death). -/
def phasePending : Fin 5 → Option (Decided 1) :=
  ![none, some (none, .toward (2, 0)), none, some (none, .stay), none]

/-- The phase after an event. -/
def nextPhase (k : Fin 5) : Silbot.Event (Fin 3) → Fin 5
  | .look 1 => if k = 0 then 1 else if k = 2 then 3 else k
  | .move 1 => if k = 1 then 2 else if k = 3 then 4 else k
  | _ => k

/-- The invariant of the run in phase `k`: `p` and `r` never decide to do anything. -/
structure Inv (s : State 1) (k : Fin 5) : Prop where
  cfg : s.cfg = phaseCfg k
  q : k ≠ 4 → s.pending 1 = phasePending k
  p : s.pending 0 = none ∨ s.pending 0 = some (none, .stay)
  r : s.pending 2 = none ∨ s.pending 2 = some (none, .stay)

theorem oriented {o : LocalOrientation} (h : o.flip = false) : o = ⟨o.rot, false⟩ := by
  cases o; cases h; rfl

theorem fitted_p (k : Fin 5) (ρ : ZMod 6) :
    decision fitted rhombus (phaseCfg k) 0 ⟨ρ, false⟩ = (none, .stay) := by
  revert k ρ; decide +kernel

theorem fitted_r (k : Fin 5) (ρ : ZMod 6) :
    decision fitted rhombus (phaseCfg k) 2 ⟨ρ, false⟩ = (none, .stay) := by
  revert k ρ; decide +kernel

theorem fitted_q_start (ρ : ZMod 6) :
    decision fitted rhombus cfgStart 1 ⟨ρ, false⟩ = (none, .toward (2, 0)) := by
  revert ρ; decide +kernel

theorem fitted_q_out (ρ : ZMod 6) :
    decision fitted rhombus cfgOut 1 ⟨ρ, false⟩ = (none, .stay) := by
  revert ρ; decide +kernel

/-- Executing "stay" changes nothing for a contracted particle that is not on the black hole. -/
theorem act_stay {s : Config c} {hole : Node} {i : Fin 3} (h : s.alive i = true)
    (ht : (s.shape i).tail = none) (hh : (s.shape i).head ≠ hole) :
    s.act hole i h (none, .stay) = s := by
  have hm : Silbot.moveShape s.living ⟨i, h⟩ .stay = s.shape i := by
    simp [Silbot.moveShape, Config.living, ht]
  have ha : decide ((s.shape i).head ≠ hole) = s.alive i := by simp [h, hh]
  simp only [Config.act, hm, Option.getD_none, ha, Function.update_eq_self]

theorem act_expand (h : cfgStart.alive 1 = true) :
    cfgStart.act (2, 0) 1 h (none, .toward (2, 0)) = cfgOut := by
  have hm : Silbot.moveShape cfgStart.living ⟨1, h⟩ (.toward (2, 0)) = ⟨(1, 0), some (2, 0)⟩ := by
    have hadj : lattice.Adj ((1, 0) : Node) (2, 0) := ⟨0, by decide⟩
    refine Silbot.expand_on_free_edge _ _ _ rfl hadj ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    fin_cases j <;> simp [Silbot.Uses, Config.living, cfgStart] at hu
  simp only [Config.act, hm, Option.getD_none, Function.update_eq_self]
  simp only [cfgOut, Config.mk.injEq]
  refine ⟨?_, rfl, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem act_die (h : cfgOut.alive 1 = true) :
    cfgOut.act (2, 0) 1 h (none, .stay) = cfgDead := by
  have hm : Silbot.moveShape cfgOut.living ⟨1, h⟩ .stay = ⟨(2, 0), none⟩ := by
    refine Silbot.contract_forced _ _ _ _ rfl ?_
    rintro ⟨⟨j, hj⟩, hu⟩
    fin_cases j <;> simp [Config.living, cfgOut] at hu
  simp only [Config.act, hm, Option.getD_none, Function.update_eq_self]
  simp only [cfgDead, Config.mk.injEq]
  refine ⟨?_, rfl, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

/-- The bystanders `p` and `r` in every phase: alive, contracted and off the black hole. -/
theorem phase_bystander (k : Fin 5) (i : Fin 3) (hi : i ≠ 1) : (phaseCfg k).alive i = true ∧
    ((phaseCfg k).shape i).tail = none ∧ ((phaseCfg k).shape i).head ≠ (2, 0) := by
  revert k i; decide

theorem Inv.of_eq {s s' : State 1} {k : Fin 5} (h : s = s') (hs : Inv s' k) : Inv s k := h ▸ hs

/-- An update of the pending decision of `p` keeps the invariant. -/
theorem Inv.set_p {k : Fin 5} {pend : Fin 3 → Option (Decided 1)} (h : Inv ⟨phaseCfg k, pend⟩ k)
    {a : Option (Decided 1)} (ha : a = none ∨ a = some (none, .stay)) :
    Inv ⟨phaseCfg k, Function.update pend 0 a⟩ k :=
  ⟨rfl, fun hk => (Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide) a pend).trans (h.q hk),
    by simpa only [Function.update_self] using ha,
    by simpa only [Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide)] using h.r⟩

/-- An update of the pending decision of `r` keeps the invariant. -/
theorem Inv.set_r {k : Fin 5} {pend : Fin 3 → Option (Decided 1)} (h : Inv ⟨phaseCfg k, pend⟩ k)
    {a : Option (Decided 1)} (ha : a = none ∨ a = some (none, .stay)) :
    Inv ⟨phaseCfg k, Function.update pend 2 a⟩ k :=
  ⟨rfl, fun hk => (Function.update_of_ne (show (1 : Fin 3) ≠ 2 by decide) a pend).trans (h.q hk),
    by simpa only [Function.update_of_ne (show (0 : Fin 3) ≠ 2 by decide)] using h.p,
    by simpa only [Function.update_self] using ha⟩

/-- An event of `q` leads to phase `l` if it leaves the configuration and the decision of `l`. -/
theorem Inv.set_q {k l : Fin 5} {pend : Fin 3 → Option (Decided 1)}
    (h : Inv ⟨phaseCfg k, pend⟩ k) {cfg : Config 1} (hc : cfg = phaseCfg l)
    {a : Option (Decided 1)} (ha : a = phasePending l) :
    Inv ⟨cfg, Function.update pend 1 a⟩ l :=
  ⟨hc, fun _ => (Function.update_self (1 : Fin 3) a pend).trans ha,
    by simpa only [Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide)] using h.p,
    by simpa only [Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] using h.r⟩

/-- The invariant is kept by every event. -/
theorem inv_step {s : State 1} {k : Fin 5} (hs : Inv s k) (o : Fin 3 → LocalOrientation)
    (ho : CommonChirality o) (e : Silbot.Event (Fin 3)) :
    Inv (s.step fitted near o e) (nextPhase k e) := by
  obtain ⟨cfg, pend⟩ := s
  obtain rfl : cfg = phaseCfg k := hs.cfg
  cases e with
  | idle => exact hs
  | look i =>
    have hoi := oriented (ho i)
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by clear hoi; revert i; decide
    · show Inv _ k
      by_cases h : (phaseCfg k).alive 0 = true ∧ pend 0 = none
      · refine Inv.of_eq (step_look fitted near o h.1 h.2) (hs.set_p (Or.inr ?_))
        rw [hoi]; exact congrArg some (fitted_p k _)
      · exact Inv.of_eq (step_look_idle fitted near o h) hs
    · have hq := hs.q
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        clear hs hq; revert k; decide
      · refine Inv.of_eq (step_look fitted near o rfl (hq (by decide))) (hs.set_q (l := 1) rfl ?_)
        rw [hoi]; exact congrArg some (fitted_q_start _)
      · exact Inv.of_eq (step_look_idle fitted near o
          fun h => nomatch (hq (by decide)).symm.trans h.2) hs
      · refine Inv.of_eq (step_look fitted near o rfl (hq (by decide))) (hs.set_q (l := 3) rfl ?_)
        rw [hoi]; exact congrArg some (fitted_q_out _)
      · exact Inv.of_eq (step_look_idle fitted near o
          fun h => nomatch (hq (by decide)).symm.trans h.2) hs
      · exact Inv.of_eq (step_look_idle fitted near o fun h => nomatch h.1) hs
    · show Inv _ k
      by_cases h : (phaseCfg k).alive 2 = true ∧ pend 2 = none
      · refine Inv.of_eq (step_look fitted near o h.1 h.2) (hs.set_r (Or.inr ?_))
        rw [hoi]; exact congrArg some (fitted_r k _)
      · exact Inv.of_eq (step_look_idle fitted near o h) hs
  | move i =>
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    · show Inv _ k
      obtain ⟨ha, ht, hh⟩ := phase_bystander k 0 (by decide)
      rcases hs.p with h0 | h0
      · exact Inv.of_eq (step_move_idle fitted near o (Or.inr h0)) hs
      · refine Inv.of_eq (step_move fitted near o ha h0) ?_
        exact Inv.of_eq (congrArg (State.mk · _) (act_stay ha ht hh)) (hs.set_p (Or.inl rfl))
    · have hq := hs.q
      obtain rfl | rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
        clear hs hq; revert k; decide
      · exact Inv.of_eq (step_move_idle fitted near o (Or.inr (hq (by decide)))) hs
      · exact Inv.of_eq (step_move fitted near o rfl (hq (by decide)))
          (hs.set_q (l := 2) (act_expand rfl) rfl)
      · exact Inv.of_eq (step_move_idle fitted near o (Or.inr (hq (by decide)))) hs
      · exact Inv.of_eq (step_move fitted near o rfl (hq (by decide)))
          (hs.set_q (l := 4) (act_die rfl) rfl)
      · exact Inv.of_eq (step_move_idle fitted near o (Or.inl rfl)) hs
    · show Inv _ k
      obtain ⟨ha, ht, hh⟩ := phase_bystander k 2 (by decide)
      rcases hs.r with h0 | h0
      · exact Inv.of_eq (step_move_idle fitted near o (Or.inr h0)) hs
      · refine Inv.of_eq (step_move fitted near o ha h0) ?_
        exact Inv.of_eq (congrArg (State.mk · _) (act_stay ha ht hh)) (hs.set_r (Or.inl rfl))

/-- The phase at time `t`. -/
def phase (r : Silbot.Run (Fin 3)) : ℕ → Fin 5
  | 0 => 0
  | t + 1 => nextPhase (phase r t) (r.ev t)

theorem inv_states (r : Silbot.Run (Fin 3)) (ho : CommonChirality r.orient) (t : ℕ) :
    Inv (states fitted near r t) (phase r t) := by
  induction t with
  | zero =>
    refine ⟨?_, fun _ => rfl, Or.inl rfl, Or.inl rfl⟩
    simp only [states, initial, phase, phaseCfg, cfgStart, Matrix.cons_val_zero, Config.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl
  | succ t ih => exact inv_step ih _ ho _

theorem le_nextPhase (k : Fin 5) (e : Silbot.Event (Fin 3)) : k ≤ nextPhase k e := by
  cases e with
  | idle => exact le_rfl
  | look i => revert k i; decide
  | move i => revert k i; decide

theorem phase_mono (r : Silbot.Run (Fin 3)) : Monotone (phase r) :=
  monotone_nat_of_le_succ fun _ => le_nextPhase _ _

/-- In a fair run `q` reaches the black hole. -/
theorem phase_reaches (r : Silbot.Run (Fin 3)) (hf : Silbot.Fair r) :
    ∀ n : ℕ, n ≤ 4 → ∃ t, n ≤ (phase r t).val := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, Nat.zero_le _⟩
  | succ n ih =>
    intro hn
    obtain ⟨t, ht⟩ := ih (by omega)
    obtain ⟨⟨u, hu, hl⟩, ⟨v, hv, hm⟩⟩ := hf 1 t
    have hu' : n ≤ (phase r u).val := ht.trans (phase_mono r hu)
    have hv' : n ≤ (phase r v).val := ht.trans (phase_mono r hv)
    have look_adv : ∀ k : Fin 5, k.val % 2 = 0 → k.val < 4 → k.val < (nextPhase k (.look 1)).val := by
      decide
    have move_adv : ∀ k : Fin 5, k.val % 2 = 1 → k.val < (nextPhase k (.move 1)).val := by decide
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · by_cases he : (phase r u).val = n
      · refine ⟨u + 1, ?_⟩
        have := look_adv (phase r u) (by omega) (by omega)
        rw [phase, hl]; omega
      · exact ⟨u, by omega⟩
    · by_cases he : (phase r v).val = n
      · refine ⟨v + 1, ?_⟩
        have := move_adv (phase r v) (by omega)
        rw [phase, hm]; omega
      · exact ⟨v, by omega⟩

/-- After the death of `q` the two survivors name exactly the black hole. -/
theorem fitted_names_hole (i : Fin 3) (hi : cfgDead.alive i = true) (ρ : ZMod 6) :
    candidates fitted rhombus cfgDead i ⟨ρ, false⟩ = {(2, 0)} := by
  revert i ρ; decide +kernel

/-- **The fitted algorithm solves the world `near`, for both goals**: in every admissible run `q`
moves into the black hole, `p` and `r` stay for ever, and each of them names exactly `b`. -/
theorem fitted_solves (g : Goal) : Solves g fitted near := by
  rintro r ⟨ho, -, hf⟩
  obtain ⟨t, ht⟩ := phase_reaches r hf 4 le_rfl
  have hlast : ∀ u ≥ t, (states fitted near r u).cfg = cfgDead := by
    intro u hu
    have h4 : phase r u = 4 := by
      have h1 : (phase r t).val ≤ (phase r u).val := phase_mono r hu
      have h2 := (phase r u).isLt
      exact Fin.ext (by show (phase r u).val = 4; omega)
    have := (inv_states r ho u).cfg
    rw [h4] at this
    exact this
  refine ⟨t, ?_, fun u hu => (hlast u hu).trans (hlast t le_rfl).symm, ?_⟩
  · rw [hlast t le_rfl]; exact ⟨0, rfl⟩
  · rw [hlast t le_rfl]
    intro i hi
    have hn := fitted_names_hole i hi (r.orient i).rot
    rw [← oriented (ho i)] at hn
    cases g with
    | exact => exact hn
    | proximity =>
      refine ⟨?_, ?_⟩
      · show (2, 0) ∈ candidates fitted rhombus cfgDead i (r.orient i)
        rw [hn]; exact Finset.mem_singleton_self _
      · intro x hx
        change x ∈ candidates fitted rhombus cfgDead i (r.orient i) at hx
        rw [hn, Finset.mem_singleton] at hx
        subst hx
        refine ⟨?_, 2, rfl, 5, by decide⟩
        clear hn; revert i; decide

/-! ## Failing algorithms -/

/-- An algorithm that never moves and never changes a colour, with any palette and any output. -/
def still (n : ℕ) (out : View (n + 1) → Finset (List (ZMod 6))) : Algo :=
  ⟨n, fun _ => (none, .stay), out⟩

/-- Its configuration never changes. -/
theorem still_cfg (n : ℕ) (out : View (n + 1) → Finset (List (ZMod 6))) (w : World)
    (hw : ∀ i, w.start i ≠ w.hole) (r : Silbot.Run (Fin 3)) (t : ℕ) :
    (states (still n out) w r t).cfg = (initial (still n out) w).cfg ∧
    ∀ i a, (states (still n out) w r t).pending i = some a → a = (none, .stay) := by
  induction t with
  | zero => exact ⟨rfl, fun i a h => by simp [states, initial] at h⟩
  | succ t ih =>
    obtain ⟨hc, hp⟩ := ih
    simp only [states]
    generalize states (still n out) w r t = s at hc hp
    cases r.ev t with
    | idle => exact ⟨hc, hp⟩
    | look i =>
      simp only [State.step]
      split_ifs
      · refine ⟨hc, fun j a h => ?_⟩
        by_cases hj : j = i
        · subst hj
          simp only [Function.update_self, Option.some.injEq] at h
          rw [← h]
          simp [decision, still, resolve]
        · exact hp j a (by simpa [Function.update_of_ne hj] using h)
      · exact ⟨hc, hp⟩
    | move i =>
      simp only [State.step]
      split_ifs with ha
      · cases hq : s.pending i with
        | none => exact ⟨hc, hp⟩
        | some a =>
          have hs : s.cfg.act w.hole i ha a = s.cfg := by
            rw [hp i a hq]
            exact act_stay ha (by rw [hc]; rfl) (by rw [hc]; exact hw i)
          refine ⟨hs.trans hc, fun j b h => ?_⟩
          by_cases hj : j = i
          · subst hj; simp at h
          · exact hp j b (by simpa [Function.update_of_ne hj] using h)
      · exact ⟨hc, hp⟩

/-- **Proximity needs a particle to come close to the black hole**: an algorithm that never moves
fails on the admitted world `far`, whatever its palette and its output. -/
theorem still_fails_proximity (n : ℕ) (out : View (n + 1) → Finset (List (ZMod 6))) :
    ¬ Solves .proximity (still n out) far := by
  intro h
  obtain ⟨t, -, -, hg⟩ := h _ (exists_admissible _ _)
  have hc := (still_cfg n out far (by decide) roundRobin t).1
  rw [hc] at hg
  obtain ⟨hb, hs⟩ := hg 0 rfl
  obtain ⟨-, j, -, d, hd⟩ := hs _ hb
  change ((4, 2) : Node) = bent j + dirVec d at hd
  revert j d
  decide

/-- **Exact location needs information**: an algorithm that never moves fails on `near` or on `far`,
because its particles have the same views in both. -/
theorem still_fails_exact (n : ℕ) (out : View (n + 1) → Finset (List (ZMod 6))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact (still n out) w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨t, -, -, h1⟩ := hcon near near_admitted _ (exists_admissible _ _)
  obtain ⟨u, -, -, h2⟩ := hcon far far_admitted _ (exists_admissible _ _)
  rw [(still_cfg n out near (by decide) roundRobin t).1] at h1
  rw [(still_cfg n out far (by decide) roundRobin u).1] at h2
  have e1 : candidates (still n out) rhombus (initial (still n out) near).cfg 0 ⟨0, false⟩
      = {(2, 0)} := h1 0 rfl
  have e2 : candidates (still n out) rhombus (initial (still n out) near).cfg 0 ⟨0, false⟩
      = {(4, 2)} := h2 0 rfl
  rw [e1] at e2
  exact absurd (Finset.singleton_injective e2) (by decide)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
