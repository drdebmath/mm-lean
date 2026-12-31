module

public import MobilityMatters.Survey.ExplorationRecolourable.PortColourModel
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.LabelGuided
public import MobilityMatters.Graphs.CubeConnectedCycles
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Exploration guided by the labels of a designer (`exploration-recolourable/label-guided`)

HAND-WRITTEN model and proofs (hub task #6797).  One robot with constant memory explores a connected
port-numbered graph and stops.  A designer who knows the graph has coloured the nodes; the robot
reads the colour of its node, the degree and the entry port, and never changes a colour.

**Model** (`model_label_guided`; [Cohen2008Label] Section 1.2, p. 113: the robot is a function
`(s', i') = f(s, i, d, l)`).  An instance is a `PortWorld`.  An algorithm is a `LabelScheme`: a
robot and one labelling per graph, which may use the ports but not the start.  The goal is that the
robot stops with every node visited.  Colours: the size of the palette.  Memory: `⌈log₂⌉` of the
number of states, one number for all graphs.  Time: the steps before the stop; the source counts
edge traversals, and before its stop every step of the robot here is one (`cohen_theorem_2_1`).

| Source | Lean name | Status |
|---|---|---|
| [Cohen2008Label] Theorem 2.1, pp. 114-115: 3 colours, one robot, every graph and start, stop, at most `20m` moves | `cohen_theorem_2_1` | PROVED (with 35 states) |
| the same theorem, "less than 25 states" | none | NOT FORMALISED (the source asserts it without a count) |
| row `obligation_Cohen2008Label_label_guided_0` | `obligation_Cohen2008Label_label_guided_0_at_model` | PROVED |
| row `obligation_optimal_memory_label_guided` | `obligation_optimal_memory_label_guided_at_model` | PROVED |
| [Cohen2008Label] Section 1.3, p. 114, and Section 5: one colour does not suffice, even on cubic graphs | `one_colour_trap`, `one_colour_impossible` | PROVED |
| row `obligation_optimal_colours_label_guided` (three suffice, one does not) | `obligation_optimal_colours_label_guided_at_model` | PROVED |
| row `obligation_lb_Cohen2008Label_label_guided_0` (uniform since 29 Dec 2026) | `lb_Cohen2008Label_label_guided_0_at_model` | PROVED |
| its earlier shape per instance | `lb_colours_false` | NEGATION PROVED (that shape only; the source's statement is `one_colour_impossible`) |
| row `obligation_lb_Bojko2022Dual_label_guided_1`: `Ω(n)` | `obligation_lb_Bojko2022Dual_label_guided_1_at_model`, `size_le_stopTime` | PROVED |
| open question: two colours | none | NOT STATED (open) |

**The robot.**  The labels are the distance to a root mod 3, so the robot sees which neighbours are
predecessors.  The parent of a node is the predecessor behind its lowest such port; the robot walks
the tree of the parents depth first and tests each edge as in `Check Edge` of the source.
Differences from the text of the source, all declared:

* the stop test at a node left by its last port (p. 116: "first checks whether `u` has a parent")
  scans the ports downwards from `d - 2` and, if it meets a predecessor, goes on with port `0`;
* after a test that has ended at the parent the robot goes on from there, and after a test that has
  ended at the child entered by its port `0` it goes on from the child; the source goes back first;
* a node of degree `0` stops the robot at once, and a root of degree `1` when its child is done.

The contract of the task announced 37 states; two of them turned out not to be needed.

**On the count of the source.**  The count on pp. 118-119 covers `Check Edge` and the tree edges.
It leaves out the way from the start to the root and the stop test.  The proof here counts both: a
node `v` other than the root with `c` ports to the next layer is charged at most `10 d - 6 - 2c`
moves (`Lay.chg_le`), and what is left pays for the way to the root layer by layer
(`Lay.credit_succ`).  If the stop test scans upwards from port `0`, a simulation of that robot (not
a Lean proof) makes 57946 moves on a graph with `m = 2600`, more than `20m`.  This is evidence
against that reading of the stop test, not against the theorem.

**One colour.**  State and entry port of a robot with one colour are eventually periodic on every
cube-connected cycle, and a large one is a trap (`Lower.trap_misses`).

**Sanity.**  Admitted instance `oneNode`; solver `cohenScheme`; failing algorithm `idleScheme`
(`idle_explores_iff`).
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

/-! ## The model -/

/-- The port back leads back. -/
theorem PortWorld.next_back (w : PortWorld) (v : Fin w.n) (p : Fin (w.deg v)) :
    w.next (w.next v p) (w.back v p) = v := w.ports.port_neighbour _ _ (w.next_adj v p).symm

/-- a robot with the entry port and a bounded palette that never recolours, and the designer's labelling,
which may depend on the graph and the ports but not on the start node -/
structure LabelScheme where
  /-- the robot -/
  robot : BoundedPortAgent true
  /-- it never changes a colour -/
  fixed : robot.1.NeverRecolours
  /-- the labelling -/
  label : (w : PortWorld) → robot.1.Colouring w
  /-- it does not depend on the start -/
  label_start : ∀ w x, label (w.withStart x) = label w

namespace LabelScheme

/-- the run of the robot on its own labelling -/
noncomputable def run (s : LabelScheme) (w : PortWorld) (t : ℕ) : s.robot.1.Conf w :=
  s.robot.1.run w (s.label w) t

/-- the robot has stopped at step `T` -/
def HaltsAt (s : LabelScheme) (w : PortWorld) (T : ℕ) : Prop := s.robot.1.Halted w (s.run w T)

/-- **The goal**: the robot stops, and by then every node has been visited. -/
def Explores (s : LabelScheme) (w : PortWorld) : Prop :=
  ∃ T, s.HaltsAt w T ∧ s.robot.1.CoveredBy w (s.label w) T

/-- **The time**: the number of steps before the stop. -/
noncomputable def stopTime (s : LabelScheme) (w : PortWorld) : ℕ := sInf {T | s.HaltsAt w T}

end LabelScheme

/-- **The model** of `exploration-recolourable/label-guided`. -/
noncomputable def model_label_guided : Model where
  assumptions := [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "finite"), ("ports", "inport"), ("recolouring", "fixed"), ("termination", "stop"), ("view", "own")]
  World := PortWorld
  Algo := LabelScheme
  goal s w := s.Explores w
  Solves s w := s.Explores w
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours s := s.robot.1.palette
  bits s _ := Nat.clog 2 s.robot.1.mem
  time s w := s.stopTime w
  timeBounded s w := ∃ T, s.HaltsAt w T
  diameter w := w.D

theorem model_label_guided_assumptions : model_label_guided.assumptions = Claims.exploration_recolourable.assumptions_label_guided := rfl

/-- the one-node graph -/
noncomputable def oneNode : PortWorld where
  n := 1
  G := ⊥
  dec := inferInstance
  conn := by
    have : Nonempty (Fin 1) := ⟨0⟩
    exact ⟨fun u v => by rw [Subsingleton.elim u v]⟩
  start := 0
  ports :=
    { neighbour := fun v _ => v
      injective := fun v i => absurd i.2 (by simp)
      adj := fun v i => absurd i.2 (by simp)
      surjective := fun v w h => absurd h (by simp) }

namespace LabelRobot

/-! ## The robot -/

/-- the seven scans of the ports of one node -/
inductive Scan
  /-- on the way to the root: the first predecessor, upwards from port `0` -/
  | F
  /-- the parent test at the child's own node: a lower predecessor, downwards -/
  | Db
  /-- the parent test made from the parent: a lower predecessor, downwards -/
  | Dc
  /-- upwards to the first predecessor, which is the parent -/
  | A
  /-- upwards back to the tested port, then return -/
  | R
  /-- upwards back to the tested port, then next port of the parent -/
  | C
  /-- the stop test: is there a predecessor, downwards from `d - 2` -/
  | RC
  deriving DecidableEq

/-- the 35 states -/
inductive Q
  /-- at a neighbour, carrying the colour of the scanned node -/
  | out (m : Scan) (c : Fin 3)
  /-- back from a neighbour that is not a predecessor -/
  | back (m : Scan)
  /-- at a neighbour whose edge is tested (`Check Edge`), carrying the colour of the node left -/
  | T (c : Fin 3)
  /-- arrival from the parent, or after a test: go on with the next port -/
  | N
  /-- arrival from a child: go on, with the stop test after the last port -/
  | U
  /-- the stop test found a predecessor -/
  | Z
  /-- the tested edge leads to a predecessor: is it the parent -/
  | P1
  deriving DecidableEq

/-- a number for each scan -/
def Scan.code : Scan → Fin 7
  | .F => 0 | .Db => 1 | .Dc => 2 | .A => 3 | .R => 4 | .C => 5 | .RC => 6

/-- the scan with a given number -/
def Scan.of (k : ℕ) : Scan :=
  if k = 0 then .F else if k = 1 then .Db else if k = 2 then .Dc else if k = 3 then .A
  else if k = 4 then .R else if k = 5 then .C else .RC

/-- the states as the numbers `0, …, 34` -/
def Q.code : Q → Fin 35
  | .out m c => ⟨3 * m.code.1 + c.1, by omega⟩
  | .back m => ⟨21 + m.code.1, by omega⟩
  | .T c => ⟨28 + c.1, by omega⟩
  | .N => 31
  | .U => 32
  | .Z => 33
  | .P1 => 34

/-- the state with a given number -/
def Q.of (k : Fin 35) : Q :=
  if k.1 < 21 then .out (Scan.of (k.1 / 3)) ⟨k.1 % 3, Nat.mod_lt _ (by omega)⟩
  else if k.1 < 28 then .back (Scan.of (k.1 - 21))
  else if h : k.1 < 31 then .T ⟨k.1 - 28, by omega⟩
  else if k.1 = 31 then .N else if k.1 = 32 then .U else if k.1 = 33 then .Z else .P1

theorem Q.of_code (q : Q) : Q.of q.code = q := by
  rcases q with ⟨m, c⟩ | m | c | _ | _ | _ | _
  · cases m <;> fin_cases c <;> rfl
  · cases m <;> rfl
  · fin_cases c <;> rfl
  all_goals rfl

/-- all 35 numbers are used -/
theorem Q.code_of (k : Fin 35) : (Q.of k).code = k := by
  fin_cases k <;> rfl

/-- arrival from a child through port `i` of a node of degree `d` and colour `a` -/
def up (d : ℕ) (a : Fin 3) (i : ℕ) : Option (Q × ℕ) :=
  if i + 1 = d then (if d = 1 then none else some (.out .RC a, d - 2)) else some (.T a, i + 1)

/-- a scan has met a predecessor of the scanned node -/
def hit (d : ℕ) (m : Scan) (a : Fin 3) (i : ℕ) : Option (Q × ℕ) :=
  match m with
  | .F => some (.out .F a, 0)
  | .Db => some (.back .R, i)
  | .Dc => some (.back .C, i)
  | .A => up d a i
  | .R => some (.N, i)
  | .C => some (.T a, (i + 1) % d)
  | .RC => some (.Z, i)

/-- back at the scanned node by port `i`, which does not lead to a predecessor -/
def miss (d : ℕ) (m : Scan) (a : Fin 3) (i : ℕ) : Option (Q × ℕ) :=
  match m with
  | .F => if i + 1 < d then some (.out .F a, i + 1) else some (.N, 0)
  | .Db => if i = 0 then some (.out .A a, 1) else some (.out .Db a, i - 1)
  | .Dc => if i = 0 then some (.out .R a, 1) else some (.out .Dc a, i - 1)
  | .A => some (.out .A a, i + 1)
  | .R => some (.out .R a, i + 1)
  | .C => some (.out .C a, i + 1)
  | .RC => if i = 0 then none else some (.out .RC a, i - 1)

/-- **The transition** at a node of degree `d` and colour `a` entered by port `i`: the new state and
the port, or `none` to stop.  A node of colour `a` is a predecessor of a neighbour of colour `c`
exactly when `a + 1 = c` (mod 3). -/
def tr (d : ℕ) (q : Q) (a : Fin 3) (i : ℕ) : Option (Q × ℕ) :=
  match q with
  | .N => some (.T a, (i + 1) % d)
  | .U => up d a i
  | .Z => some (.T a, 0)
  | .P1 => if i = 0 then some (.U, 0) else some (.out .Db a, i - 1)
  | .T c => if a = c then some (.N, i) else if a + 1 = c then some (.P1, i)
      else if i = 0 then some (.T a, 1 % d) else some (.out .Dc a, i - 1)
  | .out m c => if a + 1 = c then hit d m a i else some (.back m, i)
  | .back m => miss d m a i

/-! ## Layered port graphs -/

/-- a port-numbered graph with the distance `lv` to a root; ports are natural numbers -/
structure Lay (n : ℕ) where
  /-- the degree -/
  deg : Fin n → ℕ
  /-- the node behind a port -/
  nx : Fin n → ℕ → Fin n
  /-- the port at the other end -/
  bk : Fin n → ℕ → ℕ
  /-- the distance to the root -/
  lv : Fin n → ℕ
  /-- the root -/
  root : Fin n
  /-- the port at the other end exists -/
  bk_lt : ∀ {v p}, p < deg v → bk v p < deg (nx v p)
  /-- it leads back -/
  nx_bk : ∀ {v p}, p < deg v → nx (nx v p) (bk v p) = v
  /-- its other end is the first port -/
  bk_bk : ∀ {v p}, p < deg v → bk (nx v p) (bk v p) = p
  /-- two ports lead to two nodes -/
  nx_inj : ∀ {v p q}, p < deg v → q < deg v → nx v p = nx v q → p = q
  /-- no loops -/
  noloop : ∀ {v p}, p < deg v → nx v p ≠ v
  /-- the root has distance `0` -/
  lv_root : lv root = 0
  /-- only the root has distance `0` -/
  root_of : ∀ {v}, lv v = 0 → v = root
  /-- an edge changes the distance by at most one -/
  lv_le : ∀ {v p}, p < deg v → lv (nx v p) ≤ lv v + 1
  /-- every other node has a predecessor -/
  pred_ex : ∀ {v}, v ≠ root → ∃ p, p < deg v ∧ lv (nx v p) + 1 = lv v

/-- the number of consecutive non-members of `P` just below `n` -/
def G (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | n + 1 => if P n then 0 else G P n + 1

theorem G_spec (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∃ q, q < n ∧ P q ∧ (∀ p, q < p → p < n → ¬ P p) ∧ q + 1 + G P n = n) ∨
      ((∀ p < n, ¬ P p) ∧ G P n = n) := by
  induction n with
  | zero => exact Or.inr ⟨fun p hp => absurd hp (by omega), rfl⟩
  | succ n ih =>
    by_cases h : P n
    · exact Or.inl ⟨n, by omega, h, fun p h1 h2 => absurd h2 (by omega), by simp [G, h]⟩
    · rcases ih with ⟨q, h1, h2, h3, h4⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨q, by omega, h2, fun p hp hp' => ?_, by simp [G, h]; omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h5 | rfl
        · exact h3 p hp h5
        · exact h
      · refine Or.inr ⟨fun p hp' => ?_, by simp [G, h]; omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hp' with h5 | rfl
        · exact h1 p h5
        · exact h

theorem G_le (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : G P n ≤ n := by
  rcases G_spec P n with ⟨q, _, _, _, h⟩ | ⟨_, h⟩ <;> omega

/-- the gaps below the members and below `n` add up to the number of non-members -/
theorem G_sum (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    (∑ i ∈ Finset.range n, if P i then G P i else 0) + G P n =
      ∑ i ∈ Finset.range n, if P i then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    by_cases h : P n <;> simp [G, h] <;> omega

namespace Lay

variable {N : ℕ} (L : Lay N)

/-- the label: the distance to the root mod 3 -/
def col (v : Fin N) : Fin 3 := ⟨L.lv v % 3, Nat.mod_lt _ (by omega)⟩

/-- port `p` of `v` leads to a predecessor -/
abbrev pr (v : Fin N) (p : ℕ) : Prop := L.lv (L.nx v p) + 1 = L.lv v

/-- the parent port: the first port that leads to a predecessor -/
def pp (v : Fin N) : ℕ := if h : ∃ p, p < L.deg v ∧ L.pr v p then Nat.find h else 0

/-- port `j` of `u` leads to a child of `u` -/
abbrev child (u : Fin N) (j : ℕ) : Prop :=
  L.lv (L.nx u j) = L.lv u + 1 ∧ L.bk u j = L.pp (L.nx u j)

variable {L}

theorem lv_ge {v : Fin N} {p : ℕ} (h : p < L.deg v) : L.lv v ≤ L.lv (L.nx v p) + 1 := by
  have := L.lv_le (L.bk_lt h); rwa [L.nx_bk h] at this

theorem not_pr_root (p : ℕ) : ¬ L.pr L.root p := by
  unfold pr; rw [L.lv_root]; omega

theorem ne_root {v : Fin N} (h : 0 < L.lv v) : v ≠ L.root := by
  rintro rfl; rw [L.lv_root] at h; omega

theorem col_pr {v : Fin N} {p : ℕ} (h : p < L.deg v) :
    L.col (L.nx v p) + 1 = L.col v ↔ L.pr v p := by
  have h1 := L.lv_le h; have h2 := lv_ge h
  unfold col pr
  rw [Fin.ext_iff, Fin.val_add]
  simp only [Fin.val_one]
  change (L.lv (L.nx v p) % 3 + 1 % 3) % 3 = L.lv v % 3 ↔ _
  omega

theorem col_sib {v : Fin N} {p : ℕ} (h : p < L.deg v) :
    L.col (L.nx v p) = L.col v ↔ L.lv (L.nx v p) = L.lv v := by
  have h1 := L.lv_le h; have h2 := lv_ge h
  unfold col
  rw [Fin.ext_iff]
  simp only
  omega

theorem pp_spec {v : Fin N} (h : v ≠ L.root) : L.pp v < L.deg v ∧ L.pr v (L.pp v) := by
  have h' := L.pred_ex h
  unfold pp; rw [dite_eq_left h']; exact Nat.find_spec h'

theorem pp_min {v : Fin N} {p : ℕ} (hp : p < L.deg v) (h : L.pr v p) : L.pp v ≤ p := by
  have h' : ∃ p, p < L.deg v ∧ L.pr v p := ⟨p, hp, h⟩
  unfold pp; rw [dite_eq_left h']; exact Nat.find_min' h' ⟨hp, h⟩

theorem G_pp {v : Fin N} (h : v ≠ L.root) :
    (∀ p < L.pp v, ¬ L.pr v p) ∧ G (L.pr v) (L.pp v) = L.pp v := by
  have h1 := pp_spec h
  rcases G_spec (L.pr v) (L.pp v) with ⟨q, h2, h3, _⟩ | h2
  · have := pp_min (by omega) h3; omega
  · exact h2

/-! ## Runs -/

variable (L)

/-- where the robot is and what it does next -/
abbrev Dep (_ : Lay N) := Fin N × Option (Q × ℕ)

/-- the decision at `v` in state `q`, entered by port `i` -/
def dec (v : Fin N) (q : Q) (i : ℕ) : L.Dep := (v, tr (L.deg v) q (L.col v) i)

/-- one move -/
def nxt : L.Dep → L.Dep
  | (v, some (q, p)) => if p < L.deg v then L.dec (L.nx v p) q (L.bk v p) else (v, some (q, p))
  | (v, none) => (v, none)

/-- from `x` the robot reaches `y` in at most `B` moves and visits every node of `S` on the way -/
def Rn (x : L.Dep) (B : ℕ) (S : Fin N → Prop) (y : L.Dep) : Prop :=
  ∃ t ≤ B, L.nxt^[t] x = y ∧ ∀ v, S v → ∃ k ≤ t, (L.nxt^[k] x).1 = v

/-- `Rn` without a claim on the visits -/
abbrev R0 (x : L.Dep) (B : ℕ) (y : L.Dep) : Prop := L.Rn x B (fun _ => False) y

variable {L}

theorem Rn.mono {x y : L.Dep} {B B' : ℕ} {S S' : Fin N → Prop} (h : L.Rn x B S y)
    (hB : B ≤ B') (hS : ∀ v, S' v → S v) : L.Rn x B' S' y := by
  obtain ⟨t, h1, h2, h3⟩ := h
  exact ⟨t, h1.trans hB, h2, fun v hv => h3 v (hS v hv)⟩

theorem Rn.trans {x y z : L.Dep} {B B' : ℕ} {S S' : Fin N → Prop} (h : L.Rn x B S y)
    (h' : L.Rn y B' S' z) : L.Rn x (B + B') (fun v => S v ∨ S' v) z := by
  obtain ⟨t, h1, h2, h3⟩ := h
  obtain ⟨t', h1', h2', h3'⟩ := h'
  refine ⟨t' + t, by omega, by rw [Function.iterate_add_apply, h2, h2'], ?_⟩
  rintro v (hv | hv)
  · obtain ⟨k, hk, hkv⟩ := h3 v hv; exact ⟨k, by omega, hkv⟩
  · obtain ⟨k, hk, hkv⟩ := h3' v hv
    exact ⟨k + t, by omega, by rw [Function.iterate_add_apply, h2, hkv]⟩

theorem Rn.tl {x y z : L.Dep} {B B' : ℕ} {S : Fin N → Prop} (h : L.Rn x B S y)
    (h' : L.R0 y B' z) : L.Rn x (B + B') S z := (h.trans h').mono le_rfl fun _ => Or.inl

theorem Rn.hd {x y z : L.Dep} {B B' : ℕ} {S : Fin N → Prop} (h : L.R0 x B y)
    (h' : L.Rn y B' S z) : L.Rn x (B + B') S z := (h.trans h').mono le_rfl fun _ => Or.inr

theorem R0.refl (x : L.Dep) : L.R0 x 0 x := ⟨0, le_rfl, rfl, fun _ h => h.elim⟩

theorem Rn.here {x y : L.Dep} {B : ℕ} {S : Fin N → Prop} (h : L.Rn x B S y) :
    L.Rn x B (fun v => v = x.1 ∨ S v) y := by
  obtain ⟨t, h1, h2, h3⟩ := h
  refine ⟨t, h1, h2, ?_⟩
  rintro v (rfl | hv)
  · exact ⟨0, Nat.zero_le _, rfl⟩
  · exact h3 v hv

theorem step1 {v : Fin N} {p : ℕ} (hp : p < L.deg v) (q : Q) :
    L.R0 (v, some (q, p)) 1 (L.dec (L.nx v p) q (L.bk v p)) :=
  ⟨1, le_rfl, by simp [nxt, hp], fun _ h => h.elim⟩

/-- the move back over the same edge -/
theorem stepB {v : Fin N} {p : ℕ} (hp : p < L.deg v) (q : Q) :
    L.R0 (L.nx v p, some (q, L.bk v p)) 1 (L.dec v q p) := by
  have := step1 (L.bk_lt hp) q
  rwa [L.nx_bk hp, L.bk_bk hp] at this

/-- to a neighbour and back -/
theorem bounce {v : Fin N} {p : ℕ} (hp : p < L.deg v) {q q' : Q}
    (h : tr (L.deg (L.nx v p)) q (L.col (L.nx v p)) (L.bk v p) = some (q', L.bk v p)) :
    L.R0 (v, some (q, p)) 2 (L.dec v q' p) := by
  have h1 := step1 hp q
  unfold dec at h1; rw [h] at h1
  exact h1.tl (stepB hp q')

theorem missR {v : Fin N} {p : ℕ} (hp : p < L.deg v) (h : ¬ L.pr v p) (m : Scan) :
    L.R0 (v, some (.out m (L.col v), p)) 2 (v, miss (L.deg v) m (L.col v) p) :=
  bounce hp (q' := .back m) (by simp only [tr]; rw [ite_eq_right (mt (col_pr hp).1 h)])

theorem hitR {v : Fin N} {p : ℕ} (hp : p < L.deg v) (h : L.pr v p) (m : Scan) :
    L.R0 (v, some (.out m (L.col v), p)) 1
      (L.nx v p, hit (L.deg (L.nx v p)) m (L.col (L.nx v p)) (L.bk v p)) := by
  have := step1 hp (.out m (L.col v))
  unfold dec tr at this
  simp only [ite_eq_left ((col_pr hp).2 h)] at this
  exact this

theorem upScan {v : Fin N} {m : Scan}
    (hm : ∀ d a i, i + 1 < d → miss d m a i = some (.out m a, i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j < L.deg v) (h : ∀ p, i ≤ p → p < j → ¬ L.pr v p) :
    L.R0 (v, some (.out m (L.col v), i)) (2 * (j - i)) (v, some (.out m (L.col v), j)) := by
  induction j, hij using Nat.le_induction with
  | base => exact (R0.refl _).mono (Nat.zero_le _) fun _ => id
  | succ j hij ih =>
    have h1 := ih (by omega) fun p h1 h2 => h p h1 (by omega)
    have h2 := missR (show j < L.deg v by omega) (h j hij (by omega)) m
    rw [hm _ _ _ hj] at h2
    exact (h1.tl h2).mono (by omega) fun _ => id

theorem downScan {v : Fin N} {m : Scan}
    (hm : ∀ d a i, miss d m a (i + 1) = some (.out m a, i)) {i j : ℕ} (hij : j ≤ i)
    (hi : i < L.deg v) (h : ∀ p, j < p → p ≤ i → ¬ L.pr v p) :
    L.R0 (v, some (.out m (L.col v), i)) (2 * (i - j)) (v, some (.out m (L.col v), j)) := by
  induction i, hij using Nat.le_induction with
  | base => exact (R0.refl _).mono (Nat.zero_le _) fun _ => id
  | succ i hij ih =>
    have h1 := ih (by omega) fun p h1 h2 => h p h1 (by omega)
    have h2 := missR hi (h (i + 1) (by omega) le_rfl) m
    rw [hm] at h2
    exact (Rn.hd h2 h1).mono (by omega) fun _ => id

/-- a downward test that meets a lower predecessor, and the way back up -/
theorem probeSome {v : Fin N} {m m' : Scan}
    (hm : ∀ d a i, miss d m a (i + 1) = some (.out m a, i))
    (hh : ∀ d a i, hit d m a i = some (.back m', i))
    (hm' : ∀ d a i, i + 1 < d → miss d m' a i = some (.out m' a, i + 1))
    {j : ℕ} (hj : j < L.deg v) (h : ∃ p < j, L.pr v p) :
    L.R0 (v, some (.out m (L.col v), j - 1)) (4 * G (L.pr v) j + 2)
      (v, some (.out m' (L.col v), j)) := by
  rcases G_spec (L.pr v) j with ⟨q, h1, h2, h3, h4⟩ | ⟨h1, _⟩
  · have a1 := downScan (v := v) hm (show q ≤ j - 1 by omega) (by omega)
      fun p hp hp' => h3 p hp (by omega)
    have hq : q < L.deg v := by omega
    have a2 := bounce hq (q := .out m (L.col v)) (q' := .back m')
      (by simp only [tr]; rw [ite_eq_left ((col_pr hq).2 h2), hh])
    unfold dec tr at a2
    simp only at a2
    rw [hm' _ _ _ (by omega)] at a2
    have a3 := upScan (v := v) hm' (show q + 1 ≤ j by omega) hj fun p hp hp' => h3 p (by omega) hp'
    exact ((a1.tl a2).tl a3).mono (by omega) fun _ => id
  · obtain ⟨p, hp, hp'⟩ := h; exact absurd hp' (h1 p hp)

/-- a downward test that meets no predecessor, and the way back up -/
theorem probeNone {v : Fin N} {m m' : Scan}
    (hm : ∀ d a i, miss d m a (i + 1) = some (.out m a, i))
    (hh : ∀ d a, miss d m a 0 = some (.out m' a, 1))
    (hm' : ∀ d a i, i + 1 < d → miss d m' a i = some (.out m' a, i + 1))
    {j : ℕ} (hj : j < L.deg v) (hj0 : j ≠ 0) (h : ∀ p < j, ¬ L.pr v p) :
    L.R0 (v, some (.out m (L.col v), j - 1)) (4 * j - 2) (v, some (.out m' (L.col v), j)) := by
  have a1 := downScan (v := v) hm (Nat.zero_le (j - 1)) (by omega) fun p _ hp' => h p (by omega)
  have a2 := missR (show 0 < L.deg v by omega) (h 0 (by omega)) m
  rw [hh] at a2
  have a3 := upScan (v := v) hm' (show 1 ≤ j by omega) hj fun p _ hp' => h p hp'
  exact ((a1.tl a2).tl a3).mono (by omega) fun _ => id

/-! ## Costs -/

variable (L)

/-- moves for the test of the tree edge into `x` by its port `i`, made from the other end -/
def Td (x : Fin N) (i : ℕ) : ℕ := 4 * G (L.pr x) i + (if i = L.pp x then 1 else 4)

/-- moves for port `j` of `u`, without the tour of a child -/
def cst (u : Fin N) (j : ℕ) : ℕ :=
  if L.lv (L.nx u j) = L.lv u then 2
  else if L.pr u j then 4 * G (L.pr u) j + (if j = L.pp u then 3 else 6)
  else L.Td (L.nx u j) (L.bk u j)

/-- moves at `u`: all ports and the stop test -/
def loc (u : Fin N) : ℕ :=
  ∑ j ∈ Finset.range (L.deg u), L.cst u j + 2 * G (L.pr u) (L.deg u)

/-- the parent; the root is its own parent -/
def par (v : Fin N) : Fin N := if v = L.root then v else L.nx v (L.pp v)

open Classical in
/-- the subtree of `u` -/
noncomputable def Sub (u : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun v => ∃ k, L.par^[k] v = u

/-- the budget of the subtree of `u` -/
noncomputable def WT (u : Fin N) : ℕ := ∑ v ∈ L.Sub u, L.loc v

/-- the budget of port `j` of `u`, the tour of a child included -/
noncomputable def W (u : Fin N) (j : ℕ) : ℕ :=
  L.cst u j + if L.child u j then L.WT (L.nx u j) else 0

/-- the nodes visited through port `j` of `u` -/
def SV (u : Fin N) (j : ℕ) (v : Fin N) : Prop := L.child u j ∧ v ∈ L.Sub (L.nx u j)

variable {L}

theorem mem_Sub {u v : Fin N} : v ∈ L.Sub u ↔ ∃ k, L.par^[k] v = u := by simp [Sub]

theorem lv_par (v : Fin N) : L.lv (L.par v) = L.lv v - 1 := by
  unfold par
  split_ifs with h
  · rw [h, L.lv_root]
  · have := (pp_spec h).2; unfold pr at this; omega

theorem lv_iter (v : Fin N) (k : ℕ) : L.lv (L.par^[k] v) = L.lv v - k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', lv_par, ih]; omega

theorem Sub_root (v : Fin N) : v ∈ L.Sub L.root :=
  mem_Sub.2 ⟨L.lv v, L.root_of (by rw [lv_iter]; omega)⟩

theorem child_ne {u : Fin N} {j : ℕ} (h : L.child u j) : L.nx u j ≠ L.root :=
  ne_root (by have := h.1; omega)

theorem child_par {u : Fin N} {j : ℕ} (hj : j < L.deg u) (h : L.child u j) :
    L.par (L.nx u j) = u := by
  unfold par; rw [ite_eq_right (child_ne h), ← h.2, L.nx_bk hj]

/-- a node of the subtree is the root of it or below a child -/
theorem Sub_cases {u v : Fin N} (h : v ∈ L.Sub u) :
    v = u ∨ ∃ j < L.deg u, L.SV u j v := by
  obtain ⟨k, hk⟩ := mem_Sub.1 h
  induction k generalizing u with
  | zero => exact Or.inl hk
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hk
    set x := L.par^[k] v with hx
    by_cases hr : x = L.root
    · have : u = x := by rw [← hk, hr]; unfold par; rw [ite_eq_left rfl]
      rw [this]
      exact ih (mem_Sub.2 ⟨k, rfl⟩) rfl
    · right
      have h1 := pp_spec hr
      have hu : u = L.nx x (L.pp x) := by rw [← hk]; unfold par; rw [ite_eq_right hr]
      have h3 := L.nx_bk h1.1
      have h4 := L.bk_bk h1.1
      have h5 := L.bk_lt h1.1
      have h6 := h1.2
      unfold pr at h6
      rw [← hu] at h3 h4 h5 h6
      refine ⟨L.bk x (L.pp x), h5, ⟨?_, ?_⟩, ?_⟩
      · rw [h3]; omega
      · rw [h3, h4]
      · rw [h3]; exact mem_Sub.2 ⟨k, rfl⟩

/-- the budgets of the ports add up to at most the budget of the subtree -/
theorem WT_ge (u : Fin N) :
    ∑ j ∈ Finset.range (L.deg u), L.W u j + 2 * G (L.pr u) (L.deg u) ≤ L.WT u := by
  classical
  set ch := (Finset.range (L.deg u)).filter (L.child u)
  have hch : ∀ {j}, j ∈ ch → j < L.deg u ∧ L.child u j := fun h => by simpa [ch] using h
  have hlv : ∀ {j v}, j ∈ ch → v ∈ L.Sub (L.nx u j) →
      ∃ k, L.par^[k] v = L.nx u j ∧ L.lv v = L.lv u + 1 + k := by
    intro j v hj hv
    obtain ⟨k, hk⟩ := mem_Sub.1 hv
    have h1 := lv_iter (L := L) v k
    rw [hk, (hch hj).2.1] at h1
    exact ⟨k, hk, by omega⟩
  have hd : (ch : Set ℕ).PairwiseDisjoint fun j => L.Sub (L.nx u j) := by
    intro i hi j hj hij
    refine Finset.disjoint_left.2 fun v hv hv' => hij ?_
    obtain ⟨k, h1, h2⟩ := hlv hi hv
    obtain ⟨k', h1', h2'⟩ := hlv hj hv'
    have : k = k' := by omega
    subst this
    exact L.nx_inj (hch hi).1 (hch hj).1 (h1.symm.trans h1')
  have hu : u ∉ ch.biUnion fun j => L.Sub (L.nx u j) := by
    intro h
    obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 h
    obtain ⟨k, _, h2⟩ := hlv hj hv
    omega
  have hsub : insert u (ch.biUnion fun j => L.Sub (L.nx u j)) ⊆ L.Sub u := by
    intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact mem_Sub.2 ⟨0, rfl⟩
    · obtain ⟨j, hj, hv⟩ := Finset.mem_biUnion.1 hv
      obtain ⟨k, h1, _⟩ := hlv hj hv
      exact mem_Sub.2 ⟨k + 1, by
        rw [Function.iterate_succ_apply', h1, child_par (hch hj).1 (hch hj).2]⟩
  calc _ = L.loc u + ∑ j ∈ ch, L.WT (L.nx u j) := by
        unfold W loc
        rw [Finset.sum_add_distrib, Finset.sum_filter]; omega
    _ = ∑ v ∈ insert u (ch.biUnion fun j => L.Sub (L.nx u j)), L.loc v := by
        rw [Finset.sum_insert hu, Finset.sum_biUnion hd]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-! ## The tour of a subtree -/

variable (L)

/-- entered from its parent, the robot tours the subtree of `x` and goes back up -/
def Tour (x : Fin N) : Prop :=
  L.Rn (x, some (.T (L.col x), (L.pp x + 1) % L.deg x)) (L.WT x) (· ∈ L.Sub x)
    (L.nx x (L.pp x), up (L.deg (L.nx x (L.pp x))) (L.col (L.nx x (L.pp x))) (L.bk x (L.pp x)))

variable {L}

theorem childTour {u : Fin N} {j : ℕ} (hj : j < L.deg u) (h : L.child u j)
    (ht : L.Tour (L.nx u j)) :
    L.Rn (L.dec (L.nx u j) .N (L.bk u j)) (L.WT (L.nx u j)) (· ∈ L.Sub (L.nx u j))
      (u, up (L.deg u) (L.col u) j) := by
  unfold Tour at ht
  rw [← h.2, L.nx_bk hj, L.bk_bk hj] at ht
  exact ht

theorem rDb (d a i) : miss d .Db a (i + 1) = some (.out .Db a, i) := rfl
theorem rDc (d a i) : miss d .Dc a (i + 1) = some (.out .Dc a, i) := rfl
theorem rRC (d a i) : miss d .RC a (i + 1) = some (.out .RC a, i) := rfl

/-- one port that is not the parent port -/
theorem handle {u : Fin N} {j : ℕ} (hj : j < L.deg u) (hp : L.pr u j → j ≠ L.pp u)
    (IH : L.child u j → L.Tour (L.nx u j)) :
    L.Rn (u, some (.T (L.col u), j)) (L.W u j) (L.SV u j)
      (u, if L.child u j then up (L.deg u) (L.col u) j
        else some (.T (L.col u), (j + 1) % L.deg u)) := by
  by_cases hs : L.lv (L.nx u j) = L.lv u
  · have hc : ¬ L.child u j := fun h => by have := h.1; omega
    rw [ite_eq_right hc]
    have := bounce hj (q := .T (L.col u)) (q' := .N)
      (by simp only [tr]; rw [ite_eq_left ((col_sib hj).2 hs)])
    exact this.mono (by unfold W cst; rw [ite_eq_left hs, ite_eq_right hc]) fun v hv => hc hv.1
  have hs' := mt (col_sib hj).1 hs
  by_cases hpr : L.pr u j
  · have hc : ¬ L.child u j := fun h => by have := h.1; unfold pr at hpr; omega
    rw [ite_eq_right hc]
    have hlt : L.pp u < j := lt_of_le_of_ne (pp_min hj hpr) (hp hpr).symm
    have hr : u ≠ L.root := by rintro rfl; exact not_pr_root _ hpr
    have a1 := bounce hj (q := .T (L.col u)) (q' := .P1)
      (by simp only [tr]; rw [ite_eq_right hs', ite_eq_left ((col_pr hj).2 hpr)])
    unfold dec tr at a1
    simp only [ite_eq_right (show j ≠ 0 by omega)] at a1
    have a2 := probeSome (v := u) (m := .Db) (m' := .R) rDb (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) hj
      ⟨_, hlt, (pp_spec hr).2⟩
    have a3 := (hitR hj hpr .R).tl (stepB hj .N)
    refine ((a1.tl a2).tl a3).mono ?_ fun v hv => hc hv.1
    unfold W cst; rw [ite_eq_right hs, ite_eq_left hpr, ite_eq_right hc, ite_eq_right (hp hpr)]; omega
  · have h1 := L.lv_le hj
    have h2 := lv_ge hj
    have hl : L.lv (L.nx u j) = L.lv u + 1 := by unfold pr at hpr; omega
    have hx : L.nx u j ≠ L.root := ne_root (by omega)
    have hi := L.bk_lt hj
    have hpx : L.pr (L.nx u j) (L.bk u j) := by unfold pr; rw [L.nx_bk hj]; omega
    have a1 := step1 hj (.T (L.col u))
    unfold dec tr at a1
    simp only [ite_eq_right hs', ite_eq_right (mt (col_pr hj).1 hpr)] at a1
    have hW : L.cst u j = L.Td (L.nx u j) (L.bk u j) := by
      unfold cst; rw [ite_eq_right hs, ite_eq_right hpr]
    have back := hitR hi hpx
    rw [L.nx_bk hj, L.bk_bk hj] at back
    by_cases hc : L.child u j
    · rw [ite_eq_left hc]
      have ht := childTour hj hc (IH hc)
      have a2 : L.R0 (u, some (.T (L.col u), j)) (L.cst u j) (L.dec (L.nx u j) .N (L.bk u j)) := by
        have hG := G_pp hx
        rw [← hc.2] at hG
        rw [hW]; unfold Td; rw [ite_eq_left hc.2, hG.2]
        by_cases h0 : L.bk u j = 0
        · rw [ite_eq_left h0] at a1
          unfold dec tr; simp only
          rw [h0]
          exact a1.mono (by omega) fun _ => id
        · rw [ite_eq_right h0] at a1
          have b1 := probeNone (m := .Dc) (m' := .R) rDc (fun _ _ => rfl) (fun _ _ _ _ => rfl)
            hi h0 hG.1
          have b2 := (back .R).tl (step1 hj .N)
          exact ((a1.tl b1).tl b2).mono (by omega) fun _ => id
      refine (Rn.hd a2 ht).mono ?_ fun v hv => hv.2
      unfold W; rw [ite_eq_left hc]
    · rw [ite_eq_right hc]
      have hne : L.bk u j ≠ L.pp (L.nx u j) := fun h => hc ⟨hl, h⟩
      have hlt : L.pp (L.nx u j) < L.bk u j := lt_of_le_of_ne (pp_min hi hpx) hne.symm
      rw [ite_eq_right (show L.bk u j ≠ 0 by omega)] at a1
      have b1 := probeSome (m := .Dc) (m' := .C) rDc (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
        hi ⟨_, hlt, (pp_spec hx).2⟩
      refine ((a1.tl b1).tl (back .C)).mono ?_ fun v hv => hc hv.1
      unfold W; rw [ite_eq_right hc, hW]; unfold Td; rw [ite_eq_right hne]; omega

/-- the parent port -/
theorem toPar {u : Fin N} (hu : u ≠ L.root) :
    L.R0 (u, some (.T (L.col u), L.pp u)) (L.W u (L.pp u))
      (L.nx u (L.pp u), up (L.deg (L.nx u (L.pp u))) (L.col (L.nx u (L.pp u)))
        (L.bk u (L.pp u))) := by
  obtain ⟨hj, hpr⟩ := pp_spec hu
  obtain ⟨hG, hG'⟩ := G_pp hu
  have hs : ¬ L.lv (L.nx u (L.pp u)) = L.lv u := by unfold pr at hpr; omega
  have hW : 4 * L.pp u + 3 ≤ L.W u (L.pp u) := by
    unfold W cst; rw [ite_eq_right hs, ite_eq_left hpr, ite_eq_left rfl, hG']; omega
  have a1 := bounce hj (q := .T (L.col u)) (q' := .P1)
    (by simp only [tr]; rw [ite_eq_right (mt (col_sib hj).1 hs), ite_eq_left ((col_pr hj).2 hpr)])
  unfold dec tr at a1
  simp only at a1
  by_cases h0 : L.pp u = 0
  · rw [ite_eq_left h0] at a1
    have a2 := step1 hj .U
    rw [show (some (Q.U, 0) : Option (Q × ℕ)) = some (.U, L.pp u) by rw [h0]] at a1
    exact (a1.tl a2).mono (by omega) fun _ => id
  · rw [ite_eq_right h0] at a1
    have a2 := probeNone (m := .Db) (m' := .A) rDb (fun _ _ => rfl) (fun _ _ _ _ => rfl) hj h0 hG
    exact ((a1.tl a2).tl (hitR hj hpr .A)).mono (by omega) fun _ => id

theorem not_child_of_pr {u : Fin N} {j : ℕ} (h : L.pr u j) : ¬ L.child u j := fun h' => by
  have := h'.1; unfold pr at h; omega

/-- consecutive ports, none of them the parent port -/
theorem seg {u : Fin N} {i j : ℕ} (hij : i ≤ j) (hj : j < L.deg u)
    (hp : ∀ p, i ≤ p → p < j → L.pr u p → p ≠ L.pp u)
    (IH : ∀ p < L.deg u, L.child u p → L.Tour (L.nx u p)) :
    L.Rn (u, some (.T (L.col u), i)) (∑ p ∈ Finset.Ico i j, L.W u p)
      (fun v => ∃ p, i ≤ p ∧ p < j ∧ L.SV u p v) (u, some (.T (L.col u), j)) := by
  induction j, hij using Nat.le_induction with
  | base => exact (R0.refl _).mono (Nat.zero_le _) fun _ ⟨p, h1, h2, _⟩ => absurd h2 (by omega)
  | succ j hij ih =>
    have h1 := ih (by omega) fun p h1 h2 => hp p h1 (by omega)
    have h2 := handle (show j < L.deg u by omega) (hp j hij (by omega)) (IH j (by omega))
    have h3 : (if L.child u j then up (L.deg u) (L.col u) j
        else some (.T (L.col u), (j + 1) % L.deg u)) = some (.T (L.col u), j + 1) := by
      unfold up; rw [ite_eq_right (show j + 1 ≠ L.deg u by omega), Nat.mod_eq_of_lt hj, ite_self]
    rw [h3] at h2
    refine (h1.trans h2).mono (by rw [Finset.sum_Ico_succ_top hij]) ?_
    rintro v ⟨p, h4, h5, h6⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h7 | rfl
    · exact Or.inl ⟨p, h4, h7, h6⟩
    · exact Or.inr h6

/-- the last port of a node with a parent, and the stop test -/
theorem lastPort {u : Fin N} (hu : u ≠ L.root) {j : ℕ} (hj : j + 1 = L.deg u) (hp : L.pp u < j)
    (IH : L.child u j → L.Tour (L.nx u j)) :
    L.Rn (u, some (.T (L.col u), j)) (L.W u j + 2 * G (L.pr u) (L.deg u)) (L.SV u j)
      (u, some (.T (L.col u), 0)) := by
  have h1 := handle (show j < L.deg u by omega) (fun _ => by omega) IH
  by_cases hc : L.child u j
  · rw [ite_eq_left hc] at h1
    unfold up at h1
    rw [ite_eq_left hj, ite_eq_right (by omega)] at h1
    rcases G_spec (L.pr u) (L.deg u) with ⟨q, h2, h3, h4, h5⟩ | ⟨h2, _⟩
    · have hq : q ≠ j := by rintro rfl; exact not_child_of_pr h3 hc
      have a1 := downScan (v := u) rRC (show q ≤ L.deg u - 2 by omega) (by omega)
        fun p hp hp' => h4 p hp (by omega)
      have a2 := bounce h2 (q := .out .RC (L.col u)) (q' := .Z)
        (by simp only [tr]; rw [ite_eq_left ((col_pr h2).2 h3)]; rfl)
      exact (h1.tl (a1.tl a2)).mono (by omega) fun _ => id
    · exact absurd (pp_spec hu).2 (h2 _ (by omega))
  · rw [ite_eq_right hc, hj, Nat.mod_self] at h1
    exact h1.mono (by omega) fun _ => id

theorem tour_step {u : Fin N} (hu : u ≠ L.root)
    (IH : ∀ p < L.deg u, L.child u p → L.Tour (L.nx u p)) : L.Tour u := by
  obtain ⟨hj, hpr⟩ := pp_spec hu
  have hle := WT_ge (L := L) u
  have hnc := not_child_of_pr hpr
  have s2 := (seg (u := u) (Nat.zero_le _) hj (fun p _ h _ => by omega) IH).tl (toPar hu)
  have e2 : ∑ p ∈ Finset.Ico 0 (L.pp u), L.W u p + L.W u (L.pp u) =
      ∑ p ∈ Finset.Ico 0 (L.pp u + 1), L.W u p := (Finset.sum_Ico_succ_top (Nat.zero_le _) _).symm
  rw [e2] at s2
  rw [← Nat.Ico_zero_eq_range] at hle
  unfold Tour
  rcases Nat.lt_or_ge (L.pp u + 1) (L.deg u) with h | h
  · rw [Nat.mod_eq_of_lt h]
    obtain ⟨j, hjd⟩ : ∃ j, j + 1 = L.deg u := ⟨L.deg u - 1, by omega⟩
    have s0 := seg (u := u) (show L.pp u + 1 ≤ j by omega) (by omega)
      (fun p h _ _ => by omega) IH
    have s1 := lastPort hu hjd (by omega) (IH j (by omega))
    have e0 : ∑ p ∈ Finset.Ico (L.pp u + 1) j, L.W u p + L.W u j =
        ∑ p ∈ Finset.Ico (L.pp u + 1) (L.deg u), L.W u p := by
      rw [← hjd]; exact (Finset.sum_Ico_succ_top (by omega) _).symm
    have e3 := Finset.sum_Ico_consecutive (L.W u) (Nat.zero_le (L.pp u + 1)) h.le
    refine ((s0.trans s1).trans s2).here.mono (by omega) fun v hv => ?_
    rcases Sub_cases hv with rfl | ⟨p, hp, hv⟩
    · exact Or.inl rfl
    · right
      have : p ≠ L.pp u := by rintro rfl; exact hnc hv.1
      rcases Nat.lt_or_ge p (L.pp u) with h1 | h1
      · exact Or.inr ⟨p, Nat.zero_le _, h1, hv⟩
      · rcases Nat.lt_or_ge p j with h2 | h2
        · exact Or.inl (Or.inl ⟨p, by omega, h2, hv⟩)
        · obtain rfl : p = j := by omega
          exact Or.inl (Or.inr hv)
  · have hd : L.pp u + 1 = L.deg u := by omega
    rw [hd, Nat.mod_self]
    rw [hd] at s2
    refine s2.here.mono (by omega) fun v hv => ?_
    rcases Sub_cases hv with rfl | ⟨p, hp, hv⟩
    · exact Or.inl rfl
    · have : p ≠ L.pp u := by rintro rfl; exact hnc hv.1
      exact Or.inr ⟨p, Nat.zero_le _, by omega, hv⟩

/-- **The tour**, by induction from the deepest layer -/
theorem tour {u : Fin N} (hu : u ≠ L.root) : L.Tour u := by
  have key : ∀ k, ∀ u, u ≠ L.root → (Finset.univ.sup L.lv) < L.lv u + k → L.Tour u := by
    intro k
    induction k with
    | zero =>
      intro u _ h
      have := Finset.le_sup (f := L.lv) (Finset.mem_univ u); omega
    | succ k ih =>
      intro u hu h
      exact tour_step hu fun p _ hc => ih _ (child_ne hc) (by have := hc.1; omega)
  exact key (Finset.univ.sup L.lv + 1) u hu (by omega)

theorem root_child {j : ℕ} (hj : j < L.deg L.root) : L.child L.root j := by
  have h1 := L.lv_le hj
  have h0 := L.lv_root
  have hl : L.lv (L.nx L.root j) = 1 := by
    rcases Nat.eq_zero_or_pos (L.lv (L.nx L.root j)) with h | h
    · exact absurd (L.root_of h) (L.noloop hj)
    · omega
  refine ⟨by omega, ?_⟩
  have h2 := pp_spec (ne_root (L := L) (v := L.nx L.root j) (by omega))
  apply L.nx_inj (L.bk_lt hj) h2.1
  rw [L.nx_bk hj]
  exact (L.root_of (by have := h2.2; unfold pr at this; omega)).symm

/-- **The tour of the whole graph** from the root, and the stop -/
theorem rootTour (hd : 0 < L.deg L.root) :
    L.Rn (L.root, some (.N, 0)) (L.WT L.root) (fun _ => True) (L.root, none) := by
  have hle := WT_ge (L := L) L.root
  have hG : G (L.pr L.root) (L.deg L.root) = L.deg L.root := by
    rcases G_spec (L.pr L.root) (L.deg L.root) with ⟨q, _, h, _⟩ | h
    · exact absurd h (not_pr_root _)
    · exact h.2
  have IH : ∀ p < L.deg L.root, L.child L.root p → L.Tour (L.nx L.root p) :=
    fun p _ hc => tour (child_ne hc)
  have c0 := root_child hd
  have s0 := Rn.hd (step1 hd .N) (childTour hd c0 (IH 0 hd c0))
  have w0 : 1 + L.WT (L.nx L.root 0) ≤ L.W L.root 0 := by
    unfold W cst
    rw [ite_eq_left c0, ite_eq_right (by have := c0.1; omega), ite_eq_right (not_pr_root _)]
    unfold Td; rw [ite_eq_left c0.2]; omega
  rw [← Nat.Ico_zero_eq_range] at hle
  have e0 := Finset.sum_Ico_consecutive (L.W L.root) (Nat.zero_le 1) hd
  rw [Finset.sum_Ico_succ_top (Nat.zero_le 0), Finset.Ico_self, Finset.sum_empty] at e0
  obtain ⟨j, hjd⟩ : ∃ j, j + 1 = L.deg L.root := ⟨L.deg L.root - 1, by omega⟩
  unfold up at s0
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [ite_eq_left hjd, ite_eq_left hjd.symm] at s0
    refine s0.here.mono (by omega) fun v _ => ?_
    rcases Sub_cases (Sub_root (L := L) v) with rfl | ⟨p, hp, hv⟩
    · exact Or.inl rfl
    · obtain rfl : p = 0 := by omega
      exact Or.inr hv.2
  · rw [ite_eq_right (by omega)] at s0
    have s1 := seg (u := L.root) (show 1 ≤ j from hj) (by omega) (fun p _ _ h => absurd h (not_pr_root _)) IH
    have cj := root_child (show j < L.deg L.root by omega)
    have s2 := handle (show j < L.deg L.root by omega) (fun h => absurd h (not_pr_root _))
      (IH j (by omega))
    rw [ite_eq_left cj] at s2
    unfold up at s2
    rw [ite_eq_left hjd, ite_eq_right (by omega)] at s2
    have s3 := downScan (v := L.root) rRC (Nat.zero_le (L.deg L.root - 2)) (by omega)
      fun p _ _ => not_pr_root _
    have s4 := missR hd (not_pr_root _) .RC
    have e1 : ∑ p ∈ Finset.Ico 1 j, L.W L.root p + L.W L.root j =
        ∑ p ∈ Finset.Ico 1 (L.deg L.root), L.W L.root p := by
      rw [← hjd]; exact (Finset.sum_Ico_succ_top hj _).symm
    refine (((s0.trans s1).trans s2).tl (s3.tl s4)).here.mono (by omega) fun v _ => ?_
    rcases Sub_cases (Sub_root (L := L) v) with rfl | ⟨p, hp, hv⟩
    · exact Or.inl rfl
    · right
      rcases Nat.eq_zero_or_pos p with rfl | h1
      · exact Or.inl (Or.inl hv.2)
      · rcases Nat.lt_or_ge p j with h2 | h2
        · exact Or.inl (Or.inr ⟨p, h1, h2, hv⟩)
        · obtain rfl : p = j := by omega
          exact Or.inr hv

/-! ## The way to the root and the count -/

variable (L)

/-- the number of ports to the next layer -/
def sc (u : Fin N) : ℕ :=
  ∑ j ∈ Finset.range (L.deg u), if L.lv (L.nx u j) = L.lv u + 1 then 1 else 0

/-- the credit of the layers up to `l` for the way to the root -/
def credit (l : ℕ) : ℕ :=
  ∑ u, if u ≠ L.root ∧ L.lv u ≤ l then 2 * L.sc u + 6 else 0

variable {L}

theorem pp_le {v : Fin N} (hv : v ≠ L.root) :
    L.pp v ≤ L.sc v + (Finset.univ.filter fun u => L.lv u = L.lv v).card := by
  have h1 := pp_spec hv
  have h2 := (G_pp hv).1
  have hs : ((Finset.range (L.deg v)).filter fun j => L.lv (L.nx v j) = L.lv v).card ≤
      (Finset.univ.filter fun u => L.lv u = L.lv v).card := by
    refine Finset.card_le_card_of_injOn (L.nx v) (fun j hj => ?_) fun i hi j hj h => ?_
    · simpa using (Finset.mem_filter.1 hj).2
    · exact L.nx_inj (by simpa using (Finset.mem_filter.1 hi).1)
        (by simpa using (Finset.mem_filter.1 hj).1) h
  refine le_trans ?_ (Nat.add_le_add_left hs _)
  unfold sc
  rw [Finset.card_filter, ← Finset.sum_add_distrib]
  calc L.pp v = ∑ _j ∈ Finset.range (L.pp v), 1 := by simp
    _ ≤ ∑ j ∈ Finset.range (L.pp v), ((if L.lv (L.nx v j) = L.lv v + 1 then 1 else 0) +
        if L.lv (L.nx v j) = L.lv v then 1 else 0) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := Finset.mem_range.1 hj
        have h3 := h2 j hj'
        have h4 := L.lv_le (show j < L.deg v by omega)
        have h5 := lv_ge (show j < L.deg v by omega)
        unfold pr at h3
        split_ifs <;> omega
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono h1.1.le)

theorem credit_succ {v : Fin N} (hv : v ≠ L.root) :
    L.credit (L.lv v - 1) + (2 * L.pp v + 1) ≤ L.credit (L.lv v) := by
  have h0 : 0 < L.lv v := Nat.pos_of_ne_zero fun h => hv (L.root_of h)
  have h1 := pp_le hv
  set S := Finset.univ.filter fun u => L.lv u = L.lv v
  have hS : v ∈ S := by simp [S]
  have h2 : 2 * L.sc v + 6 * S.card ≤ ∑ u ∈ S, (2 * L.sc u + 6) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have := Finset.single_le_sum (f := fun u => 2 * L.sc u) (fun _ _ => Nat.zero_le _) hS
    omega
  have h3 : 0 < S.card := Finset.card_pos.2 ⟨v, hS⟩
  have h4 : L.credit (L.lv v) = L.credit (L.lv v - 1) + ∑ u ∈ S, (2 * L.sc u + 6) := by
    unfold credit
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = L.root
    · subst hu; have := L.lv_root; simp; omega
    · simp only [ne_eq, hu, not_false_eq_true, true_and]
      split_ifs <;> omega
  omega

/-- **The way to the root** -/
theorem toRoot (hd : 0 < L.deg L.root) : ∀ l, ∀ v : Fin N, L.lv v = l →
    L.R0 (v, some (.out .F (L.col v), 0)) (L.credit l + 2 * L.deg L.root) (L.root, some (.N, 0)) := by
  have hF : ∀ d a i, i + 1 < d → miss d .F a i = some (.out .F a, i + 1) := fun d a i h => ite_eq_left h
  intro l
  induction l with
  | zero =>
    intro v hv
    obtain rfl := L.root_of hv
    have a1 := upScan (v := L.root) hF (Nat.zero_le (L.deg L.root - 1)) (by omega)
      fun p _ _ => not_pr_root _
    have a2 := missR (show L.deg L.root - 1 < L.deg L.root by omega) (not_pr_root _) .F
    rw [show miss (L.deg L.root) .F (L.col L.root) (L.deg L.root - 1) = some (.N, 0) from
      ite_eq_right (by omega)] at a2
    exact (a1.tl a2).mono (by omega) fun _ => id
  | succ l ih =>
    intro v hv
    have hr : v ≠ L.root := ne_root (by omega)
    obtain ⟨h1, h2⟩ := pp_spec hr
    have a1 := upScan (v := v) hF (Nat.zero_le _) h1 fun p _ hp => (G_pp hr).1 p hp
    have a2 := hitR h1 h2 .F
    have a3 := ih _ (show L.lv (L.nx v (L.pp v)) = l by unfold pr at h2; omega)
    have := credit_succ hr
    rw [hv, Nat.add_sub_cancel] at this
    exact ((a1.tl a2).tl a3).mono (by omega) fun _ => id

/-- a sum over all pairs (node, port) read from the other end of the edges -/
theorem sum_flip (f : Fin N → ℕ → ℕ) :
    ∑ v, ∑ j ∈ Finset.range (L.deg v), f (L.nx v j) (L.bk v j) =
      ∑ v, ∑ j ∈ Finset.range (L.deg v), f v j := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨L.nx x.1 x.2, L.bk x.1 x.2⟩)
    (fun x => ⟨L.nx x.1 x.2, L.bk x.1 x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨v, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h ⊢
    exact L.bk_lt h
  · rintro ⟨v, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h ⊢
    exact L.bk_lt h
  · rintro ⟨v, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h
    simp only [L.nx_bk h, L.bk_bk h]
  · rintro ⟨v, j⟩ h; simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_range, true_and] at h
    simp only [L.nx_bk h, L.bk_bk h]
  · rintro ⟨v, j⟩ _; rfl

variable (L)

/-- the moves charged to `v` by its port `j`: its own test, and the test of the edge from above -/
def chg (v : Fin N) (j : ℕ) : ℕ :=
  (if L.lv (L.nx v j) = L.lv v then 2 else 0) +
    if L.pr v j then 8 * G (L.pr v) j + (if j = L.pp v then 4 else 10) else 0

variable {L}

theorem sum_loc : ∑ v, L.loc v =
    ∑ v, (∑ j ∈ Finset.range (L.deg v), L.chg v j + 2 * G (L.pr v) (L.deg v)) := by
  have h := sum_flip (L := L) fun x i => if L.pr x i then L.Td x i else 0
  have h1 : ∑ v, L.loc v = ∑ v, ((∑ j ∈ Finset.range (L.deg v),
      ((if L.lv (L.nx v j) = L.lv v then 2 else 0) +
        if L.pr v j then 4 * G (L.pr v) j + (if j = L.pp v then 3 else 6) else 0)) +
      2 * G (L.pr v) (L.deg v)) + ∑ v, ∑ j ∈ Finset.range (L.deg v),
        if L.pr (L.nx v j) (L.bk v j) then L.Td (L.nx v j) (L.bk v j) else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold loc
    rw [Nat.add_right_comm, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    have h1 := L.lv_le hj
    have h2 := lv_ge hj
    unfold cst pr
    rw [L.nx_bk hj]
    by_cases a : L.lv (L.nx v j) = L.lv v
    · have b : ¬ L.lv (L.nx v j) + 1 = L.lv v := by omega
      have c : ¬ L.lv v + 1 = L.lv (L.nx v j) := by omega
      simp only [ite_eq_left a, ite_eq_right b, ite_eq_right c]
    · by_cases b : L.lv (L.nx v j) + 1 = L.lv v
      · have c : ¬ L.lv v + 1 = L.lv (L.nx v j) := by omega
        simp only [ite_eq_right a, ite_eq_left b, ite_eq_right c]; omega
      · have c : L.lv v + 1 = L.lv (L.nx v j) := by omega
        simp only [ite_eq_right a, ite_eq_right b, ite_eq_left c]; omega
  rw [h1, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Nat.add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold chg Td
  split_ifs <;> omega

/-- **The charge of a node** other than the root is at most `10 d - 6 - 2 c`. -/
theorem chg_le {v : Fin N} (hv : v ≠ L.root) :
    ∑ j ∈ Finset.range (L.deg v), L.chg v j + 2 * G (L.pr v) (L.deg v) + (2 * L.sc v + 6) ≤
      10 * L.deg v := by
  have hG := G_sum (L.pr v) (L.deg v)
  have h1 : ∑ j ∈ Finset.range (L.deg v), L.chg v j + 6 = ∑ j ∈ Finset.range (L.deg v),
      ((if L.lv (L.nx v j) = L.lv v then 2 else 0) + (if L.pr v j then 10 else 0)) +
      8 * ∑ j ∈ Finset.range (L.deg v), (if L.pr v j then G (L.pr v) j else 0) := by
    have h2 : (6 : ℕ) = ∑ j ∈ Finset.range (L.deg v), if j = L.pp v then 6 else 0 := by
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.2 (pp_spec hv).1)]
    conv_lhs => rw [h2]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold chg
    by_cases a : j = L.pp v
    · have := (pp_spec hv).2
      rw [← a] at this
      rw [ite_eq_left this, ite_eq_left this, ite_eq_left this, ite_eq_left a, ite_eq_left a]; omega
    · rw [ite_eq_right a, ite_eq_right a]; split_ifs <;> omega
  have h3 : ∑ j ∈ Finset.range (L.deg v),
      ((if L.lv (L.nx v j) = L.lv v then 2 else 0) + (if L.pr v j then 10 else 0)) +
      8 * (∑ j ∈ Finset.range (L.deg v), if L.pr v j then 0 else 1) + 2 * L.sc v ≤
        10 * L.deg v := by
    unfold sc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _j ∈ Finset.range (L.deg v), 10 := by
          refine Finset.sum_le_sum fun j _ => ?_
          unfold pr
          split_ifs <;> omega
      _ = _ := by simp [mul_comm]
  omega

theorem credit_le (l : ℕ) : L.credit l ≤ ∑ u, if u ≠ L.root then 2 * L.sc u + 6 else 0 := by
  refine Finset.sum_le_sum fun u _ => ?_
  by_cases h : u = L.root <;> simp [h]
  split_ifs <;> omega

/-- **The count**: the way to the root and the tour together. -/
theorem total (l : ℕ) :
    L.credit l + 2 * L.deg L.root + L.WT L.root ≤ 10 * ∑ v, L.deg v := by
  have h1 : L.WT L.root ≤ ∑ v, L.loc v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_loc] at h1
  have h2 := credit_le (L := L) l
  have h3 : 2 * L.deg L.root = ∑ u, if u = L.root then 2 * L.deg u else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have h4 : (∑ u, if u ≠ L.root then 2 * L.sc u + 6 else 0) +
      (∑ u, if u = L.root then 2 * L.deg u else 0) +
      ∑ v, (∑ j ∈ Finset.range (L.deg v), L.chg v j + 2 * G (L.pr v) (L.deg v)) ≤
        10 * ∑ v, L.deg v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : v = L.root
    · rw [ite_eq_right (not_not.2 hv), ite_eq_left hv]
      have h5 : ∑ j ∈ Finset.range (L.deg v), L.chg v j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        subst hv
        have := (root_child (Finset.mem_range.1 hj)).1
        unfold chg; rw [ite_eq_right (by omega), ite_eq_right (not_pr_root _)]; rfl
      have := G_le (L.pr v) (L.deg v)
      omega
    · rw [ite_eq_left hv, ite_eq_right hv]
      have := chg_le hv
      omega
  omega

/-- **From every start the robot visits every node and stops, within `10 ∑ deg` moves.** -/
theorem explore (hd : 0 < L.deg L.root) (x : Fin N) :
    L.Rn (x, some (.out .F (L.col x), 0)) (10 * ∑ v, L.deg v) (fun _ => True) (L.root, none) :=
  (Rn.hd (toRoot hd _ x rfl) (rootTour hd)).mono (total _) fun _ => id

end Lay

end LabelRobot

/-! ## The robot as a `PortAgent` -/

namespace LabelRobot

/-- what the robot wants to do: at the start it begins the way to the root -/
def want (d : ℕ) (q : Fin 35) (s : Fin 3) : Option (Fin d) → Option (Q × ℕ)
  | none => if 0 < d then some (.out .F s, 0) else none
  | some i => tr d (Q.of q) s i.1

/-- the wish as a decision; a port that does not exist is read as a stop -/
def conv (d : ℕ) (q : Fin 35) (s : Fin 3) : Option (Q × ℕ) → Fin 35 × Fin 3 × Option (Fin d)
  | some (q', p) => if h : p < d then (q'.code, s, some ⟨p, h⟩) else (q, s, none)
  | none => (q, s, none)

/-- **The robot**: 35 states, 3 colours, reads the entry port. -/
def agent : PortAgent true where
  mem := 35
  init := Q.N.code
  states := fun _ => 3
  states_pos := fun _ => by omega
  step := fun d q s e => conv d q s (want d q s e)

theorem conv_col (d q s o) : (conv d q s o).2.1 = s := by
  rcases o with _ | ⟨q', p⟩
  · rfl
  · unfold conv; dsimp only; split_ifs <;> rfl

theorem agent_fixed : agent.NeverRecolours := fun _ _ _ _ => conv_col _ _ _ _

theorem agent_palette : agent.palette = 3 := by
  unfold PortAgent.palette
  rw [show agent.states = fun _ => 3 from rfl, Set.range_const, csSup_singleton]

/-- the root: the node with number `0` -/
def rootOf (w : PortWorld) : Fin w.n := ⟨0, w.start.pos⟩

open Classical in
/-- the node behind port `p`, a natural number -/
noncomputable def nxN (w : PortWorld) (v : Fin w.n) (p : ℕ) : Fin w.n :=
  if h : p < w.deg v then w.next v ⟨p, h⟩ else v

open Classical in
/-- the port at the other end, a natural number -/
noncomputable def bkN (w : PortWorld) (v : Fin w.n) (p : ℕ) : ℕ :=
  if h : p < w.deg v then (w.back v ⟨p, h⟩).1 else 0

theorem nxN_of {w : PortWorld} {v : Fin w.n} {p : ℕ} (h : p < w.deg v) :
    nxN w v p = w.next v ⟨p, h⟩ := dite_eq_left h

theorem bkN_of {w : PortWorld} {v : Fin w.n} {p : ℕ} (h : p < w.deg v) :
    bkN w v p = (w.back v ⟨p, h⟩).1 := dite_eq_left h

/-- the port graph of an instance with the distance to its root -/
noncomputable def lay (w : PortWorld) : Lay w.n where
  deg := w.deg
  nx := nxN w
  bk := bkN w
  lv v := w.G.dist (rootOf w) v
  root := rootOf w
  bk_lt := by
    intro v p h
    rw [nxN_of h, bkN_of h]; exact (w.back v ⟨p, h⟩).2
  nx_bk := by
    intro v p h
    rw [nxN_of h, bkN_of h, nxN_of (w.back v ⟨p, h⟩).2]
    exact w.next_back v ⟨p, h⟩
  bk_bk := by
    intro v p h
    rw [nxN_of h, bkN_of h, bkN_of (w.back v ⟨p, h⟩).2]
    exact w.port_eq (w.next_back v ⟨p, h⟩) (w.next_back (w.next v ⟨p, h⟩) (w.back v ⟨p, h⟩))
  nx_inj := by
    intro v p q hp hq h
    rw [nxN_of hp, nxN_of hq] at h
    exact w.port_eq rfl h
  noloop := by
    intro v p h
    rw [nxN_of h]; exact (w.next_adj v ⟨p, h⟩).ne'
  lv_root := SimpleGraph.dist_self
  root_of := by
    intro v h
    exact ((w.conn.dist_eq_zero_iff).1 h).symm
  lv_le := by
    intro v p h
    rw [nxN_of h]
    have := w.conn.dist_triangle (u := rootOf w) (v := v) (w := w.next v ⟨p, h⟩)
    rwa [SimpleGraph.dist_eq_one_iff_adj.2 (w.next_adj v ⟨p, h⟩)] at this
  pred_ex := by
    intro v hv
    obtain ⟨q, hq⟩ := w.conn.exists_walk_length_eq_dist v (rootOf w)
    cases q with
    | nil => exact absurd rfl hv
    | @cons _ x _ hx q =>
      obtain ⟨p, hp⟩ := w.ports.surjective v x hx
      refine ⟨p.1, p.2, ?_⟩
      have hn : w.next v ⟨p.1, p.2⟩ = x := hp
      rw [nxN_of p.2, hn]
      have h1 := SimpleGraph.dist_le q
      have h2 := w.conn.dist_triangle (u := rootOf w) (v := x) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 hx.symm] at h2
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm] at hq
      rw [SimpleGraph.dist_comm] at h1
      omega

/-- **The labelling of [Cohen2008Label]**: the distance to the root mod 3. -/
noncomputable def label (w : PortWorld) : agent.Colouring w := fun v => (lay w).col v

theorem label_start (w : PortWorld) (x : Fin w.n) : label (w.withStart x) = label w := rfl

/-- where the robot is and what it does next -/
noncomputable def depOf (w : PortWorld) (c : agent.Conf w) : (lay w).Dep :=
  (c.pos, want (w.deg c.pos) c.mem (c.col c.pos) c.entry)

theorem act_eq (w : PortWorld) (c : agent.Conf w) :
    agent.act w c = conv (w.deg c.pos) c.mem (c.col c.pos)
      (want (w.deg c.pos) c.mem (c.col c.pos) c.entry) := rfl

/-- a robot that stays is halted -/
theorem halted_of_none (w : PortWorld) (c : agent.Conf w) (h : (agent.act w c).2.2 = none) :
    agent.Halted w c := by
  have h1 : agent.act w c = (c.mem, c.col c.pos, none) := by
    rw [act_eq] at h ⊢
    generalize want (w.deg c.pos) c.mem (c.col c.pos) c.entry = o at h ⊢
    rcases o with _ | ⟨q', p⟩
    · rfl
    · unfold conv at h ⊢
      dsimp only at h ⊢
      split_ifs at h ⊢
      rfl
  unfold PortAgent.Halted
  rw [PortAgent.next_of_none _ _ _ h, h1]
  change (⟨c.pos, c.mem, Function.update c.col c.pos (c.col c.pos), c.entry⟩ : agent.Conf w) = c
  rw [Function.update_eq_self]

/-- **The run of the agent is the run on the layered graph.** -/
theorem sim (w : PortWorld) (c : agent.Conf w) (hc : c.col = label w) :
    depOf w (agent.next w c) = (lay w).nxt (depOf w c) ∧ (agent.next w c).col = label w := by
  have hcol : Function.update c.col c.pos (agent.act w c).2.1 = c.col := by
    rw [show (agent.act w c).2.1 = c.col c.pos from conv_col _ _ _ _, Function.update_eq_self]
  rcases ho : want (w.deg c.pos) c.mem (c.col c.pos) c.entry with _ | ⟨q', p⟩
  · have ha : (agent.act w c).2.2 = none := by rw [act_eq, ho]; rfl
    rw [halted_of_none w c ha]
    refine ⟨?_, hc⟩
    unfold depOf; rw [ho]; rfl
  · by_cases hp : p < w.deg c.pos
    · have ha : agent.act w c = (q'.code, c.col c.pos, some ⟨p, hp⟩) := by
        rw [act_eq, ho]; unfold conv; dsimp only; rw [dite_eq_left hp]; rfl
      have hn := PortAgent.next_of_some agent w c (p := ⟨p, hp⟩) (by rw [ha])
      rw [hcol] at hn
      rw [hn]
      refine ⟨?_, hc⟩
      have h1 : depOf w c = (c.pos, some (q', p)) := by unfold depOf; rw [ho]
      have h2 : (lay w).nxt (c.pos, some (q', p)) =
          (lay w).dec ((lay w).nx c.pos p) q' ((lay w).bk c.pos p) := ite_eq_left hp
      have h3 : (lay w).nx c.pos p = w.next c.pos ⟨p, hp⟩ := nxN_of hp
      have h4 : (lay w).bk c.pos p = (w.back c.pos ⟨p, hp⟩).1 := bkN_of hp
      rw [h1, h2, h3, h4]
      unfold depOf Lay.dec
      dsimp only
      rw [ha, hc]
      change (w.next c.pos ⟨p, hp⟩, tr _ (Q.of q'.code) _ _) = _
      rw [Q.of_code]; rfl
    · have ha : (agent.act w c).2.2 = none := by
        rw [act_eq, ho]; unfold conv; dsimp only; rw [dite_eq_right hp]
      rw [halted_of_none w c ha]
      refine ⟨?_, hc⟩
      have h1 : depOf w c = (c.pos, some (q', p)) := by unfold depOf; rw [ho]
      rw [h1]
      exact (ite_eq_right hp).symm

theorem sim_run (w : PortWorld) (t : ℕ) :
    depOf w (agent.run w (label w) t) = (lay w).nxt^[t] (depOf w (agent.start w (label w))) ∧
      (agent.run w (label w) t).col = label w := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    rw [PortAgent.run_succ, Function.iterate_succ_apply', ← ih.1]
    exact sim w _ ih.2

end LabelRobot

open LabelRobot in
/-- **The scheme of [Cohen2008Label], Theorem 2.1.** -/
noncomputable def cohenScheme : LabelScheme where
  robot := ⟨agent, ⟨3, by rintro _ ⟨d, rfl⟩; exact le_rfl⟩⟩
  fixed := agent_fixed
  label := label
  label_start := label_start

open LabelRobot in
/-- the robot halts with every node visited within `20 m` steps -/
theorem cohen_halts (w : PortWorld) :
    ∃ T ≤ 20 * w.m, cohenScheme.HaltsAt w T ∧ agent.CoveredBy w (label w) T := by
  rcases subsingleton_or_nontrivial (Fin w.n) with hs | hs
  · refine ⟨0, Nat.zero_le _, halted_of_none _ _ ?_, fun v => ⟨0, le_rfl, Subsingleton.elim _ _⟩⟩
    rcases h : (agent.act w (agent.run w (label w) 0)).2.2 with _ | p
    · exact h
    · have h1 := p.2
      have h2 := w.deg_eq_zero (agent.run w (label w) 0).pos
      omega
  · have hd : 0 < (lay w).deg (lay w).root := w.deg_pos (rootOf w)
    obtain ⟨T, hT, h1, h2⟩ := Lay.explore hd w.start
    have hst : depOf w (agent.start w (label w)) =
        (w.start, some (.out .F ((lay w).col w.start), 0)) := by
      change (w.start, if 0 < w.deg w.start then some _ else none) = _
      rw [ite_eq_left (w.deg_pos _)]; rfl
    refine ⟨T, ?_, halted_of_none _ _ ?_, fun v => ?_⟩
    · have h3 : ∑ v, (lay w).deg v = 2 * w.m := w.sum_deg
      omega
    · have h3 := (sim_run w T).1
      rw [hst, h1] at h3
      have h4 := congrArg Prod.snd h3
      change want _ _ _ _ = none at h4
      change (agent.act w (agent.run w (label w) T)).2.2 = none
      rw [act_eq, h4]; rfl
    · obtain ⟨k, hk, hkv⟩ := h2 v trivial
      refine ⟨k, hk, ?_⟩
      have h3 := congrArg Prod.fst (sim_run w k).1
      rw [hst, hkv] at h3
      exact h3

/-- **[Cohen2008Label], Theorem 2.1** (pp. 114-115) without the count "less than 25 states": one
robot (here with 35 states), three colours fixed by the designer, independently of the start.  On
every connected graph with any port numbers and from every start the robot visits every node, stops,
and makes at most `20 m` edge traversals; every step before the stop is a traversal. -/
theorem cohen_theorem_2_1 : cohenScheme.robot.1.palette = 3 ∧ cohenScheme.robot.1.mem = 35 ∧
    ∀ w, cohenScheme.Explores w ∧ cohenScheme.stopTime w ≤ 20 * w.m ∧
      ∀ t < cohenScheme.stopTime w, (cohenScheme.robot.1.act w (cohenScheme.run w t)).2.2.isSome := by
  refine ⟨LabelRobot.agent_palette, rfl, fun w => ?_⟩
  obtain ⟨T, hT, h1, h2⟩ := cohen_halts w
  refine ⟨⟨T, h1, h2⟩, (Nat.sInf_le h1).trans hT, fun t ht => ?_⟩
  by_contra h
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
  exact absurd (Nat.sInf_le (LabelRobot.halted_of_none _ _ h)) (not_le.2 ht)

theorem cohen_claim : ClaimT model_label_guided Bound.finite (Bound.atMost fun _ => 3)
    (Bound.bigO fun _ => 1) (Bound.bigO fun w => model_label_guided.edges w) := by
  refine ⟨cohenScheme, 0, ⟨oneNode, trivial, trivial⟩, fun w _ => cohen_theorem_2_1.1.le,
    ⟨6, fun w _ => ?_⟩, ⟨⟨20, fun w _ => ?_⟩, fun w _ => ?_⟩, fun w _ => (cohen_theorem_2_1.2.2 w).1⟩
  · change Nat.clog 2 35 ≤ 6 * 1 + 6
    have : Nat.clog 2 35 ≤ 6 := Nat.clog_le_of_le_pow (by norm_num)
    omega
  · change cohenScheme.stopTime w ≤ 20 * w.m + 20
    have := (cohen_theorem_2_1.2.2 w).2.1; omega
  · obtain ⟨T, h, _⟩ := (cohen_theorem_2_1.2.2 w).1; exact ⟨T, h⟩

/-- **Row `obligation_Cohen2008Label_label_guided_0`** -/
theorem obligation_Cohen2008Label_label_guided_0_at_model :
    Claims.exploration_recolourable.obligation_Cohen2008Label_label_guided_0 model_label_guided
      model_label_guided_assumptions := cohen_claim

/-- **Row `obligation_optimal_memory_label_guided`** -/
theorem obligation_optimal_memory_label_guided_at_model :
    Claims.exploration_recolourable.obligation_optimal_memory_label_guided model_label_guided
      model_label_guided_assumptions := cohen_claim

/-! ## One colour: the trap -/

section trap

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Exploration.IncDFS

noncomputable instance cccDec {m : ℕ} (hm : 2 ≤ m) : DecidableRel (CCC.cccH hm).Adj :=
  Classical.decRel _

theorem ccc_degree {m : ℕ} (hm : 2 ≤ m) (v) : (CCC.cccH hm).degree v = 3 := by
  have h : (CCC.cccH hm).neighborFinset v = Finset.univ.image ((CCC.cccPG hm).nbr v) := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, CCC.ccc_compat, Finset.mem_image]
    exact ⟨fun ⟨p, _, hp⟩ => ⟨p, Finset.mem_univ _, hp⟩, fun ⟨p, _, hp⟩ => ⟨p, p.2, hp⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, Finset.card_image_of_injective, Finset.card_fin]
  intro p q hpq
  by_contra hne
  exact (CCC.cccPG hm).nbr_inj v p q p.2 q.2 hne hpq

/-- the cube-connected cycles as an instance -/
noncomputable def cccWorld {m : ℕ} (hm : 2 ≤ m) : PortWorld where
  n := Fintype.card (CCC.Node m)
  G := CCC.cccH hm
  dec := cccDec hm
  conn := CCC.ccc_connected hm
  start := ⟨0, CCC.card_pos hm⟩
  ports :=
    { neighbour := fun v i => (CCC.cccPG hm).nbr v (Fin.cast (ccc_degree hm v) i)
      injective := fun v i j h => by
        by_contra hne
        exact (CCC.cccPG hm).nbr_inj v _ _ (Fin.cast (ccc_degree hm v) i).2
          (Fin.cast (ccc_degree hm v) j).2 (fun h' => hne (Fin.cast_injective _ h')) h
      adj := fun v i => (CCC.ccc_compat hm _ _).2 ⟨_, (Fin.cast (ccc_degree hm v) i).2, rfl⟩
      surjective := fun v u h => by
        obtain ⟨p, _, hp⟩ := (CCC.ccc_compat hm _ _).1 h
        exact ⟨Fin.cast (ccc_degree hm v).symm p, hp⟩ }

theorem cccWorld_deg {m : ℕ} (hm : 2 ≤ m) (v) : (cccWorld hm).deg v = 3 := ccc_degree hm v

theorem cccWorld_next {m : ℕ} (hm : 2 ≤ m) (v : Fin (cccWorld hm).n)
    (p : Fin ((cccWorld hm).deg v)) : (cccWorld hm).next v p =
      CCC.eqv m (CCC.nbrC ((CCC.eqv m).symm v) (Fin.cast (cccWorld_deg hm v) p)) := rfl

/-- the entry port is the port of departure -/
theorem cccWorld_back {m : ℕ} (hm : 2 ≤ m) (v : Fin (cccWorld hm).n)
    (p : Fin ((cccWorld hm).deg v)) : ((cccWorld hm).back v p).1 = p.1 := by
  have h1 := (cccWorld hm).next_back v p
  have h2 : (cccWorld hm).next ((cccWorld hm).next v p)
      (Fin.cast ((cccWorld_deg hm v).trans (cccWorld_deg hm _).symm) p) = v := by
    rw [cccWorld_next, cccWorld_next, Equiv.symm_apply_apply]
    exact (congrArg _ (CCC.nbrC_nbrC hm _ _)).trans (Equiv.apply_symm_apply _ _)
  exact (cccWorld hm).port_eq (u := (cccWorld hm).next v p) (v := (cccWorld hm).next v p)
    (q := Fin.cast ((cccWorld_deg hm v).trans (cccWorld_deg hm _).symm) p) rfl (h1.trans h2.symm)

variable (a : PortAgent true)

/-- the decision of a one-colour robot at a node of degree `3` -/
def one (x : Fin a.mem × Option (Fin 3)) : Fin a.mem × Fin (a.states 3) × Option (Fin 3) :=
  a.step 3 x.1 ⟨0, a.states_pos 3⟩ x.2

/-- state and entry port of a one-colour robot on a cubic graph whose edges have one port number -/
def oneSeq : ℕ → Fin a.mem × Option (Fin 3)
  | 0 => (a.init, none)
  | t + 1 => ((one a (oneSeq t)).1, (one a (oneSeq t)).2.2.or (oneSeq t).2)

/-- its moves -/
def oneAct (t : ℕ) : AgentAct (Fin 3) :=
  match (one a (oneSeq a t)).2.2 with
  | none => .stay
  | some p => .leave p

variable {a}

theorem step_cast (h1 : ∀ d, a.states d = 1) {d : ℕ} (hd : d = 3) (q : Fin a.mem)
    (s : Fin (a.states d)) (e : Option (Fin d)) :
    (a.step d q s e).1 = (one a (q, e.map (Fin.cast hd))).1 ∧
      (a.step d q s e).2.2.map (Fin.cast hd) = (one a (q, e.map (Fin.cast hd))).2.2 := by
  subst hd
  have hs : s = ⟨0, a.states_pos 3⟩ := Fin.ext (by have := s.2; have := h1 3; simp only; omega)
  subst hs
  have hf : ∀ o : Option (Fin 3), o.map (Fin.cast rfl) = o := fun o => by cases o <;> rfl
  rw [hf, hf]
  exact ⟨rfl, rfl⟩

theorem oneSeq_run (h1 : ∀ d, a.states d = 1) {m : ℕ} (hm : 2 ≤ m) (c₀ : a.Colouring (cccWorld hm))
    (t : ℕ) : (a.run _ c₀ t).mem = (oneSeq a t).1 ∧
      Option.map (Fin.cast (cccWorld_deg hm _)) (a.run _ c₀ t).entry = (oneSeq a t).2 ∧
      (CCC.eqv m).symm (a.run _ c₀ (t + 1)).pos =
        Lower.sig (oneAct a t) ((CCC.eqv m).symm (a.run _ c₀ t).pos) := by
  have key : ∀ t, ((a.run _ c₀ t).mem = (oneSeq a t).1 ∧
      Option.map (Fin.cast (cccWorld_deg hm _)) (a.run _ c₀ t).entry = (oneSeq a t).2) →
      ((a.run _ c₀ (t + 1)).mem = (oneSeq a (t + 1)).1 ∧
        Option.map (Fin.cast (cccWorld_deg hm _)) (a.run _ c₀ (t + 1)).entry =
          (oneSeq a (t + 1)).2) ∧
      (CCC.eqv m).symm (a.run _ c₀ (t + 1)).pos =
        Lower.sig (oneAct a t) ((CCC.eqv m).symm (a.run _ c₀ t).pos) := by
    intro t ⟨h2, h3⟩
    rw [PortAgent.run_succ]
    generalize a.run _ c₀ t = c at h2 h3 ⊢
    obtain ⟨h4, h5⟩ := step_cast h1 (cccWorld_deg hm c.pos) c.mem (c.col c.pos) c.entry
    change (a.act _ c).1 = _ at h4
    change (a.act _ c).2.2.map _ = _ at h5
    rw [h2, h3] at h4 h5
    unfold oneAct
    rw [show oneSeq a (t + 1) = ((one a (oneSeq a t)).1,
      (one a (oneSeq a t)).2.2.or (oneSeq a t).2) from rfl]
    change _ = (one a (oneSeq a t)).1 at h4
    change _ = (one a (oneSeq a t)).2.2 at h5
    rw [← h5, ← h4]
    rcases hp : (a.act _ c).2.2 with _ | p
    · rw [PortAgent.next_of_none _ _ _ hp]
      exact ⟨⟨rfl, h3⟩, rfl⟩
    · rw [PortAgent.next_of_some _ _ _ hp]
      refine ⟨⟨rfl, ?_⟩, ?_⟩
      · exact congrArg some (Fin.ext (cccWorld_back hm c.pos p))
      · dsimp only
        rw [cccWorld_next, Equiv.symm_apply_apply]; rfl
  have all : ∀ t, (a.run _ c₀ t).mem = (oneSeq a t).1 ∧
      Option.map (Fin.cast (cccWorld_deg hm _)) (a.run _ c₀ t).entry = (oneSeq a t).2 := by
    intro t
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih => exact (key t ih).1
  exact ⟨(all t).1, (all t).2, (key t (all t)).2⟩

/-- **One colour does not suffice** ([Cohen2008Label], Section 5 and Section 1.3, p. 114, from the
trap graphs of [Fraigniaud2005Automaton]): every robot with one colour has a cubic graph with a node
that it never visits, whether or not it stops. -/
theorem one_colour_trap (a : PortAgent true) (h1 : ∀ d, a.states d = 1) :
    ∃ w : PortWorld, (∀ v, w.deg v = 3) ∧ ∀ c₀ : a.Colouring w, ∃ v, ∀ t, (a.run w c₀ t).pos ≠ v := by
  obtain ⟨i, j, hij, h⟩ : ∃ i j, i < j ∧ oneSeq a i = oneSeq a j := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (oneSeq a)
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', h⟩
    · exact ⟨j, i, h', h.symm⟩
  have hs : ∀ k, oneSeq a (i + k) = oneSeq a (j + k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih =>
      have e : ∀ t, oneSeq a (t + 1) = ((one a (oneSeq a t)).1,
        (one a (oneSeq a t)).2.2.or (oneSeq a t).2) := fun _ => rfl
      rw [← Nat.add_assoc, ← Nat.add_assoc, e, e, ih]
  have hper : ∀ t, i ≤ t → oneAct a (t + (j - i)) = oneAct a t := by
    intro t ht
    have := hs (t - i)
    rw [show i + (t - i) = t by omega, show j + (t - i) = t + (j - i) by omega] at this
    unfold oneAct; rw [this]
  have hm : 2 ≤ i + (j - i) + 2 := by omega
  refine ⟨cccWorld hm, cccWorld_deg hm, fun c₀ => ?_⟩
  obtain ⟨y, hy⟩ := Lower.trap_misses (oneAct a)
    (fun t => (CCC.eqv _).symm (a.run (cccWorld hm) c₀ t).pos)
    (fun t => (oneSeq_run h1 hm c₀ t).2.2) i (j - i) (by omega) hper le_rfl
  exact ⟨CCC.eqv _ y, fun t ht => hy t
    ((congrArg (CCC.eqv _).symm ht).trans (Equiv.symm_apply_apply _ _))⟩

end trap

/-- **The lower half, uniform over the graphs**: no scheme with at most one colour explores every
instance (whatever its memory and its time). -/
theorem one_colour_impossible (b t : Bound PortWorld) :
    QuestionT model_label_guided Bound.finite (Bound.atMost fun _ => 1) b t := by
  rintro ⟨s, C, ⟨w₀, hw₀⟩, hc, _, _, hsol⟩
  have hp : s.robot.1.palette ≤ 1 := hc w₀ hw₀
  have h1 : ∀ d, s.robot.1.states d = 1 := fun d => by
    have h2 := PortAgent.states_le_palette s.robot.2 d
    have h3 := s.robot.1.states_pos d
    omega
  obtain ⟨w, _, hw⟩ := one_colour_trap s.robot.1 h1
  obtain ⟨v, hv⟩ := hw (s.label w)
  obtain ⟨T, _, hT⟩ := hsol w ⟨trivial, trivial⟩
  obtain ⟨k, _, hk⟩ := hT v
  exact hv k hk

/-- **Row `obligation_optimal_colours_label_guided`**: three colours suffice, one does not. -/
theorem obligation_optimal_colours_label_guided_at_model :
    Claims.exploration_recolourable.obligation_optimal_colours_label_guided model_label_guided
      model_label_guided_assumptions := ⟨cohen_claim, one_colour_impossible _ _⟩

/-! ## The trivial time bound -/

/-- **A solver needs at least `n - 1` steps** on every instance. -/
theorem size_le_stopTime {s : LabelScheme} {w : PortWorld} (h : s.Explores w) :
    w.n ≤ s.stopTime w + 1 := by
  obtain ⟨T, hT, hc⟩ := h
  have h0 : s.HaltsAt w (s.stopTime w) := Nat.sInf_mem (s := {T | s.HaltsAt w T}) ⟨T, hT⟩
  have h1 : (Finset.univ : Finset (Fin w.n)) ⊆
      (Finset.range (s.stopTime w + 1)).image fun t => (s.run w t).pos := by
    intro v _
    obtain ⟨t, _, ht⟩ := hc v
    refine Finset.mem_image.2 ⟨min t (s.stopTime w), Finset.mem_range.2 (by omega), ?_⟩
    rcases Nat.le_total t (s.stopTime w) with h2 | h2
    · rw [min_eq_left h2]; exact ht
    · rw [min_eq_right h2]
      exact (congrArg PortAgent.Conf.pos (h0.run_eq h2)).symm.trans ht
  have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
  rwa [Finset.card_univ, Fintype.card_fin, Finset.card_range] at h2

/-- **Row `obligation_lb_Bojko2022Dual_label_guided_1`**: every solver takes `Ω(n)` steps. -/
theorem obligation_lb_Bojko2022Dual_label_guided_1_at_model :
    Claims.exploration_recolourable.obligation_lb_Bojko2022Dual_label_guided_1 model_label_guided
      model_label_guided_assumptions := by
  intro s hs
  refine ⟨1, Nat.one_pos, fun N => ?_⟩
  have hm : 2 ≤ N + 2 := by omega
  refine ⟨cccWorld hm, trivial, ?_, Or.inr ?_⟩
  · change N ≤ Fintype.card (Exploration.IncDFS.CCC.Node (N + 2))
    rw [Exploration.IncDFS.CCC.card_node]
    have : 0 < 2 ^ (2 * (N + 2)) := by positivity
    nlinarith
  · change (cccWorld hm).n ≤ 1 * s.stopTime (cccWorld hm) + 1
    have := size_le_stopTime (hs (cccWorld hm) trivial)
    omega

/-! ## Sanity: an algorithm that fails, and the per-instance colour row -/

/-- the robot that never moves, one colour -/
def idle : PortAgent true := ⟨1, 0, fun _ => 1, fun _ => Nat.one_pos, fun _ q s _ => (q, s, none)⟩

def idleScheme : LabelScheme where
  robot := ⟨idle, ⟨1, by rintro _ ⟨d, rfl⟩; exact le_rfl⟩⟩
  fixed := fun _ _ _ _ => rfl
  label w := idle.uniform w
  label_start _ _ := rfl

theorem idle_halted (w : PortWorld) (T : ℕ) : idleScheme.HaltsAt w T := by
  unfold LabelScheme.HaltsAt PortAgent.Halted
  rw [PortAgent.next_of_none _ _ _ rfl]
  have : ∀ c : idle.Conf w, (⟨c.pos, (idle.act w c).1, Function.update c.col c.pos (idle.act w c).2.1,
      c.entry⟩ : idle.Conf w) = c := by
    intro c
    change (⟨c.pos, c.mem, Function.update c.col c.pos (c.col c.pos), c.entry⟩ : idle.Conf w) = c
    rw [Function.update_eq_self]
  exact this _

theorem oneNode_explored : idleScheme.Explores oneNode :=
  ⟨0, idle_halted _ _, fun _ => ⟨0, le_rfl, Subsingleton.elim (α := Fin 1) _ _⟩⟩

theorem idle_pos (w : PortWorld) (t : ℕ) : (idleScheme.run w t).pos = w.start :=
  congrArg PortAgent.Conf.pos (PortAgent.Halted.run_eq (idle_halted w 0) (Nat.zero_le t))

/-- **A failing algorithm**: the robot that never moves explores the one-node graphs only. -/
theorem idle_explores_iff (w : PortWorld) : idleScheme.Explores w ↔ w.n = 1 := by
  constructor
  · rintro ⟨T, _, h⟩
    have h1 : ∀ v, v = w.start := fun v => by
      obtain ⟨t, _, ht⟩ := h v
      exact ht.symm.trans (idle_pos w t)
    have h2 := Fintype.card_le_one_iff.2 fun u v => (h1 u).trans (h1 v).symm
    rw [Fintype.card_fin] at h2
    have := w.start.pos
    omega
  · intro h
    have : Subsingleton (Fin w.n) := by rw [h]; infer_instance
    exact ⟨0, idle_halted _ _, fun v => ⟨0, le_rfl, Subsingleton.elim _ _⟩⟩

theorem idle_palette : idle.palette = 1 := by
  unfold PortAgent.palette
  rw [show idle.states = fun _ => 1 from rfl, Set.range_const, csSup_singleton]

/-- **The per-instance shape of the colour row is false**: `Needs` asks for two colours on every
single instance, and the robot that never moves explores the one-node graph with one colour.  This
refutes that shape only; the statement of the source, uniform over the graphs, is
`one_colour_impossible`. -/
theorem lb_colours_false :
    ¬ Needs model_label_guided (fun alg _ => model_label_guided.colours alg) 2 := by
  intro h
  exact h idleScheme oneNode trivial (by change idle.palette < 2; rw [idle_palette]; omega) oneNode_explored

/-- **Row `obligation_lb_Cohen2008Label_label_guided_0`** (uniform shape since 29 Dec 2026): one colour does not suffice. -/
theorem lb_Cohen2008Label_label_guided_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Cohen2008Label_label_guided_0
      model_label_guided model_label_guided_assumptions :=
  one_colour_impossible _ _

end MobilityMatters.Survey.ExplorationRecolourable
