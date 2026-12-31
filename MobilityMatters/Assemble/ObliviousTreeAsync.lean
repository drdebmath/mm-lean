module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Option
public import MobilityMatters.Formalization.Framework.Core
public import MobilityMatters.Survey.GatheringObliviousGraphs.Goal

@[expose] public section

/-!
# The asynchronous tree engine of the family `gathering-oblivious-graphs`

The engines of the family have no tree network and no asynchronous scheduler on trees (engine
finding E1 of hub task 266).  This file assembles the variant `tree_async_blind`
(hub task 821, contract approved 8 Dec 2026) from [DAngelo2016Gathering], *Gathering of robots
on anonymous grids and trees without multiplicity detection*, TCS 610 (2016) 158–168.

## The source

§1 p.159: "In each cycle, a robot takes a snapshot of the current global configuration (Look),
then, based on the perceived configuration, decides either to stay idle or to move to one of its
adjacent nodes (Compute), and in the latter case it makes an instantaneous move to this neighbor
(Move). Cycles are performed asynchronously for each robot. This means that the time between
Look, Compute, and Move operations is finite but unbounded, and is decided by the adversary for
each robot. Hence, robots may move based on significantly outdated perceptions"; the snapshot
shows the occupied nodes only (no multiplicity detection, title and abstract).

§4 p.166: "we consider an anonymous and undirected tree of n nodes where initially, each node is
occupied by at most one robot. Given a tree, a node at minimal distance from all the other ones
is called center. [...] within a tree either there is one center or there are two neighboring
centers."

**Definition 3** p.166 (verbatim): "Given two input instances of the gathering problem, i.e., two
trees T 1 = ( V 1 , E 1 ) and T 2 = ( V 2 , E 2 ) along with the disposal of robots on their
nodes, T 1 is said to be isomorphic to T 2 if there exists a function f : V 1 → V 2 such that
{u , v } ∈ E 1 if and only if { f (u ), f ( v )} ∈ E 2 , u is occupied if and only if f (u ) is
occupied, and v is occupied if and only if f ( v ) is occupied."

**Theorem 6** p.166 (verbatim): "Given an input tree admitting two centers, if the two subtrees
rooted at the centers obtained by removing the edge connecting the centers are isomorphic, then
the gathering is impossible."  Its proof: "Since the two considered subtrees are isomorphic, with
the same disposal of robots, if one robot is allowed to move within one subtree, there must exist
another robot that is allowed to accomplish the same specular movement."

§4 p.166, after the strategy: "It follows that any configuration not satisfying the hypothesis
of Theorem 6 is gatherable by means of the above strategy."  Time is not analysed.

## The two readings of Theorem 6's class (contract D2)

Definition 3 does not mention roots; Theorem 6 speaks of "the two subtrees **rooted at the
centers**".  *Unrooted reading*: some occupancy-preserving isomorphism `T₁ → T₂`.  *Rooted
reading*: one that maps `c₁` to `c₂`.  The class `TwoCentreSymmetric` uses the **rooted**
reading, in the equivalent form of an automorphism `σ` of the whole tree with `σ c₁ = c₂`,
`σ ∘ σ = id` and `σ` preserving the occupied nodes (a rooted isomorphism `f` gives
`σ = f ∪ f⁻¹`; conversely `σ` maps the half of `c₁` onto the half of `c₂`).  The proof of
Theorem 6 (a "specular movement" in the whole tree) needs this automorphism; under the unrooted
reading (two halves isomorphic only as unrooted trees, e.g. the path `p₁ p₂ p₃ p₄` with a leaf on
`p₃`, rooted at `p₁` and at `p₄`) there is no automorphism to mirror with.

## The executions

An execution (`TreeAsyncExecution`) keeps positions and **pending targets**.  At every step the
adversary selects one robot (`sel t`) and a **frame** (`frame t`, an automorphism of the tree):
a robot with no pending target **looks** and computes `treeDest` (its rule applied to the
occupied nodes and its own node, as seen through the frame) on the configuration of that step;
a robot with a pending target **moves** there, instantaneously, possibly on an outdated view.
Every robot is selected infinitely often (`fair`).  The frames are the anonymity of the nodes:
for a fixed view the adversary chooses among the images of the rule's answer under the
automorphisms, as in the other engines of the family (engine finding E4).  The robots see the
occupied nodes only (`occupied`), not the multiplicities.  A rule's target is its own node or a
neighbour (`TreeRule.valid`).  One event per step loses no execution of the source: Looks and
instantaneous Moves at one instant are an interleaving the adversary may choose (the synchronous
adversary of Theorem 6's proof is `mirrorSel`).

## The model (`assembleTreeAsync`)

`World` = `TreeInstance` (a tree on `Fin n`, a team of `k ≥ 1` robots and its start), `Algo` =
`TreeRule` (one rule, run by every robot of the team of the instance), `admits` = the start is
dispersed (`treeAdmits`, §4 "at most one robot"), `Solves` = admitted and **every** execution
gathers for good (`Gathers`).  Contract D1: the source gives finite time only, so `time := 0` is
a junk value and `timeBounded := Solves`; only `Bound.finite` time claims are meant to be stated.

## What is proved here

| statement | Lean name | status |
|---|---|---|
| `P_{n+1}` is a tree | `pathGraph_isTree` | PROVED |
| executions exist for every rule and instance | `rrExecution` | PROVED (construction) |
| an automorphism swapping two adjacent nodes of a tree fixes no node | `iso_swap_no_fixed` | PROVED |
| **R2** (Theorem 6, per start): `∀ u w, admits u w → TwoCentreSymmetric w → ¬ Solves u w` | `assembleTreeAsync_symmetric_not_solves` | PROVED (mirror adversary) |
| R2's class is inhabited (`P₂`, both nodes occupied) | `twoCentreSymmetric_inhabited` | PROVED |
| R1's class is met: `P₄` with robots on `0, 2` (equal counts, not Theorem 6) is solved by the §4 tie-break (`2 → 1` first) under every execution | `treeSolvable_met` | PROVED |
| a solver and a failing rule on `P₃` with robots on both leaves | `p3_demo` | PROVED |
| **R1** (§4: the strategy gathers every dispersed start outside Theorem 6's class, finite time) | — | STATED ONLY (generator patch; not proved) |

The demo rule (`demoRule`) plays the §4 strategy on the labelled paths `P₃` and `P₄` only (for
`P₄`, on the occupancies of at most two nodes); it is an instance check of the model, not R1's
witness.
-/

namespace MobilityMatters.Assemble.ObliviousTreeAsync

open SimpleGraph
open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## Paths are trees -/

/-- **The path on `n + 1` nodes is a tree** (connected, `n` edges). -/
theorem pathGraph_isTree (n : ℕ) : (pathGraph (n + 1)).IsTree := by
  classical
  rw [isTree_iff_connected_and_card]
  refine ⟨pathGraph_connected n, ?_⟩
  have hinj : Function.Injective (fun i : Fin n => s(i.castSucc, i.succ)) := fun a b h => by
    simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
    exact Fin.ext (by omega)
  have : (pathGraph (n+1)).edgeFinset =
      (Finset.univ : Finset (Fin n)).image (fun i => s(i.castSucc, i.succ)) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, pathGraph_adj, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]
      constructor
      · rintro (h | h)
        · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, by omega⟩⟩
        · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, by simp; omega⟩⟩
      · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, this,
    Finset.card_image_of_injective _ hinj]
  simp

/-! ## Instances, rules, views -/

/-- An **instance**: a tree on the nodes `Fin n` and the start of a team of `k ≥ 1` robots. -/
structure TreeInstance where
  n : ℕ
  G : SimpleGraph (Fin n)
  isTree : G.IsTree
  k : ℕ
  k_pos : 0 < k
  start : Fin k → Fin n

/-- A **rule** (the Compute of an oblivious robot): from the graph, the set of occupied nodes
(no multiplicity) and its own node, the node it moves to: its own or a neighbour. -/
structure TreeRule where
  move : (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n) → Fin n → Fin n
  valid : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (occ : Finset (Fin n)) (own : Fin n),
    G.Adj own (move n G occ own) ∨ move n G occ own = own

/-- The **occupied nodes** of a configuration. -/
def occupied {n k : ℕ} (c : Fin k → Fin n) : Finset (Fin n) := Finset.univ.image c

/-- The target of robot `j` in the configuration `c` when the adversary gives it the frame
`φ` (an automorphism of the tree). -/
def treeDest (u : TreeRule) (w : TreeInstance) (φ : w.G ≃g w.G) (c : Fin w.k → Fin w.n)
    (j : Fin w.k) : Fin w.n :=
  φ.symm (u.move w.n w.G (occupied (fun i => φ (c i))) (φ (c j)))

/-- The target is the robot's node or a neighbour. -/
theorem treeDest_valid (u : TreeRule) (w : TreeInstance) (φ : w.G ≃g w.G)
    (c : Fin w.k → Fin w.n) (j : Fin w.k) :
    w.G.Adj (c j) (treeDest u w φ c j) ∨ treeDest u w φ c j = c j := by
  rcases u.valid w.n w.G (occupied (fun i => φ (c i))) (φ (c j)) with h | h
  · left
    have := (φ.symm.map_adj_iff).2 h
    simpa [treeDest] using this
  · right
    simp [treeDest, h]

/-! ## The executions -/

/-- An **asynchronous execution** of the rule `u` on the instance `w`: positions, pending
targets, the robot of every step and its frame. -/
structure TreeAsyncExecution (w : TreeInstance) (u : TreeRule) where
  pos : ℕ → Fin w.k → Fin w.n
  pending : ℕ → Fin w.k → Option (Fin w.n)
  sel : ℕ → Fin w.k
  frame : ℕ → (w.G ≃g w.G)
  start : pos 0 = w.start
  pending_start : ∀ j, pending 0 j = none
  look : ∀ t, pending t (sel t) = none →
    pos (t + 1) = pos t ∧
      pending (t + 1) = Function.update (pending t) (sel t)
        (some (treeDest u w (frame t) (pos t) (sel t)))
  move : ∀ t x, pending t (sel t) = some x →
    pos (t + 1) = Function.update (pos t) (sel t) x ∧
      pending (t + 1) = Function.update (pending t) (sel t) none
  fair : ∀ j t, ∃ t', t ≤ t' ∧ sel t' = j

namespace TreeAsyncExecution

variable {w : TreeInstance} {u : TreeRule}

/-- **The robots not selected keep their node and their pending target.** -/
theorem other (e : TreeAsyncExecution w u) {t : ℕ} {j : Fin w.k} (h : j ≠ e.sel t) :
    e.pos (t + 1) j = e.pos t j ∧ e.pending (t + 1) j = e.pending t j := by
  cases hp : e.pending t (e.sel t) with
  | none =>
    obtain ⟨h1, h2⟩ := e.look t hp
    exact ⟨by rw [h1], by rw [h2, Function.update_of_ne h]⟩
  | some x =>
    obtain ⟨h1, h2⟩ := e.move t x hp
    exact ⟨by rw [h1, Function.update_of_ne h], by rw [h2, Function.update_of_ne h]⟩

/-- **The selected robot looks (no pending target) or moves (to its pending target).** -/
theorem selected (e : TreeAsyncExecution w u) {t : ℕ} {j : Fin w.k} (h : e.sel t = j) :
    (e.pending t j = none ∧ e.pos (t + 1) j = e.pos t j ∧
        e.pending (t + 1) j = some (treeDest u w (e.frame t) (e.pos t) j)) ∨
      (∃ x, e.pending t j = some x ∧ e.pos (t + 1) j = x ∧ e.pending (t + 1) j = none) := by
  subst h
  cases hp : e.pending t (e.sel t) with
  | none =>
    obtain ⟨h1, h2⟩ := e.look t hp
    exact Or.inl ⟨rfl, by rw [h1], by rw [h2, Function.update_self]⟩
  | some x =>
    obtain ⟨h1, h2⟩ := e.move t x hp
    exact Or.inr ⟨x, rfl, by rw [h1, Function.update_self], by rw [h2, Function.update_self]⟩

end TreeAsyncExecution

/-! ## Executions from a schedule -/

/-- The state of an execution: positions and pending targets. -/
abbrev TState (w : TreeInstance) := (Fin w.k → Fin w.n) × (Fin w.k → Option (Fin w.n))

/-- One event: robot `j`, with the frame `φ`, looks (no pending target) or moves. -/
def tStep (u : TreeRule) (w : TreeInstance) (j : Fin w.k) (φ : w.G ≃g w.G) (s : TState w) :
    TState w :=
  match s.2 j with
  | none => (s.1, Function.update s.2 j (some (treeDest u w φ s.1 j)))
  | some x => (Function.update s.1 j x, Function.update s.2 j none)

theorem tStep_none (u : TreeRule) (w : TreeInstance) {j : Fin w.k} (φ : w.G ≃g w.G)
    {s : TState w} (h : s.2 j = none) :
    tStep u w j φ s = (s.1, Function.update s.2 j (some (treeDest u w φ s.1 j))) := by
  simp [tStep, h]

theorem tStep_some (u : TreeRule) (w : TreeInstance) {j : Fin w.k} (φ : w.G ≃g w.G)
    {s : TState w} {x : Fin w.n} (h : s.2 j = some x) :
    tStep u w j φ s = (Function.update s.1 j x, Function.update s.2 j none) := by
  simp [tStep, h]

/-- The states of the execution with the schedule `sel` and the frames `frame`. -/
def tRun (u : TreeRule) (w : TreeInstance) (sel : ℕ → Fin w.k) (frame : ℕ → (w.G ≃g w.G)) :
    ℕ → TState w
  | 0 => (w.start, fun _ => none)
  | t + 1 => tStep u w (sel t) (frame t) (tRun u w sel frame t)

/-- **The execution of a fair schedule.** -/
def tRunOf (u : TreeRule) (w : TreeInstance) (sel : ℕ → Fin w.k) (frame : ℕ → (w.G ≃g w.G))
    (hfair : ∀ j t, ∃ t', t ≤ t' ∧ sel t' = j) : TreeAsyncExecution w u where
  pos t := (tRun u w sel frame t).1
  pending t := (tRun u w sel frame t).2
  sel := sel
  frame := frame
  start := rfl
  pending_start _ := rfl
  look t h := by
    show (tStep u w (sel t) (frame t) _).1 = _ ∧ (tStep u w (sel t) (frame t) _).2 = _
    rw [tStep_none u w _ h]
    exact ⟨rfl, rfl⟩
  move t x h := by
    show (tStep u w (sel t) (frame t) _).1 = _ ∧ (tStep u w (sel t) (frame t) _).2 = _
    rw [tStep_some u w _ h]
    exact ⟨rfl, rfl⟩
  fair := hfair

/-- The round-robin schedule. -/
def rrSel (w : TreeInstance) (t : ℕ) : Fin w.k := ⟨t % w.k, Nat.mod_lt _ w.k_pos⟩

theorem rrSel_fair (w : TreeInstance) : ∀ j t, ∃ t', t ≤ t' ∧ rrSel w t' = j := by
  intro j t
  refine ⟨w.k * t + j, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left t w.k_pos
    omega
  · apply Fin.ext
    simp [rrSel, Nat.mod_eq_of_lt j.isLt]

/-- **Executions exist**: every rule has an asynchronous execution on every instance (round
robin, every frame the identity). -/
def rrExecution (u : TreeRule) (w : TreeInstance) : TreeAsyncExecution w u :=
  tRunOf u w (rrSel w) (fun _ => Iso.refl) (rrSel_fair w)

/-! ## Admission, solving, the model -/

/-- **Admitted starts**: dispersed, at most one robot per node ([DAngelo2016Gathering] §4
p.166). -/
def treeAdmits (w : TreeInstance) : Prop := Function.Injective w.start

/-- The rule **solves** the instance: the start is admitted and every asynchronous execution
gathers for good. -/
def treeSolves (u : TreeRule) (w : TreeInstance) : Prop :=
  treeAdmits w ∧ ∀ e : TreeAsyncExecution w u, Gathers e.pos

/-- The assumptions of the variant `tree_async_blind`, in the survey's (alphabetical) order. -/
def treeAsyncAssumptions : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"),
   ("initial", "dispersed"), ("multiplicity", "none"), ("network", "tree"),
   ("scheduler", "async")]

open Classical in
/-- **The model of the variant `tree_async_blind`**: one rule, run by the team of the instance;
dispersed starts; every asynchronous execution gathers for good.  `time` is the junk `0` and
`timeBounded := Solves` (contract D1: the source gives finite time only); `agents` is unused
(the team is the instance's, `teamAt`). -/
noncomputable def assembleTreeAsync : Model where
  assumptions := treeAsyncAssumptions
  World := TreeInstance
  Algo := TreeRule
  goal u w := treeSolves u w
  Solves u w := treeSolves u w
  team w := w.k
  size w := w.n
  edges w := w.n - 1
  degree w := w.G.maxDegree
  agents _ := 0
  colours _ := 0
  bits _ _ := 0
  time _ _ := 0
  admits _ w := treeAdmits w
  timeBounded u w := treeSolves u w
  teamAt _ w := w.k

@[simp] theorem assembleTreeAsync_assumptions :
    assembleTreeAsync.assumptions = treeAsyncAssumptions := rfl

theorem assembleTreeAsync_admits (u : TreeRule) (w : TreeInstance) :
    assembleTreeAsync.admits u w ↔ Function.Injective w.start := Iff.rfl

theorem assembleTreeAsync_solves (u : TreeRule) (w : TreeInstance) :
    assembleTreeAsync.Solves u w ↔ treeSolves u w := Iff.rfl

theorem assembleTreeAsync_teamAt (u : TreeRule) (w : TreeInstance) :
    assembleTreeAsync.teamAt u w = assembleTreeAsync.team w := rfl

/-! ## The start classes -/

/-- The **eccentricity** of `v`: its largest distance to a node. -/
noncomputable def ecc {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (fun x => G.dist v x)

/-- A **centre**: a node of least eccentricity ([DAngelo2016Gathering] §4 p.166). -/
def IsCentre {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n) : Prop :=
  ∀ v, ecc G c ≤ ecc G v

/-- **The starts of [DAngelo2016Gathering] Theorem 6 p.166**, rooted reading (see the module
documentation for Definition 3 verbatim and the two readings): the tree has two adjacent
centres `c₁`, `c₂` and an involutive automorphism `σ` with `σ c₁ = c₂` that maps occupied
nodes to occupied nodes, i.e. the halves rooted at `c₁` and `c₂` are isomorphic, robots
included. -/
def TwoCentreSymmetric (w : TreeInstance) : Prop :=
  ∃ c₁ c₂ : Fin w.n, IsCentre w.G c₁ ∧ IsCentre w.G c₂ ∧ w.G.Adj c₁ c₂ ∧
    ∃ σ : w.G ≃g w.G, σ c₁ = c₂ ∧ (∀ v, σ (σ v) = v) ∧
      ∀ v, (∃ j, w.start j = v) ↔ (∃ j, w.start j = σ v)

/-- The starts of the §4 strategy: not in the class of Theorem 6. -/
def TreeSolvableStart (w : TreeInstance) : Prop := ¬ TwoCentreSymmetric w

/-! ## The impossibility (R2) -/

/-- **An automorphism of a tree that swaps two adjacent nodes fixes no node.** -/
theorem iso_swap_no_fixed {n : ℕ} {G : SimpleGraph (Fin n)} (hT : G.IsTree) (σ : G ≃g G)
    {c₁ c₂ : Fin n} (hadj : G.Adj c₁ c₂) (h1 : σ c₁ = c₂) (v : Fin n) : σ v ≠ v := by
  intro hv
  obtain ⟨p0⟩ := hT.connected.preconnected v c₁
  have hp : p0.bypass.IsPath := p0.bypass_isPath
  let m : G.Walk v c₂ := (p0.bypass.map σ.toHom).copy hv h1
  have hm : m.IsPath := by
    simp only [m, Walk.isPath_copy]
    exact (Walk.isPath_map_iff_of_injective σ.injective).2 hp
  have hml : m.length = p0.bypass.length := by simp [m]
  by_cases hc : c₂ ∈ p0.bypass.support
  · have hq := hp.takeUntil hc
    have huniq := (hT.isAcyclic.subsingleton_path v c₂).elim ⟨_, hq⟩ ⟨m, hm⟩
    have hlen : (p0.bypass.takeUntil c₂ hc).length = m.length :=
      congrArg (fun q : G.Path v c₂ => q.1.length) huniq
    have hsplit := congrArg Walk.length (p0.bypass.take_spec hc)
    rw [Walk.length_append] at hsplit
    have hpos : 0 < (p0.bypass.dropUntil c₂ hc).length := by
      rcases Nat.eq_zero_or_pos (p0.bypass.dropUntil c₂ hc).length with h | h
      · exact absurd (Walk.eq_of_length_eq_zero h) hadj.ne.symm
      · exact h
    omega
  · have hq : (Walk.cons hadj.symm p0.bypass.reverse).reverse.IsPath :=
      (Walk.IsPath.cons hp.reverse (by simpa using hc)).reverse
    have huniq := (hT.isAcyclic.subsingleton_path v c₂).elim ⟨_, hq⟩ ⟨m, hm⟩
    have hlen := congrArg (fun q : G.Path v c₂ => q.1.length) huniq
    simp only [Walk.length_reverse, Walk.length_cons] at hlen
    omega

/-- The schedule of the mirror adversary: blocks of four steps. -/
def mirrorSel (w : TreeInstance) (π : Fin w.k → Fin w.k) (t : ℕ) : Fin w.k :=
  if t % 4 = 1 ∨ t % 4 = 3 then π ⟨t / 4 % w.k, Nat.mod_lt _ w.k_pos⟩
  else ⟨t / 4 % w.k, Nat.mod_lt _ w.k_pos⟩

/-- The frames of the mirror adversary. -/
def mirrorFrame (w : TreeInstance) (σ : w.G ≃g w.G) (t : ℕ) : w.G ≃g w.G :=
  if t % 4 = 1 then σ else Iso.refl

theorem mirrorSel_fair (w : TreeInstance) (π : Fin w.k → Fin w.k) :
    ∀ j t, ∃ t', t ≤ t' ∧ mirrorSel w π t' = j := by
  intro j t
  refine ⟨4 * (w.k * t + j), ?_, ?_⟩
  · have := Nat.le_mul_of_pos_left t w.k_pos
    omega
  · have h1 : 4 * (w.k * t + j) % 4 = 0 := by omega
    have h2 : 4 * (w.k * t + j) / 4 = w.k * t + j := by omega
    simp only [mirrorSel, h1, h2]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt j.isLt]

/-- **The mirror execution is never gathered** on a start of Theorem 6. -/
theorem symmetric_not_gathers (u : TreeRule) (w : TreeInstance)
    (hinj : Function.Injective w.start) (hs : TwoCentreSymmetric w) :
    ∃ e : TreeAsyncExecution w u, ¬ Gathers e.pos := by
  obtain ⟨c₁, c₂, -, -, hadj, σ, h1, hinv, hocc⟩ := hs
  have hfix : ∀ v, σ v ≠ v := fun v => iso_swap_no_fixed w.isTree σ hadj h1 v
  have hex : ∀ j, ∃ i, w.start i = σ (w.start j) := fun j => (hocc (w.start j)).1 ⟨j, rfl⟩
  choose π hπ using hex
  have hππ : ∀ j, π (π j) = j := fun j => hinj (by rw [hπ, hπ, hinv])
  have hπne : ∀ j, π j ≠ j := fun j h => hfix (w.start j) (by rw [← hπ, h])
  have hσs : ∀ y, σ.symm y = σ y := fun y => σ.symm_apply_eq.2 (hinv y).symm
  let sel := mirrorSel w π
  let frame := mirrorFrame w σ
  refine ⟨tRunOf u w sel frame (mirrorSel_fair w π), ?_⟩
  have key : ∀ b, (∀ j, (tRun u w sel frame (4 * b)).2 j = none) ∧
      ∀ j, (tRun u w sel frame (4 * b)).1 (π j) = σ ((tRun u w sel frame (4 * b)).1 j) := by
    intro b
    induction b with
    | zero => exact ⟨fun _ => rfl, fun j => hπ j⟩
    | succ b ih =>
      obtain ⟨hn, hc⟩ := ih
      let r : Fin w.k := ⟨b % w.k, Nat.mod_lt _ w.k_pos⟩
      have hr : r ≠ π r := fun h => hπne r h.symm
      have e0 : sel (4 * b) = r := by
        simp only [sel, mirrorSel, show 4 * b % 4 = 0 by omega, show 4 * b / 4 = b by omega]
        rfl
      have e1 : sel (4 * b + 1) = π r := by
        simp only [sel, mirrorSel, show (4 * b + 1) % 4 = 1 by omega,
          show (4 * b + 1) / 4 = b by omega]
        rfl
      have e2 : sel (4 * b + 2) = r := by
        simp only [sel, mirrorSel, show (4 * b + 2) % 4 = 2 by omega,
          show (4 * b + 2) / 4 = b by omega]
        rfl
      have e3 : sel (4 * b + 3) = π r := by
        simp only [sel, mirrorSel, show (4 * b + 3) % 4 = 3 by omega,
          show (4 * b + 3) / 4 = b by omega]
        rfl
      have f0 : frame (4 * b) = Iso.refl := by
        simp only [frame, mirrorFrame, show 4 * b % 4 = 0 by omega]
        rfl
      have f1 : frame (4 * b + 1) = σ := by
        simp only [frame, mirrorFrame, show (4 * b + 1) % 4 = 1 by omega]
        rfl
      set s := tRun u w sel frame (4 * b) with hsdef
      have hstep : tRun u w sel frame (4 * (b + 1)) =
          tStep u w (sel (4 * b + 3)) (frame (4 * b + 3))
            (tStep u w (sel (4 * b + 2)) (frame (4 * b + 2))
              (tStep u w (sel (4 * b + 1)) (frame (4 * b + 1))
                (tStep u w (sel (4 * b)) (frame (4 * b)) s))) := by
        rw [show 4 * (b + 1) = 4 * b + 1 + 1 + 1 + 1 by ring]
        rfl
      set d := treeDest u w Iso.refl s.1 r with hd
      set d' := treeDest u w σ s.1 (π r) with hd'
      have hocc' : occupied (fun i => σ (s.1 i)) = occupied s.1 := by
        ext x
        simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨π i, by rw [hc]; exact hi⟩
        · rintro ⟨i, hi⟩
          exact ⟨π i, by rw [← hc, hππ]; exact hi⟩
      have hdd : d' = σ d := by
        rw [hd', hd]
        simp only [treeDest]
        rw [hocc', hc, hinv, hσs]
        rfl
      let s1 : TState w := (s.1, Function.update s.2 r (some d))
      let s2 : TState w := (s.1, Function.update s1.2 (π r) (some d'))
      let s3 : TState w := (Function.update s.1 r d, Function.update s2.2 r none)
      let s4 : TState w :=
        (Function.update (Function.update s.1 r d) (π r) d', Function.update s3.2 (π r) none)
      have hs1 : tStep u w r Iso.refl s = s1 := tStep_none u w Iso.refl (hn r)
      have hs2 : tStep u w (π r) σ s1 = s2 :=
        tStep_none u w σ (s := s1) (by
          show Function.update s.2 r (some d) (π r) = none
          rw [Function.update_of_ne (hπne r), hn])
      have hs3 : tStep u w r (frame (4 * b + 2)) s2 = s3 :=
        tStep_some u w _ (s := s2) (x := d) (by
          show Function.update (Function.update s.2 r (some d)) (π r) (some d') r = some d
          rw [Function.update_of_ne hr, Function.update_self])
      have hs4 : tStep u w (π r) (frame (4 * b + 3)) s3 = s4 :=
        tStep_some u w _ (s := s3) (x := d') (by
          show Function.update (Function.update (Function.update s.2 r (some d)) (π r) (some d'))
            r none (π r) = some d'
          rw [Function.update_of_ne hr.symm, Function.update_self])
      rw [e0, f0, hs1, e1, f1, hs2, e2, hs3, e3, hs4] at hstep
      rw [hstep]
      refine ⟨fun j => ?_, fun j => ?_⟩
      · show Function.update (Function.update (Function.update (Function.update s.2 r (some d))
          (π r) (some d')) r none) (π r) none j = none
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      · show Function.update (Function.update s.1 r d) (π r) d' (π j) =
          σ (Function.update (Function.update s.1 r d) (π r) d' j)
        simp only [Function.update_apply]
        by_cases hj : j = r
        · subst hj
          simp [hr, hdd]
        · by_cases hj' : j = π r
          · subst hj'
            simp [hππ, hr, hdd, hinv]
          · have a1 : π j ≠ π r := fun h => hj (by rw [← hππ j, h, hππ])
            have a2 : π j ≠ r := fun h => hj' (by rw [← h, hππ])
            simp [hj, hj', a1, a2, hc]
  rintro ⟨T, x, hT⟩
  have h0 := (key T).2 ⟨0, w.k_pos⟩
  have ha : (tRun u w sel frame (4 * T)).1 (π ⟨0, w.k_pos⟩) = x := hT (4 * T) (by omega) _
  have hb : (tRun u w sel frame (4 * T)).1 ⟨0, w.k_pos⟩ = x := hT (4 * T) (by omega) _
  rw [ha, hb] at h0
  exact hfix x h0.symm

/-- **R2 at the model level** ([DAngelo2016Gathering] Theorem 6 p.166, per start). -/
theorem assembleTreeAsync_symmetric_not_solves :
    ∀ (u : assembleTreeAsync.Algo) (w : assembleTreeAsync.World),
      assembleTreeAsync.admits u w → TwoCentreSymmetric w → ¬ assembleTreeAsync.Solves u w := by
  intro u w hadm hs hsol
  obtain ⟨e, he⟩ := symmetric_not_gathers u w hadm hs
  exact he (hsol.2 e)

/-! ## Fairness: a rank that drops whenever one robot is selected reaches `0` -/

/-- If `r` never grows while `P` holds (and `P` is kept), and drops whenever robot `j` is
selected, then `r` reaches `0` for good. -/
theorem eventually_zero {k : ℕ} (sel : ℕ → Fin k) (hfair : ∀ j t, ∃ t', t ≤ t' ∧ sel t' = j)
    (j : Fin k) (P : ℕ → Prop) (r : ℕ → ℕ) (hP : ∀ t, P t → P (t + 1))
    (hmono : ∀ t, P t → r (t + 1) ≤ r t)
    (hdec : ∀ t, P t → sel t = j → 0 < r t → r (t + 1) < r t) :
    ∀ t₀, P t₀ → ∃ T, t₀ ≤ T ∧ ∀ t, T ≤ t → r t = 0 ∧ P t := by
  have stay : ∀ t₀, P t₀ → ∀ d, P (t₀ + d) ∧ r (t₀ + d) ≤ r t₀ := by
    intro t₀ h₀ d
    induction d with
    | zero => exact ⟨h₀, le_rfl⟩
    | succ d ih => exact ⟨hP _ ih.1, (hmono _ ih.1).trans ih.2⟩
  have main : ∀ m t₀, r t₀ = m → P t₀ → ∃ T, t₀ ≤ T ∧ ∀ t, T ≤ t → r t = 0 ∧ P t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro t₀ hm h₀
      obtain ⟨t', ht', hs⟩ := hfair j t₀
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht'
      obtain ⟨hP', hr'⟩ := stay t₀ h₀ d
      by_cases hz : r (t₀ + d) = 0
      · refine ⟨t₀ + d, ht', fun t ht => ?_⟩
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨h1, h2⟩ := stay (t₀ + d) hP' d'
        exact ⟨by omega, h1⟩
      · have hlt := hdec _ hP' hs (Nat.pos_of_ne_zero hz)
        obtain ⟨T, hT, hT'⟩ := ih (r (t₀ + d + 1)) (by omega) (t₀ + d + 1) rfl (hP _ hP')
        exact ⟨T, by omega, hT'⟩
  intro t₀ h₀
  exact main _ t₀ rfl h₀

/-! ## Instance checks -/

/-- The reversal `i ↦ n - 1 - i` of the path on `n` nodes, an automorphism. -/
def pathRev (n : ℕ) : pathGraph n ≃g pathGraph n where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    omega

@[simp] theorem pathRev_apply (n : ℕ) (x : Fin n) : pathRev n x = Fin.rev x := rfl

/-- **The automorphisms of `P₃` fix the middle node.** -/
theorem p3_fix (φ : pathGraph 3 ≃g pathGraph 3) : φ 1 = 1 := by
  have h := fun a b => (φ.map_adj_iff (v := a) (w := b))
  simp only [pathGraph_adj] at h
  have h01 := h 0 1; have h12 := h 1 2; have h02 := h 0 2
  have n01 : φ 0 ≠ φ 1 := fun e => by simpa using φ.injective e
  have n02 : φ 0 ≠ φ 2 := fun e => by simpa using φ.injective e
  have n12 : φ 1 ≠ φ 2 := fun e => by simpa using φ.injective e
  simp only [Fin.ext_iff, ne_eq] at *
  have b0 := (φ 0).isLt; have b1 := (φ 1).isLt; have b2 := (φ 2).isLt
  simp at h01 h12 h02
  have : ((φ 1 : Fin 3) : ℕ) = 1 := by omega
  simpa using this

/-- **The automorphisms of `P₄` are the identity and the reversal.** -/
theorem p4_auto (φ : pathGraph 4 ≃g pathGraph 4) :
    (∀ x, φ x = x) ∨ (∀ x, φ x = Fin.rev x) := by
  have h := fun a b => (φ.map_adj_iff (v := a) (w := b))
  simp only [pathGraph_adj] at h
  have h01 := h 0 1; have h12 := h 1 2; have h23 := h 2 3
  have h02 := h 0 2; have h03 := h 0 3; have h13 := h 1 3
  have n01 : φ 0 ≠ φ 1 := fun e => by simpa using φ.injective e
  have n02 : φ 0 ≠ φ 2 := fun e => by simpa using φ.injective e
  have n03 : φ 0 ≠ φ 3 := fun e => by simpa using φ.injective e
  have n12 : φ 1 ≠ φ 2 := fun e => by simpa using φ.injective e
  have n13 : φ 1 ≠ φ 3 := fun e => by simpa using φ.injective e
  have n23 : φ 2 ≠ φ 3 := fun e => by simpa using φ.injective e
  simp only [Fin.ext_iff, ne_eq] at *
  have b0 := (φ 0).isLt; have b1 := (φ 1).isLt; have b2 := (φ 2).isLt; have b3 := (φ 3).isLt
  simp at h01 h12 h23 h02 h03 h13
  have : ((φ 0 : ℕ) = 0 ∧ (φ 1 : ℕ) = 1 ∧ (φ 2 : ℕ) = 2 ∧ (φ 3 : ℕ) = 3) ∨
      ((φ 0 : ℕ) = 3 ∧ (φ 1 : ℕ) = 2 ∧ (φ 2 : ℕ) = 1 ∧ (φ 3 : ℕ) = 0) := by omega
  rcases this with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · left; intro x; fin_cases x <;> simp [a, b, c, d]
  · right; intro x; fin_cases x <;> simp [a, b, c, d]

/-- The occupied nodes of two robots. -/
theorem occupied_two {n : ℕ} (c : Fin 2 → Fin n) : occupied c = {c 0, c 1} := by
  ext x
  simp only [occupied, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two,
    Finset.mem_insert, Finset.mem_singleton]
  constructor <;> rintro (rfl | rfl) <;> simp

/-- The moves of the §4 strategy of [DAngelo2016Gathering] on the path `0 - 1 - 2 - 3`
(centres `1`, `2`; halves `{0, 1}`, `{2, 3}`) for the occupancies of at most two nodes.
Equal counts: the half whose string (root first, `0` occupied, `1` empty) is smaller moves
toward the other centre (`{0, 2}`: the half `{2, 3}`, string `01` < `10`, so `2 → 1`);
a half empty: the robots step to the centre of the other half; a symmetric occupancy
(`{0, 3}`, `{1, 2}`) or any other: stay. -/
def p4Move (occ : Finset (Fin 4)) (own : Fin 4) : Fin 4 :=
  if occ = {0, 2} ∧ own = 2 then 1
  else if occ = {1, 3} ∧ own = 1 then 2
  else if occ = {0, 1} ∧ own = 0 then 1
  else if occ = {2, 3} ∧ own = 3 then 2
  else if occ = {0} ∧ own = 0 then 1
  else if occ = {3} ∧ own = 3 then 2
  else own

theorem p4Move_valid (occ : Finset (Fin 4)) (own : Fin 4) :
    (pathGraph 4).Adj own (p4Move occ own) ∨ p4Move occ own = own := by
  unfold p4Move
  split_ifs with h1 h2 h3 h4 h5 h6
  · obtain ⟨-, rfl⟩ := h1; left; rw [pathGraph_adj]; decide
  · obtain ⟨-, rfl⟩ := h2; left; rw [pathGraph_adj]; decide
  · obtain ⟨-, rfl⟩ := h3; left; rw [pathGraph_adj]; decide
  · obtain ⟨-, rfl⟩ := h4; left; rw [pathGraph_adj]; decide
  · obtain ⟨-, rfl⟩ := h5; left; rw [pathGraph_adj]; decide
  · obtain ⟨-, rfl⟩ := h6; left; rw [pathGraph_adj]; decide
  · right; rfl

/-- **`p4Move` commutes with the reversal** (the strategy reads the tree, not the labels). -/
theorem p4Move_rev : ∀ a b : Fin 4,
    Fin.rev (p4Move {Fin.rev a, Fin.rev b} (Fin.rev a)) = p4Move {a, b} a ∧
    Fin.rev (p4Move {Fin.rev a, Fin.rev b} (Fin.rev b)) = p4Move {a, b} b := by
  decide

open Classical in
/-- The raw moves of the demo rule: the §4 strategy on the paths `P₃` (one centre, node `1`:
every robot steps to it) and `P₄` (`p4Move`); stay on every other graph. -/
noncomputable def demoRaw : (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n) → Fin n → Fin n
  | 3, G, _, own => if G = pathGraph 3 then 1 else own
  | 4, G, occ, own => if G = pathGraph 4 then p4Move occ own else own
  | _, _, _, own => own

open Classical in
/-- A raw move made a rule: a target that is not a neighbour is replaced by the own node. -/
noncomputable def TreeRule.clamp
    (f : (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n) → Fin n → Fin n) : TreeRule where
  move n G occ own := if G.Adj own (f n G occ own) then f n G occ own else own
  valid n G occ own := by
    split_ifs with h
    · exact Or.inl h
    · exact Or.inr rfl

theorem TreeRule.clamp_move
    (f : (n : ℕ) → SimpleGraph (Fin n) → Finset (Fin n) → Fin n → Fin n) {n : ℕ}
    {G : SimpleGraph (Fin n)} {occ : Finset (Fin n)} {own : Fin n}
    (h : G.Adj own (f n G occ own) ∨ f n G occ own = own) :
    (TreeRule.clamp f).move n G occ own = f n G occ own := by
  classical
  show (if G.Adj own (f n G occ own) then f n G occ own else own) = _
  split_ifs with ha
  · rfl
  · rcases h with h | h
    · exact absurd h ha
    · exact h.symm

/-- **The demo rule** (the §4 strategy on `P₃` and on `P₄`, see `demoRaw`). -/
noncomputable def demoRule : TreeRule := TreeRule.clamp demoRaw

/-- The rule that never moves. -/
def idleRule : TreeRule := ⟨fun _ _ _ own => own, fun _ _ _ _ => Or.inr rfl⟩

theorem demoRule_p3 (occ : Finset (Fin 3)) (x : Fin 3) :
    demoRule.move 3 (pathGraph 3) occ x = 1 := by
  have hraw : demoRaw 3 (pathGraph 3) occ x = 1 := by simp [demoRaw]
  show (TreeRule.clamp demoRaw).move 3 (pathGraph 3) occ x = 1
  rw [TreeRule.clamp_move _ (by rw [hraw, pathGraph_adj]; fin_cases x <;> simp), hraw]

theorem demoRule_p4 (occ : Finset (Fin 4)) (x : Fin 4) :
    demoRule.move 4 (pathGraph 4) occ x = p4Move occ x := by
  have hraw : demoRaw 4 (pathGraph 4) occ x = p4Move occ x := by simp [demoRaw]
  show (TreeRule.clamp demoRaw).move 4 (pathGraph 4) occ x = _
  rw [TreeRule.clamp_move _ (by rw [hraw]; exact p4Move_valid occ x), hraw]

theorem idle_dest (w : TreeInstance) (φ : w.G ≃g w.G) (c : Fin w.k → Fin w.n) (j : Fin w.k) :
    treeDest idleRule w φ c j = c j := by
  simp [treeDest, idleRule]

/-- **Under the idle rule nobody moves.** -/
theorem idle_never_moves (w : TreeInstance) (e : TreeAsyncExecution w idleRule) :
    ∀ t, e.pos t = w.start ∧ ∀ j, e.pending t j = none ∨ e.pending t j = some (w.start j) := by
  intro t
  induction t with
  | zero => exact ⟨e.start, fun j => Or.inl (e.pending_start j)⟩
  | succ t ih =>
    obtain ⟨hp, hq⟩ := ih
    have key : ∀ j, e.pos (t + 1) j = w.start j ∧
        (e.pending (t + 1) j = none ∨ e.pending (t + 1) j = some (w.start j)) := by
      intro j
      by_cases hj : j = e.sel t
      · rcases e.selected hj.symm with ⟨-, h1, h2⟩ | ⟨x, h0, h1, h2⟩
        · exact ⟨by rw [h1, hp], Or.inr (by rw [h2, idle_dest, hp])⟩
        · have hx : x = w.start j := by
            rcases hq j with h | h <;> rw [h0] at h
            · simp at h
            · exact Option.some.inj h
          exact ⟨by rw [h1, hx], Or.inl h2⟩
      · obtain ⟨h1, h2⟩ := e.other hj
        exact ⟨by rw [h1, hp], by rw [h2]; exact hq j⟩
    exact ⟨funext fun j => (key j).1, fun j => (key j).2⟩

/-! ### `P₂` with both nodes occupied: the class of Theorem 6 -/

/-- Two robots on the two nodes of `P₂`. -/
abbrev p2World : TreeInstance := ⟨2, pathGraph 2, pathGraph_isTree 1, 2, by norm_num, ![0, 1]⟩

theorem p2_ecc (v : Fin 2) : ecc (pathGraph 2) v = 1 := by
  have hd : ∀ a b : Fin 2, (pathGraph 2).dist a b = if a = b then 0 else 1 := by
    intro a b
    split_ifs with h
    · subst h; exact SimpleGraph.dist_self
    · rw [SimpleGraph.dist_eq_one_iff_adj, pathGraph_adj]
      fin_cases a <;> fin_cases b <;> simp_all
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    rw [hd]
    split_ifs <;> simp
  · have hne : v ≠ Fin.rev v := by fin_cases v <;> decide
    have h1 : (pathGraph 2).dist v (Fin.rev v) = 1 := by rw [hd]; simp [hne]
    calc 1 = (pathGraph 2).dist v (Fin.rev v) := h1.symm
      _ ≤ ecc (pathGraph 2) v :=
        Finset.le_sup (f := fun x => (pathGraph 2).dist v x) (Finset.mem_univ _)

theorem p2_admitted : assembleTreeAsync.admits idleRule p2World := by
  show Function.Injective ![(0 : Fin 2), 1]
  decide

/-- **`P₂` with both nodes occupied is in the class of Theorem 6.** -/
theorem p2_symmetric : TwoCentreSymmetric p2World := by
  have hall : ∀ x : Fin 2, ∃ j : Fin 2, (![0, 1] : Fin 2 → Fin 2) j = x :=
    fun x => ⟨x, by fin_cases x <;> rfl⟩
  refine ⟨0, 1, fun v => ?_, fun v => ?_, ?_, pathRev 2, rfl, fun v => Fin.rev_rev v,
    fun v => ⟨fun _ => hall _, fun _ => hall _⟩⟩
  · show ecc (pathGraph 2) 0 ≤ ecc (pathGraph 2) v
    rw [p2_ecc, p2_ecc]
  · show ecc (pathGraph 2) 1 ≤ ecc (pathGraph 2) v
    rw [p2_ecc, p2_ecc]
  · show (pathGraph 2).Adj 0 1
    rw [pathGraph_adj]
    decide

/-! ### `P₃` with robots on both leaves: a solver and a failing rule -/

/-- Two robots on the leaves `0`, `2` of `P₃`. -/
abbrev p3World : TreeInstance := ⟨3, pathGraph 3, pathGraph_isTree 2, 2, by norm_num, ![0, 2]⟩

theorem p3_admitted (u : TreeRule) : assembleTreeAsync.admits u p3World := by
  show Function.Injective ![(0 : Fin 3), 2]
  decide

theorem p3_dest (φ : pathGraph 3 ≃g pathGraph 3) (c : Fin 2 → Fin 3) (j : Fin 2) :
    treeDest demoRule p3World φ c j = 1 := by
  show φ.symm (demoRule.move 3 (pathGraph 3) _ _) = 1
  rw [demoRule_p3]
  exact φ.symm_apply_eq.2 (p3_fix φ).symm

/-- **The demo rule gathers `P₃` from its leaves under every asynchronous execution.** -/
theorem p3_demo_gathers (e : TreeAsyncExecution p3World demoRule) : Gathers e.pos := by
  have hinv : ∀ t j, e.pending t j = none ∨ e.pending t j = some 1 := by
    intro t
    induction t with
    | zero => exact fun j => Or.inl (e.pending_start j)
    | succ t ih =>
      intro j
      by_cases hj : j = e.sel t
      · rcases e.selected hj.symm with ⟨-, -, h⟩ | ⟨x, -, -, h⟩
        · exact Or.inr (by rw [h, p3_dest])
        · exact Or.inl h
      · rw [(e.other hj).2]
        exact ih j
  let r : Fin 2 → ℕ → ℕ := fun j t =>
    if e.pos t j = 1 then 0 else if e.pending t j = some 1 then 1 else 2
  have step : ∀ j t, r j (t + 1) ≤ r j t ∧ (e.sel t = j → 0 < r j t → r j (t + 1) < r j t) := by
    intro j t
    by_cases hj : j = e.sel t
    · rcases e.selected hj.symm with ⟨hq, hp, hq'⟩ | ⟨x, hq, hp, hq'⟩
      · have : r j (t + 1) = if e.pos t j = 1 then 0 else 1 := by
          simp only [r, hp, hq', p3_dest]; simp
        have h2 : r j t = if e.pos t j = 1 then 0 else 2 := by
          simp only [r, hq]; simp
        rw [this, h2]
        split_ifs <;> simp
      · have hx : x = 1 := by
          rcases hinv t j with h | h <;> rw [hq] at h
          · simp at h
          · exact Option.some.inj h
        have : r j (t + 1) = 0 := by simp only [r, hp, hx]; simp
        rw [this]
        exact ⟨Nat.zero_le _, fun _ h => h⟩
    · obtain ⟨h1, h2⟩ := e.other hj
      have : r j (t + 1) = r j t := by simp only [r, h1, h2]
      rw [this]
      exact ⟨le_rfl, fun h => absurd h.symm hj⟩
  have hT : ∀ j : Fin 2, ∃ T, ∀ t, T ≤ t → e.pos t j = 1 := by
    intro j
    obtain ⟨T, -, hT⟩ := eventually_zero e.sel e.fair j (fun _ => True) (r j)
      (fun _ _ => trivial) (fun t _ => (step j t).1) (fun t _ hs hp => (step j t).2 hs hp) 0
      trivial
    refine ⟨T, fun t ht => ?_⟩
    have h0 := (hT t ht).1
    simp only [r] at h0
    split_ifs at h0 with h
    exact h
  choose T hT using hT
  exact ⟨T 0 + T 1, 1, fun t ht j => hT j t (by fin_cases j <;> simp <;> omega)⟩

/-- **The idle rule fails on `P₃` from its leaves.** -/
theorem p3_idle_fails : ¬ treeSolves idleRule p3World := by
  intro h
  obtain ⟨T, x, hT⟩ := h.2 (rrExecution idleRule p3World)
  have h0 := hT T le_rfl 0
  have h1 := hT T le_rfl 1
  rw [(idle_never_moves _ _ T).1] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

/-! ### `P₄` with robots on `0` and `2`: the tie-break of §4 -/

/-- Two robots on the nodes `0` and `2` of `P₄` (equal counts, halves not isomorphic). -/
abbrev p4World : TreeInstance := ⟨4, pathGraph 4, pathGraph_isTree 3, 2, by norm_num, ![0, 2]⟩

theorem p4_admitted (u : TreeRule) : assembleTreeAsync.admits u p4World := by
  show Function.Injective ![(0 : Fin 4), 2]
  decide

/-- **`P₄` with robots on `0`, `2` is not in the class of Theorem 6.** -/
theorem p4_solvable : TreeSolvableStart p4World := by
  rintro ⟨c₁, c₂, -, -, hadj, σ, h1, -, hocc⟩
  rcases p4_auto σ with h | h
  · rw [h] at h1
    exact hadj.ne h1
  · obtain ⟨j, hj⟩ := (hocc (0 : Fin 4)).1 ⟨0, rfl⟩
    rw [h] at hj
    revert hj
    revert j
    decide

theorem p4_dest (φ : pathGraph 4 ≃g pathGraph 4) (c : Fin 2 → Fin 4) (j : Fin 2) :
    treeDest demoRule p4World φ c j = p4Move {c 0, c 1} (c j) := by
  show φ.symm (demoRule.move 4 (pathGraph 4) (occupied (fun i => φ (c i))) (φ (c j))) = _
  rw [demoRule_p4, occupied_two]
  rcases p4_auto φ with h | h
  · have hs : ∀ y, φ.symm y = y := fun y => φ.symm_apply_eq.2 (h y).symm
    simp only [h, hs]
  · have hs : ∀ y, φ.symm y = Fin.rev y := fun y => φ.symm_apply_eq.2 (by rw [h, Fin.rev_rev])
    simp only [h, hs]
    fin_cases j
    · exact (p4Move_rev (c 0) (c 1)).1
    · exact (p4Move_rev (c 0) (c 1)).2

/-- The reachable states of the demo run on `P₄`: positions `(a, b)`, pending `(x, y)`. -/
abbrev G4 (a b : Fin 4) (x y : Option (Fin 4)) : Prop :=
  ((a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1)) ∧ (y = none ∨ y = some 1) ∧
    (x = none ∨ x = some 0 ∨ x = some 1) ∧ (x = some 0 → a = 0) ∧ (x = some 1 → b = 1)

set_option synthInstance.maxSize 2000 in
theorem g4_look0 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), G4 a b x y → x = none →
    G4 a b (some (p4Move {a, b} a)) y := by decide

set_option synthInstance.maxSize 2000 in
theorem g4_move0 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), ∀ z : Fin 4, G4 a b x y →
    x = some z → G4 z b none y := by decide

set_option synthInstance.maxSize 2000 in
theorem g4_look1 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), G4 a b x y → y = none →
    G4 a b x (some (p4Move {a, b} b)) := by decide

set_option synthInstance.maxSize 2000 in
theorem g4_move1 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), ∀ z : Fin 4, G4 a b x y →
    y = some z → G4 a z x none := by decide

/-- The rank of robot `1` (start `2`). -/
def rk1 (b : Fin 4) (y : Option (Fin 4)) : ℕ := if b = 1 then 0 else if y = some 1 then 1 else 2

/-- The rank of robot `0` (start `0`). -/
def rk0 (a : Fin 4) (x : Option (Fin 4)) : ℕ :=
  if a = 1 then 0 else if x = some 1 then 1 else if x = none then 2 else 3

set_option synthInstance.maxSize 2000 in
theorem rk1_look1 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), G4 a b x y → y = none →
    rk1 b (some (p4Move {a, b} b)) ≤ rk1 b y ∧
      (0 < rk1 b y → rk1 b (some (p4Move {a, b} b)) < rk1 b y) := by decide

set_option synthInstance.maxSize 2000 in
theorem rk1_move1 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), ∀ z : Fin 4, G4 a b x y →
    y = some z → rk1 z none ≤ rk1 b y ∧ (0 < rk1 b y → rk1 z none < rk1 b y) := by decide

set_option synthInstance.maxSize 2000 in
theorem rk0_look0 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), G4 a b x y → b = 1 → x = none →
    rk0 a (some (p4Move {a, b} a)) ≤ rk0 a x ∧
      (0 < rk0 a x → rk0 a (some (p4Move {a, b} a)) < rk0 a x) := by decide

set_option synthInstance.maxSize 2000 in
theorem rk0_move0 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), ∀ z : Fin 4, G4 a b x y → b = 1 →
    x = some z → rk0 z none ≤ rk0 a x ∧ (0 < rk0 a x → rk0 z none < rk0 a x) := by decide

set_option synthInstance.maxSize 2000 in
theorem g4_stay1 : ∀ a b : Fin 4, ∀ x y : Option (Fin 4), ∀ z : Fin 4, G4 a b x y → b = 1 →
    y = some z → z = 1 := by decide

theorem rk1_zero : ∀ b : Fin 4, ∀ y : Option (Fin 4), rk1 b y = 0 → b = 1 := by decide

theorem rk0_zero : ∀ a : Fin 4, ∀ x : Option (Fin 4), rk0 a x = 0 → a = 1 := by decide

/-- One step of an execution on `P₄`: robot `0` or robot `1` looks or moves. -/
theorem p4_step (e : TreeAsyncExecution p4World demoRule) (t : ℕ) :
    (e.sel t = 0 ∧ e.pending t 0 = none ∧ e.pos (t + 1) 0 = e.pos t 0 ∧
      e.pos (t + 1) 1 = e.pos t 1 ∧
      e.pending (t + 1) 0 = some (p4Move {e.pos t 0, e.pos t 1} (e.pos t 0)) ∧
      e.pending (t + 1) 1 = e.pending t 1) ∨
    (e.sel t = 0 ∧ ∃ z, e.pending t 0 = some z ∧ e.pos (t + 1) 0 = z ∧
      e.pos (t + 1) 1 = e.pos t 1 ∧ e.pending (t + 1) 0 = none ∧
      e.pending (t + 1) 1 = e.pending t 1) ∨
    (e.sel t = 1 ∧ e.pending t 1 = none ∧ e.pos (t + 1) 0 = e.pos t 0 ∧
      e.pos (t + 1) 1 = e.pos t 1 ∧ e.pending (t + 1) 0 = e.pending t 0 ∧
      e.pending (t + 1) 1 = some (p4Move {e.pos t 0, e.pos t 1} (e.pos t 1))) ∨
    (e.sel t = 1 ∧ ∃ z, e.pending t 1 = some z ∧ e.pos (t + 1) 0 = e.pos t 0 ∧
      e.pos (t + 1) 1 = z ∧ e.pending (t + 1) 0 = e.pending t 0 ∧
      e.pending (t + 1) 1 = none) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain hs | hs : e.sel t = 0 ∨ e.sel t = 1 := by
    generalize e.sel t = s
    fin_cases s <;> simp
  · have ho := e.other (j := 1) (by rw [hs]; exact h01.symm)
    rcases e.selected hs with ⟨hq, hp, hq'⟩ | ⟨z, hq, hp, hq'⟩
    · exact Or.inl ⟨hs, hq, hp, ho.1, by rw [hq', p4_dest], ho.2⟩
    · exact Or.inr (Or.inl ⟨hs, z, hq, hp, ho.1, hq', ho.2⟩)
  · have ho := e.other (j := 0) (by rw [hs]; exact h01)
    rcases e.selected hs with ⟨hq, hp, hq'⟩ | ⟨z, hq, hp, hq'⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hs, hq, ho.1, hp, ho.2, by rw [hq', p4_dest]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hs, z, hq, ho.1, hp, ho.2, hq'⟩))

theorem p4_inv (e : TreeAsyncExecution p4World demoRule) :
    ∀ t, G4 (e.pos t 0) (e.pos t 1) (e.pending t 0) (e.pending t 1) := by
  intro t
  induction t with
  | zero =>
    rw [e.start, e.pending_start, e.pending_start]
    decide
  | succ t ih =>
    rcases p4_step e t with ⟨-, hq, h0, h1, h2, h3⟩ | ⟨-, z, hq, h0, h1, h2, h3⟩ |
        ⟨-, hq, h0, h1, h2, h3⟩ | ⟨-, z, hq, h0, h1, h2, h3⟩
    · rw [h0, h1, h2, h3]; exact g4_look0 _ _ _ _ ih hq
    · rw [h0, h1, h2, h3]; exact g4_move0 _ _ _ _ z ih hq
    · rw [h0, h1, h2, h3]; exact g4_look1 _ _ _ _ ih hq
    · rw [h0, h1, h2, h3]; exact g4_move1 _ _ _ _ z ih hq

/-- **The demo rule gathers `P₄` from `{0, 2}` under every asynchronous execution**: robot `1`
(on the centre `2`, the smaller half) steps to `1`; then robot `0` steps to `1`. -/
theorem p4_demo_gathers (e : TreeAsyncExecution p4World demoRule) : Gathers e.pos := by
  have I := p4_inv e
  have h01 : ¬ ((0 : Fin 2) = 1) := by decide
  have step1 : ∀ t, rk1 (e.pos (t + 1) 1) (e.pending (t + 1) 1) ≤ rk1 (e.pos t 1) (e.pending t 1)
      ∧ (e.sel t = 1 → 0 < rk1 (e.pos t 1) (e.pending t 1) →
        rk1 (e.pos (t + 1) 1) (e.pending (t + 1) 1) < rk1 (e.pos t 1) (e.pending t 1)) := by
    intro t
    rcases p4_step e t with ⟨hs, hq, h0, h1, h2, h3⟩ | ⟨hs, z, hq, h0, h1, h2, h3⟩ |
        ⟨hs, hq, h0, h1, h2, h3⟩ | ⟨hs, z, hq, h0, h1, h2, h3⟩
    · rw [h1, h3]; exact ⟨le_rfl, fun h => absurd (hs.symm.trans h) h01⟩
    · rw [h1, h3]; exact ⟨le_rfl, fun h => absurd (hs.symm.trans h) h01⟩
    · rw [h1, h3]
      exact ⟨(rk1_look1 _ _ _ _ (I t) hq).1, fun _ => (rk1_look1 _ _ _ _ (I t) hq).2⟩
    · rw [h1, h3]
      exact ⟨(rk1_move1 _ _ _ _ _ (I t) hq).1, fun _ => (rk1_move1 _ _ _ _ _ (I t) hq).2⟩
  have stay : ∀ t, e.pos t 1 = 1 → e.pos (t + 1) 1 = 1 := by
    intro t ht
    rcases p4_step e t with ⟨-, -, -, h1, -, -⟩ | ⟨-, z, -, -, h1, -, -⟩ |
        ⟨-, -, -, h1, -, -⟩ | ⟨-, z, hq, -, h1, -, -⟩
    · rw [h1, ht]
    · rw [h1, ht]
    · rw [h1, ht]
    · rw [h1]; exact g4_stay1 _ _ _ _ _ (I t) ht hq
  have step0 : ∀ t, e.pos t 1 = 1 →
      rk0 (e.pos (t + 1) 0) (e.pending (t + 1) 0) ≤ rk0 (e.pos t 0) (e.pending t 0) ∧
      (e.sel t = 0 → 0 < rk0 (e.pos t 0) (e.pending t 0) →
        rk0 (e.pos (t + 1) 0) (e.pending (t + 1) 0) < rk0 (e.pos t 0) (e.pending t 0)) := by
    intro t ht
    rcases p4_step e t with ⟨hs, hq, h0, h1, h2, h3⟩ | ⟨hs, z, hq, h0, h1, h2, h3⟩ |
        ⟨hs, hq, h0, h1, h2, h3⟩ | ⟨hs, z, hq, h0, h1, h2, h3⟩
    · rw [h0, h2]
      exact ⟨(rk0_look0 _ _ _ _ (I t) ht hq).1, fun _ => (rk0_look0 _ _ _ _ (I t) ht hq).2⟩
    · rw [h0, h2]
      exact ⟨(rk0_move0 _ _ _ _ _ (I t) ht hq).1, fun _ => (rk0_move0 _ _ _ _ _ (I t) ht hq).2⟩
    · rw [h0, h2]; exact ⟨le_rfl, fun h => absurd (hs.symm.trans h) (Ne.symm h01)⟩
    · rw [h0, h2]; exact ⟨le_rfl, fun h => absurd (hs.symm.trans h) (Ne.symm h01)⟩
  obtain ⟨T1, -, hT1⟩ := eventually_zero e.sel e.fair 1 (fun _ => True)
    (fun t => rk1 (e.pos t 1) (e.pending t 1)) (fun _ _ => trivial) (fun t _ => (step1 t).1)
    (fun t _ hs hp => (step1 t).2 hs hp) 0 trivial
  have hb : e.pos T1 1 = 1 := rk1_zero _ _ (hT1 T1 le_rfl).1
  obtain ⟨T0, -, hT0⟩ := eventually_zero e.sel e.fair 0 (fun t => e.pos t 1 = 1)
    (fun t => rk0 (e.pos t 0) (e.pending t 0)) stay (fun t ht => (step0 t ht).1)
    (fun t ht hs hp => (step0 t ht).2 hs hp) T1 hb
  refine ⟨T0, 1, fun t ht j => ?_⟩
  obtain ⟨h0, h1⟩ := hT0 t ht
  fin_cases j
  · exact rk0_zero _ _ h0
  · exact h1

/-! ## The instance checks at the model level -/

/-- **R1's class is met**: `P₄` with robots on `0`, `2` is admitted, outside the class of
Theorem 6, and gathered by the demo rule (the §4 tie-break) under every execution. -/
theorem treeSolvable_met : ∃ (u : assembleTreeAsync.Algo) (w : assembleTreeAsync.World),
    assembleTreeAsync.admits u w ∧ TreeSolvableStart w ∧ assembleTreeAsync.Solves u w :=
  ⟨demoRule, p4World, p4_admitted demoRule, p4_solvable, p4_admitted demoRule, p4_demo_gathers⟩

/-- **R2's class is inhabited**: `P₂` with both nodes occupied is admitted and in the class of
Theorem 6. -/
theorem twoCentreSymmetric_inhabited : ∃ (u : assembleTreeAsync.Algo)
    (w : assembleTreeAsync.World), assembleTreeAsync.admits u w ∧ TwoCentreSymmetric w :=
  ⟨idleRule, p2World, p2_admitted, p2_symmetric⟩

/-- **The model tells a solver from a failing rule**: on `P₃` with robots on both leaves the
demo rule (every robot steps to the centre) solves, the idle rule fails. -/
theorem p3_demo : assembleTreeAsync.admits demoRule p3World ∧
    assembleTreeAsync.Solves demoRule p3World ∧ ¬ assembleTreeAsync.Solves idleRule p3World :=
  ⟨p3_admitted demoRule, ⟨p3_admitted demoRule, p3_demo_gathers⟩, p3_idle_fails⟩

end MobilityMatters.Assemble.ObliviousTreeAsync
