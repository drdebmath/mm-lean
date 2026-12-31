module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination.Lemmas
public import Mathlib.Tactic.Ring.Basic

@[expose] public section

/-!
# Lower bounds for exclusive perpetual exploration of a ring

**Linkage to the survey (artifact audit, hub task 330).**  Class: a result in its own model (the
FSYNC model of [BMPT10]) and a supporting lemma file.  User: `Survey/ObliviousExploration/Proofs.lean`
(`no_perpetual_exploration_evenlySpaced` for `lb_agents_ring_exclusive_perpetual_vacuous` and
`_small_vacuous`: the rows `obligation_lb_Blin2010Exclusive_ring_exclusive_perpetual_0`/`_1`,
recorded there as proved **vacuously**, in a library model, not over the generated model);
`Theorems/RingExclusiveMultiple10.lean` builds on its model.  Reachable (root import).

This file formalises the two lower bounds of `proof/ring-exclusive-multiple-3.md` (the report
"Exclusive perpetual exploration of rings whose size is a multiple of 3"), in the model of
Blin, Milani, Potop-Butucaru and Tixeuil [BMPT10] and of the survey's variant
`oblivious-exploration / ring-exclusive-perpetual`.

> **Lemma A** (evenly spaced; [Ilc19, Lemma 1], adapted to "every robot visits every node").
> If `k ∣ n` and `k < n`, then `k` robots fail.
>
> **Lemma B** (even `k`; stated by [Ilc19] from [BMPT10]). If `k` is even and `k < n`, then `k`
> robots fail.

Both lower bounds hold already under FSYNC, hence also under SSYNC and ASYNC: the adversary
plays FSYNC in both proofs, and an FSYNC execution is a special ASYNC execution.

## The model

* **Ring.** An anonymous, unoriented ring of `n` nodes, written `ZMod n`. The two neighbours of a
  node are its clockwise and its counterclockwise neighbour; the ring has no orientation that the
  robots share, and the *reflection* `σ_a x = a - x` is the symmetry of the ring used below.
* **Robots.** `k` anonymous, oblivious robots, numbered in clockwise order.
* **Visibility.** Full visibility: a robot sees the whole ring. Its *view* is the ring seen from
  its node, that is the two readings of the gaps (the numbers of empty nodes between consecutive
  robots) in the two directions, given as an unordered pair. The two readings of a robot `i` are
  `readF c i` (clockwise) and `readB c i` (counterclockwise); they are equal exactly when the
  view is symmetric, that is when the robot cannot tell its two sides apart.
* **Algorithm.** An algorithm maps a view to *stay*, or to *move towards the first side*, or to
  *move towards the second side*. Since the view is an unordered pair of readings, the decision
  must not depend on the order in which the two readings are presented; this is the field
  `Algo.consistent`. The direction of a move is then determined by the *content* of the view,
  except when the view is symmetric: there the scheduler chooses the direction, as in
  [Flocchini2013Ring] and [BMPT10].
* **Scheduler.** FSYNC: in every round every robot looks, computes and moves. The scheduler
  chooses, for every robot with a symmetric view, the direction of its move.
* **Exclusive.** No two robots are ever on one node, and no two robots ever cross one edge in
  opposite directions.
* **Exclusive perpetual exploration.** Every robot visits every node infinitely often, and the
  execution is exclusive.

The *configuration* records the node of every robot and, separately, the gaps between
consecutive robots. The two agree as long as no two robots have exchanged places across an edge
(which is a violation of exclusivity); keeping them apart is what lets the view be read off a
configuration in which two robots have met.

## The proof, in outline

* **Lemma A.** From the evenly spaced start all the views are equal and symmetric, so all the
  robots make the same decision and the scheduler chooses their direction. The adversary sends
  all the robots clockwise in the even rounds and counterclockwise in the odd rounds: the
  configuration stays evenly spaced (the gaps are `m - 1 ≥ 1`, so no two robots ever meet and no
  two ever cross an edge), and every robot visits only the two nodes it oscillates between.
  Since `n ≥ 3`, one of them never visits some node.
* **Lemma B.** From a symmetric start, the two robots that are mirror images of each other have
  mirror images of each other's views, hence the same decision, hence mirror images of each
  other's moves: the scheduler sends them in opposite directions when their view is symmetric,
  and the content-determined directions are opposite when it is not. The adversary therefore
  keeps the configuration symmetric. A robot that reaches a node of the axis reaches it together
  with its mirror image, which is a collision; a robot that crosses an edge of the axis crosses
  it together with its mirror image, which is forbidden. So in an exclusive execution no robot
  ever leaves the half of the ring it started in, and some node is never visited.

## What is formalised, and what is not

* **Lemma A** is proved in full: `no_perpetual_exploration_evenlySpaced`.
* **Lemma B** is proved for a symmetric configuration whose axis meets a node of the ring (the
  case of an odd number of nodes, and of an even number of nodes whose axis passes through two
  nodes): `no_perpetual_exploration_symmetric`. The second case of the report, in which the axis
  of an even ring crosses two *edges* and the argument is that a robot that crosses such an edge
  swaps with its mirror image, is **not** formalised here: it needs a description of the two
  halves of the ring, which the configuration of this file does not carry.
* The *construction* of the symmetric starting configuration (the report places the `k` robots in
  `k/2` mirror pairs avoiding the axis) is not formalised either: the theorems below are stated
  for every configuration that is symmetric in the two senses `Symmetric` and `Palindromic`, so
  they apply to the configuration the report constructs.
* The exclusivity of the adversary's executions is not proved (the "no two robots cross one
  edge" part); the theorems show that the executions do not explore the ring perpetually, which
  is what the lower bounds need, and the sanity lemma `run_evenlySpaced_distinct` shows that the
  robots of the execution of Lemma A never meet.

## Correspondence

| proof by hand (`proof/ring-exclusive-multiple-3.md`) | Lean declaration | status |
| --- | --- | --- |
| §1 the model: the ring, the robots, the view, the algorithm, the scheduler | `Config`, `readF`, `readB`, `Algo`, `dirOf`, `disp`, `step`, `Execution` | defined |
| Lemma A: the evenly spaced configuration | `evenlySpaced` | defined |
| Lemma A: "all the robots have the same symmetric view" | `readF_evenlySpaced`, `readB_evenlySpaced`, `symmetricView_evenlySpaced` | proved |
| Lemma A: "if it says 'move', the FSYNC scheduler moves all robots clockwise in odd rounds and counterclockwise in even rounds" | `evenSched`, `evenDisp`, `evenShift` | defined (remark: the code moves clockwise when `t % 2 = 0`, i.e. in the even rounds of a run numbered from `0`, and counterclockwise in the odd ones; the report does not say whether its rounds start at `0` or `1`, and the argument does not depend on which parity goes clockwise: every robot alternates between two nodes either way) |
| Lemma A: "the configuration stays evenly spaced" | `run_move` | proved |
| Lemma A: "if the algorithm says 'stay', nothing ever moves" | `run_stay` | proved |
| Lemma A: "each robot visits only 2 nodes" | `run_move`, `no_perpetual_exploration_evenlySpaced` | proved |
| Lemma A (sanity): the robots never meet | `evenlySpaced_nodes_ne`, `run_evenlySpaced_distinct` | proved |
| Lemma A: the conclusion | `no_perpetual_exploration_evenlySpaced` | proved |
| Lemma B: the start (mirror pairs, no robot on the axis) | `Symmetric`, `Palindromic` | defined (hypotheses of the theorem) |
| Lemma B: "twins `x` and `σ(x)` have mirrored views" | `palindromic_zmod`, `readF_twin`, `readF_twin'` | proved |
| Lemma B: "the scheduler picks mirrored directions" | `symmSched`, `symmSched_twin`, `disp_asym`, `disp_twin` | `symmSched` defined; `symmSched_twin`, `disp_asym`, `disp_twin` proved |
| Lemma B: "the scheduler keeps the configuration `σ`-symmetric" | `step_symmetric`, `run_symmetric` | proved |
| Lemma B: "a robot that enters `w` does so together with its twin, which is a collision" | `no_perpetual_exploration_symmetric` | proved |
| Lemma B: "a robot that crosses `e_i` swaps with its twin" | — | not formalised |
| Lemma B: the conclusion | `no_perpetual_exploration_symmetric` | proved (axis meeting a node) |
-/

namespace MobilityMatters.Theorems.RingExclusiveLowerBounds

open Finset

variable {n k : ℕ}

/-! ## The ring -/

/-- The reflection of the ring about the axis `a`: it sends the node `x` to `a - x`. The axis of
`σ_a` is the set of points fixed by it: for odd `n` it contains one node, for even `n` it
contains two nodes or crosses two edges. -/
def refl (a x : ZMod n) : ZMod n := a - x

/-! ## The index of a robot -/

/-- The robots are numbered `0, …, k-1` in clockwise order; `finZMod` identifies the number of a
robot with its residue modulo `k`, which is what makes the cyclic arithmetic (the successor, the
mirror image) easy. -/
def finZMod (k : ℕ) (hk : 0 < k) : Fin k ≃ ZMod k := by
  letI : NeZero k := NeZero.of_pos hk
  exact
    { toFun := fun v => ((v.val : ℕ) : ZMod k)
      invFun := fun z => ⟨z.val, ZMod.val_lt z⟩
      left_inv := by
        intro v
        apply Fin.ext
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt v.isLt]
      right_inv := by
        intro z
        apply ZMod.val_injective k
        simp [ZMod.val_natCast, Nat.mod_eq_of_lt (ZMod.val_lt z)] }

/-- The index of a robot, as a residue modulo `k`. -/
def zidx {k : ℕ} (hk : 0 < k) (i : Fin k) : ZMod k := (finZMod k hk) i

/-- The robot with a given index. -/
def ofzidx {k : ℕ} (hk : 0 < k) (z : ZMod k) : Fin k := (finZMod k hk).symm z

@[simp] theorem zidx_ofzidx {k : ℕ} (hk : 0 < k) (z : ZMod k) : zidx hk (ofzidx hk z) = z := by
  simp [zidx, ofzidx, Equiv.apply_symm_apply]

@[simp] theorem ofzidx_zidx {k : ℕ} (hk : 0 < k) (i : Fin k) : ofzidx hk (zidx hk i) = i := by
  simp [zidx, ofzidx, Equiv.symm_apply_apply]

/-- The clockwise successor of a robot: robot `i+1` is the next robot clockwise. -/
def csucc {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k := ofzidx hk (zidx hk i + 1)

/-- The robot just before `i` clockwise. -/
def cprev {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k := ofzidx hk (zidx hk i - 1)

/-- The mirror image of a robot in a symmetric configuration: the robots are numbered clockwise
and a reflection reverses that order, so the mirror image of robot `i` is robot `k-1-i`. -/
def twin {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k := ⟨k - 1 - i.val, by omega⟩

/-- The index of a robot is its number modulo `k`. -/
theorem zidx_eq {k : ℕ} (hk : 0 < k) (i : Fin k) : zidx hk i = ((i.val : ℕ) : ZMod k) := rfl

@[simp] theorem zidx_csucc {k : ℕ} (hk : 0 < k) (i : Fin k) :
    zidx hk (csucc hk i) = zidx hk i + 1 := by
  simp only [csucc, zidx_ofzidx]

@[simp] theorem zidx_cprev {k : ℕ} (hk : 0 < k) (i : Fin k) :
    zidx hk (cprev hk i) = zidx hk i - 1 := by
  simp only [cprev, zidx_ofzidx]

@[simp] theorem zidx_twin {k : ℕ} (hk : 0 < k) (i : Fin k) :
    zidx hk (twin hk i) = -1 - zidx hk i := by
  have hk1 : ((k - 1 : ℕ) : ZMod k) = -1 := by
    have h2 : (k - 1 : ℕ) = (k : ℕ) - 1 := by omega
    rw [h2, Nat.cast_sub (by omega), ZMod.natCast_self k]
    ring
  have h1 : ((k - 1 - i.val : ℕ) : ZMod k) = -1 - (i.val : ZMod k) := by
    have h2 : (k - 1 - i.val : ℕ) = (k - 1) - i.val := by omega
    rw [h2, Nat.cast_sub (by omega), hk1]
  have h2 : zidx hk (twin hk i) = ((k - 1 - i.val : ℕ) : ZMod k) := by
    rw [zidx_eq]
    rfl
  rw [h2, h1, zidx_eq]

/-- The mirror image of a robot is a different robot, when the number of robots is even. -/
theorem twin_ne_self {k : ℕ} (hk : 0 < k) (he : Even k) (i : Fin k) : twin hk i ≠ i := by
  intro h
  have h1 : i.val = k - 1 - i.val := by
    have h2 := congrArg Fin.val h
    simpa [twin] using h2.symm
  obtain ⟨r, hr⟩ := he
  omega

theorem csucc_injective {k : ℕ} (hk : 0 < k) : Function.Injective (csucc hk) := by
  intro i j h
  have h' : zidx hk (csucc hk i) = zidx hk (csucc hk j) := congrArg (zidx hk) h
  simp only [zidx_csucc] at h'
  have h'' : zidx hk i = zidx hk j := by linear_combination h'
  rw [← ofzidx_zidx hk i, ← ofzidx_zidx hk j, h'']

theorem csucc_cprev {k : ℕ} (hk : 0 < k) (i : Fin k) : csucc hk (cprev hk i) = i := by
  have h2 : zidx hk (csucc hk (cprev hk i)) = zidx hk i := by simp [csucc]
  calc csucc hk (cprev hk i) = ofzidx hk (zidx hk (csucc hk (cprev hk i))) :=
      (ofzidx_zidx hk _).symm
    _ = ofzidx hk (zidx hk i) := by rw [h2]
    _ = i := ofzidx_zidx hk i

theorem csucc_surjective {k : ℕ} (hk : 0 < k) : Function.Surjective (csucc hk) := by
  intro i
  exact ⟨cprev hk i, csucc_cprev hk i⟩

/-! ## Configurations -/

-- atlas: mobile-agents-on-graphs/topology/ring
-- atlas: mobile-agents-on-graphs/ids/anonymous
-- atlas: mobile-agents-on-graphs/direction/undirected
-- atlas: mobile-agents-on-graphs/dynamics/static
-- atlas: mobile-agents-on-graphs/communication/global
/-- **A configuration of `k` anonymous robots on a ring of `n` nodes.** The robots are numbered in
clockwise order. `nodes i` is the node of robot `i`; `gaps i` is the number of empty nodes
between robot `i` and robot `i+1` (cyclically), which is what the robots see; `hsum` says that
the robots and the gaps fill the ring.

The two fields agree whenever the robots have never exchanged places across an edge. Keeping
them apart is what allows the view of a robot to be read off a configuration in which two robots
have met: at that point the cyclic order of the robots is no longer the one of the nodes. -/
structure Config (n k : ℕ) where
  /-- the node of every robot -/
  nodes : Fin k → ZMod n
  /-- the number of empty nodes between robot `i` and robot `i+1`, clockwise -/
  gaps : Fin k → ℤ
  /-- the robots and the gaps fill the ring -/
  hsum : (∑ i : Fin k, (gaps i + 1)) = (n : ℤ)

/-- The robots of the configuration are on distinct nodes. -/
def NodesDistinct {n k : ℕ} (c : Config n k) : Prop := Function.Injective c.nodes

/-- The first robot. -/
def robot0 {k : ℕ} (hk : 0 < k) : Fin k := ⟨0, hk⟩

/-! ## The view of a robot -/

/-- The gaps read by robot `i` in the clockwise direction: the gap after robot `i`, then the gap
after its clockwise successor, and so on, `k` times. -/
def readF {n k : ℕ} (hk : 0 < k) (c : Config n k) (i : Fin k) : Fin k → ℤ :=
  fun j => c.gaps (ofzidx hk (zidx hk i + zidx hk j))

/-- The robot that comes just before `j` in the clockwise order. -/
def prevFin {k : ℕ} (j : Fin k) : Fin k := ⟨k - 1 - j.val, by omega⟩

/-- The reversal of a reading. -/
def rev {k : ℕ} (f : Fin k → ℤ) : Fin k → ℤ := fun j => f (prevFin j)

/-- The gaps read by robot `i` in the counterclockwise direction: the reversal of `readF`. -/
def readB {n k : ℕ} (hk : 0 < k) (c : Config n k) (i : Fin k) : Fin k → ℤ :=
  rev (readF hk c i)

/-- The view of robot `i` is symmetric: the two readings are equal, so the robot cannot tell its
two sides apart. -/
def SymmetricView {n k : ℕ} (hk : 0 < k) (c : Config n k) (i : Fin k) : Prop :=
  readF hk c i = readB hk c i

/-! ## Algorithms -/

/-- What a robot does after looking: it stays, or it moves towards the first of the two sides of
its view, or towards the second. -/
inductive Act where
  /-- stay put -/
  | stay
  /-- move towards the first side of the view -/
  | first
  /-- move towards the second side of the view -/
  | second
  deriving DecidableEq, BEq

namespace Act

/-- Exchanging the two sides of a view. -/
def swap : Act → Act
  | .stay => .stay
  | .first => .second
  | .second => .first

@[simp] theorem swap_swap (a : Act) : a.swap.swap = a := by cases a <;> rfl

@[simp] theorem swap_stay : Act.stay.swap = Act.stay := rfl

@[simp] theorem swap_first : Act.first.swap = Act.second := rfl

@[simp] theorem swap_second : Act.second.swap = Act.first := rfl

end Act

-- atlas: mobile-agents-on-graphs/algorithm/deterministic
/-- **An algorithm for oblivious robots on a ring.** It is given the two readings of its view, in
some order, and decides to stay, or to move towards the first of the two sides of the view, or
towards the second.

The field `consistent` says that the decision does not depend on the order in which the two
readings are presented: this is what makes the decision a function of the *view*, which is an
unordered pair of readings, and what makes the direction of a move a property of the
configuration rather than of the frame of the robot. -/
structure Algo (k : ℕ) where
  /-- the decision on a view, given as the two readings of it -/
  decide : (Fin k → ℤ) → (Fin k → ℤ) → Act
  /-- the decision does not depend on the order of the two readings -/
  consistent : ∀ v w, v ≠ w → decide w v = (decide v w).swap

/-- The direction of the move of a robot: `true` is clockwise. The direction is determined by the
content of the view, unless the view is symmetric, in which case the scheduler chooses it. -/
def dirOf {k : ℕ} (act : Act) (v w : Fin k → ℤ) (sched : Bool) : Bool :=
  if v = w then sched else act == .first

/-! ## One round -/

/-- The displacement of robot `i` in one round: `0` if it stays, `+1` if it moves clockwise, `-1`
if it moves counterclockwise. -/
def disp {n k : ℕ} (hk : 0 < k) (A : Algo k) (c : Config n k) (sched : Fin k → Bool)
    (i : Fin k) : ℤ :=
  match A.decide (readF hk c i) (readB hk c i) with
  | .stay => 0
  | act => if dirOf act (readF hk c i) (readB hk c i) (sched i) then 1 else -1

/-- Summing over the cyclic successors is the same as summing over the robots. -/
theorem sum_csucc {k : ℕ} (hk : 0 < k) (f : Fin k → ℤ) :
    (∑ j : Fin k, f (csucc hk j)) = ∑ i : Fin k, f i := by
  classical
  rw [Finset.sum_bij (s := (Finset.univ : Finset (Fin k))) (t := (Finset.univ : Finset (Fin k)))
    (f := fun j => f (csucc hk j)) (g := fun i => f i)
    (fun a _ => csucc hk a) (fun _ _ => Finset.mem_univ _)
    (fun a₁ _ a₂ _ h => csucc_injective hk h)
    (fun b _ => ⟨cprev hk b, Finset.mem_univ _, csucc_cprev hk b⟩)
    (fun a _ => rfl)]

/-- The configuration after one FSYNC round. Every robot moves at most one step; the gap between
robot `j` and robot `j+1` shrinks by one when robot `j` moves clockwise and grows by one when
robot `j+1` does. -/
def step {n k : ℕ} (hk : 0 < k) (A : Algo k) (c : Config n k) (sched : Fin k → Bool) :
    Config n k where
  nodes := fun i => c.nodes i + ((disp hk A c sched i : ℤ) : ZMod n)
  gaps := fun j => c.gaps j - disp hk A c sched j + disp hk A c sched (csucc hk j)
  hsum := by
    have h : (∑ j : Fin k, (disp hk A c sched (csucc hk j) - disp hk A c sched j)) = 0 := by
      rw [Finset.sum_sub_distrib, sum_csucc hk]
      simp
    calc (∑ i : Fin k, (c.gaps i - disp hk A c sched i + disp hk A c sched (csucc hk i) + 1))
        = ∑ i : Fin k, (c.gaps i + 1 + (disp hk A c sched (csucc hk i) - disp hk A c sched i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
      _ = n := by rw [Finset.sum_add_distrib, c.hsum, h]; simp

/-! ## Executions and goals -/

-- atlas: oblivious-exploration/scheduler/fsync
-- atlas: mobile-agents-on-graphs/faults/none
/-- **An FSYNC execution.** In each round every robot looks at the configuration, computes, and
moves; the scheduler chooses, for every robot whose view is symmetric, the direction of its move
(the strategy `sched` may depend on the round and on the configuration). -/
structure Execution {n k : ℕ} (hk : 0 < k) (A : Algo k) (c₀ : Config n k) where
  /-- the configurations -/
  conf : ℕ → Config n k
  /-- the scheduler's strategy -/
  sched : ℕ → Config n k → Fin k → Bool
  /-- the initial configuration -/
  start : conf 0 = c₀
  /-- the rounds -/
  step : ∀ t, conf (t + 1) = step hk A (conf t) (sched t (conf t))

variable {hk : 0 < k} {A : Algo k} {c₀ : Config n k}

/-- Two robots cross one edge in opposite directions: robot `i` leaves the node of robot `j` while
robot `j` takes it. -/
def Cross {n k : ℕ} (c c' : Config n k) (i j : Fin k) : Prop :=
  c.nodes j = c'.nodes i ∧ c.nodes i = c'.nodes j

/-- The round from `c` to `c'` is exclusive: no two robots are on the same node afterwards, and
no two robots cross one edge in opposite directions. -/
def Exclusive {n k : ℕ} (c c' : Config n k) : Prop :=
  Function.Injective c'.nodes ∧ ∀ i j, i ≠ j → ¬ Cross c c' i j

/-- Every node is visited by every robot infinitely often. -/
def ExploresPerpetually {n k : ℕ} {hk : 0 < k} {A : Algo k} {c₀ : Config n k}
    (e : Execution hk A c₀) : Prop :=
  ∀ x : ZMod n, ∀ t, ∀ i, ∃ t' ≥ t, (e.conf t').nodes i = x

-- atlas: oblivious-exploration/goal/exclusive-perpetual
/-- **Exclusive perpetual exploration** [BMPT10; Ilc19, §2.1]: every robot visits every node
infinitely often, no two robots are ever on one node, and no two robots ever cross one edge in
opposite directions. -/
def ExclusivePerpetualExploration {n k : ℕ} {hk : 0 < k} {A : Algo k} {c₀ : Config n k}
    (e : Execution hk A c₀) : Prop :=
  (∀ t, Exclusive (e.conf t) (e.conf (t + 1))) ∧ ExploresPerpetually e

/-! ## The execution of the adversary -/

/-- The configurations of an execution, given the scheduler's strategy. -/
def run {n k : ℕ} (hk : 0 < k) (A : Algo k) (c₀ : Config n k)
    (sched : ℕ → Config n k → Fin k → Bool) : ℕ → Config n k
  | 0 => c₀
  | t + 1 => step hk A (run hk A c₀ sched t) (sched t (run hk A c₀ sched t))

/-- The execution of a given scheduler's strategy. -/
def Execution.ofRun {n k : ℕ} (hk : 0 < k) (A : Algo k) (c₀ : Config n k)
    (sched : ℕ → Config n k → Fin k → Bool) : Execution hk A c₀ where
  conf := run hk A c₀ sched
  sched := sched
  start := rfl
  step := fun t => rfl

theorem Execution.ofRun_conf {n k : ℕ} (hk : 0 < k) (A : Algo k) (c₀ : Config n k)
    (sched : ℕ → Config n k → Fin k → Bool) (t : ℕ) :
    (Execution.ofRun hk A c₀ sched).conf t = run hk A c₀ sched t := rfl

/-! ## Lemma A: the evenly spaced start -/

/-- **The evenly spaced configuration.** The `k` robots sit at the nodes `0, m, 2m, …` of the
ring, where `m = n / k` is the distance between two consecutive robots. The report calls this the
configuration in which "all the robots have the same symmetric view"
(`proof/ring-exclusive-multiple-3.md`, Lemma A). -/
def evenlySpaced (n k : ℕ) (hk : 0 < k) (m : ℕ) (hm : k * m = n) : Config n k where
  nodes := fun i => ((i.val * m : ℕ) : ZMod n)
  gaps := fun _ => (m : ℤ) - 1
  hsum := by
    have h : (∑ i : Fin k, ((m : ℤ) - 1 + 1)) = (k : ℤ) * m := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    rw [h]
    exact_mod_cast hm

/-- In the evenly spaced configuration every robot reads the same gaps. -/
theorem readF_evenlySpaced {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (i j : Fin k) :
    readF hk (evenlySpaced n k hk m hm) i j = (m : ℤ) - 1 := by
  simp [readF, evenlySpaced]

/-- In the evenly spaced configuration every robot reads the same gaps counterclockwise, too. -/
theorem readB_evenlySpaced {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (i j : Fin k) :
    readB hk (evenlySpaced n k hk m hm) i j = (m : ℤ) - 1 := by
  simp [readB, rev, readF_evenlySpaced]

/-- **The view of the evenly spaced configuration is symmetric**: the two readings of every robot
are equal, so the robot cannot tell its two sides apart and the scheduler chooses its direction.
This is the first step of the proof of Lemma A of the report. -/
theorem symmetricView_evenlySpaced {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (i : Fin k) :
    SymmetricView hk (evenlySpaced n k hk m hm) i := by
  funext j
  rw [readF_evenlySpaced, readB_evenlySpaced]

/-- The decision of the algorithm on the view of the evenly spaced configuration: it is the same
for every robot, since the views are the same. -/
def evenAct {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k) : Act :=
  A.decide (fun _ => (m : ℤ) - 1) (fun _ => (m : ℤ) - 1)

theorem act_evenlySpaced {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k) (i : Fin k) :
    A.decide (readF hk (evenlySpaced n k hk m hm) i) (readB hk (evenlySpaced n k hk m hm) i)
      = evenAct hk m hm A := by
  have h1 : readF hk (evenlySpaced n k hk m hm) i = fun _ => (m : ℤ) - 1 := by
    funext j
    rw [readF_evenlySpaced]
  have h2 : readB hk (evenlySpaced n k hk m hm) i = fun _ => (m : ℤ) - 1 := by
    funext j
    rw [readB, rev, h1]
  rw [h1, h2]
  rfl

/-- **In a configuration whose views are all symmetric, the scheduler chooses the direction of
every robot.** This is the sentence of the report "if such a robot moves, the scheduler chooses
the direction" (`proof/ring-exclusive-multiple-3.md`, §1). -/
theorem disp_symm {n k : ℕ} (hk : 0 < k) (A : Algo k) (c : Config n k) (sched : Fin k → Bool)
    (i : Fin k) (hsym : readF hk c i = readB hk c i) :
    disp hk A c sched i =
      match A.decide (readF hk c i) (readB hk c i) with
      | .stay => 0
      | _ => if sched i then 1 else -1 := by
  unfold disp
  cases h : A.decide (readF hk c i) (readB hk c i) with
  | stay => rfl
  | first =>
    simp only [h, dirOf]
    rw [hsym]
    simp
  | second =>
    simp only [h, dirOf]
    rw [hsym]
    simp

/-- The scheduler's strategy of Lemma A: all the robots move clockwise in the even rounds and
counterclockwise in the odd ones. -/
def evenSched (t : ℕ) (c : Config n k) (i : Fin k) : Bool := decide (t % 2 = 0)

/-- The displacement of the robots of the evenly spaced configuration in round `t`: they all move
one step clockwise in the even rounds and one step counterclockwise in the odd ones. -/
def evenDisp (t : ℕ) : ℤ := if t % 2 = 0 then 1 else -1

/-- The accumulated displacement of the robots after `t` rounds: they oscillate between two
nodes. -/
def evenShift (t : ℕ) : ℤ := if t % 2 = 0 then 0 else 1

theorem evenShift_add {t : ℕ} : evenShift t + evenDisp t = evenShift (t + 1) := by
  by_cases h : t % 2 = 0 <;> simp [evenShift, evenDisp, h] <;> omega

/-- The configuration `c` is *evenly spaced by `s`*: the robots are at the nodes `i·m + s` and
the gaps are `m-1`. -/
def EvenlySpacedAt (n k : ℕ) (m : ℕ) (s : ℤ) (c : Config n k) : Prop :=
  (∀ i, c.nodes i = (((i.val * m : ℤ) + s : ℤ) : ZMod n)) ∧ (∀ i, c.gaps i = (m : ℤ) - 1)

/-- If all the gaps of a configuration are equal, all the robots read the same gaps. -/
theorem readF_const {n k : ℕ} (hk : 0 < k) (c : Config n k) (m : ℕ)
    (hg : ∀ i, c.gaps i = (m : ℤ) - 1) (i j : Fin k) : readF hk c i j = (m : ℤ) - 1 := by
  simp [readF, hg]

/-- In an evenly spaced configuration all the robots have the same view, hence the same
decision. -/
theorem act_evenlySpacedAt {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k)
    (c : Config n k) (hc : EvenlySpacedAt n k m 0 c) (i : Fin k) :
    A.decide (readF hk c i) (readB hk c i) = evenAct hk m hm A := by
  have h1 : readF hk c i = fun _ => (m : ℤ) - 1 := by
    funext j
    rw [readF_const hk c m hc.2 i j]
  have h2 : readB hk c i = fun _ => (m : ℤ) - 1 := by
    funext j
    rw [readB, rev, h1]
  rw [h1, h2]
  rfl

/-- In an evenly spaced configuration all the views are symmetric. -/
theorem symmetricView_evenlySpacedAt {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k)
    (c : Config n k) (hc : EvenlySpacedAt n k m 0 c) (i : Fin k) :
    SymmetricView hk c i := by
  funext j
  rw [readF_const hk c m hc.2 i j, readB, rev]
  rw [readF_const hk c m hc.2 i]

/-- **If the algorithm decides to stay on the evenly spaced view, the robots never move.** -/
theorem run_stay {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k)
    (hstay : evenAct hk m hm A = .stay) (t : ℕ) :
    EvenlySpacedAt n k m 0 (run hk A (evenlySpaced n k hk m hm) evenSched t) := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp [run, evenlySpaced, evenShift]
    · simp [run, evenlySpaced]
  | succ t ih =>
    rcases ih with ⟨hn, hg⟩
    have hact : ∀ j, A.decide (readF hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j)
        (readB hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j) = .stay := by
      intro j
      rw [act_evenlySpacedAt hk m hm A _ ⟨hn, hg⟩ j, hstay]
    have hsym : ∀ j, readF hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j
        = readB hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j := by
      intro j
      funext l
      rw [readF_const hk _ m hg j l, readB, rev, readF_const hk _ m hg j]
    have hdisp : ∀ j, disp hk A (run hk A (evenlySpaced n k hk m hm) evenSched t)
        (evenSched t (run hk A (evenlySpaced n k hk m hm) evenSched t)) j = 0 := by
      intro j
      rw [disp_symm hk A _ _ j (hsym j), hact j]
    refine ⟨?_, ?_⟩
    · intro i
      simp only [run, step, step]
      rw [hdisp i, hn i]
      simp
    · intro i
      simp only [run, step, step]
      rw [hdisp i, hdisp (csucc hk i), hg i]
      ring

/-- **The adversary's execution from the evenly spaced start.** If the algorithm does not decide
to stay, all the robots move in the same direction, and the configuration stays evenly spaced,
translated by one node every other round: every robot oscillates between two nodes. This is the
second step of the proof of Lemma A of the report. -/
theorem run_move {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm : k * m = n) (A : Algo k)
    (hstay : evenAct hk m hm A ≠ .stay) (t : ℕ) :
    EvenlySpacedAt n k m (evenShift t) (run hk A (evenlySpaced n k hk m hm) evenSched t) := by
  induction t with
  | zero =>
    refine ⟨fun i => ?_, fun i => ?_⟩
    · simp [run, evenlySpaced, evenShift]
    · simp [run, evenlySpaced]
  | succ t ih =>
    rcases ih with ⟨hn, hg⟩
    have hview : ∀ j, readF hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j
        = fun _ => (m : ℤ) - 1 := by
      intro j
      funext l
      rw [readF_const hk _ m hg]
    have hsym : ∀ j, readB hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j
        = fun _ => (m : ℤ) - 1 := by
      intro j
      funext l
      rw [readB, rev, hview j]
    have hsym' : ∀ j, readF hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j
        = readB hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j := by
      intro j
      rw [hview j, hsym j]
    have hact : ∀ j, A.decide (readF hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j)
          (readB hk (run hk A (evenlySpaced n k hk m hm) evenSched t) j) = evenAct hk m hm A := by
      intro j
      rw [hview j, hsym j]
      rfl
    have hdisp : ∀ j, disp hk A (run hk A (evenlySpaced n k hk m hm) evenSched t)
          (fun l => evenSched t (run hk A (evenlySpaced n k hk m hm) evenSched t) l) j
        = evenDisp t := by
      intro j
      rw [disp_symm hk A _ _ j (hsym' j), hact j]
      cases he : evenAct hk m hm A with
      | stay => exact (hstay he).elim
      | first =>
        simp only [evenSched, decide_eq_true_eq]
        rfl
      | second =>
        simp only [evenSched, decide_eq_true_eq]
        rfl
    refine ⟨?_, ?_⟩
    · intro i
      simp only [run, step, step]
      rw [hdisp i, hn i]
      have h1 : ((i.val * m : ℤ) + evenShift t : ℤ) + (evenDisp t : ℤ)
          = ((i.val * m : ℤ) + evenShift (t + 1) : ℤ) := by
        rw [← evenShift_add]
        ring
      rw [← Int.cast_add, h1]
    · intro i
      simp only [run, step, step]
      rw [hdisp i, hdisp (csucc hk i), hg i]
      ring

/-! ## Lemma A: the conclusion -/

/-- Two residues of `ZMod n` with different representatives are different. -/
lemma zmod_ne_of_val_ne {n : ℕ} {a b : ZMod n} (h : a.val ≠ b.val) : a ≠ b := by
  intro he
  exact h (congrArg ZMod.val he)

/-- **The nodes of the evenly spaced configuration are distinct.** -/
theorem evenlySpaced_nodes_ne {n k : ℕ} (hk : 0 < k) (m : ℕ) (hm0 : 0 < m) (hm : k * m = n) (s : ℤ)
    (i j : Fin k) (hij : i ≠ j) :
    (((i.val * m : ℤ) + s : ℤ) : ZMod n) ≠ (((j.val * m : ℤ) + s : ℤ) : ZMod n) := by
  intro h
  have hz : (((((i.val * m : ℤ) + s) - ((j.val * m : ℤ) + s)) : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_sub, ← h]
    simp
  have hdvd : (n : ℤ) ∣ (((i.val * m : ℤ) + s) - ((j.val * m : ℤ) + s)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hz
  have hdvd' : (k : ℤ) ∣ ((i.val : ℤ) - (j.val : ℤ)) := by
    have h1 : ((i.val * m : ℤ) + s) - ((j.val * m : ℤ) + s)
        = ((i.val : ℤ) - (j.val : ℤ)) * m := by ring
    have h2 : (n : ℤ) = ((k : ℤ) * (m : ℤ)) := by exact_mod_cast hm.symm
    rw [h1, h2] at hdvd
    rw [mul_comm (k : ℤ) (m : ℤ), mul_comm ((i.val : ℤ) - (j.val : ℤ)) (m : ℤ)] at hdvd
    exact (mul_dvd_mul_iff_left (by exact_mod_cast (Nat.ne_of_gt hm0) : (m : ℤ) ≠ 0)).mp hdvd
  have hz' : ((i.val : ℤ) - (j.val : ℤ)) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdvd'
    have hi := i.isLt
    have hj := j.isLt
    rw [abs_lt]
    constructor <;> omega
  have : i.val = j.val := by omega
  exact absurd (Fin.ext this) hij

/-! ## Lemma A: the conclusion -/

/-- On a ring of at least three nodes, the node `2` is neither `0` nor `1`. -/
lemma zmod_two_ne {n : ℕ} (hn : 3 ≤ n) : ((2 : ℕ) : ZMod n) ≠ 0 ∧ ((2 : ℕ) : ZMod n) ≠ 1 := by
  have h2 : ((2 : ℕ) : ZMod n).val = 2 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have h0 : (0 : ZMod n).val = 0 := ZMod.val_zero
  have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  exact ⟨zmod_ne_of_val_ne (by omega), zmod_ne_of_val_ne (by omega)⟩

/-- The accumulated displacement of the robots is `0` or `1`: they oscillate between two
nodes. -/
theorem evenShift_range (t : ℕ) : evenShift t = 0 ∨ evenShift t = 1 := by
  by_cases h : t % 2 = 0 <;> simp [evenShift, h]

/-- **Sanity check: the robots of the evenly spaced execution never meet.** The nodes of the
adversary's execution from the evenly spaced start are distinct, because the distance between two
robots is at least `m ≥ 2` and the whole configuration is translated rigidly. -/
theorem run_evenlySpaced_distinct {n k : ℕ} (hk : 0 < k) (hn : 3 ≤ n) (hdiv : k ∣ n) (hlt : k < n)
    (A : Algo k) (t : ℕ) (i j : Fin k) (hij : i ≠ j) :
    (((run hk A (evenlySpaced n k hk (n / k) (Nat.mul_div_cancel' hdiv)) evenSched t).nodes i) ≠
      ((run hk A (evenlySpaced n k hk (n / k) (Nat.mul_div_cancel' hdiv)) evenSched t).nodes j)) := by
  set m := n / k with hmdef
  have hm : k * m = n := by rw [hmdef]; exact Nat.mul_div_cancel' hdiv
  have hm0 : 0 < m := by
    have hlt' : k < k * m := by
      rw [hm]
      exact hlt
    have hlt'' : 1 * k < m * k := by
      calc 1 * k = k := by ring
        _ < k * m := hlt'
        _ = m * k := by ring
    have : 1 < m := (Nat.mul_lt_mul_right hk).mp hlt''
    omega
  intro hcon
  by_cases hstay : evenAct hk m hm A = .stay
  · have h1 := (run_stay hk m hm A hstay t).1 i
    have h2 := (run_stay hk m hm A hstay t).1 j
    rw [h1, h2] at hcon
    exact evenlySpaced_nodes_ne hk m hm0 hm (0 : ℤ) i j hij hcon
  · have h1 := (run_move hk m hm A hstay t).1 i
    have h2 := (run_move hk m hm A hstay t).1 j
    rw [h1, h2] at hcon
    exact evenlySpaced_nodes_ne hk m hm0 hm (evenShift t) i j hij hcon

/-- **Lemma A (the evenly spaced start).** If `k` divides `n` and `k < n`, then no algorithm
explores the ring perpetually and exclusively from the evenly spaced start.

This is Lemma A of `proof/ring-exclusive-multiple-3.md` (which is [Ilc19, Lemma 1] adapted to
the goal "every robot visits every node"): the adversary sends all the robots clockwise in the
even rounds and counterclockwise in the odd ones, so every robot oscillates between two nodes,
and since `n ≥ 3` it never visits some node. -/
theorem no_perpetual_exploration_evenlySpaced {n k : ℕ} (hk : 0 < k) (hn : 3 ≤ n) (hdiv : k ∣ n)
    (hlt : k < n) (A : Algo k) :
    ∃ e : Execution hk A (evenlySpaced n k hk (n / k) (Nat.mul_div_cancel' hdiv)),
      ¬ ExclusivePerpetualExploration e := by
  have hm : k * (n / k) = n := Nat.mul_div_cancel' hdiv
  set m := n / k with hmdef
  have hm' : k * m = n := by rw [hmdef]; exact hm
  set c₀ : Config n k := evenlySpaced n k hk m hm' with hc₀
  by_cases hstay : evenAct hk m hm' A = .stay
  · -- the robots never move
    refine ⟨Execution.ofRun hk A c₀ evenSched, fun h => ?_⟩
    obtain ⟨_, hexp⟩ := h
    have hnodes : ∀ t, (run hk A c₀ evenSched t).nodes (robot0 hk) = 0 := by
      intro t
      have h1 := (run_stay hk m hm' A hstay t).1 (robot0 hk)
      rw [← hc₀] at h1
      norm_num [robot0] at h1
      exact h1
    obtain ⟨hx0, hx1⟩ := zmod_two_ne hn
    obtain ⟨t', ht', hnode⟩ := hexp ((2 : ℕ) : ZMod n) 0 (robot0 hk)
    rw [Execution.ofRun_conf] at hnode
    rw [hnodes t'] at hnode
    exact hx0 hnode.symm
  · -- the robots oscillate between two nodes
    refine ⟨Execution.ofRun hk A c₀ evenSched, fun h => ?_⟩
    obtain ⟨_, hexp⟩ := h
    have hnodes : ∀ t, (run hk A c₀ evenSched t).nodes (robot0 hk) = 0
        ∨ (run hk A c₀ evenSched t).nodes (robot0 hk) = 1 := by
      intro t
      have h1 := (run_move hk m hm' A hstay t).1 (robot0 hk)
      rw [← hc₀] at h1
      norm_num [robot0] at h1
      rcases evenShift_range t with h2 | h2
      · left
        rw [h2] at h1
        norm_num at h1
        exact h1
      · right
        rw [h2] at h1
        norm_num at h1
        exact h1
    obtain ⟨hx0, hx1⟩ := zmod_two_ne hn
    obtain ⟨t', ht', hnode⟩ := hexp ((2 : ℕ) : ZMod n) 0 (robot0 hk)
    rw [Execution.ofRun_conf] at hnode
    rcases hnodes t' with h2 | h2
    · exact hx0 ((h2.symm.trans hnode).symm)
    · exact hx1 ((h2.symm.trans hnode).symm)

/-! ## Lemma B: a symmetric start -/

/-- The gap word of a configuration is *palindromic*: the gap after robot `j` is the gap after
the mirror image of the robot that follows `j`. This is the combinatorial form of the symmetry of
the configuration: a reflection reverses the clockwise order of the robots. -/
def Palindromic {n k : ℕ} (hk : 0 < k) (c : Config n k) : Prop :=
  ∀ j : Fin k, c.gaps j = c.gaps (twin hk (csucc hk j))

/-- The configuration `c` is *symmetric* about the axis `a`: the reflection `σ_a` sends the
robot `i` to the robot `twin i`. -/
def Symmetric {n k : ℕ} (hk : 0 < k) (a : ZMod n) (c : Config n k) : Prop :=
  ∀ i : Fin k, refl a (c.nodes i) = c.nodes (twin hk i)

/-- The index of a robot determines it. -/
theorem zidx_injective {k : ℕ} (hk : 0 < k) : Function.Injective (zidx hk) := by
  intro i j h
  rw [← ofzidx_zidx hk i, ← ofzidx_zidx hk j]
  exact congrArg (ofzidx hk) h

/-- The index of a robot determines it. -/
theorem ofzidx_inj_iff {k : ℕ} (hk : 0 < k) {x y : ZMod k} :
    ofzidx hk x = ofzidx hk y ↔ x = y := by
  constructor
  · intro h
    rw [← zidx_ofzidx hk x, ← zidx_ofzidx hk y, h]
  · intro h
    rw [h]

/-- The reversal of a reading is the reading of the other direction. -/
theorem rev_apply {k : ℕ} (f : Fin k → ℤ) (j : Fin k) : rev f j = f (prevFin j) := rfl

theorem rev_rev {k : ℕ} (f : Fin k → ℤ) : rev (rev f) = f := by
  funext j
  rw [rev_apply, rev_apply]
  have h : prevFin (prevFin j) = j := by
    apply Fin.ext
    simp only [prevFin, Fin.val_mk]
    omega
  rw [h]

/-- The index of the last robot is the index of `j` minus one. -/
theorem zidx_rev {k : ℕ} (hk : 0 < k) (j : Fin k) :
    zidx hk (prevFin j) = -1 - zidx hk j := by
  have hk1 : ((k - 1 : ℕ) : ZMod k) = -1 := by
    have h2 : (k - 1 : ℕ) = (k : ℕ) - 1 := by omega
    rw [h2, Nat.cast_sub (by omega), ZMod.natCast_self k]
    ring
  have h1 : ((k - 1 - j.val : ℕ) : ZMod k) = -1 - (j.val : ZMod k) := by
    have h2 : (k - 1 - j.val : ℕ) = (k - 1) - j.val := by omega
    rw [h2, Nat.cast_sub (by omega), hk1]
  have h3 : zidx hk (prevFin j) = ((k - 1 - j.val : ℕ) : ZMod k) := by
    rw [zidx_eq]
    rfl
  rw [h3, h1, zidx_eq]

/-- The palindrome, in the form in which it is used: the gap at the index `x` is the gap at the
index `-2-x`. -/
theorem palindromic_zmod {n k : ℕ} (hk : 0 < k) (c : Config n k) (hpal : Palindromic hk c)
    (x : ZMod k) : c.gaps (ofzidx hk x) = c.gaps (ofzidx hk (-2 - x)) := by
  calc c.gaps (ofzidx hk x) = c.gaps (twin hk (csucc hk (ofzidx hk x))) := hpal (ofzidx hk x)
    _ = c.gaps (ofzidx hk (-2 - x)) := by
      rw [← ofzidx_zidx hk (twin hk (csucc hk (ofzidx hk x)))]
      apply congrArg c.gaps
      apply congrArg (ofzidx hk)
      rw [zidx_twin, zidx_csucc, zidx_ofzidx]
      ring

/-- **The mirror lemma**, one entry at a time. The view of the robot that is the mirror image of
`i` is the mirror image of the view of `i`: its two readings are the two readings of `i`,
exchanged. This is the step "twins `x` and `σ(x)` have mirrored views" of the proof of Lemma B of
the report. -/
theorem readF_twin' {n k : ℕ} (hk : 0 < k) (c : Config n k) (hpal : Palindromic hk c) (i j : Fin k) :
    readF hk c (twin hk i) j = rev (readF hk c i) j := by
  rw [readF, rev, readF]
  rw [palindromic_zmod hk c hpal (zidx hk (twin hk i) + zidx hk j)]
  apply congrArg c.gaps
  rw [ofzidx_inj_iff]
  rw [zidx_twin, zidx_rev]
  ring

/-- **The mirror lemma.** -/
theorem readF_twin {n k : ℕ} (hk : 0 < k) (c : Config n k) (hpal : Palindromic hk c) (i : Fin k) :
    readF hk c (twin hk i) = rev (readF hk c i) := by
  funext j
  exact readF_twin' hk c hpal i j

/-- The mirror image of the mirror image of a robot is the robot itself. -/
theorem twin_twin {k : ℕ} (hk : 0 < k) (i : Fin k) : twin hk (twin hk i) = i := by
  ext
  simp [twin]
  omega

/-- The scheduler's strategy of Lemma B: in a configuration whose view is symmetric, the two
robots that are mirror images of each other are sent in opposite directions. -/
def symmSched {n k : ℕ} (hk : 0 < k) (c : Config n k) (i : Fin k) : Bool :=
  i.val < (twin hk i).val

/-- The strategy of Lemma B sends the twins in opposite directions. -/
theorem symmSched_twin {n k : ℕ} (hk : 0 < k) (he : Even k) (c : Config n k) (i : Fin k) :
    symmSched hk c (twin hk i) = ! symmSched hk c i := by
  have hne : (twin hk i).val ≠ i.val := by
    intro h
    have h2 : twin hk i = i := Fin.ext h
    exact (twin_ne_self hk he i) h2
  have hinv : twin hk (twin hk i) = i := twin_twin hk i
  have h1 : (twin hk (twin hk i)).val = i.val := by rw [hinv]
  unfold symmSched
  rw [h1]
  by_cases h : i.val < (twin hk i).val
  · have h2 : ¬ (twin hk i).val < i.val := by omega
    simp [h, h2]
  · have h2 : (twin hk i).val < i.val := by omega
    simp [h, h2]

/-- In a configuration whose view is not symmetric, the direction of the move is determined by
the content of the view, and the scheduler has no say. -/
theorem disp_asym {n k : ℕ} (hk : 0 < k) (A : Algo k) (c : Config n k) (sched : Fin k → Bool)
    (i : Fin k) (hne : readF hk c i ≠ readB hk c i) :
    disp hk A c sched i =
      match A.decide (readF hk c i) (readB hk c i) with
      | .stay => 0
      | .first => 1
      | .second => -1 := by
  unfold disp
  cases h : A.decide (readF hk c i) (readB hk c i) with
  | stay => rfl
  | first =>
    simp only [h, dirOf, if_neg hne]
    rfl
  | second =>
    simp only [h, dirOf, if_neg hne]
    rfl

/-- **The twins move in opposite directions.** This is the step "the scheduler keeps the
configuration `σ`-symmetric" of the proof of Lemma B of the report. -/
theorem disp_twin {n k : ℕ} (hk : 0 < k) (he : Even k) (A : Algo k) (c : Config n k)
    (hpal : Palindromic hk c) (i : Fin k) :
    disp hk A c (symmSched hk c) (twin hk i) = - disp hk A c (symmSched hk c) i := by
  have h1 : readF hk c (twin hk i) = rev (readF hk c i) := by
    funext l
    exact readF_twin' hk c hpal i l
  have h2 : readB hk c (twin hk i) = readF hk c i := by
    rw [readB, h1, rev_rev]
  by_cases hsym : readF hk c i = readB hk c i
  · -- the view is symmetric: the scheduler sends the twins in opposite directions
    have h3 : readF hk c i = rev (readF hk c i) := by
      rw [← readB]
      exact hsym
    have hsym' : readF hk c (twin hk i) = readB hk c (twin hk i) := by
      rw [h1, h2, ← h3]
    have hact : A.decide (readF hk c (twin hk i)) (readB hk c (twin hk i))
        = A.decide (readF hk c i) (readB hk c i) := by
      calc A.decide (readF hk c (twin hk i)) (readB hk c (twin hk i))
          = A.decide (rev (readF hk c i)) (readF hk c i) := by rw [h1, h2]
        _ = A.decide (readB hk c i) (readF hk c i) := by rw [readB]
        _ = A.decide (readF hk c i) (readB hk c i) := by rw [hsym]
    rw [disp_symm hk A c (symmSched hk c) (twin hk i) hsym',
      disp_symm hk A c (symmSched hk c) i hsym, hact]
    cases h : A.decide (readF hk c i) (readB hk c i) with
    | stay => simp [h]
    | first =>
      rw [symmSched_twin hk he c i]
      cases hb : symmSched hk c i <;> simp [hb]
    | second =>
      rw [symmSched_twin hk he c i]
      cases hb : symmSched hk c i <;> simp [hb]
  · -- the view is not symmetric: the direction is determined by the content of the view
    have hsym' : readF hk c (twin hk i) ≠ readB hk c (twin hk i) := by
      intro heq
      have hthis : rev (readF hk c i) = readF hk c i := by
        calc rev (readF hk c i) = readF hk c (twin hk i) := h1.symm
          _ = readB hk c (twin hk i) := heq
          _ = readF hk c i := h2
      have h4 : readB hk c i = readF hk c i := by
        rw [readB, hthis]
      exact hsym h4.symm
    have hact : A.decide (readF hk c (twin hk i)) (readB hk c (twin hk i))
        = (A.decide (readF hk c i) (readB hk c i)).swap := by
      rw [h1, h2]
      exact A.consistent (readF hk c i) (readB hk c i) hsym
    rw [disp_asym hk A c (symmSched hk c) (twin hk i) hsym',
      disp_asym hk A c (symmSched hk c) i hsym, hact]
    cases h : A.decide (readF hk c i) (readB hk c i) with
    | stay => simp [h]
    | first => simp [h]
    | second => simp [h]

/-- The reflection sends `x + d` to `σ(x) - d`. -/
theorem refl_add {n : ℕ} (a x d : ZMod n) : refl a (x + d) = refl a x - d := by
  simp only [refl]
  ring

/-- **The adversary keeps the configuration symmetric.** One round of the adversary's execution
from a symmetric configuration is symmetric again. -/
theorem step_symmetric {n k : ℕ} (hk : 0 < k) (he : Even k) (A : Algo k) (a : ZMod n) (c : Config n k)
    (hsym : Symmetric hk a c) (hpal : Palindromic hk c) :
    Symmetric hk a (step hk A c (symmSched hk c)) ∧ Palindromic hk (step hk A c (symmSched hk c)) := by
  constructor
  · intro i
    simp only [step]
    have hd := disp_twin hk he A c hpal i
    have hnode := hsym i
    rw [hd]
    rw [refl_add, hnode, Int.cast_neg]
    ring
  · intro j
    simp only [step]
    have hd := disp_twin hk he A c hpal j
    have hd2 := disp_twin hk he A c hpal (csucc hk j)
    have hpal' := hpal j
    have htw : twin hk (twin hk j) = j := twin_twin hk j
    have hsucc : csucc hk (twin hk (csucc hk j)) = twin hk j := by
      have hz : zidx hk (csucc hk (twin hk (csucc hk j))) = zidx hk (twin hk j) := by
        rw [zidx_csucc, zidx_twin, zidx_csucc, zidx_twin]
        ring
      rw [← ofzidx_zidx hk (csucc hk (twin hk (csucc hk j))), hz]
      exact ofzidx_zidx hk _
    rw [hpal', hd2, hsucc, hd]
    ring

/-- The scheduler's strategy of Lemma B, as a strategy of the execution: it does not depend on
the round. -/
def symmSchedT {n k : ℕ} (hk : 0 < k) (t : ℕ) (c : Config n k) (i : Fin k) : Bool :=
  symmSched hk c i

theorem symmSchedT_eq {n k : ℕ} (hk : 0 < k) (t : ℕ) (c : Config n k) :
    symmSchedT hk t c = symmSched hk c := by rfl

/-- **The adversary keeps the configuration symmetric.** Every configuration of the adversary's
execution from a symmetric start is symmetric again. -/
theorem run_symmetric {n k : ℕ} (hk : 0 < k) (he : Even k) (A : Algo k) (a : ZMod n)
    (c₀ : Config n k) (hsym : Symmetric hk a c₀) (hpal : Palindromic hk c₀) (t : ℕ) :
    Symmetric hk a (run hk A c₀ (symmSchedT hk) t) ∧ Palindromic hk (run hk A c₀ (symmSchedT hk) t) := by
  induction t with
  | zero => exact ⟨hsym, hpal⟩
  | succ t ih =>
    rcases ih with ⟨hs, hp⟩
    have hstep := step_symmetric hk he A a _ hs hp
    refine ⟨?_, ?_⟩
    · rw [run, symmSchedT_eq]
      exact hstep.1
    · rw [run, symmSchedT_eq]
      exact hstep.2

/-- **Lemma B (an even number of robots).** Let the ring have `n ≥ 3` nodes and let `k` be an even
number of robots. If the configuration is symmetric about an axis of the ring and no robot lies on
the axis, then no algorithm explores the ring perpetually and exclusively: the adversary keeps the
configuration symmetric, and a robot that reaches a node of the axis reaches it together with its
mirror image, which is a collision.

This is Lemma B of `proof/ring-exclusive-multiple-3.md` (stated by [Ilc19] from [BMPT10]). The
report starts from a configuration in which the `k` robots are placed in `k/2` mirror pairs, and
concludes that "no robot ever stands on `w` or crosses `e_1` or `e_2`"; the case formalised here
is the one in which the axis meets a node `w` of the ring, which is the case of an odd number of
nodes (and of an even number of nodes whose axis passes through two nodes). -/
theorem no_perpetual_exploration_symmetric {n k : ℕ} (hk : 0 < k) (he : Even k) (hn : 3 ≤ n)
    (A : Algo k) (c₀ : Config n k) (a : ZMod n)
    (hsym : Symmetric hk a c₀) (hpal : Palindromic hk c₀)
    (hnodes : Function.Injective c₀.nodes)
    (haxis : ∃ w : ZMod n, refl a w = w) :
    ∃ e : Execution hk A c₀, ¬ ExclusivePerpetualExploration e := by
  obtain ⟨w, hw⟩ := haxis
  have hnoaxis : ∀ i, refl a (c₀.nodes i) ≠ c₀.nodes i := by
    intro i h
    have h1 := hsym i
    rw [h] at h1
    have h2 : twin hk i = i := hnodes h1.symm
    exact (twin_ne_self hk he i) h2
  have hclaim : ∀ t, (∀ t' < t, Exclusive (run hk A c₀ (symmSchedT hk) t')
        (run hk A c₀ (symmSchedT hk) (t' + 1))) →
      ∀ i, (run hk A c₀ (symmSchedT hk) t).nodes i ≠ w := by
    intro t
    induction t with
    | zero =>
      intro _ i h
      have h1 : (run hk A c₀ (symmSchedT hk) 0).nodes i = c₀.nodes i := by simp [run]
      rw [h1] at h
      have h2 : refl a (c₀.nodes i) = c₀.nodes i := by
        rw [h, hw]
      exact hnoaxis i h2
    | succ t ih =>
      intro hex i h
      have hex' : Exclusive (run hk A c₀ (symmSchedT hk) t) (run hk A c₀ (symmSchedT hk) (t + 1)) :=
        hex t (by omega)
      have hs1 := (run_symmetric hk he A a c₀ hsym hpal (t + 1)).1
      have htw : (run hk A c₀ (symmSchedT hk) (t + 1)).nodes (twin hk i)
          = refl a ((run hk A c₀ (symmSchedT hk) (t + 1)).nodes i) := (hs1 i).symm
      have h2 : (run hk A c₀ (symmSchedT hk) (t + 1)).nodes (twin hk i) = w := by
        rw [htw, h, hw]
      have h3 : (run hk A c₀ (symmSchedT hk) (t + 1)).nodes i
          = (run hk A c₀ (symmSchedT hk) (t + 1)).nodes (twin hk i) := by rw [h, h2]
      have h4 : i = twin hk i := hex'.1 h3
      exact (twin_ne_self hk he i) h4.symm
  refine ⟨Execution.ofRun hk A c₀ (symmSchedT hk), fun h => ?_⟩
  obtain ⟨hex, hexp⟩ := h
  have hwnever : ∀ t i, ((Execution.ofRun hk A c₀ (symmSchedT hk)).conf t).nodes i ≠ w := by
    intro t i
    have h1 := hclaim t (fun t' ht' => hex t') i
    rwa [← Execution.ofRun_conf] at h1
  obtain ⟨t', -, hnode⟩ := hexp w 0 (robot0 hk)
  exact hwnever t' (robot0 hk) hnode

end MobilityMatters.Theorems.RingExclusiveLowerBounds
