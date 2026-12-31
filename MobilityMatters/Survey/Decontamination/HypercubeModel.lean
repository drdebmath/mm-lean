module

public import MobilityMatters.Survey.Decontamination.Goal
public import MobilityMatters.Formalization.Claims.Decontamination.Hypercube
public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Decontamination of the hypercube: the model

Hub task #6906 (Step-1 contract approved by the coordinator on 24 Dec 2026).  This file holds the
hand-written leaf model of the variant `decontamination/hypercube`, two facts on its contaminated
set, an admitted instance and a failing program.  **No survey row is proved in this file.**

Source: [Flocchini2008Hypercubes], P. Flocchini, M. J. Huang, F. L. Luccio, *Decontamination of
hypercubes by mobile agents*, Networks 2008.

| source | Lean name | status |
|---|---|---|
| the model, §1.1 p. 167-168 and §2 p. 169 | `model_hypercube` | DEFINED (deviations D1, D2, D4 below) |
| the survey's assumptions of the variant | `model_hypercube_assumptions` | PROVED |
| Theorem 1, p. 169: `Ω(n/√log n)` agents (row `lb_hypercube_0`) | `lb_hypercube_0` in `HypercubeIsoperimetry.lean` | PROVED there, by an own proof |
| Theorem 3, p. 172, and Theorem 4, p. 172-173: `O(n/√log n)` agents and `O(n log n)` time (row `hypercube_0`) | `hypercube_0` in `HypercubeSweep.lean` | PROVED there in fair SSYNC, for an own program |
| sanity: an admitted instance | `edgeWorld`, `edgeWorld_admitted` | PROVED |
| sanity: a program that solves it | `sweep_solves_edgeWorld` in `HypercubeSweep.lean` | PROVED there |
| sanity: a program that fails on it | `idleHypercube_fails` | PROVED |
| the visibility, cloning and synchronous variants, Theorems 5-12 | none | NOT STATED (other variants) |

## The model

* **Instances** (`HWorld`): the dimension `d`, a team of `k ≥ 1` agents, the home base and distinct
  identifiers (p. 169).  The adversary chooses all of them.  All agents start at the home base
  (p. 168).
* **Ports**: port `p` of a node flips bit `p`, the dimensional labelling of p. 169.  An agent
  moves only through a port of its node (`hMove`), so it cannot jump.
* **Programs** (`HAlgo`): deterministic, one program for all agents, dimensions, teams, home bases
  and identifiers.  An active agent reads the degree `d` (it "knows that it is operating in a
  hypercube", p. 169), its own identifier, and the identifiers and states of the agents at its node
  (face-to-face communication, p. 169).  It is not told the home base, the team size, the name of
  its node, or which nodes are contaminated.
* **Runs** (`hRun`): under any fair round schedule.  The contaminated set (`hCont`) is a function of
  the run: at first every node without an agent, then `Specs.recontaminate`.
* **Goal** (`HSolves`): `HypercubeGoal` under every fair schedule, which includes that the clean
  part is connected and that no clean node is contaminated again.

## The measures

* `teamAt` is the number of agents of the instance.  The fields `agents` and `colours` are `0`, the
  library's convention for a team taken from the instance; the rows read `teamAt`.  The agents have
  no lights: all that others see is the state, which `bits` counts.
* `time` is the least `E` such that in every fair run the network is clean by the end of epoch `E`;
  `timeBounded` says that such an `E` exists.  Waiting and computing are counted, not only moves.
* `moves` is the least bound on the edge traversals of a whole run, with `movesBounded`.
* `bits` is the least bound on the length of the states of a whole run.  It is `0` if there is no
  bound, so a statement on memory must use `HBitsBy`, not `bits`.

## Deviations

* **D1.** Atomic cycles under a fair schedule (fair SSYNC): an agent is never on an edge.  The
  source's agents are asynchronous, so an upper bound here is weaker than the source's.  The lower
  bound uses only the synchronous run.
* **D2.** Time is counted in epochs, not in the source's ideal time (footnote 1, p. 168).
* **D4.** An agent that leaves a node while it cleans the last contaminated neighbour of this node
  does not contaminate the node again (ruling on hub task #194, H2; the source's Lemma 2, p. 171).

D3 concerns the program and is in `HypercubeSweep.lean`.
-/

namespace MobilityMatters.Survey.Decontamination.Models

open MobilityMatters MobilityMatters.Formalization MobilityMatters.Survey.Decontamination
open MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents

/-- The nodes of the hypercube of dimension `d`. -/
abbrev HNode (d : ℕ) := Fin d → Bool

/-- An instance: the dimension, the team, the home base and the distinct identifiers
(p. 168-169).  All four are chosen by the adversary. -/
structure HWorld where
  /-- The dimension. -/
  d : ℕ
  /-- The number of agents. -/
  k : ℕ
  hk : 0 < k
  /-- The home base. -/
  home : HNode d
  /-- The identifiers. -/
  ids : Fin k → ℕ
  ids_inj : Function.Injective ids

/-- What an active agent reads: the degree of its node (which is `d`), its own identifier, and
the identifiers and states of the other agents at its node. -/
structure HView where
  /-- The degree of the node. -/
  deg : ℕ
  /-- The agent's own identifier. -/
  id : ℕ
  /-- The identifiers and states of the other agents at the node. -/
  others : Finset (ℕ × ℕ)

/-- A deterministic program, the same for every agent, dimension, team, home base and
assignment of identifiers.  States and ports are natural numbers. -/
structure HAlgo where
  /-- The initial state. -/
  init : ℕ
  /-- The new state and the port to leave by, if any. -/
  step : ℕ → HView → ℕ × Option ℕ

/-- A configuration: the node and the state of every agent. -/
abbrev HConf (w : HWorld) := Fin w.k → HNode w.d × ℕ

/-- The view of agent `a`. -/
def hView (w : HWorld) (c : HConf w) (a : Fin w.k) : HView where
  deg := w.d
  id := w.ids a
  others := (Finset.univ.filter fun b => b ≠ a ∧ (c b).1 = (c a).1).image
    fun b => (w.ids b, (c b).2)

/-- Port `p` of a node flips bit `p` (the dimensional labelling, p. 169).  An agent moves only
through a port, so it cannot jump. -/
def hMove {d : ℕ} (x : HNode d) : Option ℕ → HNode d
  | some p => if h : p < d then Function.update x ⟨p, h⟩ (!x ⟨p, h⟩) else x
  | none => x

open Classical in
/-- The run under the round schedule `σ`: the active agents execute one atomic cycle. -/
noncomputable def hRun (A : HAlgo) (w : HWorld) (σ : RoundSchedule (Fin w.k)) : ℕ → HConf w
  | 0 => fun _ => (w.home, A.init)
  | t + 1 => fun a =>
    let c := hRun A w σ t
    if a ∈ σ t then
      let r := A.step (c a).2 (hView w c a)
      (hMove (c a).1 r.2, r.1)
    else c a

/-- The contaminated set, a function of the run. -/
noncomputable def hCont (A : HAlgo) (w : HWorld) (σ : RoundSchedule (Fin w.k)) : ℕ → Set (HNode w.d)
  | 0 => (Set.range fun a => (hRun A w σ 0 a).1)ᶜ
  | t + 1 => Specs.recontaminate (Graphs.hypercube w.d) (hCont A w σ t)
      (Set.range fun a => (hRun A w σ (t + 1) a).1)

/-- The run as a run of the family (`Goal.lean`). -/
noncomputable def hDecon (A : HAlgo) (w : HWorld) (σ : RoundSchedule (Fin w.k)) :
    Survey.Decontamination.Run (HNode w.d) w.k :=
  fun t => ⟨fun a => (hRun A w σ t a).1, hCont A w σ t⟩

/-- The program decontaminates the instance under every fair schedule, with a connected clean
part and monotonically. -/
def HSolves (A : HAlgo) (w : HWorld) : Prop :=
  ∀ σ : RoundSchedule (Fin w.k), σ.Fair → HypercubeGoal (Graphs.hypercube w.d) (hDecon A w σ)

/-- Under every fair schedule the network is clean by the end of the `E`-th epoch. -/
def HCleanBy (A : HAlgo) (w : HWorld) (E : ℕ) : Prop :=
  ∀ σ : RoundSchedule (Fin w.k), σ.Fair → ∀ r, EpochsBy σ E r →
    ∃ r' ≤ r, (hDecon A w σ r').contaminated = ∅

/-- At most `m` edge traversals in every run, over the whole run. -/
def HMovesBy (A : HAlgo) (w : HWorld) (m : ℕ) : Prop :=
  ∀ σ : RoundSchedule (Fin w.k), σ.Fair → ∀ T, MoveCost (hDecon A w σ) T ≤ m

/-- At most `b` bits of state in every run, over the whole run. -/
def HBitsBy (A : HAlgo) (w : HWorld) (b : ℕ) : Prop :=
  ∀ σ : RoundSchedule (Fin w.k), σ.Fair → ∀ t a, Nat.size (hRun A w σ t a).2 ≤ b

open Classical in
/-- The least number with the property `P`, and `0` if there is none. -/
noncomputable def hLeast (P : ℕ → Prop) : ℕ := if h : ∃ m, P m then Nat.find h else 0

/-- **The model of the variant `decontamination/hypercube`.** -/
noncomputable def model_hypercube : Model where
  assumptions := [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "known"),
    ("topology", "hypercube")]
  World := HWorld
  Algo := HAlgo
  goal := HSolves
  Solves := HSolves
  team w := w.k
  teamAt _ w := w.k
  size w := 2 ^ w.d
  edges w := w.d * 2 ^ (w.d - 1)
  degree w := w.d
  diameter w := w.d
  agents _ := 0
  colours _ := 0
  bits A w := hLeast (HBitsBy A w)
  time A w := hLeast (HCleanBy A w)
  timeBounded A w := ∃ E, HCleanBy A w E
  moves A w := hLeast (HMovesBy A w)
  movesBounded A w := ∃ m, HMovesBy A w m

theorem model_hypercube_assumptions : model_hypercube.assumptions = Claims.decontamination.assumptions_hypercube := rfl

/-! ## Facts on the contaminated set -/

theorem adj_update {d : ℕ} (x : HNode d) (i : Fin d) :
    (Graphs.hypercube d).Adj (Function.update x i (!x i)) x :=
  ⟨i, by simp, fun j hj => by simp [hj]⟩

/-- A clean node with a contaminated neighbour is occupied. -/
theorem boundary_occ (A : HAlgo) (w : HWorld) (σ : RoundSchedule (Fin w.k)) (t : ℕ)
    (x : HNode w.d) (hx : x ∉ hCont A w σ t) (i : Fin w.d)
    (hi : Function.update x i (!x i) ∈ hCont A w σ t) :
    x ∈ Set.range fun a => (hRun A w σ t a).1 := by
  cases t with
  | zero => simpa [hCont] using hx
  | succ t =>
    by_contra hocc
    obtain ⟨h1, u, hu, hu', hpath⟩ := hi
    exact hx ⟨hocc, u, hu, hu', hpath.tail ⟨adj_update x i, h1, hocc⟩⟩

/-- A node cleaned in one round is newly occupied. -/
theorem new_clean_occ (A : HAlgo) (w : HWorld) (σ : RoundSchedule (Fin w.k)) (t : ℕ)
    (x : HNode w.d) (hx : x ∈ hCont A w σ t) (hx' : x ∉ hCont A w σ (t + 1)) :
    x ∈ Set.range fun a => (hRun A w σ (t + 1) a).1 := by
  by_contra hocc
  exact hx' ⟨hocc, x, hx, hocc, .refl⟩

/-! ## Sanity: an admitted instance and a failing program -/

/-- The program that never moves. -/
def idleHypercube : HAlgo := ⟨0, fun s _ => (s, none)⟩

/-- **The idle program fails** on every instance of dimension at least one. -/
theorem idleHypercube_fails (w : HWorld) (hd : 0 < w.d) :
    ¬ model_hypercube.Solves idleHypercube w := by
  intro h
  let σ : RoundSchedule (Fin w.k) := fun _ => Set.univ
  have hrun : ∀ t a, (hRun idleHypercube w σ t a).1 = w.home := by
    intro t
    induction t with
    | zero => intro a; rfl
    | succ t ih =>
      intro a
      have : (hRun idleHypercube w σ (t + 1) a).1 = (hRun idleHypercube w σ t a).1 := by
        simp only [hRun]
        split_ifs <;> rfl
      rw [this, ih]
  let x : HNode w.d := Function.update w.home ⟨0, hd⟩ (!w.home ⟨0, hd⟩)
  have hx : x ≠ w.home := fun e => by
    have := congrFun e ⟨0, hd⟩
    simp [x] at this
  have hocc : ∀ t, x ∉ Set.range fun a => (hRun idleHypercube w σ t a).1 := by
    rintro t ⟨a, ha⟩
    exact hx (ha.symm.trans (hrun t a))
  have hC : ∀ t, x ∈ hCont idleHypercube w σ t := by
    intro t
    induction t with
    | zero => exact hocc 0
    | succ t ih => exact ⟨hocc _, x, ih, hocc _, .refl⟩
  obtain ⟨T, hT⟩ := ((goal_iff _ _).1 (h σ fun a t => ⟨t, le_rfl, trivial⟩).1).2.2
  have hT' : hCont idleHypercube w σ T = ∅ := hT
  have := hC T
  rw [hT'] at this
  exact this

/-- An admitted instance: dimension `1`, three agents. -/
def edgeWorld : HWorld := ⟨1, 3, by decide, fun _ => false, Fin.val, Fin.val_injective⟩

/-- `edgeWorld` is admitted, and the idle program fails on it.  `HypercubeSweep.lean` has a
program that solves it (`sweep_solves_edgeWorld`). -/
theorem edgeWorld_admitted :
    model_hypercube.admits idleHypercube edgeWorld ∧
      ¬ model_hypercube.Solves idleHypercube edgeWorld :=
  ⟨trivial, idleHypercube_fails _ Nat.one_pos⟩

end MobilityMatters.Survey.Decontamination.Models
