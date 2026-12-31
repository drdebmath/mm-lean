module

public import MobilityMatters.Assemble.DecidingAgentsVerify

@[expose] public section

/-!
# Simple instances for the deciding-agents assembler (hub task #805, engine finding D1)

Source: [Fraigniaud2017Decidability] (Fraigniaud & Pelc, "Decidability classes for mobile
agents computing", arXiv:1011.2719v1), §2, printed pp. 2–4: the configurations are finite,
**simple**, undirected, connected port-labelled graphs `G` with a nonempty start multiset `S`,
arbitrary injective positive identifiers and arbitrary binary inputs; all agents must eventually
decide, all yes on membership and at least one no otherwise.  The statements affected by this
finding are §2.2 p.4 (with footnote 2: path, tree, #nodes are not in `MAD`), Thm 4.2 p.13 and
Thm 4.3 pp.13–14 (single agent, with and without size/map knowledge), and §4 p.12 / §5 p.14
with Claims 3.3–3.4 pp.10–11 (`k ≥ 2` known agents decide every problem of `Δ`).

**Finding D1.**  `InstanceOk` (with `Team.ok`) of the assembler `assemble` admits every valid,
connected port graph, including self-loops and parallel edges, while the source assumes simple
graphs.  `VerifyWF` of the verification module already requires `PGraph.Simple`.  The engine
change (adding `PGraph.Simple` to `InstanceOk`) is coordinator work; this leaf file supplies the
source reading as an additive component and does not change `DecidingAgents.lean` or
`DecidingAgentsVerify.lean`.

Affected generated builders (all `assemble ax familyGoal`): `model_base`, `model_single`,
`model_known_team`, `model_single_size`, `model_single_map`.  Until the engine changes, their
restated row classes carry `w.c.g.Simple` explicitly.

Scope remark (D3), verbatim from the contract: Lean's Id-free, iso-invariant `Problem` does not
encode central computability (D3).

This task books no row.  The PROVED rows 1–3 and 10–12 (explicit simple classes) and the
broader known-team row 9 keep their names and statuses; the three open questions of hub task
#191 remain text records.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| §2 p.2–4, simple graphs | `SimpleInstanceOk`, `assembleSimple` | definitions |
| (component) admits/Solves/goal are the old ones ∧ simple | `assembleSimple_admits_iff`, `assembleSimple_solves_iff`, `assembleSimple_goal_iff` | PROVED |
| old reading recovered on simple worlds | `assembleSimple_admits_iff_of_simple`, `assembleSimple_solves_iff_of_simple`, `assembleSimple_goal_iff_of_simple` | PROVED |
| run, knowledge and bounds retained | `assembleSimple_bits`, `_time`, `_timeBounded`, `_size`, `_team`, … | PROVED (`rfl`) |
| bridge to the verification model | `simpleInstanceOk_iff_verifyWF` | PROVED |
| separating execution (one node, one loop), any admitted `k` | `loop_separates` | PROVED |
| `k = 1` (base, single, size, map) | `loop_separates_one` | PROVED |
| `k = 2` (known team) | `loop_separates_two` | PROVED |

The separating execution is run in the real engine (`runOf`, `Decides`, `DSolves`): on the
one-node graph with one loop (degree 2, both ports lead to the node, return ports `0 ↔ 1`),
all agents start at the node with empty inputs and identifiers `i + 1`; the program `yesProg`
takes port `0` and outputs yes in round `1` (`loopWorld_run_one`).  The old builder admits and
solves this instance of the constant-true problem, the simple builder admits no algorithm on
it, since port `0` leads back to its own node.
-/

namespace MobilityMatters.Assemble.DecidingAgents

open MobilityMatters.Formalization

/-! ## The simple reading -/

/-- A **well-formed simple** instance: `InstanceOk` and a simple graph (`PGraph.Simple`). -/
def SimpleInstanceOk (ax : DecideAxes) (w : DInstance) : Prop :=
  InstanceOk ax w ∧ w.c.g.Simple

/-- **Bridge** to the verification model: a simple well-formed instance is a `VerifyWF`
configuration with injective identifiers. -/
theorem simpleInstanceOk_iff_verifyWF (ax : DecideAxes) (w : DInstance) :
    SimpleInstanceOk ax w ↔ VerifyWF ax w.c ∧ Function.Injective w.ids :=
  ⟨fun ⟨⟨a, b, c, d⟩, s⟩ => ⟨⟨a, s, b, c⟩, d⟩, fun ⟨⟨a, s, b, c⟩, d⟩ => ⟨⟨a, b, c, d⟩, s⟩⟩

/-- The **assembled model on simple graphs**: the record `assemble ax g` with simplicity
conjoined in `admits`, `Solves` and `goal`. -/
noncomputable def assembleSimple (ax : DecideAxes) (g : DecideGoal) : Model :=
  { assemble ax g with
    goal := fun (alg : Problem → Program) (w : DInstance) =>
      (assemble ax g).goal alg w ∧ w.c.g.Simple
    Solves := fun (alg : Problem → Program) (w : DInstance) =>
      (assemble ax g).Solves alg w ∧ w.c.g.Simple
    admits := fun (alg : Problem → Program) (w : DInstance) =>
      (assemble ax g).admits alg w ∧ w.c.g.Simple }

section
variable (ax : DecideAxes) (g : DecideGoal) (alg : Problem → Program) (w : DInstance)

theorem assembleSimple_admits_iff :
    (assembleSimple ax g).admits alg w ↔ (assemble ax g).admits alg w ∧ w.c.g.Simple :=
  Iff.rfl

theorem assembleSimple_admits_iff_simpleInstanceOk :
    (assembleSimple ax g).admits alg w ↔ SimpleInstanceOk ax w :=
  Iff.rfl

theorem assembleSimple_solves_iff :
    (assembleSimple ax g).Solves alg w ↔ (assemble ax g).Solves alg w ∧ w.c.g.Simple :=
  Iff.rfl

theorem assembleSimple_solves_iff_dsolves :
    (assembleSimple ax g).Solves alg w ↔ DSolves ax alg w ∧ w.c.g.Simple :=
  Iff.rfl

theorem assembleSimple_goal_iff :
    (assembleSimple ax g).goal alg w ↔ (assemble ax g).goal alg w ∧ w.c.g.Simple :=
  Iff.rfl

/-- **The old reading is recovered on simple worlds** (admission). -/
theorem assembleSimple_admits_iff_of_simple (hs : w.c.g.Simple) :
    (assembleSimple ax g).admits alg w ↔ (assemble ax g).admits alg w :=
  ⟨And.left, fun h => ⟨h, hs⟩⟩

/-- **The old reading is recovered on simple worlds** (solving). -/
theorem assembleSimple_solves_iff_of_simple (hs : w.c.g.Simple) :
    (assembleSimple ax g).Solves alg w ↔ (assemble ax g).Solves alg w :=
  ⟨And.left, fun h => ⟨h, hs⟩⟩

/-- **The old reading is recovered on simple worlds** (goal). -/
theorem assembleSimple_goal_iff_of_simple (hs : w.c.g.Simple) :
    (assembleSimple ax g).goal alg w ↔ (assemble ax g).goal alg w :=
  ⟨And.left, fun h => ⟨h, hs⟩⟩

/-! ### The run, the knowledge and the bounds are the old builder's -/

theorem assembleSimple_assumptions :
    (assembleSimple ax g).assumptions = (assemble ax g).assumptions := rfl
theorem assembleSimple_World : (assembleSimple ax g).World = (assemble ax g).World := rfl
theorem assembleSimple_Algo : (assembleSimple ax g).Algo = (assemble ax g).Algo := rfl
theorem assembleSimple_bits :
    (assembleSimple ax g).bits alg w = (assemble ax g).bits alg w := rfl
theorem assembleSimple_bits_eq : (assembleSimple ax g).bits alg w = instanceBits ax alg w := rfl
theorem assembleSimple_time :
    (assembleSimple ax g).time alg w = (assemble ax g).time alg w := rfl
theorem assembleSimple_time_eq : (assembleSimple ax g).time alg w = instanceTime ax alg w := rfl
theorem assembleSimple_timeBounded :
    (assembleSimple ax g).timeBounded alg w ↔ (assemble ax g).timeBounded alg w := Iff.rfl
theorem assembleSimple_size : (assembleSimple ax g).size w = (assemble ax g).size w := rfl
theorem assembleSimple_team : (assembleSimple ax g).team w = (assemble ax g).team w := rfl
theorem assembleSimple_teamAt :
    (assembleSimple ax g).teamAt alg w = (assemble ax g).teamAt alg w := rfl
theorem assembleSimple_edges : (assembleSimple ax g).edges w = (assemble ax g).edges w := rfl
theorem assembleSimple_degree : (assembleSimple ax g).degree w = (assemble ax g).degree w := rfl
theorem assembleSimple_diameter :
    (assembleSimple ax g).diameter w = (assemble ax g).diameter w := rfl
theorem assembleSimple_cost : (assembleSimple ax g).cost alg w = (assemble ax g).cost alg w := rfl

end

/-! ## The separating execution -/

/-- The one-node graph with one loop: degree `2`, both ports lead to the node, return ports
`0 ↔ 1`. -/
def loopGraph : PGraph where
  n := 1
  deg _ := 2
  nbr _ _ := ⟨0, Nat.one_pos⟩
  back _ p := if p = 0 then 1 else 0

theorem loopGraph_valid : loopGraph.Valid := by
  intro v p hp
  change p < 2 at hp
  refine ⟨?_, Fin.ext (by have := v.2; change _ < 1 at this; change 0 = v.val; omega), ?_⟩
  · change (if p = 0 then 1 else 0) < 2
    split_ifs <;> omega
  · change (if (if p = 0 then 1 else 0) = 0 then 1 else 0) = p
    interval_cases p <;> rfl

theorem loopGraph_connected : loopGraph.Connected := by
  refine ⟨Nat.one_pos, fun v w => ?_⟩
  have hv := v.2
  have hw := w.2
  change _ < 1 at hv hw
  obtain rfl : v = w := Fin.ext (by omega)
  exact Relation.ReflTransGen.refl

/-- The loop graph is not simple: its port `0` leads back to its own node. -/
theorem loopGraph_not_simple : ¬ loopGraph.Simple := fun h =>
  (h ⟨0, Nat.one_pos⟩ 0 (show 0 < 2 from Nat.two_pos)).1 rfl

/-- The configuration: `k` agents at the node, with empty inputs. -/
def loopConfig (k : ℕ) : Config where
  g := loopGraph
  k := k
  start _ := ⟨0, Nat.one_pos⟩
  inputs _ := []

/-- The constant-true problem. -/
def trueProb : Problem := ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩

/-- The instance: the constant-true problem on `loopConfig k`, identifiers `i + 1`. -/
def loopWorld (k : ℕ) : DInstance where
  prob := trueProb
  c := loopConfig k
  ids i := i.val + 1

/-- The program: take port `0` and output yes. -/
def yesProg : Program where
  init _ _ _ := 0
  step _ _ := (0, some 0, some true)

theorem moveAgent_dec (g : PGraph) (a : AState g.n) (st : ℕ) (mv : Option ℕ)
    (out : Option Bool) :
    (moveAgent g a st mv out).dec = (match a.dec with
      | some b => some b
      | none => out) := by
  cases mv with
  | none => rfl
  | some p =>
    simp only [moveAgent]
    split_ifs <;> rfl

/-- Under `yesProg`, on every configuration, no agent has decided in round `0` and every
agent has decided yes from round `1` on. -/
theorem yesProg_dec (know : Know) (c : Config) (ids : Fin c.k → ℕ) :
    ∀ t i, (run yesProg know c ids t i).dec = if t = 0 then none else some true
  | 0, _ => rfl
  | t + 1, i => by
    show (stepAll yesProg c (run yesProg know c ids t) i).dec = _
    simp only [stepAll, moveAgent_dec, yesProg_dec know c ids t i]
    by_cases ht : t = 0 <;> simp [ht, yesProg]

/-- In round `1` of the loop world every agent is at the node, entered by port `1`, and has
decided yes. -/
theorem loopWorld_run_one (ax : DecideAxes) (k : ℕ) (i : Fin k) :
    runOf ax (fun _ => yesProg) (loopWorld k) 1 i =
      ⟨0, ⟨0, Nat.one_pos⟩, some 1, some true⟩ := rfl

theorem loopWorld_instanceOk (ax : DecideAxes) (k : ℕ) (hk : ax.team.ok k) :
    InstanceOk ax (loopWorld k) :=
  ⟨loopGraph_valid, loopGraph_connected, hk, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

/-- The agents running `yesProg` decide the loop world, in the real engine. -/
theorem loopWorld_decides (ax : DecideAxes) (k : ℕ) :
    Decides ax (fun _ => yesProg) (loopWorld k) := by
  refine ⟨fun i => ⟨1, ?_⟩, fun _ i t b h => ?_, fun h => absurd trivial h⟩
  · rw [runOf, yesProg_dec]; simp
  · rw [runOf, yesProg_dec] at h
    by_cases ht : t = 0
    · simp [ht] at h
    · simpa [ht] using h

/-- **The separating execution**, for every axes and team size `k` the axes admit: the old
builder admits and is solved on `loopWorld k`, the simple builder admits no algorithm there
and is solved by none. -/
theorem loop_separates (ax : DecideAxes) (g : DecideGoal) (k : ℕ) (hk : ax.team.ok k) :
    (assemble ax g).admits (fun _ => yesProg) (loopWorld k) ∧
      (assemble ax g).Solves (fun _ => yesProg) (loopWorld k) ∧
      DSolves ax (fun _ => yesProg) (loopWorld k) ∧
      ∀ alg : Problem → Program,
        ¬ (assembleSimple ax g).admits alg (loopWorld k) ∧
          ¬ (assembleSimple ax g).Solves alg (loopWorld k) ∧
          ¬ (assembleSimple ax g).goal alg (loopWorld k) :=
  ⟨loopWorld_instanceOk ax k hk, ⟨loopWorld_instanceOk ax k hk, loopWorld_decides ax k⟩,
    ⟨loopWorld_instanceOk ax k hk, loopWorld_decides ax k⟩,
    fun _ => ⟨fun h => loopGraph_not_simple h.2, fun h => loopGraph_not_simple h.2,
      fun h => loopGraph_not_simple h.2⟩⟩

/-- The separating execution with one agent (base, single, size, map: team `unknown` or
`single`). -/
theorem loop_separates_one (ax : DecideAxes) (g : DecideGoal) (hax : ax.team ≠ .known) :
    (assemble ax g).Solves (fun _ => yesProg) (loopWorld 1) ∧
      ∀ alg : Problem → Program, ¬ (assembleSimple ax g).admits alg (loopWorld 1) := by
  have hk : ax.team.ok 1 := by
    cases h : ax.team with
    | unknown => exact le_refl 1
    | single => rfl
    | known => exact absurd h hax
  exact ⟨(loop_separates ax g 1 hk).2.1, fun alg => ((loop_separates ax g 1 hk).2.2.2 alg).1⟩

/-- The separating execution with two agents (known team, also `unknown`). -/
theorem loop_separates_two (ax : DecideAxes) (g : DecideGoal) (hax : ax.team ≠ .single) :
    (assemble ax g).Solves (fun _ => yesProg) (loopWorld 2) ∧
      ∀ alg : Problem → Program, ¬ (assembleSimple ax g).admits alg (loopWorld 2) := by
  have hk : ax.team.ok 2 := by
    cases h : ax.team with
    | unknown => show 1 ≤ 2; omega
    | single => exact absurd h hax
    | known => exact le_refl 2
  exact ⟨(loop_separates ax g 2 hk).2.1, fun alg => ((loop_separates ax g 2 hk).2.2.2 alg).1⟩

end MobilityMatters.Assemble.DecidingAgents
