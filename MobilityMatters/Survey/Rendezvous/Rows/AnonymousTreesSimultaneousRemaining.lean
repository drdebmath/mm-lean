module

public import MobilityMatters.Survey.Rendezvous.Models.AnonymousTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.AnonymousTreesSimultaneous
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Shared.LookEq
public import MobilityMatters.Survey.Rendezvous.Shared.InvStep
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# Rendezvous, variant `anonymous_trees_simultaneous`: the outstanding source-scoped row (hub task #909)

NOT GENERATED.  The row of the brief, read at the variant's own model
`model_anonymous_trees_simultaneous`, is **REFUTED** at that model, with a Lean witness below.
Since 23 Dec 2026 the credited statement
`Claims.rendezvous.obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_at_model` reads
the feasible-start model instead (ruling of 8 Dec 2026 on task #105), so this theorem does not
refute the credited row.

**Source and quantifiers.**  [Fraigniaud2013Delays] §1, Fact 1.1, and §1.1 (PDF pp. 1-3): rendezvous
with simultaneous start in a tree is feasible iff the start nodes are not perfectly symmetrizable;
"throughout the paper, we consider only non perfectly symmetrizable initial positions"; two
identical agents with `O(log ℓ + log log n)` bits meet in all trees with `n` nodes and `ℓ` leaves.
Quantifiers: `∃ alg ∀ tree T ∀ port labelling ∀ start (u, v) not perfectly symmetrizable, meet`.

**Why refuted (a model artefact, not a source error; finding F1 of contract #879, task #105, the
same as sibling task #908 `Rows/AnonymousRemaining.lean`).**  `model_anonymous_trees_simultaneous`
admits every two-agent tree instance, among them `ComposeFacts.twoPathInstance` (`K₂`, port `0` at
both ends, one agent at each end): `K₂` is a tree (`top_two_isTree`), and the start is perfectly
symmetrizable.  In the fully synchronous run two identical silent anonymous agents keep equal
states and lights and swap or stay together, so they never share a node (`not_solves_twoPath`; the
same fact as `Proofs.no_algorithm_meets_anonymous_trees_simultaneous`, proved here again on the
light invariant of `AsyncNodeOnly.lean` / `AnonymousRemaining.lean`, because `Proofs.lean` alone has
an import closure of 76).  The feasible-start sibling `model_anonymous_trees_simultaneous_feasible`
(`CoverageModels.lean`, task #105) is the model of the source's reading; the credited row is bound
to it.

| source | Lean | status |
|---|---|---|
| [Fraigniaud2013Delays] §1.1 p.2: `O(log ℓ + log log n)` bits, every non perfectly symmetrizable tree start, simultaneous start | `obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_refuted` | REFUTED at `model_anonymous_trees_simultaneous` (witness `ComposeFacts.twoPathInstance`) |
| the credited row `…_at_model`, at `model_anonymous_trees_simultaneous_feasible` | — | NOT FORMALISED |
| the bound `O(log ℓ + log log n)` itself | — | NOT STATED (`ℓ` is not a model quantity; the generated row is `Claim` with `Bound.finite` everywhere) |

Helper results: `top_two_isTree`, `twoPath_instanceOk` (the witness is a well-formed instance of
the model); `syncConf`, `syncExec`, `Inv`, `look_eq`, `inv_init`, `nbr_ne`, `inv_step`, `inv_all`
(under the fully synchronous schedule two identical silent anonymous agents keep equal states and
lights and stay on different nodes); `not_solves_twoPath`; `solves_team_two`, `no_universal` (no
algorithm solves every admitted instance once it admits one).
-/

namespace MobilityMatters.Survey.Rendezvous.AnonymousTreesSimultaneousRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

/-- **The two-node path is a tree**: it is connected, and it has `1 = 2 - 1` edge. -/
theorem top_two_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨by decide, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The symmetric two-node path is a well-formed instance of `model_anonymous_trees_simultaneous`
(the topology meaning `Tree` asks for a tree: `K₂` is one). -/
theorem twoPath_instanceOk :
    parts_anonymous_trees_simultaneous.instanceOk axes_anonymous_trees_simultaneous
      ComposeFacts.twoPathInstance :=
  ⟨(by decide : 1 ≤ 2), trivial, fun i => i.isLt, ⟨(by decide : 1 ≤ 2), (by decide : 2 ≤ 2), fun _ => rfl⟩,
    trivial, top_two_isTree, fun _ => ComposeFacts.twoPath_connected,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The environment of every round: empty whiteboards. -/
def env0 (p : GraphAgentProgram) : (graphAgentSystem ComposeFacts.twoPathInstance p).Adv :=
  ⟨fun _ => 0, ()⟩

/-- The configurations of the fully synchronous run (simultaneous start). -/
noncomputable def syncConf (p : GraphAgentProgram)
    (h : p.agents = ComposeFacts.twoPathInstance.team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType
  | 0 => parts_anonymous_trees_simultaneous.initialConf ComposeFacts.twoPathInstance p h
  | t + 1 => MobilityMatters.Common.step _ (p.toAlgorithm ComposeFacts.twoPathInstance) Set.univ
      (env0 p) (syncConf p h t)

/-- The fully synchronous execution of a program on the two-node path. -/
noncomputable def syncExec (p : GraphAgentProgram)
    (h : p.agents = ComposeFacts.twoPathInstance.team) :
    MobilityMatters.Common.Execution (graphAgentSystem ComposeFacts.twoPathInstance p)
      (p.toAlgorithm ComposeFacts.twoPathInstance) where
  conf := syncConf p h
  sched := fun _ => Set.univ
  adv := fun _ => env0 p
  step_eq := fun _ => rfl

/-- The invariant: equal states, equal lights, distinct nodes. -/
def Inv (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) : Prop :=
  ∀ i j, (c i).2 = (c j).2 ∧ (c i).1.2 = (c j).1.2 ∧ (i ≠ j → (c i).1.1 ≠ (c j).1.1)

/-- If `Inv p c` holds, any two agents `i`, `j` get the same snapshot once the other agents are forgotten: equal own lights, and each is alone on its node (the nodes are pairwise distinct). The proof is the shared lemma `Shared.LookEq.look_eq_of_lights_nodes` (task #4937). -/
theorem look_eq (p : GraphAgentProgram)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) (hc : Inv p c) (i j : Fin p.agents) :
    forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) i) =
      forgetOthers ((graphAgentSystem ComposeFacts.twoPathInstance p).look (env0 p)
        (fun a => (c a).1) j) :=
  MobilityMatters.Survey.Rendezvous.Shared.LookEq.look_eq_of_lights_nodes p c
    (fun i j => (hc i j).2.1) (fun i j => (hc i j).2.2) i j

/-- The invariant holds at the start: anonymous agents carry equal lights. -/
theorem inv_init (p : GraphAgentProgram) (h : p.agents = ComposeFacts.twoPathInstance.team) :
    Inv p (parts_anonymous_trees_simultaneous.initialConf ComposeFacts.twoPathInstance p h) := by
  intro i j
  exact ⟨rfl, rfl, fun hij hpos => hij (Fin.ext (congrArg (fun x : Fin 2 => x.val) hpos))⟩

/-- Crossing the edge from two different nodes ends on two different nodes. The proof is the
shared lemma `Shared.InvStep.twoPath_nbr_ne` (task #4966). -/
theorem nbr_ne : ∀ (u v : Fin 2) (q : Fin 1), u ≠ v →
    ComposeFacts.twoPathPortGraph.nbr u q ≠ ComposeFacts.twoPathPortGraph.nbr v q :=
  MobilityMatters.Survey.Rendezvous.Shared.InvStep.twoPath_nbr_ne

/-- One fully synchronous round keeps the invariant. The proof is the shared lemma
`Shared.InvStep.symInv_step_of_silent` (task #4966): `Inv` and `env0` are definitionally its
`SymInv` and `env0`. -/
theorem inv_step (p : GraphAgentProgram) (hp : p.Silent)
    (c : MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType) (hc : Inv p c) :
    Inv p (MobilityMatters.Common.step _ (p.toAlgorithm ComposeFacts.twoPathInstance) Set.univ
      (env0 p) c) :=
  MobilityMatters.Survey.Rendezvous.Shared.InvStep.symInv_step_of_silent p hp c hc

/-- For a silent program `p` on the symmetric two-node path, the invariant `Inv` holds at every round `t` of the fully synchronous run `syncConf`: by induction, from `inv_init` and `inv_step`. -/
theorem inv_all (p : GraphAgentProgram) (hp : p.Silent)
    (h : p.agents = ComposeFacts.twoPathInstance.team) (t : ℕ) :
    Inv p (syncConf p h t) := by
  induction t with
  | zero => exact inv_init p h
  | succ t ih => exact inv_step p hp _ ih

/-- **No algorithm of `model_anonymous_trees_simultaneous` meets on the symmetric two-node
path**: in the fully synchronous run (simultaneous start) the two agents never share a node. -/
theorem not_solves_twoPath (alg : model_anonymous_trees_simultaneous.Algo) :
    ¬ model_anonymous_trees_simultaneous.Solves alg ComposeFacts.twoPathInstance := by
  intro hs
  obtain ⟨hag, ⟨hsil, -⟩, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hp : alg.1.program.Silent := hsil rfl
  obtain ⟨t, i, j, hij, hpos⟩ := hread hag (syncExec alg.1.program hag).toRelaxed
    (fun _ => rfl) rfl
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl, fun _ => rfl,
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact (inv_all alg.1.program hp hag t i j).2.2 hij hpos

/-- Every solving algorithm of `model_anonymous_trees_simultaneous` runs on a team of two. -/
theorem solves_team_two (alg : model_anonymous_trees_simultaneous.Algo) (w : GraphAgentInstance)
    (h : model_anonymous_trees_simultaneous.Solves alg w) : w.team = 2 := by
  obtain ⟨-, -, -, h2, -⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from h)
  exact h2 rfl

/-- No algorithm of `model_anonymous_trees_simultaneous` solves every instance it admits, once it admits one. -/
theorem no_universal (alg : model_anonymous_trees_simultaneous.Algo) (w : GraphAgentInstance)
    (hw : model_anonymous_trees_simultaneous.admits alg w)
    (hall : ∀ v, model_anonymous_trees_simultaneous.admits alg v →
      model_anonymous_trees_simultaneous.Solves alg v) : False := by
  have h2 : ComposeFacts.twoPathInstance.team = alg.1.program.agents := by
    rw [← hw.1]; exact (solves_team_two alg w (hall w hw)).symm
  exact not_solves_twoPath alg (hall _ ⟨h2, twoPath_instanceOk⟩)

/-- **[Fraigniaud2013Delays] row, REFUTED at `model_anonymous_trees_simultaneous`**: the model
admits the symmetric start `ComposeFacts.twoPathInstance`, on which no algorithm meets. -/
theorem obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0_refuted :
    ¬ Claims.rendezvous.obligation_Fraigniaud2013Delays_anonymous_trees_simultaneous_0
      model_anonymous_trees_simultaneous model_anonymous_trees_simultaneous_assumptions := by
  rintro ⟨alg, -, -, -, -, ⟨w, hw⟩, hs⟩
  exact no_universal alg w hw hs

end MobilityMatters.Survey.Rendezvous.AnonymousTreesSimultaneousRemaining
