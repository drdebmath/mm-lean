module

public import MobilityMatters.Survey.Rendezvous.Models.Anonymous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.Anonymous
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Survey.Rendezvous.Shared.LookEq
public import MobilityMatters.Survey.Rendezvous.Shared.InvStep
public import MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok

@[expose] public section

/-!
# Rendezvous, variant `anonymous`: the outstanding source-scoped rows (hub task #908)

NOT GENERATED.  The three rows of the brief, read at the variant's own model `model_anonymous`,
are **REFUTED** at that model: each is false, with a Lean witness below.  Since 23 Dec 2026 the
credited statements `Claims.rendezvous.<row>_at_model` read the feasible-start models instead
(ruling of 8 Dec 2026 on task #105), so these theorems do not refute the credited rows.

**Why (a model artefact, not a source error; finding F1 of the source contract #879,
confirmed by task #105).**  `model_anonymous := composeDelayAnon axes_anonymous familyGoal
parts_anonymous` admits every two-agent instance and reads the goal on every delayed run,
delay `0` included.  The instance `ComposeFacts.twoPathInstance` (`K₂`, port `0` at both ends,
one agent at each end) is a symmetric start; with delay `0` no deterministic algorithm meets
(`not_solves_twoPath` below; the same fact as `Proofs.no_algorithm_meets_anonymous`, proved
here again on the light invariant of `AsyncNodeOnly.lean` to keep the import closure within
budget: `Proofs.lean` alone has a closure of 76).  The sources read their results on the
feasible starts only:

* [Czyzowicz2012Forget] abstract p.1 ("guarantees deterministic rendezvous when it is
  feasible ... regardless of the delay"), p.3 after Lemma 1: an algorithm with `O(log n)`
  bits solves rendezvous for every pair of nonsymmetric start nodes (`V(u) ≠ V(v)`) and
  every delay; quantifiers `∃ alg ∀ G (n nodes) ∀ nonsymmetric u v ∀ τ, meet`.
* [Pelc2019Time] Def. 3.1 and Lemma 3.1 (p.5), Thm 3.1 and Cor. 3.1 (PDF p.9): the STIC
  `[(u, v), δ]` is feasible iff `u, v` are nonsymmetric, or symmetric with `δ ≥ Shrink(u, v)`;
  algorithm UniversalRV meets for every feasible STIC; quantifiers
  `∃ alg ∀ G ∀ feasible [(u,v),δ], meet`.

So the model's reading moves the feasibility condition out (it admits symmetric starts at delay
`0`), and every existence row over it is false.  Task #105 (accepted 8 Dec 2026) added the
feasible-start sibling models `model_anonymous_nonsym` and `model_anonymous_feasible`
(`Survey/Rendezvous/FeasibleStarts.lean`), and the credited rows are bound to them.  The proofs
of the rows at those models are NOT FORMALISED here.

| source | Lean | status |
|---|---|---|
| [Czyzowicz2012Forget] p.1, p.3: `O(log n)` bits, every nonsymmetric start, every delay | `obligation_Czyzowicz2012Forget_anonymous_0_refuted` | REFUTED at `model_anonymous` (witness `ComposeFacts.twoPathInstance`, delay 0) |
| [Pelc2019Time] Thm 3.1, Cor 3.1 p.9: UniversalRV meets every feasible STIC | `obligation_Pelc2019Time_anonymous_1_refuted` | REFUTED at `model_anonymous` (same witness) |
| optimality of memory `Θ(log n)` ([Czyzowicz2012Forget]) | `obligation_optimal_memory_anonymous_refuted` | REFUTED at `model_anonymous` (its upper half is the first row) |
| the credited rows `…_at_model`, at `model_anonymous_nonsym` / `model_anonymous_feasible` | — | NOT FORMALISED |
| time `(n+τ)^{O(n+τ)}` of [Pelc2019Time] | — | NOT STATED (`τ` is not a model quantity) |

Helper results: `twoPath_instanceOk` (the witness is a well-formed instance of the model);
`syncConf`, `Inv`, `look_eq`, `inv_step`, `inv_all` (under the fully synchronous schedule, delay
`0`, two identical silent anonymous agents keep equal states and lights and stay on different
nodes; adapted from `Survey/Rendezvous/AsyncNodeOnly.lean`, task 309 D1); `not_solves_twoPath`;
`solves_team_two`, `no_universal` (no algorithm solves every admitted instance once it admits
one).  The row refutations follow the compiled sanity witnesses of contract #879.
-/

namespace MobilityMatters.Survey.Rendezvous.AnonymousRemaining

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models

open MobilityMatters.Assemble.GraphAgents.Compose in
/-- The symmetric two-node path is a well-formed instance of `model_anonymous`. -/
theorem twoPath_instanceOk :
    parts_anonymous.instanceOk axes_anonymous ComposeFacts.twoPathInstance :=
  MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok.twoPath_instanceOk

/-- The environment of every round: empty whiteboards. -/
def env0 (p : GraphAgentProgram) : (graphAgentSystem ComposeFacts.twoPathInstance p).Adv :=
  ⟨fun _ => 0, ()⟩

/-- The configurations of the fully synchronous run (delay `0`). -/
noncomputable def syncConf (p : GraphAgentProgram)
    (h : p.agents = ComposeFacts.twoPathInstance.team) :
    ℕ → MobilityMatters.Common.Configuration (graphAgentSystem ComposeFacts.twoPathInstance p)
      p.stateType
  | 0 => parts_anonymous.initialConf ComposeFacts.twoPathInstance p h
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

/-- Under the invariant `Inv`, any two agents of the two-node path see the same snapshot once the other agents are forgotten: same own light entry and same count (one) of agents at their node. The proof is the shared lemma `Shared.LookEq.look_eq_of_lights_nodes` (task #4937). -/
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
    Inv p (parts_anonymous.initialConf ComposeFacts.twoPathInstance p h) := by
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

/-- For a silent program on the two-node path, the invariant `Inv` (equal states and lights, distinct nodes) holds at every round `t` of the fully synchronous run `syncConf`, by induction from `inv_init` and `inv_step`. -/
theorem inv_all (p : GraphAgentProgram) (hp : p.Silent)
    (h : p.agents = ComposeFacts.twoPathInstance.team) (t : ℕ) :
    Inv p (syncConf p h t) := by
  induction t with
  | zero => exact inv_init p h
  | succ t ih => exact inv_step p hp _ ih

/-- **No algorithm of `model_anonymous` meets on the symmetric two-node path**: in the run with
delay `0` the two agents never share a node. -/
theorem not_solves_twoPath (alg : model_anonymous.Algo) :
    ¬ model_anonymous.Solves alg ComposeFacts.twoPathInstance := by
  intro hs
  obtain ⟨hag, ⟨hsil, -⟩, -, -, hread⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from hs)
  have hp : alg.1.program.Silent := hsil rfl
  obtain ⟨t, i, j, hij, hpos⟩ := hread hag (syncExec alg.1.program hag).toRelaxed
    ⟨fun _ => 0, fun _ _ => iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩ rfl
    ⟨MobilityMatters.Common.Execution.noFaults _, fun _ _ _ => rfl,
      fun h => absurd (h : Start.delay = .simultaneous) (by decide),
      fun h => absurd (h : GraphAgentFamily.rendezvous = .blackHoleSearch) (by decide)⟩
  exact (inv_all alg.1.program hp hag t i j).2.2 hij hpos

/-- Every solving algorithm of `model_anonymous` runs on a team of two. -/
theorem solves_team_two (alg : model_anonymous.Algo) (w : GraphAgentInstance)
    (h : model_anonymous.Solves alg w) : w.team = 2 := by
  obtain ⟨-, -, -, h2, -⟩ := (show _ ∧ _ ∧ _ ∧ _ ∧ _ from h)
  exact h2 rfl

/-- No algorithm of `model_anonymous` solves every instance it admits, once it admits one. -/
theorem no_universal (alg : model_anonymous.Algo) (w : GraphAgentInstance)
    (hw : model_anonymous.admits alg w)
    (hall : ∀ v, model_anonymous.admits alg v → model_anonymous.Solves alg v) : False := by
  have h2 : ComposeFacts.twoPathInstance.team = alg.1.program.agents := by
    rw [← hw.1]; exact (solves_team_two alg w (hall w hw)).symm
  exact not_solves_twoPath alg (hall _ ⟨h2, twoPath_instanceOk⟩)

/-- **[Czyzowicz2012Forget] row, REFUTED at `model_anonymous`.** -/
theorem obligation_Czyzowicz2012Forget_anonymous_0_refuted :
    ¬ Claims.rendezvous.obligation_Czyzowicz2012Forget_anonymous_0 model_anonymous
      model_anonymous_assumptions := by
  rintro ⟨alg, C, ⟨w, hw⟩, -, -, -, hs⟩
  exact no_universal alg w hw.1 (fun v hv => hs v ⟨hv, trivial⟩)

/-- **[Pelc2019Time] row, REFUTED at `model_anonymous`.** -/
theorem obligation_Pelc2019Time_anonymous_1_refuted :
    ¬ Claims.rendezvous.obligation_Pelc2019Time_anonymous_1 model_anonymous
      model_anonymous_assumptions := by
  rintro ⟨alg, -, -, -, -, ⟨w, hw⟩, hs⟩
  exact no_universal alg w hw hs

/-- **Memory optimality row, REFUTED at `model_anonymous`** (its upper half is false). -/
theorem obligation_optimal_memory_anonymous_refuted :
    ¬ Claims.rendezvous.obligation_optimal_memory_anonymous model_anonymous
      model_anonymous_assumptions := by
  rintro ⟨⟨alg, C, ⟨w, hw⟩, -, -, -, hs⟩, -⟩
  exact no_universal alg w hw.1 (fun v hv => hs v ⟨hv, trivial⟩)

end MobilityMatters.Survey.Rendezvous.AnonymousRemaining
