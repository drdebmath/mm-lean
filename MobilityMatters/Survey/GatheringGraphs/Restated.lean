module

public import MobilityMatters.Assemble.GraphAgents.DormantStart.IdleFails
public import MobilityMatters.Assemble.GraphAgents.DetectingGoal
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Local
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Initial.Arbitrary
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Simultaneous

@[expose] public section

/-!
# Restated rows of `gathering-graphs` (hub task #1365): sanity facts of the three reviewed models

Hub task #1365 restates three of the rows withdrawn by hub task #265 (Step-1 contract of 9 Dec 2026,
approved by the coordinator ruling of 9 Dec 2026) over three reviewed models that the generator
patch of the task adds (`scripts/generate_models.py`, sequenced after the #1643 2b):

* `model_labelled_dormant_detecting :=
    Compose.composeTStart axes_labelled familyGoal false
      { parts_labelled with goal := DetectingGoal.meaningSimultaneous }`
  ([Bouchard2023Chatter] Thm 4.1, PDF p.47; model p.2: a team of at least two agents with distinct
  positive labels, dispersed starts, adversarial wake-up and wake-on-visit, an occupancy counter and
  no direct communication, gathering with simultaneous declaration);
* `model_homonymous_dormant_detecting := Model.withAdvice (Compose.composeArbitraryTStart
    axes_homonymous_local familyGoal false parts_homonymous_dormant_detecting)` with
  `axes_homonymous_local := { axes_homonymous with communication := .local }` and
  `parts_homonymous_dormant_detecting := { parts_homonymous with communication :=
    Communication.Local.meaning, goal := DetectingGoal.meaningSimultaneous }`
  ([Devismes2026Homonymous] Thm 4.1, PDF p.37; model p.2-3: k >= 2 agents, positive labels that may
  repeat, dormant agents woken by the adversary or by the first visitor, co-located non-dormant agents
  access all information the others hold, advice from an oracle, gathering with simultaneous
  declaration);
* `model_labelled_molla := withTold (Compose.composeT axes_labelled_molla familyGoal false
    parts_labelled_molla) (fun w => w.n) (known := fun w => w.n)` with
  `axes_labelled_molla := { axes_labelled with communication := .local, initial := .arbitrary,
    start := .simultaneous }` and the matching parts with goal `DetectingGoal.meaning`
  ([Molla2023Fast] Thm 16(i), PDF p.16: arbitrary placement, IDs in `[1, n^b]`, all robots awake,
  face-to-face exchange, `n` known, gathering with detection in `O(n^3)` rounds when
  `k >= floor(n/2) + 1`).

The rows (generator patch `ownscratch/lane7/1365/1365-generator.diff`, on top of
`ownscratch/lane2/generate_models-1643.patch`), all STATED ONLY:

| source | Lean name | model | status |
|---|---|---|---|
| [Bouchard2023Chatter] Thm 4.1 p.47 | `obligation_Bouchard2023Chatter_labelled_0` = `ClaimT M (Bound.atLeast 2) finite finite finite` | `model_labelled_dormant_detecting` | STATED ONLY (restated) |
| [Molla2023Fast] Thm 16(i) p.16 | `obligation_Molla2023Fast_labelled_1` (∀ b, class `instances b`, time `C n^3 + C`) | `model_labelled_molla` | STATED ONLY (restated) |
| [Devismes2026Homonymous] Thm 4.1 p.37, class Thm 3.1 p.10 | `obligation_Devismes2026Homonymous_homonymous_0` (oracle `devismesAdvice`, class `2 ≤ k`, symmetry index 1, time `C (n + |λ| + 1)^d`) | `model_homonymous_dormant_detecting` | STATED ONLY (restated) |
| [Dieudonne2016Anonymous] Thm 3.1 / 4.2 | `obligation_Dieudonne2016Anonymous_anonymous_0` | — | NOT STATED (reason updated: survey split pending, G not on engine instances) |
| [Dieudonne2016Anonymous] Thm 4.1 p.16 | `obligation_lb_Dieudonne2016Anonymous_anonymous_0` | — | NOT STATED (reason updated: needs G on `GraphAgentInstance`) |
| open question, labelled | `open_labelled_gathering_graphs_0` | — | OPEN, NOT STATED (reason updated: answered as worded by Bouchard Thm 4.1; rewording pending) |

Step-2 amendments to the approved contract (posted on the task): A1 the Bouchard and Devismes rows
carry the sources' `k ≥ 2` ([Bouchard2023Chatter] p.2: "a team of at least two agents";
[Devismes2026Homonymous] p.2: "Given a team of k ≥ 2 agents"), without which the rows are false (a
lone agent cannot know that it is alone); A2 the Devismes model has `.local` communication
([Devismes2026Homonymous] p.3: a non-dormant agent "can access all information they currently
hold"); A3 the oracle is pinned by the binder `fixedOracle` (not `programs`, whose `ProgramsMet`
obligation asks a solver on every admitted instance, false outside the gatherable class).

The generated model files do not exist before the coordinator's 2b, so the facts below are stated
over the same engine terms (the generated `model_…` are these terms by definition). The witness
instance is the path `0-1-2` of hub task #1643 (`path3Instance`: two good agents at nodes `0` and
`1`, labels `1, 2`); the failing program is the idle program `idleUniform` (every agent stays and
never declares), on its fully synchronous run `path3IdleRun` (a wake run, `wakeRun_of_FSync`).

| item | Lean name | status |
|---|---|---|
| R3 model admits `path3Instance` (team `2 ≥ 2`), idle program admitted and not solving | `labelledDormantDetecting_idle` | PROVED |
| R5 model admits `path3Instance` with the oracle of Thm 4.1, idle program admitted and not solving | `homonymousDormantDetecting_idle` | PROVED |
| R5 class: `2 ≤ team` and symmetry index `1` hold on `path3Instance` | `path3_devismes_class` | PROVED |
| R4 model admits `path3Instance` (arbitrary start, `.local`), idle family admitted and not solving | `labelledMolla_idle` | PROVED |
| R4 class `P_1`: labels in `[1, n^1]`, `n / 2 + 1 ≤ k` on `path3Instance` | `path3_molla_class` | PROVED |
| R4 class `P_0`: one node, one agent with label `1` (`one1Instance`) admitted, in `P_0` (review item `b = 0`) | `molla_b0_admitted` | PROVED |
| R4 class `P_b` inhabited by an admitted instance, every `b` | `molla_class_inhabited` | PROVED |
| R4 / R5 size measures are `w.n` (`withTold`, `withAdvice` wrappers) | `mollaModel_size`, `homModel_size` | PROVED (`rfl`) |
| R5 `minLabel` = smallest label of the team (attained, below every label); `labelBits` = its `Nat.size` | `homModel_minLabel` | PROVED |
| generic: no declaration, so no detecting goal, over wake runs | `path3_idle_not_detecting_W` | PROVED |
| generic: the same over fully synchronous runs | `path3_idle_not_detecting_U` | PROVED |
| a solver separated from the failing program (K2 detecting solver) | — | NOT STATED (a detecting two-agent solver on the dormant models needs a declaration protocol and its run analysis; left to the rows' proof tasks) |

Sources: [Bouchard2023Chatter] p.2 l.78-86 and Thm 4.1 p.47; [Devismes2026Homonymous] p.2 l.80,
p.2-3 (model), Thm 3.1 p.10, Thm 4.1 p.37; [Molla2023Fast] Thm 16(i) p.16.
-/

namespace MobilityMatters.Survey.GatheringGraphs.Restated

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.GatheringGraphs.Models

noncomputable section

/-- The idle run never declares: its output has no flag. -/
theorem path3IdleRun_no_declare (X : Parts) (t : ℕ) (i : Fin path3IP.agents) :
    ¬ DetectingGoal.declaresOf (a := (idleUniform.runAlgorithm path3Instance.team))
      (path3IdleRun X) t i :=
  Bool.false_ne_true

/-- The first good agent of `path3Instance`. -/
theorem path3_good0 :
    (⟨0, by decide⟩ : Fin path3IP.agents) ∈ goodTeamOf (p := path3IP) (w := path3Instance) :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩

/-- A detecting read of the idle run is impossible (either detecting goal). -/
theorem path3_idle_read_false (X : Parts)
    (hgoal : X.goal = DetectingGoal.meaning ∨ X.goal = DetectingGoal.meaningSimultaneous) :
    ¬ X.read (idleUniform.runAlgorithm path3Instance.team) path3Instance (path3IdleRun X) := by
  intro hr
  unfold Parts.read at hr
  have hdet : DetectingGoal.readOf (a := idleUniform.runAlgorithm path3Instance.team)
      (path3IdleRun X) := by
    rcases hgoal with h | h
    · rw [h] at hr
      exact hr
    · rw [h] at hr
      exact hr.1
  obtain ⟨⟨t, v, -, hdecl⟩, -⟩ := hdet
  exact path3IdleRun_no_declare X t _ (hdecl _ path3_good0)

/-- The execution conditions of the idle run, for fault-free parts without global communication
and a goal that is not black-hole search. -/
theorem path3IdleRun_execOk (X : Parts) (axes : GraphAgentAxes)
    (hglob : X.communication.glob = false)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hbh : ¬ X.goal.isBlackHole) :
    X.execOk axes path3Instance (rfl : path3IP.agents = path3Instance.team) (path3IdleRun X) := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ => rfl, fun hb => absurd hb hbh⟩
  rw [hglob, hfaults]
  exact path3IdleRun_noFaults X

/-- **The two detecting goals are not black-hole search**: both `DetectingGoal.meaning` and
`DetectingGoal.meaningSimultaneous` set `isBlackHole := (gatheringGraphs = blackHoleSearch)`, which
is false. It discharges the hypothesis `¬ X.goal.isBlackHole` of `path3IdleRun_execOk` in the two
generic lemmas below. -/
theorem detecting_not_blackHole (X : Parts)
    (hgoal : X.goal = DetectingGoal.meaning ∨ X.goal = DetectingGoal.meaningSimultaneous) :
    ¬ X.goal.isBlackHole := by
  rcases hgoal with h | h <;> rw [h] <;> intro hb <;> cases hb

/-- **Generic, wake runs**: for fault-free parts without global communication whose goal is one
of the two detecting goals, the idle program is admitted on `path3Instance` (given `hok`) and does
not solve it in the dormant reading `composeUW` (all wake runs): on the fully synchronous run
`path3IdleRun`, a wake run, no agent ever declares. -/
theorem path3_idle_not_detecting_W (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (hglob : X.communication.glob = false)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (hgoal : X.goal = DetectingGoal.meaning ∨ X.goal = DetectingGoal.meaningSimultaneous)
    (hok : X.instanceOk axes path3Instance) :
    (composeUW axes goal X).admits (idleAlgoOf X) path3Instance ∧
      ¬ (composeUW axes goal X).Solves (idleAlgoOf X) path3Instance := by
  refine ⟨⟨rfl, hok⟩, ?_⟩
  intro hS
  obtain ⟨-, -, -, -, hall⟩ := hS
  have hg : 1 ≤ path3Instance.goodCount := by decide
  exact path3_idle_read_false X hgoal (hall rfl (path3IdleRun X)
    (wakeRun_of_FSync (path3IdleRun X) (path3IdleRun_fsync X) hg).1 rfl
    (path3IdleRun_execOk X axes hglob hfaults (detecting_not_blackHole X hgoal)))

/-- **Generic, fully synchronous runs**: the same over the team builder `composeU`, for parts
with synchronous timing. The detecting goals are not live, so the task is `Parts.graphTask`, and
`path3IdleRun` is one of its fully synchronous runs. -/
theorem path3_idle_not_detecting_U (X : Parts) (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool)
    (hglob : X.communication.glob = false)
    (hfaults : X.faults = Assumptions.Model.Faults.None.meaning)
    (htiming : X.timing = Assumptions.Model.Timing.Sync.meaning)
    (hgoal : X.goal = DetectingGoal.meaning ∨ X.goal = DetectingGoal.meaningSimultaneous)
    (hok : X.instanceOk axes path3Instance) :
    (composeU axes goal epochs X).admits (idleAlgoOf X) path3Instance ∧
      ¬ (composeU axes goal epochs X).Solves (idleAlgoOf X) path3Instance := by
  refine ⟨⟨rfl, hok⟩, ?_⟩
  intro hS
  have hlive : X.goal.live = false := by
    rcases hgoal with h | h <;> rw [h] <;> rfl
  have hS' : X.graphTask axes (idleUniform.runAlgorithm path3Instance.team) path3Instance
      (fun e => X.read _ _ e) := by
    have h0 : (bif X.goal.live then
        X.bhTask axes (idleUniform.runAlgorithm path3Instance.team) path3Instance
          (fun e => X.read _ _ e)
      else X.graphTask axes (idleUniform.runAlgorithm path3Instance.team) path3Instance
          (fun e => X.read _ _ e)) := hS
    rw [hlive] at h0
    exact h0
  obtain ⟨-, -, -, -, hall⟩ := hS'
  have ht : X.timing.predicate (path3IdleRun X).sched := by
    rw [htiming]
    exact path3IdleRun_fsync X
  exact path3_idle_read_false X hgoal (hall rfl (path3IdleRun X) ht rfl
    (path3IdleRun_execOk X axes hglob hfaults (detecting_not_blackHole X hgoal)))

/-- `path3Instance` is admitted by the parts of the variant `labelled` (distinct labels `1, 2`). -/
theorem path3_labelled_instanceOk : parts_labelled.instanceOk axes_labelled path3Instance :=
  path3_instanceOk parts_labelled axes_labelled rfl
    (fun _ _ h => Fin.ext (Nat.succ_injective h)) rfl rfl rfl rfl rfl rfl

/-- **R3 ([Bouchard2023Chatter] Thm 4.1)**: the dormant detecting model of `labelled` admits the
idle program on `path3Instance` (a team of `2` agents, in the row's class `2 ≤ k`), and the idle
program does not solve it (it never declares). -/
theorem labelledDormantDetecting_idle :
    2 ≤ path3Instance.team ∧
    (composeTStart axes_labelled familyGoal false
        { parts_labelled with goal := DetectingGoal.meaningSimultaneous }).admits
      (idleAlgoOf parts_labelled) path3Instance ∧
    ¬ (composeTStart axes_labelled familyGoal false
        { parts_labelled with goal := DetectingGoal.meaningSimultaneous }).Solves
      (idleAlgoOf parts_labelled) path3Instance :=
  ⟨le_rfl, path3_idle_not_detecting_W { parts_labelled with goal := DetectingGoal.meaningSimultaneous }
    axes_labelled familyGoal rfl rfl (Or.inr rfl) path3_labelled_instanceOk⟩

/-- **The oracle of [Devismes2026Homonymous] Thm 4.1 (p.37) on the witness**: the advice is the
binary representation of `⌈log log (μ + 1)⌉` (`log` the binary logarithm, p.4; `μ` the
multiplicity index), read here as `Nat.bits (Nat.clog 2 (Nat.clog 2 (μ + 1)))`. On `path3Instance`
it is the empty bit string. This is the advice used by `homonymousDormantDetecting_idle`. -/
theorem devismes_oracle_one :
    Nat.bits (Nat.clog 2 (Nat.clog 2 (AdviceLabelMeasure.multiplicityIndex path3Instance + 1))) =
      [] := by
  decide

/-- **R5 class on the witness**: `path3Instance` has two agents and symmetry index `1`. -/
theorem path3_devismes_class :
    2 ≤ path3Instance.team ∧ AdviceLabelMeasure.symmetryIndex path3Instance = 1 := by
  decide

/-- `path3Instance` is admitted with positive unbounded labels by the `.local` homonymous parts. -/
theorem path3_homonymous_local_ok :
    ({ parts_homonymous with
        communication := Assumptions.Model.Communication.Local.meaning
        goal := DetectingGoal.meaningSimultaneous } : Parts).arbitraryInstanceOk
      { axes_homonymous with communication := .local } path3Instance :=
  path3_arbitraryInstanceOk _ _ rfl trivial rfl rfl rfl rfl rfl rfl

/-- **R5 ([Devismes2026Homonymous] Thm 4.1)**: in the dormant detecting model of `homonymous` with
`.local` communication and advice, the idle program with the oracle of Thm 4.1 is admitted on
`path3Instance` and does not solve it. -/
theorem homonymousDormantDetecting_idle :
    let X : Parts := { parts_homonymous with
        communication := Assumptions.Model.Communication.Local.meaning
        goal := DetectingGoal.meaningSimultaneous }
    let M := (composeArbitraryTStart { axes_homonymous with communication := .local }
      familyGoal false X).withAdvice
    let alg : M.Algo := ⟨fun _ => idleAlgoOf X,
      fun w => Nat.bits (Nat.clog 2 (Nat.clog 2 (AdviceLabelMeasure.multiplicityIndex w + 1))),
      fun _ => rfl⟩
    M.admits alg path3Instance ∧ ¬ M.Solves alg path3Instance := by
  intro X M alg
  obtain ⟨-, hns⟩ := path3_idle_not_detecting_W X { axes_homonymous with communication := .local }
    familyGoal rfl rfl (Or.inr rfl)
    (path3_instanceOk X { axes_homonymous with communication := .local } rfl trivial rfl rfl rfl
      rfl rfl rfl)
  exact ⟨path3_homonymous_local_ok, hns⟩

/-- **R4 class on the witness**: labels `1, 2` lie in `[1, 3^1]` and `3 / 2 + 1 ≤ 2`. -/
theorem path3_molla_class :
    (∀ i, 1 ≤ path3Instance.labels i ∧ path3Instance.labels i ≤ path3Instance.n ^ 1) ∧
      path3Instance.n / 2 + 1 ≤ path3Instance.team := by
  decide

/-- `path3Instance` is admitted by the Molla parts (arbitrary start, `.local`, all awake). -/
theorem path3_molla_instanceOk :
    ({ parts_labelled with
        communication := Assumptions.Model.Communication.Local.meaning
        initial := Assumptions.Model.Initial.Arbitrary.meaning
        start := Assumptions.Family.Start.Simultaneous.meaning
        goal := DetectingGoal.meaning } : Parts).instanceOk
      { axes_labelled with communication := .local, initial := .arbitrary, start := .simultaneous }
      path3Instance := by
  obtain ⟨h1, h2, h3, h4, -, h6, h7, h8, h9, h10, h11, h12⟩ := path3_labelled_instanceOk
  exact ⟨h1, h2, h3, h4, trivial, h6, h7, h8, h9, h10, h11, h12⟩

/-- **R4 ([Molla2023Fast] Thm 16(i))**: in the known-`n` model with `.local` communication,
arbitrary starts and all agents awake, the constant idle family is admitted on `path3Instance`
and does not solve it. -/
theorem labelledMolla_idle :
    let X : Parts := { parts_labelled with
        communication := Assumptions.Model.Communication.Local.meaning
        initial := Assumptions.Model.Initial.Arbitrary.meaning
        start := Assumptions.Family.Start.Simultaneous.meaning
        goal := DetectingGoal.meaning }
    let axes : GraphAgentAxes :=
      { axes_labelled with communication := .local, initial := .arbitrary, start := .simultaneous }
    let M := Assumptions.Family.Knowledge.MaxLabel.withTold (composeT axes familyGoal false X)
      (fun w => w.n) (known := fun w => w.n)
    let alg : M.Algo := BoundedFamily.constant _ (idleAlgoOf X)
    M.admits alg path3Instance ∧ ¬ M.Solves alg path3Instance := by
  intro X axes M alg
  exact path3_idle_not_detecting_U X axes familyGoal false rfl rfl rfl (Or.inl rfl)
    path3_molla_instanceOk

/-! ### Review items (coordinator note of 9 Dec 2026, 14:3x)

The two wrapper models measure size by `w.n`; the label length of the Devismes row is the length of
the smallest label of the team; and the Molla class at `b = 0` is inhabited by an admitted instance
(one node, one agent with label `1`), so the conjunct `b = 0` of the Molla row is not false for an
engine reason. -/

/-- The parts of the Molla model (`.local`, arbitrary start, all awake, detecting goal). -/
abbrev mollaParts : Parts := { parts_labelled with
    communication := Assumptions.Model.Communication.Local.meaning
    initial := Assumptions.Model.Initial.Arbitrary.meaning
    start := Assumptions.Family.Start.Simultaneous.meaning
    goal := DetectingGoal.meaning }

/-- The axes of the Molla model. -/
abbrev mollaAxes : GraphAgentAxes :=
  { axes_labelled with communication := .local, initial := .arbitrary, start := .simultaneous }

/-- The Molla model (`model_labelled_molla` of the generator patch). -/
abbrev mollaModel : Model :=
  Assumptions.Family.Knowledge.MaxLabel.withTold (composeT mollaAxes familyGoal false mollaParts)
    (fun w => w.n) (known := fun w => w.n)

/-- **Size of the Molla model** is the number of nodes. -/
theorem mollaModel_size (w : GraphAgentInstance) : mollaModel.size w = w.n := rfl

/-- The parts of the Devismes model (`.local`, simultaneous detecting goal). -/
abbrev homParts : Parts := { parts_homonymous with
    communication := Assumptions.Model.Communication.Local.meaning
    goal := DetectingGoal.meaningSimultaneous }

/-- The axes of the Devismes model. -/
abbrev homAxes : GraphAgentAxes := { axes_homonymous with communication := .local }

/-- The Devismes model (`model_homonymous_dormant_detecting` of the generator patch). -/
abbrev homModel : Model := (composeArbitraryTStart homAxes familyGoal false homParts).withAdvice

/-- **Size of the Devismes model** is the number of nodes. -/
theorem homModel_size (w : GraphAgentInstance) : homModel.size w = w.n := rfl

/-- **The `minLabel` reading of the Devismes model**: it is the smallest label of the team
(`sInf` of the labels, attained, below every label), and `labelBits` is its binary length `|λ|`. -/
theorem homModel_minLabel (w : GraphAgentInstance) :
    homModel.minLabel w = MobilityMatters.Assemble.GraphAgentsArbitraryLabels.minLabel w ∧
      AdviceLabelMeasure.labelBits homModel w = Nat.size (MobilityMatters.Assemble.GraphAgentsArbitraryLabels.minLabel w) ∧
      (∃ i, w.labels i = homModel.minLabel w) ∧ ∀ i, homModel.minLabel w ≤ w.labels i := by
  have h : homModel.minLabel w = MobilityMatters.Assemble.GraphAgentsArbitraryLabels.minLabel w := rfl
  refine ⟨h, ?_, ?_, ?_⟩
  · show Nat.size (homModel.minLabel w) = _
    rw [h]
  · rw [h]
    exact MobilityMatters.Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  · intro i
    rw [h]
    exact MobilityMatters.Assemble.GraphAgentsArbitraryLabels.minLabel_le w i

/-- The graph with one node and no edge. -/
def one1Graph : SimpleGraph (Fin 1) where
  Adj _ _ := False
  symm := ⟨fun _ _ h => h⟩
  loopless := ⟨fun _ h => h⟩

/-- Adjacency of `one1Graph` is decidable (it is `False`). -/
instance one1Graph_decAdj : DecidableRel one1Graph.Adj := fun _ _ =>
  inferInstanceAs (Decidable False)

/-- The one-node graph is connected (its only node reaches itself). -/
theorem one1Graph_connected : one1Graph.Connected :=
  ⟨fun u v => by
    obtain rfl := Subsingleton.elim u v
    exact SimpleGraph.Reachable.refl u⟩

/-- **One node, one agent** (label `1`): the instance of the Molla class at `b = 0`. -/
def one1Instance : GraphAgentInstance where
  n := 1
  D := 0
  G := { degree := fun _ => 0, degree_le := fun _ => le_rfl, nbr := fun _ p => p.elim0,
         nbr_inj := fun _ p => p.elim0, rev := fun _ p => p.elim0,
         rev_valid := fun _ p => p.elim0, rev_spec := fun _ p => p.elim0 }
  H := one1Graph
  hAdj := one1Graph_decAdj
  compat := fun _ _ => ⟨fun h => False.elim h, fun ⟨p, _⟩ => p.elim0⟩
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 1
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0
  labelBound := 1

/-- `one1Instance` is admitted by parts with arbitrary start and the shared axes of `labelled`. -/
theorem one1_instanceOk (X : Parts) (axes : GraphAgentAxes)
    (hcount : X.count = Assumptions.Model.Count.Any.meaning)
    (hids : X.ids.admits one1Instance.labels)
    (hinit : X.initial = Assumptions.Model.Initial.Arbitrary.meaning)
    (htop : X.topology = Assumptions.Model.Topology.Arbitrary.meaning)
    (hteam : X.team = Assumptions.Family.Team.Any.meaning)
    (hsize : X.graphSize = Assumptions.Family.GraphSize.Countable.meaning)
    (hnode : X.nodeIds = Assumptions.Model.NodeIds.Anonymous.meaning)
    (hls : axes.labelSpace = .any) : X.instanceOk axes one1Instance := by
  unfold Parts.instanceOk
  refine ⟨?_, hids, ?_, ⟨by decide, by decide, fun _ => rfl⟩, ?_, ?_, fun _ => ?_,
    fun _ _ _ h => SimpleGraph.Adj.symm h, ?_, ?_, ?_, ?_⟩
  · rw [hcount]
    show 1 ≤ 1
    exact le_rfl
  · intro _
    show 1 < 1 + 1
    decide
  · rw [hinit]
    trivial
  · rw [htop]
    exact one1Graph_connected
  · exact one1Graph_connected
  · rw [hteam]
    show 1 ≤ 1
    exact le_rfl
  · rw [hsize]
    exact (inferInstance : Countable (Fin 1))
  · rw [hnode]
    rfl
  · rw [hls]
    trivial

/-- `one1Instance` is admitted by the Molla parts. -/
theorem one1_molla_instanceOk : mollaParts.instanceOk mollaAxes one1Instance :=
  one1_instanceOk mollaParts mollaAxes rfl
    (by
      intro i j _
      have hi : i.val < 1 := i.isLt
      have hj : j.val < 1 := j.isLt
      exact Fin.ext (by omega))
    rfl rfl rfl rfl rfl rfl

/-- **R4, `b = 0`**: the Molla model admits `one1Instance`, which lies in the class `P_0`
(labels in `[1, n^0]`, `n / 2 + 1 ≤ k`). -/
theorem molla_b0_admitted :
    mollaModel.admits (BoundedFamily.constant _ (idleAlgoOf mollaParts)) one1Instance ∧
      (∀ i, 1 ≤ one1Instance.labels i ∧ one1Instance.labels i ≤ one1Instance.n ^ 0) ∧
      one1Instance.n / 2 + 1 ≤ one1Instance.team :=
  ⟨⟨rfl, one1_molla_instanceOk⟩, by decide⟩

/-- **R4, every `b`**: the Molla class `P_b` contains an instance the Molla model admits. -/
theorem molla_class_inhabited (b : ℕ) :
    ∃ w : GraphAgentInstance,
      mollaModel.admits (BoundedFamily.constant _ (idleAlgoOf mollaParts)) w ∧
      (∀ i, 1 ≤ w.labels i ∧ w.labels i ≤ w.n ^ b) ∧ w.n / 2 + 1 ≤ w.team := by
  cases b with
  | zero => exact ⟨one1Instance, molla_b0_admitted⟩
  | succ b =>
    refine ⟨path3Instance,
      (path3_idle_not_detecting_U mollaParts mollaAxes familyGoal false rfl rfl rfl (Or.inl rfl)
        path3_molla_instanceOk).1, ?_, by decide⟩
    intro i
    have hi : i.val < 2 := i.isLt
    have h3 : 3 ≤ 3 ^ (b + 1) := by
      simpa using Nat.pow_le_pow_right (show 3 > 0 by decide) (show 1 ≤ b + 1 by omega)
    exact ⟨show 1 ≤ i.val + 1 by omega, show i.val + 1 ≤ 3 ^ (b + 1) by omega⟩

end

end MobilityMatters.Survey.GatheringGraphs.Restated
