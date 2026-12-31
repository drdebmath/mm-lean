module

public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Survey.Exploration.Models.TreesPerpetual
public import MobilityMatters.Techniques.TreeExploration.ChooseNextWalk

@[expose] public section

/-!
# CHOOSE-NEXT explores every tree perpetually (Diks et al. 2004, Proposition 2.2)

Diks, Fraigniaud, Kranakis, Pelc, *Tree exploration with little memory*, J. Algorithms
51 (2004), Proposition 2.2, p. 591 (`papers/Diks2004Tree.pdf`): algorithm
**CHOOSE-NEXT** -- leave the start by port `0`; after entering a node of degree `d` by
port `i`, leave it by port `(i + 1) mod d` -- performs perpetual exploration of every
tree.

**What is proved** (`chooseNext_solves`): in the generated model `model_trees_perpetual`
(asynchronous fair rounds, one anonymous agent, the start chosen by the adversary, a
fault budget of `0`), the algorithm `chooseNextAlgorithm`, of one agent, **solves every
admitted world**.  This certifies that the lower bound
`obligation_lb_Diks2004Tree_trees_perpetual_0_generated`
(`Survey/Exploration/TreesPerpetualLower.lean`) is not vacuous.

**Layers.**  `cnPort`, `cnStep`, `Good`, `good_step` and `iterate_good` (the walk on darts, used by
other families) are in `Techniques/TreeExploration/ChooseNextWalk.lean` (hub task 4676), same
namespace and names; this file keeps the program and its run in the model.

**The engine and the arrival port.**  The engine never writes the arrival port into
the agent's memory: the *program* does, from the view's `arrival` field
(`arrival = G.rev v`).  CHOOSE-NEXT writes `entry := some (arrival p)` when it leaves by
`p`.

**The proof.**  The positions of the agent at its activations are the iterates of the
one-agent map `cnStep` (`exec_tracks`; between activations nothing changes, and fairness
gives infinitely many activations).  The iterates of `cnStep` follow the orbit of the
dart `(start, 0)` under the CHOOSE-NEXT map on darts (`iterate_good`), and that orbit
visits every node of a finite tree (`ChooseNextTree.orbit_visits`: the dart map is a
permutation, so its orbits are periodic; every edge of a tree is a bridge, so the
orbit crosses each used edge both ways; hence the used ports of a visited node are closed
under `+1 mod deg`).  A start of degree `0` is the whole (one-node) tree.

**Memory, informally.**  Under the model's measure (`usedMemory`: the triples
(state, data, arrival port) the agent takes on the instance), CHOOSE-NEXT has one state
and one data value, and its arrival port ranges over `none` and the ports of the tree, so
it uses at most `Δ + 1` memory values, i.e. `⌈log₂ (Δ + 1)⌉` bits, matching the
`⌊log₂ Δ⌋` lower bound of Proposition 2.1 up to rounding.
-/

namespace MobilityMatters.Survey.Exploration.ChooseNext

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Schedule
open MobilityMatters.Problems

/-- **CHOOSE-NEXT**, as a program of the assembler: one agent, one state, one data
value.  It writes the arrival port (read off the view's `arrival` field) into its
memory when it leaves. -/
def chooseNextProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, ()⟩
  compute := fun D _ snap =>
    if h : cnPort snap.entry snap.degree < snap.degree ∧ cnPort snap.entry snap.degree < D then
      (0, ⟨⟨some (snap.arrival ⟨_, h.2⟩), 0⟩, snap.own.label, ()⟩, .leave ⟨_, h.2⟩)
    else (0, snap.own, .stay)

/-- CHOOSE-NEXT, with an output channel that produces nothing. -/
def chooseNextAlgorithm : GraphAgentAlgorithm where
  program := chooseNextProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- CHOOSE-NEXT does not read the co-located agents.  (Task 90: the legacy
`chooseNextProgram.Admissible axes`, unfolded; `AdmissibleCheck.chooseNext_admissible_eq`.) -/
theorem chooseNext_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → chooseNextProgram.Silent := fun _ _ _ _ => rfl

/-- The (position, arrival port) of the agent `i`. -/
def pe {w : GraphAgentInstance} (c : GraphAgentConf w chooseNextProgram)
    (i : Fin chooseNextProgram.agents) : Fin w.n × Option (Fin w.D) :=
  ((c i).1.1, (c i).1.2.mem.entry)

/-- An active round applies `cnStep`. -/
theorem step_active_pe (w : GraphAgentInstance) (active : Set (Fin chooseNextProgram.agents))
    (adv : (graphAgentSystem w chooseNextProgram).Adv) (c : GraphAgentConf w chooseNextProgram)
    (i : Fin chooseNextProgram.agents) (hi : i ∈ active) :
    pe (Common.step (graphAgentSystem w chooseNextProgram) (chooseNextProgram.toAlgorithm w)
      active adv c) i = cnStep w.G (pe c i) := by
  unfold pe Common.step cnStep
  simp only [hi, ite_true]
  by_cases h : cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.G.degree (c i).1.1 ∧
      cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.D
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, chooseNextProgram]
    split
    · exact Prod.ext (ite_eq_left h.1) (congrArg some (ite_eq_left h.1))
    · rename_i hn; exact (hn h).elim
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, chooseNextProgram]
    split
    · rename_i hn; exact (h hn).elim
    · rfl

/-- **The run tracks the iterates of `cnStep`**: under fairness, with the agent following
the algorithm, every iterate is reached in some round. -/
theorem exec_tracks (w : GraphAgentInstance)
    (e : Common.RelaxedExecution (graphAgentSystem w chooseNextProgram)
      (chooseNextProgram.toAlgorithm w))
    (i : Fin chooseNextProgram.agents) (hfair : e.sched.Fair)
    (hfol : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, pe (e.conf t) i = (cnStep w.G)^[j] (pe (e.conf 0) i) := by
  classical
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    have hex : ∃ t', t ≤ t' ∧ i ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair i t; exact ⟨t', h1, h2⟩
    let t' := Nat.find hex
    have hspec : t ≤ t' ∧ i ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ r, t ≤ r → r ≤ t' → e.conf r i = e.conf t i := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => intro _; rfl
      | succ r hr ih =>
        intro hle
        have hna : i ∉ e.sched r := fun hin => Nat.find_min hex (by omega) ⟨hr, hin⟩
        rw [RelaxedExecution.inactive_unchanged (hfol r) hna]
        exact ih (by omega)
    refine ⟨t' + 1, ?_⟩
    have : pe (e.conf (t' + 1)) i = cnStep w.G (pe (e.conf t') i) := by
      have hf := hfol t'
      unfold RelaxedExecution.FollowsStep at hf
      unfold pe; rw [hf]
      exact step_active_pe w (e.sched t') (e.adv t') (e.conf t') i hspec.2
    rw [this, Function.iterate_succ_apply', ← ht]
    unfold pe
    rw [hconst t' hspec.1 le_rfl]

/-- **Diks et al. 2004, Proposition 2.2, in the generated model.**  CHOOSE-NEXT, of one
agent, solves every admitted world of `model_trees_perpetual`. -/
theorem chooseNext_solves_all (w : GraphAgentInstance)
    (hw : model_trees_perpetual.admits ⟨chooseNextAlgorithm, chooseNext_admissible axes_trees_perpetual⟩ w) :
    model_trees_perpetual.Solves ⟨chooseNextAlgorithm, chooseNext_admissible axes_trees_perpetual⟩ w := by
  obtain ⟨hteam, hok⟩ := hw
  have hteam1 : w.team = 1 := hteam
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hok
  have htree : w.H.IsTree := htopo
  refine ⟨hteam.symm, ⟨chooseNext_admissible axes_trees_perpetual,
    (partsOf axes_trees_perpetual familyGoal).regBoundedOn_of_not_usesReg axes_trees_perpetual w
      chooseNextProgram rfl⟩, fun _ => hteam1,
    fun h => absurd h (by decide), ?_⟩
  intro h e hT h0 hexec
  have hfair : e.sched.Fair := hT
  let i0 : Fin chooseNextProgram.agents := ⟨0, by decide⟩
  obtain ⟨F, hF, hfol, -⟩ := hexec.1
  have hi0 : i0 ∉ F := by
    intro hin
    have h1 : 0 < F.ncard := (Set.ncard_pos hF.1).2 ⟨i0, hin⟩
    have h2 : F.ncard ≤ 0 := hF.2
    omega
  have htrack := exec_tracks w e i0 hfair (fun t => hfol t i0 hi0)
  set s := w.start (Fin.cast h i0) with hs
  have hpe0 : pe (e.conf 0) i0 = (s, none) := by rw [h0]; rfl
  change ExplorePerpetual (fun t => (e.conf t i0).1.1)
  intro v
  by_cases hdeg : 0 < w.G.degree s
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hdeg (w.G.degree_le s)
    let d0 : Dart w.G := ⟨(s, ⟨0, hD⟩), hdeg⟩
    have hgood : Good w.G (s, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨k, hk⟩ := orbit_visits w.G w.H w.compat htree d0 v
    obtain ⟨t, ht⟩ := htrack k
    refine ⟨t, ?_⟩
    have hg := (iterate_good w.G _ d0 hgood k).1
    rw [← hpe0, ← ht] at hg
    exact hg.trans hk
  · -- a start of degree `0`: the tree is the start alone
    have hvs : v = s := by
      obtain ⟨wk⟩ := htree.connected.preconnected s v
      cases wk with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
        omega
    refine ⟨0, ?_⟩
    have := congrArg Prod.fst hpe0
    exact this.trans hvs.symm

/-- **Diks et al. 2004, Proposition 2.2, in the generated model**, existential form. -/
theorem chooseNext_solves :
    ∃ alg : model_trees_perpetual.Algo, alg.1.program.agents = 1 ∧
      ∀ w, model_trees_perpetual.admits alg w → model_trees_perpetual.Solves alg w :=
  ⟨⟨chooseNextAlgorithm, chooseNext_admissible axes_trees_perpetual⟩, rfl, chooseNext_solves_all⟩

end MobilityMatters.Survey.Exploration.ChooseNext

