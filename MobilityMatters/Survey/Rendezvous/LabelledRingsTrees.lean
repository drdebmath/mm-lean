module

public import MobilityMatters.Survey.Rendezvous.LabelledTrees
public import MobilityMatters.Survey.Rendezvous.Proofs
public import MobilityMatters.Survey.Rendezvous.Models.LabelledRingsSimultaneous
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledInfiniteTrees
public import MobilityMatters.Survey.Rendezvous.Models.Assumptions.LabelledInfiniteTreesSimultaneous

@[expose] public section

/-!
# Labelled rendezvous on rings, and on the trees of the "infinite trees" variants, over the
# generated models

`LabelledTrees.lean` discharges the row of the variant `labelled-trees` with the two-agent
program `wfmProgram`: the agent whose label is `0` waits, the other one runs CHOOSE-NEXT.
This file makes that argument **generic in the axes** (`wfm_solves_of_reach`): on any variant
with unique labels, FSYNC and fault budget `0`, the program meets the goal in every admitted
instance as soon as the CHOOSE-NEXT walk from any node passes through every node of the
instance.  Then it discharges four further generated rows:

* **`labelled-rings-simultaneous`** ([Dessmark2006Deterministic], Theorem 3.1): on a ring
  (connected, 2-regular) every node has at most two ports, so CHOOSE-NEXT never turns back
  (it leaves a node by the port it did not enter by), and its orbit passes through every
  node (`orbit_visits_deg_le_two`).  The proof holds for every connected port-labelled graph
  of maximum degree `2` -- paths and rings.
* **`labelled-infinite-trees`** and **`labelled-infinite-trees-simultaneous`**
  ([Bhagat2024Deterministic], Theorems 2.1, 3.1-3.3): the generated instance has a **finite**
  set of nodes (`GraphAgentInstance.n`), so the instances of these variants are the finite
  trees, on which the tree argument of `LabelledTrees.lean` applies.  This is a **sub-family**
  of the survey's statement: the model cannot host an infinite tree, and on an infinite tree
  CHOOSE-NEXT can run off along an infinite branch and miss the waiting agent, so the program
  of this file is *not* an algorithm for the survey's variant.

**What is lost** (the same qualifiers as row 5 of the tracker): the generator dropped the time
bounds (`O(d log λ)`, `O(ball(d) log L)`, `O(d log L)`, `O(d² + log² L)`) -- every generated
obligation of these rows is `Claim M finite finite finite finite`; the model draws the labels
from `{0, 1}` (`LabelsOk`), so `λ` (or `L`) is a constant and "the agent labelled `0` waits" is
available; the engine's timing is FSYNC, so the `start` axis only restricts the runs.  On every
admitted instance whose two agents are good the time measure is a uniform bound
(`wfm_timeBounded_of_reach`).
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledRingsTrees

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.LabelledTrees
open MobilityMatters.Survey.Exploration.ChooseNext
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Schedule

/-! ## CHOOSE-NEXT on a graph of maximum degree two -/

section degTwo

variable {V : Type*} {D : ℕ} [Finite V] (G : PortGraph V D) (H : SimpleGraph V)
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include compat in
/-- **The orbit of every dart passes through every node of a connected graph of maximum
degree two.**  A node `a` the orbit passes through is entered by some dart (the orbit is
periodic) and left by the next one; the two ports used there are distinct when `a` has two
ports, so both neighbours of `a` are on the orbit. -/
theorem orbit_visits_deg_le_two (hconn : H.Connected) (hdeg : ∀ v, G.degree v ≤ 2)
    (d0 : Dart G) (v : V) : ∃ k, (orb G d0 k).1.1 = v := by
  obtain ⟨N, hN, hper⟩ := exists_period G d0
  let Vis : V → Prop := fun x => ∃ k, (orb G d0 k).1.1 = x
  have hstep : ∀ a b, H.Adj a b → Vis a → Vis b := by
    rintro a b hab ⟨k, hk⟩
    obtain ⟨p, hp, hpb⟩ := (compat a b).1 hab
    set m := k + N - 1 with hmdef
    have hm : orb G d0 (m + 1) = orb G d0 k := by
      have : m + 1 = k + N := by omega
      rw [this]
      simp only [orb]
      rw [Function.iterate_add_apply, hper]
    set d' := orb G d0 m with hd'
    have hnext : orb G d0 (m + 1) = next G d' := orb_succ G d0 m
    have hin : G.nbr d'.1.1 d'.1.2 = a := by
      rw [← next_tail G d', ← hnext, hm, hk]
    have hport : (orb G d0 (m + 1)).1.2.val =
        ((G.rev d'.1.1 d'.1.2).val + 1) % G.degree a := by
      rw [hnext, next_port_val, hin]
    have hr : (G.rev d'.1.1 d'.1.2).val < G.degree a := by
      rw [← hin]; exact G.rev_valid _ _ d'.2
    by_cases hpo : p.val = (orb G d0 (m + 1)).1.2.val
    · refine ⟨m + 2, ?_⟩
      rw [show m + 2 = (m + 1) + 1 by omega, orb_succ, next_tail, hm, hk]
      rw [hm] at hpo
      have : (orb G d0 k).1.2 = p := Fin.ext hpo.symm
      rw [this]
      exact hpb
    · have hpr : p = G.rev d'.1.1 d'.1.2 := by
        apply Fin.ext
        rw [hport] at hpo
        have h2 := hdeg a
        rcases (show G.degree a = 1 ∨ G.degree a = 2 by omega) with h | h <;>
          rw [h] at hpo hp hr <;> omega
      refine ⟨m, ?_⟩
      rw [← hpb, hpr, ← hd']
      have := G.rev_spec d'.1.1 d'.1.2 d'.2
      rw [hin] at this
      exact this.symm
  have hwalk : ∀ a b (w : H.Walk a b), Vis a → Vis b := by
    intro a b w
    induction w with
    | nil => exact id
    | cons hadj _ ih => exact fun h => ih (hstep _ _ hadj h)
  obtain ⟨wk⟩ := hconn.preconnected d0.1.1 v
  exact hwalk _ _ wk ⟨0, rfl⟩

end degTwo

/-- On a ring every node has at most two ports: distinct ports lead to distinct neighbours. -/
theorem degree_le_two_of_ring {w : GraphAgentInstance}
    (hring : let _ := w.hAdj; Graphs.IsRing w.H) (v : Fin w.n) : w.G.degree v ≤ 2 := by
  let _ : DecidableRel w.H.Adj := w.hAdj
  have hreg : w.H.degree v = 2 := hring.2 v
  have hcard : (Finset.univ : Finset (Fin (w.G.degree v))).card ≤
      (w.H.neighborFinset v).card := by
    apply Finset.card_le_card_of_injOn
      (fun i => w.G.nbr v ⟨i.val, lt_of_lt_of_le i.isLt (w.G.degree_le v)⟩)
    · intro i _
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
      exact (w.compat _ _).2 ⟨_, i.isLt, rfl⟩
    · intro i _ j _ hij
      by_contra hne
      exact w.G.nbr_inj v _ _ i.isLt j.isLt
        (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hij
  rw [Finset.card_univ, Fintype.card_fin, SimpleGraph.card_neighborFinset_eq_degree,
    hreg] at hcard
  exact hcard

/-- **The walker reaches every node of a ring** (more generally, of a connected graph of
maximum degree two). -/
theorem walker_reaches_deg_le_two {w : GraphAgentInstance} (hconn : w.H.Connected)
    (hdeg : ∀ v, w.G.degree v ≤ 2) (s v : Fin w.n) :
    ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v := by
  by_cases hpos : 0 < w.G.degree s
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hpos (w.G.degree_le s)
    let d0 : Dart w.G := ⟨(s, ⟨0, hD⟩), hpos⟩
    have hgood : Good w.G (s, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨k, hk⟩ := orbit_visits_deg_le_two w.G w.H w.compat hconn hdeg d0 v
    exact ⟨k, (iterate_good w.G _ d0 hgood k).1.trans hk⟩
  · refine ⟨0, ?_⟩
    obtain ⟨wk⟩ := hconn.preconnected s v
    cases wk with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
      omega

/-! ## The waiting agent and the walker, for any axes -/

section generic

variable (axes : GraphAgentAxes)

/-- The label an agent starts with, under unique labels. -/
theorem initialConf_label (hids : axes.ids = .unique) (w : GraphAgentInstance)
    (h : wfmProgram.agents = w.team) (i : Fin wfmProgram.agents) :
    ((partsOf axes familyGoal).initialConf w wfmProgram h i).1.2.label = some (w.labels (Fin.cast h i)) := by
  show (idsOf axes.ids).visible w (Fin.cast h i) = _
  rw [hids]
  rfl

/-- **The walker stands on the waiter's node at the round the CHOOSE-NEXT orbit reaches it**,
for any axes with unique labels. -/
theorem meets_at (hids : axes.ids = .unique) {w : GraphAgentInstance}
    (h : wfmProgram.agents = w.team) (a b : Fin wfmProgram.agents)
    (ha : w.labels (Fin.cast h a) = 0) (hb : w.labels (Fin.cast h b) ≠ 0) (k : ℕ)
    (hk : ((cnStep w.G)^[k] (w.start (Fin.cast h b), none)).1 = w.start (Fin.cast h a))
    (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
    (hfs : IsFSync e.sched) (hfol : ∀ t i, e.FollowsStep t i)
    (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w wfmProgram h) :
    (e.conf k b).1.1 = (e.conf k a).1.1 := by
  have hla : (e.conf 0 a).1.2.label = some 0 := by
    rw [h0, initialConf_label axes hids]; exact congrArg some ha
  have hlb : (e.conf 0 b).1.2.label ≠ some 0 := by
    rw [h0, initialConf_label axes hids]; exact fun he => hb (Option.some_injective _ he)
  have hwalk := congrArg Prod.fst (walker_iterate e hfs hfol b hlb k)
  have hpe0 : pe w (e.conf 0) b = (w.start (Fin.cast h b), none) := by rw [h0]; rfl
  rw [hpe0] at hwalk
  have hstill := waiter_still e hfs hfol a hla k
  have ha0 : (e.conf 0 a).1.1 = w.start (Fin.cast h a) := by rw [h0]; rfl
  exact hwalk.trans (hk.trans (ha0.symm.trans hstill.symm))

/-- With the fault budget `0`, every agent of an admitted run follows the program. -/
theorem follows_of_execOk' (hfaults : axes.faults = .none) (hcr : axes.crashes = 0)
    {w : GraphAgentInstance} (h : wfmProgram.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w wfmProgram) (wfmProgram.toAlgorithm w))
    (hok : (partsOf axes familyGoal).execOk axes w h e)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    ∀ t i, e.FollowsStep t i := by
  exact execOk_noFaults hfaults hok hglob

/-- The algorithm `wfmAlgorithm`, in the generated model of the axes. -/
def wfmAlgoOf : (compose axes familyGoal false (partsOf axes familyGoal)).Algo :=
  ⟨wfmAlgorithm, fun hc => wfm_admissible axes (cast (communicationOf_isNone _) hc)⟩

/-- **The generic discharge**: on a variant with unique labels, FSYNC and fault budget `0`,
`wfmAlgorithm` solves every admitted instance on which the CHOOSE-NEXT walk from any node
passes through every node. -/
theorem wfm_solves_of_reach (hids : axes.ids = .unique) (hls : axes.labelSpace = .team)
    (hfaults : axes.faults = .none) (hcr : axes.crashes = 0)
    (htime : axes.timing = .sync)
    (hreach : ∀ w : GraphAgentInstance, (partsOf axes familyGoal).instanceOk axes w →
      ∀ s v : Fin w.n, ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v)
    (w : GraphAgentInstance) (hw : (compose axes familyGoal false (partsOf axes familyGoal)).admits (wfmAlgoOf axes) w)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).Solves (wfmAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  have hteam2 : w.team = 2 := hteam
  refine ⟨hteam.symm, ⟨(wfmAlgoOf axes).2,
    Parts.regBoundedOn_of_not_usesReg _ _ _ _ rfl⟩, fun h => absurd h (show ¬ (goalOf familyGoal).isExploration by decide), fun _ => hteam2, ?_⟩
  intro h e hT h0 hok
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'
    exact hT'
  have hlabels := Parts.instanceOk_labels_lt_team hinst hls
  have hinst' := hinst
  obtain ⟨-, hidsOk, -, -⟩ := hinst'
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk
    rw [hids] at this
    exact this
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hinj hlabels
  obtain ⟨k, hk⟩ := hreach w hinst (w.start (Fin.cast h b)) (w.start (Fin.cast h a))
  exact ⟨k, b, a, hab.symm, meets_at axes hids h a b ha hb k hk e hfs
    (follows_of_execOk' axes hfaults hcr h e hok hglob) h0⟩

/-- **A uniform time bound, when both agents are good** (the generic form of
`LabelledTrees.wfm_timeBounded`). -/
theorem wfm_timeBounded_of_reach (hids : axes.ids = .unique) (hls : axes.labelSpace = .team)
    (hfaults : axes.faults = .none) (hcr : axes.crashes = 0)
    (htime : axes.timing = .sync)
    (hreach : ∀ w : GraphAgentInstance, (partsOf axes familyGoal).instanceOk axes w →
      ∀ s v : Fin w.n, ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v)
    (w : GraphAgentInstance) (hw : (compose axes familyGoal false (partsOf axes familyGoal)).admits (wfmAlgoOf axes) w)
    (hgood : w.goodCount = 2)
    (hglob : (communicationOf axes.communication).glob = false := by decide) :
    (compose axes familyGoal false (partsOf axes familyGoal)).timeBounded (wfmAlgoOf axes) w := by
  obtain ⟨hteam, hinst⟩ := hw
  have h : wfmProgram.agents = w.team := hteam.symm
  refine ⟨h, ?_⟩
  have hlabels := Parts.instanceOk_labels_lt_team hinst hls
  have hinst' := hinst
  obtain ⟨-, hidsOk, -, -⟩ := hinst'
  have hinj : Function.Injective w.labels := by
    have : (idsOf axes.ids).admits w.labels := hidsOk
    rw [hids] at this
    exact this
  obtain ⟨a, b, hab, ha, hb⟩ := labels_split h hinj hlabels
  obtain ⟨k, hk⟩ := hreach w hinst (w.start (Fin.cast h b)) (w.start (Fin.cast h a))
  refine ⟨k, fun e hT h0 hok => ⟨k, Nat.le_add_left _ _, ?_⟩⟩
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [htime] at hT'
    exact hT'
  have hmeet := meets_at axes hids h a b ha hb k hk e hfs
    (follows_of_execOk' axes hfaults hcr h e hok hglob) h0
  refine ⟨b, a, ?_, ?_, hab.symm, hmeet⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩
  · simp only [goodTeamOf]
    rw [hgood]
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩

end generic

/-! ## The variant `labelled-rings-simultaneous` -/

/-- On every admitted instance of `labelled-rings-simultaneous`, the walk reaches every node. -/
theorem reach_rings (w : GraphAgentInstance)
    (hinst : (partsOf axes_labelled_rings_simultaneous familyGoal).instanceOk axes_labelled_rings_simultaneous w) (s v : Fin w.n) :
    ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v := by
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hinst
  exact walker_reaches_deg_le_two htopo.1 (degree_le_two_of_ring htopo) s v

/-- The port-labelled four-ring of `Proofs.lean`, with the two agents labelled `0` and `1`
and at two opposite nodes. -/
def ring4Labelled : GraphAgentInstance where
  n := 4
  D := 2
  G := Proofs.ring4PortGraph
  H := SimpleGraph.cycleGraph 4
  hAdj := inferInstance
  compat := by decide
  team := 2
  hteam := by decide
  hgoodCount := by decide
  start := fun i => ⟨2 * i.val, by have := i.isLt; omega⟩
  labels := fun i => i.val
  blackHole := 0
  goodCount := 2
  weights := fun _ => 0
  treasure := 0

/-- The graph `ring4Labelled.H` (the cycle graph on four nodes) is a ring: it is connected and every
node has degree `2`.  It is the ring hypothesis that `ring4Labelled_ok` supplies for the topology
component of the instance check. -/
theorem ring4Labelled_ring : letI := ring4Labelled.hAdj; Graphs.IsRing ring4Labelled.H := by
  refine ⟨SimpleGraph.cycleGraph_connected, ?_⟩
  intro v
  decide +revert

/-- The labelled four-ring is well formed for the axes of `labelled-rings-simultaneous`. -/
theorem ring4Labelled_ok : (partsOf axes_labelled_rings_simultaneous familyGoal).instanceOk axes_labelled_rings_simultaneous ring4Labelled := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ring4Labelled_ring, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount ring4Labelled.team ring4Labelled.n
    exact (by decide : 1 ≤ 2)
  · show Graphs.UniqueIds ring4Labelled.labels
    simp [ring4Labelled, Graphs.UniqueIds]
    intro a b hab
    exact Fin.val_injective (by simpa using hab)
  · intro i
    exact i.isLt
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [ring4Labelled]
  · show Graphs.ArbitraryStart ring4Labelled.start
    simp [Graphs.ArbitraryStart]
  · intro _
    exact SimpleGraph.cycleGraph_connected
  · intro _ u v huv
    exact huv.symm
  · show 1 ≤ ring4Labelled.team
    simp [ring4Labelled]
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Not vacuous**: the algorithm is admitted on the labelled four-ring, whose agents start at
opposite nodes, solves it, and its time there is a uniform bound. -/
theorem wfm_admits_ring4 :
    model_labelled_rings_simultaneous_bounded_labels.admits (wfmAlgoOf axes_labelled_rings_simultaneous)
        ring4Labelled ∧
      model_labelled_rings_simultaneous_bounded_labels.Solves (wfmAlgoOf axes_labelled_rings_simultaneous)
        ring4Labelled ∧
      model_labelled_rings_simultaneous_bounded_labels.timeBounded
        (wfmAlgoOf axes_labelled_rings_simultaneous) ring4Labelled ∧
      ring4Labelled.start ⟨0, by decide⟩ ≠ ring4Labelled.start ⟨1, by decide⟩ := by
  have hadm : model_labelled_rings_simultaneous_bounded_labels.admits
      (wfmAlgoOf axes_labelled_rings_simultaneous) ring4Labelled := ⟨rfl, ring4Labelled_ok⟩
  exact ⟨hadm, wfm_solves_of_reach _ rfl rfl rfl rfl rfl reach_rings _ hadm,
    wfm_timeBounded_of_reach _ rfl rfl rfl rfl rfl reach_rings _ hadm rfl, by decide⟩

/-! ## The variants `labelled-infinite-trees` and `labelled-infinite-trees-simultaneous`

The instances of the model are finite (`GraphAgentInstance.n`), so the admitted instances of
these variants are the **finite** trees: what follows is the sub-family of finite trees. -/

/-- On every admitted instance `w` of `labelled-infinite-trees`, the CHOOSE-NEXT walk from any
node `s` passes through every node `v`.  The topology component of `instanceOk` gives a (finite)
tree, and `walker_reaches` applies.  It is the `hreach` hypothesis passed to both
`wfm_solves_of_reach` and `wfm_timeBounded_of_reach` in `wfm_admits_twoPath_infinite_trees`, and
to `wfm_solves_of_reach` alone in `labelled_infinite_trees_claim`. -/
theorem reach_infinite_trees (w : GraphAgentInstance)
    (hinst : (partsOf axes_labelled_infinite_trees familyGoal).instanceOk axes_labelled_infinite_trees w) (s v : Fin w.n) :
    ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v := by
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hinst
  exact walker_reaches htopo s v

/-- The same statement as `reach_infinite_trees`, for the axes
`axes_labelled_infinite_trees_simultaneous`: on every admitted instance `w`, the CHOOSE-NEXT walk
from any node `s` passes through every node `v`.  It is the `hreach` hypothesis passed to both
`wfm_solves_of_reach` and `wfm_timeBounded_of_reach` in
`wfm_admits_twoPath_infinite_trees_simultaneous`, and to `wfm_solves_of_reach` alone in
`labelled_infinite_trees_simultaneous_claim`. -/
theorem reach_infinite_trees_simultaneous (w : GraphAgentInstance)
    (hinst : (partsOf axes_labelled_infinite_trees_simultaneous familyGoal).instanceOk axes_labelled_infinite_trees_simultaneous w) (s v : Fin w.n) :
    ∃ k, ((cnStep w.G)^[k] (s, none)).1 = v := by
  obtain ⟨-, -, -, -, -, htopo, -, -, -, -⟩ := hinst
  exact walker_reaches htopo s v

/-- The two-node path is well formed for the axes of `labelled-infinite-trees`. -/
theorem twoPath_ok_infinite_trees : (partsOf axes_labelled_infinite_trees familyGoal).instanceOk axes_labelled_infinite_trees ComposeFacts.twoPathInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, twoPath_tree, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount ComposeFacts.twoPathInstance.team ComposeFacts.twoPathInstance.n
    exact (by decide : 1 ≤ 2)
  · show Graphs.UniqueIds ComposeFacts.twoPathInstance.labels
    simp [ComposeFacts.twoPathInstance, Graphs.UniqueIds]
    intro a b hab
    exact Fin.val_injective (by simpa using hab)
  · intro i
    exact i.isLt
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [ComposeFacts.twoPathInstance]
  · show Graphs.ArbitraryStart ComposeFacts.twoPathInstance.start
    simp [Graphs.ArbitraryStart]
  · intro _
    exact ComposeFacts.twoPath_connected
  · intro _ u v huv
    exact huv.symm
  · show 1 ≤ ComposeFacts.twoPathInstance.team
    simp [ComposeFacts.twoPathInstance]
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- The two-node path is well formed for the axes of `labelled-infinite-trees-simultaneous`. -/
theorem twoPath_ok_infinite_trees_simultaneous :
    (partsOf axes_labelled_infinite_trees_simultaneous familyGoal).instanceOk axes_labelled_infinite_trees_simultaneous ComposeFacts.twoPathInstance := by
  refine ⟨?_, ?_, ?_, ?_, ?_, twoPath_tree, ?_, ?_, ?_, ?_⟩
  · show Graphs.AnyCount ComposeFacts.twoPathInstance.team ComposeFacts.twoPathInstance.n
    exact (by decide : 1 ≤ 2)
  · show Graphs.UniqueIds ComposeFacts.twoPathInstance.labels
    simp [ComposeFacts.twoPathInstance, Graphs.UniqueIds]
    intro a b hab
    exact Fin.val_injective (by simpa using hab)
  · intro i
    exact i.isLt
  · refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [ComposeFacts.twoPathInstance]
  · show Graphs.ArbitraryStart ComposeFacts.twoPathInstance.start
    simp [Graphs.ArbitraryStart]
  · intro _
    exact ComposeFacts.twoPath_connected
  · intro _ u v huv
    exact huv.symm
  · show 1 ≤ ComposeFacts.twoPathInstance.team
    simp [ComposeFacts.twoPathInstance]
  · exact ⟨partsOf_graphSize_ok _ _ _, by first | rfl | decide, LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Not vacuous** (`labelled-infinite-trees`): admitted on the two-node path with the agents
apart, solved, time uniformly bounded. -/
theorem wfm_admits_twoPath_infinite_trees :
    model_labelled_infinite_trees_bounded_labels.admits (wfmAlgoOf axes_labelled_infinite_trees)
        ComposeFacts.twoPathInstance ∧
      model_labelled_infinite_trees_bounded_labels.Solves (wfmAlgoOf axes_labelled_infinite_trees)
        ComposeFacts.twoPathInstance ∧
      model_labelled_infinite_trees_bounded_labels.timeBounded (wfmAlgoOf axes_labelled_infinite_trees)
        ComposeFacts.twoPathInstance := by
  have hadm : model_labelled_infinite_trees_bounded_labels.admits (wfmAlgoOf axes_labelled_infinite_trees)
      ComposeFacts.twoPathInstance := ⟨rfl, twoPath_ok_infinite_trees⟩
  exact ⟨hadm, wfm_solves_of_reach _ rfl rfl rfl rfl rfl reach_infinite_trees _ hadm,
    wfm_timeBounded_of_reach _ rfl rfl rfl rfl rfl reach_infinite_trees _ hadm rfl⟩

/-- **Not vacuous** (`labelled-infinite-trees-simultaneous`). -/
theorem wfm_admits_twoPath_infinite_trees_simultaneous :
    model_labelled_infinite_trees_simultaneous_bounded_labels.admits
        (wfmAlgoOf axes_labelled_infinite_trees_simultaneous) ComposeFacts.twoPathInstance ∧
      model_labelled_infinite_trees_simultaneous_bounded_labels.Solves
        (wfmAlgoOf axes_labelled_infinite_trees_simultaneous) ComposeFacts.twoPathInstance ∧
      model_labelled_infinite_trees_simultaneous_bounded_labels.timeBounded
        (wfmAlgoOf axes_labelled_infinite_trees_simultaneous) ComposeFacts.twoPathInstance := by
  have hadm : model_labelled_infinite_trees_simultaneous_bounded_labels.admits
      (wfmAlgoOf axes_labelled_infinite_trees_simultaneous) ComposeFacts.twoPathInstance :=
    ⟨rfl, twoPath_ok_infinite_trees_simultaneous⟩
  exact ⟨hadm, wfm_solves_of_reach _ rfl rfl rfl rfl rfl reach_infinite_trees_simultaneous _ hadm,
    wfm_timeBounded_of_reach _ rfl rfl rfl rfl rfl reach_infinite_trees_simultaneous _ hadm rfl⟩


/-- **The generated claim of `labelled-rings-simultaneous`**. -/
theorem labelled_rings_simultaneous_claim :
    Claim model_labelled_rings_simultaneous_bounded_labels Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  ⟨wfmAlgoOf axes_labelled_rings_simultaneous, trivial, trivial, trivial, trivial,
    ⟨_, wfm_admits_ring4.1⟩, wfm_solves_of_reach axes_labelled_rings_simultaneous rfl rfl rfl rfl rfl reach_rings⟩

/-! **Not the survey's row any more (10 Nov 2026, fix queue).**  Since 10 Nov 2026 the row
`obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0` states the source's time
bound `O(d log λ)` (`d` the initial distance, `log λ` the length `⌊log₂ λ⌋ + 1` of the smaller
label); the theorem named `…_finite_time` below is the **weaker** claim without a time bound,
over the bounded-label submodel (labels `{0, 1}`), which is all it proves.  The rows of
[Bhagat2024Deterministic] keep their statements (their bounds assume oriented trees, which the
model does not have), and their proofs below stand. -/

/-- **Row 6 of the tracker** ([Dessmark2006Deterministic], Theorem 3.1), over the generated
model `model_labelled_rings_simultaneous_bounded_labels`, without its time bound. -/
theorem obligation_Dessmark2006Deterministic_labelled_rings_simultaneous_0_generated_finite_time :
    Claim model_labelled_rings_simultaneous_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  labelled_rings_simultaneous_claim

/-- **The generated claim of `labelled-infinite-trees`**, on the finite trees the model has. -/
theorem labelled_infinite_trees_claim :
    Claim model_labelled_infinite_trees_bounded_labels Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨wfmAlgoOf axes_labelled_infinite_trees, trivial, trivial, trivial, trivial,
    ⟨_, wfm_admits_twoPath_infinite_trees.1⟩, wfm_solves_of_reach axes_labelled_infinite_trees rfl rfl rfl rfl rfl reach_infinite_trees⟩

/-- **The generated claim of `labelled-infinite-trees-simultaneous`**, on the finite trees the
model has. -/
theorem labelled_infinite_trees_simultaneous_claim :
    Claim model_labelled_infinite_trees_simultaneous_bounded_labels Bound.finite Bound.finite Bound.finite
      Bound.finite :=
  ⟨wfmAlgoOf axes_labelled_infinite_trees_simultaneous, trivial, trivial, trivial, trivial,
    ⟨_, wfm_admits_twoPath_infinite_trees_simultaneous.1⟩, wfm_solves_of_reach axes_labelled_infinite_trees_simultaneous rfl rfl rfl rfl rfl
      reach_infinite_trees_simultaneous⟩

end MobilityMatters.Survey.Rendezvous.LabelledRingsTrees
