module

public import MobilityMatters.Techniques.TreeExploration.ChooseNextWalk
public import MobilityMatters.Assemble.GraphAgentsFacts
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeAsyncGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeNAgents
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeSilent

@[expose] public section

/-!
# Fixed-team CHOOSE-NEXT lemmas for collaborative tree exploration

For every positive team, CHOOSE-NEXT follows the dart traversal on a tree. The
fixed-team lemmas below establish exploration for synchronous and fair asynchronous
schedules, non-vacuity, and a synchronous `2(n-1)` round bound. The generated
models now use uniform programs; `TeamShapes.lean` transfers these lemmas to one
index-free program. The time-bounded generated obligations require separate proofs.
-/

set_option linter.style.haveILetI false

namespace MobilityMatters.Survey.CollaborativeExploration.TreeClaims

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Survey.Exploration.ChooseNext
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Schedule

/-! The fixed-team models are retained locally for the per-team lemmas below; generated
models now use the uniform-program assembler.  Since 12 Nov 2026 the two whiteboard variants
have no model (defect queue item 38: the engine's whiteboard is adversary-written and read-only
for the agents), and their legs are dropped from the lemmas below. -/
noncomputable def legacy_tree_global :=
  compose axes_tree_global collaborativeExplorationGoal false (partsOf axes_tree_global collaborativeExplorationGoal)
/-- The fixed-team model of `tree_silent` (synchronous, no communication): `compose` of `axes_tree_silent` with the
collaborative-exploration goal and its `partsOf`. Used by `cnTeam_not_vacuous_team_any`, `sync_tree_variants_time`
and `sync_tree_variants_time_pos`. -/
noncomputable def legacy_tree_silent :=
  compose axes_tree_silent collaborativeExplorationGoal false (partsOf axes_tree_silent collaborativeExplorationGoal)
/-- The fixed-team model of `tree_async_global` (fair asynchronous schedule, global communication): `compose` of
`axes_tree_async_global` with the collaborative-exploration goal and its `partsOf`. Used by
`cnTeam_not_vacuous_team_any`. -/
noncomputable def legacy_tree_async_global :=
  compose axes_tree_async_global collaborativeExplorationGoal false (partsOf axes_tree_async_global collaborativeExplorationGoal)
/-- The fixed-team model of `tree_n_agents` (synchronous, team of exactly `n` agents): `compose` of
`axes_tree_n_agents` with the collaborative-exploration goal and its `partsOf`. Used by
`cnTeam_admits_twoPath_n_agents` and `sync_tree_variants_time`. -/
noncomputable def legacy_tree_n_agents :=
  compose axes_tree_n_agents collaborativeExplorationGoal false (partsOf axes_tree_n_agents collaborativeExplorationGoal)


/-! ## CHOOSE-NEXT, run by every agent of a team of `k` -/

/-- **CHOOSE-NEXT for a team of `k` agents**: every agent runs CHOOSE-NEXT on its own (one
state, one data value); it writes the arrival port into its memory when it leaves. -/
def cnTeamProgram (k : ℕ) (hk : 1 ≤ k) : GraphAgentProgram where
  agents := k
  hagents := hk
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

/-- The team program, with an output channel that produces nothing. -/
def cnTeamAlgorithm (k : ℕ) (hk : 1 ≤ k) : GraphAgentAlgorithm where
  program := cnTeamProgram k hk
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The team program never reads the co-located agents: it is admissible for every value of
the `communication` axis. -/
theorem cnTeam_admissible (axes : GraphAgentAxes) (k : ℕ) (hk : 1 ≤ k) :
    axes.communication = .none → (cnTeamProgram k hk).Silent := fun _ _ _ _ => rfl

/-- The (position, arrival port) of the agent `i`. -/
def peT {w : GraphAgentInstance} {k : ℕ} {hk : 1 ≤ k} (c : GraphAgentConf w (cnTeamProgram k hk))
    (i : Fin (cnTeamProgram k hk).agents) : Fin w.n × Option (Fin w.D) :=
  ((c i).1.1, (c i).1.2.mem.entry)

/-- An active round applies `cnStep` to the agent. -/
theorem step_active_peT (w : GraphAgentInstance) (k : ℕ) (hk : 1 ≤ k)
    (active : Set (Fin (cnTeamProgram k hk).agents))
    (adv : (graphAgentSystem w (cnTeamProgram k hk)).Adv)
    (c : GraphAgentConf w (cnTeamProgram k hk)) (i : Fin (cnTeamProgram k hk).agents)
    (hi : i ∈ active) :
    peT (Common.step (graphAgentSystem w (cnTeamProgram k hk))
      ((cnTeamProgram k hk).toAlgorithm w) active adv c) i = cnStep w.G (peT c i) := by
  unfold peT Common.step cnStep
  simp only [hi, ite_true]
  by_cases h : cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.G.degree (c i).1.1 ∧
      cnPort (c i).1.2.mem.entry (w.G.degree (c i).1.1) < w.D
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, cnTeamProgram]
    split
    · simp [graphAgentSystem, labelledAgentSystem, h.1]
    · rename_i hn; exact (hn h).elim
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, cnTeamProgram]
    split
    · rename_i hn; exact (h hn).elim
    · rfl

/-- **The run of an agent tracks the iterates of `cnStep`**: under a fair schedule, with the
agent following the algorithm, every iterate is reached in some round. -/
theorem exec_tracks_team (w : GraphAgentInstance) (k : ℕ) (hk : 1 ≤ k)
    (e : Common.RelaxedExecution (graphAgentSystem w (cnTeamProgram k hk))
      ((cnTeamProgram k hk).toAlgorithm w))
    (i : Fin (cnTeamProgram k hk).agents) (hfair : e.sched.Fair)
    (hfol : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, peT (e.conf t) i = (cnStep w.G)^[j] (peT (e.conf 0) i) := by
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
    have : peT (e.conf (t' + 1)) i = cnStep w.G (peT (e.conf t') i) := by
      have hf := hfol t'
      unfold RelaxedExecution.FollowsStep at hf
      unfold peT; rw [hf]
      exact step_active_peT w k hk (e.sched t') (e.adv t') (e.conf t') i hspec.2
    rw [this, Function.iterate_succ_apply', ← ht]
    unfold peT
    rw [hconst t' hspec.1 le_rfl]

/-- **One agent alone visits every node of a finite tree**: an agent that starts on `s` with
no arrival port, follows the algorithm and is activated infinitely often, stands on every
node in some round. -/
theorem agent_visits_every_node {w : GraphAgentInstance} (htree : w.H.IsTree) (k : ℕ)
    (hk : 1 ≤ k)
    (e : Common.RelaxedExecution (graphAgentSystem w (cnTeamProgram k hk))
      ((cnTeamProgram k hk).toAlgorithm w))
    (i : Fin (cnTeamProgram k hk).agents) (hfair : e.sched.Fair)
    (hfol : ∀ t, e.FollowsStep t i) (s : Fin w.n) (hpe0 : peT (e.conf 0) i = (s, none)) (v : Fin w.n) :
    ∃ t, (e.conf t i).1.1 = v := by
  have htrack := exec_tracks_team w k hk e i hfair hfol
  by_cases hdeg : 0 < w.G.degree s
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hdeg (w.G.degree_le s)
    let d0 : Dart w.G := ⟨(s, ⟨0, hD⟩), hdeg⟩
    have hgood : Good w.G (s, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨j, hj⟩ := orbit_visits w.G w.H w.compat htree d0 v
    obtain ⟨t, ht⟩ := htrack j
    refine ⟨t, ?_⟩
    have hg := (iterate_good w.G _ d0 hgood j).1
    rw [← hpe0, ← ht] at hg
    exact hg.trans hj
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

/-- Every schedule the `timing` axis allows is **fair**: FSYNC activates every agent in every
round, and the `async` value of the assembler is the fair round schedule. -/
theorem timing_fair {ι : Type} (t : Timing) (σ : RoundSchedule ι)
    (h : (timingOf t).predicate σ) : σ.Fair := by
  cases t with
  | async => exact h
  | sync => exact fun a r => ⟨r, le_rfl, by rw [show σ r = Set.univ from h r]; trivial⟩

/-- The instance of a tree variant is a tree. -/
theorem tree_of_instanceOk (axes : GraphAgentAxes) (htopo : axes.topology = .tree)
    {w : GraphAgentInstance}
    (hok : (partsOf axes collaborativeExplorationGoal).instanceOk axes w) : w.H.IsTree := by
  obtain ⟨-, -, -, -, -, h6, -, -, -, -⟩ := hok
  have h6' : (topologyOf axes.topology).ok w := h6
  rw [htopo] at h6'
  exact h6'

/-! ## The generic claim: CHOOSE-NEXT solves every tree variant of the family -/

section generic

variable (axes : GraphAgentAxes)

/-- The team program, as an algorithm of the assembled model of the axes. -/
def cnTeamAlgo (k : ℕ) (hk : 1 ≤ k) : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).Algo :=
  ⟨cnTeamAlgorithm k hk, fun _ _ _ _ => rfl⟩

/-- **CHOOSE-NEXT solves every admitted instance of a tree variant.**  For every team size
`k ≥ 1`, on every variant of the family with the `tree` topology and no faults, the `k`-agent
program meets the goal of the family -- the team visits every node -- in every execution the
axes admit (FSYNC or the fair asynchronous schedule, any whiteboards, any start delay). -/
theorem cnTeam_solves (htopo : axes.topology = .tree) (hfaults : axes.faults = .none)
    (k : ℕ) (hk : 1 ≤ k) (w : GraphAgentInstance)
    (hw : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk) w) :
    (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).Solves (cnTeamAlgo axes k hk) w := by
  classical
  obtain ⟨hteam, hok⟩ := hw
  have htree : w.H.IsTree := tree_of_instanceOk axes htopo hok
  change (partsOf axes collaborativeExplorationGoal).graphTask axes (cnTeamAlgorithm k hk) w
    (fun e => (partsOf axes collaborativeExplorationGoal).read (cnTeamAlgorithm k hk) w e)
  refine ⟨hteam.symm, ⟨fun _ _ _ _ => rfl,
    (partsOf axes collaborativeExplorationGoal).regBoundedOn_of_not_usesReg axes w _ rfl⟩,
    fun h => ((by decide : ¬ (goalOf collaborativeExplorationGoal).isExploration) h).elim,
    fun h => ((by decide : ¬ (goalOf collaborativeExplorationGoal).isRendezvous) h).elim, ?_⟩
  intro h e hT h0 hexec
  have hfair : e.sched.Fair := timing_fair axes.timing e.sched hT
  have hnf : ∀ t i, e.FollowsStep t i :=
    execOk_noFaults_of_silent (fun _ _ _ => rfl) hfaults hexec
  let i0 : Fin (cnTeamProgram k hk).agents := ⟨0, hk⟩
  have hpe0 : peT (e.conf 0) i0 = (w.start (Fin.cast h i0), none) := by rw [h0]; rfl
  have hv : ∀ v : Fin w.n, ∃ t, (e.conf t i0).1.1 = v := fun v =>
    agent_visits_every_node htree k hk e i0 hfair (fun t => hnf t i0) _ hpe0 v
  choose tv htv using hv
  refine ⟨Finset.univ.sup tv, fun v => ⟨tv v, Finset.le_sup (Finset.mem_univ v), i0, htv v⟩⟩

/-- **For every team, CHOOSE-NEXT is a witness** of the claim on a tree variant: for every
`k ≥ 1` there is an algorithm of `k` agents of the model that solves every instance it
admits. -/
theorem cnTeam_every_team (htopo : axes.topology = .tree) (hfaults : axes.faults = .none)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ alg : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).Algo,
      (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).agents alg = k ∧
      ∀ w, (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits alg w →
        (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).Solves alg w :=
  ⟨cnTeamAlgo axes k hk, rfl, cnTeam_solves axes htopo hfaults k hk⟩

/-- **The fixed-team `Claim` with no bound**, on a tree variant without faults, witnessed by
the `k`-agent program. -/
theorem cnTeam_claim (htopo : axes.topology = .tree) (hfaults : axes.faults = .none)
    (k : ℕ) (hk : 1 ≤ k)
    (hin : ∃ w, (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk) w) :
    Claim (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal))
      Bound.finite Bound.finite Bound.finite Bound.finite :=
  ⟨cnTeamAlgo axes k hk, trivial, trivial, trivial, trivial, hin,
    cnTeam_solves axes htopo hfaults k hk⟩

end generic

/-! ## The time of CHOOSE-NEXT under FSYNC

With the round-level reading of the goal (`GraphAgentGoal.holdsAt` of the family is
`Specs.TeamExploresBy (agentPosition e) t`, repaired on 5 Nov 2026), the time measure of the
model is the number of rounds until the team has visited every node.  Under FSYNC every agent
acts in every round, so the agent's run *is* the orbit of its first dart, and the orbit comes
back within the number of darts; on a tree that number is `2 (n - 1)`.  So the `k`-agent
CHOOSE-NEXT has a **uniform** time bound on every admitted instance of a synchronous tree
variant, and that bound is at most `2 (n - 1)` rounds: the single depth-first traversal that
[Fraigniaud2006Collective] use as the `O(k)`-competitive baseline. -/

section syncTime

/-- **The orbit repeats within the number of darts**: every iterate of a dart is one of the
first `Nat.card (Dart G)` iterates. -/
theorem orb_within {V : Type*} {D : ℕ} [Finite V] (G : PortGraph V D) (d0 : Dart G) (j : ℕ) :
    ∃ j' < Nat.card (Dart G), orb G d0 j' = orb G d0 j := by
  classical
  have : Fintype (Dart G) := Fintype.ofFinite _
  obtain ⟨a, b, hab, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card (Dart G) + 1) => (next G)^[i.val] d0) (by simp)
  have hinj := next_injective G
  have hab' : a.val ≠ b.val := fun h => hab (Fin.ext h)
  obtain ⟨P, hP0, hPle, hP⟩ : ∃ P, 0 < P ∧ P ≤ Fintype.card (Dart G) ∧
      (next G)^[P] d0 = d0 := by
    rcases Nat.lt_or_gt_of_ne hab' with h | h
    · refine ⟨b.val - a.val, by omega, by have := b.isLt; omega, ?_⟩
      have he' : (next G)^[a.val] d0 = (next G)^[a.val] ((next G)^[b.val - a.val] d0) := by
        rw [← Function.iterate_add_apply, show a.val + (b.val - a.val) = b.val by omega]
        exact he
      exact (hinj.iterate a.val he').symm
    · refine ⟨a.val - b.val, by omega, by have := a.isLt; omega, ?_⟩
      have he' : (next G)^[b.val] d0 = (next G)^[b.val] ((next G)^[a.val - b.val] d0) := by
        rw [← Function.iterate_add_apply, show b.val + (a.val - b.val) = a.val by omega]
        exact he.symm
      exact (hinj.iterate b.val he').symm
  refine ⟨j % P, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]
    exact lt_of_lt_of_le (Nat.mod_lt _ hP0) hPle
  · exact Function.IsPeriodicPt.iterate_mod_apply (f := next G) hP j

/-- **Under FSYNC the run of an agent is the sequence of iterates of `cnStep`.** -/
theorem sync_tracks_team (w : GraphAgentInstance) (k : ℕ) (hk : 1 ≤ k)
    (e : Common.RelaxedExecution (graphAgentSystem w (cnTeamProgram k hk))
      ((cnTeamProgram k hk).toAlgorithm w))
    (i : Fin (cnTeamProgram k hk).agents) (hfs : IsFSync e.sched)
    (hfol : ∀ t, e.FollowsStep t i) :
    ∀ t, peT (e.conf t) i = (cnStep w.G)^[t] (peT (e.conf 0) i) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf := hfol t
    unfold RelaxedExecution.FollowsStep at hf
    rw [Function.iterate_succ_apply', ← ih]
    unfold peT
    rw [hf]
    exact step_active_peT w k hk (e.sched t) (e.adv t) (e.conf t) i
      (by rw [show e.sched t = Set.univ from hfs t]; trivial)

/-- **Under FSYNC one agent visits every node of a finite tree within the number of
darts.** -/
theorem agent_visits_by_sync {w : GraphAgentInstance} (htree : w.H.IsTree) (k : ℕ)
    (hk : 1 ≤ k)
    (e : Common.RelaxedExecution (graphAgentSystem w (cnTeamProgram k hk))
      ((cnTeamProgram k hk).toAlgorithm w))
    (i : Fin (cnTeamProgram k hk).agents) (hfs : IsFSync e.sched)
    (hfol : ∀ t, e.FollowsStep t i) (s : Fin w.n)
    (hpe0 : peT (e.conf 0) i = (s, none)) (v : Fin w.n) :
    ∃ t ≤ Nat.card (Dart w.G), (e.conf t i).1.1 = v := by
  have htrack := sync_tracks_team w k hk e i hfs hfol
  by_cases hdeg : 0 < w.G.degree s
  · have hD : 0 < w.D := Nat.lt_of_lt_of_le hdeg (w.G.degree_le s)
    let d0 : Dart w.G := ⟨(s, ⟨0, hD⟩), hdeg⟩
    have hgood : Good w.G (s, none) d0 := ⟨rfl, rfl⟩
    obtain ⟨j, hj⟩ := orbit_visits w.G w.H w.compat htree d0 v
    obtain ⟨j', hj'lt, hj'⟩ := orb_within w.G d0 j
    refine ⟨j', hj'lt.le, ?_⟩
    have hg := (iterate_good w.G _ d0 hgood j').1
    rw [← hpe0, ← htrack j'] at hg
    have hv : (orb w.G d0 j').1.1 = v := (congrArg (fun d : Dart w.G => d.1.1) hj').trans hj
    exact hg.trans hv
  · have hvs : v = s := by
      obtain ⟨wk⟩ := htree.connected.preconnected s v
      cases wk with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨p, hp, -⟩ := (w.compat _ _).1 hadj
        omega
    refine ⟨0, Nat.zero_le _, ?_⟩
    have := congrArg Prod.fst hpe0
    exact this.trans hvs.symm

/-- **A uniform time bound under FSYNC**: in every execution a synchronous tree variant
admits, the team of CHOOSE-NEXT agents has visited every node by the round
`Nat.card (Dart w.G)`. -/
theorem cnTeam_timeBound (axes : GraphAgentAxes) (htopo : axes.topology = .tree)
    (hfaults : axes.faults = .none) (hsync : axes.timing = .sync) (k : ℕ) (hk : 1 ≤ k)
    (w : GraphAgentInstance) (hok : (partsOf axes collaborativeExplorationGoal).instanceOk axes w)
    (h : (cnTeamAlgorithm k hk).program.agents = w.team) :
    (partsOf axes collaborativeExplorationGoal).TimeBound axes (cnTeamAlgorithm k hk) w h
      (Nat.card (Dart w.G)) := by
  have htree := tree_of_instanceOk axes htopo hok
  intro e hT h0 hexec
  have hfs : IsFSync e.sched := by
    have hT' : (timingOf axes.timing).predicate e.sched := hT
    rw [hsync] at hT'
    exact hT'
  have hnf : ∀ t i, e.FollowsStep t i :=
    execOk_noFaults_of_silent (fun _ _ _ => rfl) hfaults hexec
  let i0 : Fin (cnTeamProgram k hk).agents := ⟨0, hk⟩
  have hpe0 : peT (e.conf 0) i0 = (w.start (Fin.cast h i0), none) := by rw [h0]; rfl
  refine ⟨Nat.card (Dart w.G), Nat.le_add_left _ _, ?_⟩
  show Specs.TeamExploresBy (agentPosition e) (Nat.card (Dart w.G))
  intro v
  obtain ⟨t, ht, htv⟩ :=
    agent_visits_by_sync htree k hk e i0 hfs (fun t => hnf t i0) _ hpe0 v
  exact ⟨t, ht, i0, htv⟩

/-- **The time of CHOOSE-NEXT on a synchronous tree variant**: on every admitted instance the
time is a uniform bound (`timeBounded`), and it is at most the number of darts. -/
theorem cnTeam_time_le (axes : GraphAgentAxes) (htopo : axes.topology = .tree)
    (hfaults : axes.faults = .none) (hsync : axes.timing = .sync) (k : ℕ) (hk : 1 ≤ k)
    (w : GraphAgentInstance)
    (hw : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk) w) :
    (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).timeBounded (cnTeamAlgo axes k hk) w ∧
      (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).time (cnTeamAlgo axes k hk) w ≤
        Nat.card (Dart w.G) := by
  obtain ⟨hteam, hok⟩ := hw
  have h : (cnTeamAlgorithm k hk).program.agents = w.team := hteam.symm
  have hb := cnTeam_timeBound axes htopo hfaults hsync k hk w hok h
  refine ⟨⟨h, _, hb⟩, ?_⟩
  exact leastTime_le h _ hb

/-- **A port of a node and a neighbour of it are the same thing**: the number of ports of a
node of an instance is its degree in the underlying simple graph. -/
theorem portDegree_eq (w : GraphAgentInstance) (v : Fin w.n) :
    letI := w.hAdj; w.G.degree v = w.H.degree v := by
  classical
  letI := w.hAdj
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hfilt : (Finset.univ.filter fun p : Fin w.D => p.val < w.G.degree v).card =
      w.G.degree v := by
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (w.G.degree_le v)
  rw [← hfilt]
  have himg : (Finset.univ.filter fun p : Fin w.D => p.val < w.G.degree v).image (w.G.nbr v) =
      w.H.neighborFinset v := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      SimpleGraph.mem_neighborFinset]
    exact (w.compat v x).symm
  rw [← himg, Finset.card_image_of_injOn]
  intro p hp q hq hpq
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
  by_contra hne
  exact w.G.nbr_inj v p q hp hq hne hpq

/-- **The number of darts of a tree instance is `2 (n - 1)`.** -/
theorem card_dart_tree (w : GraphAgentInstance) (htree : w.H.IsTree) :
    Nat.card (Dart w.G) + 2 = 2 * w.n := by
  classical
  letI := w.hAdj
  have hsum : Nat.card (Dart w.G) = ∑ v, w.G.degree v := by
    unfold Dart
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter]
    simp only
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (w.G.degree_le v)
  have hdeg : ∑ v, w.G.degree v = ∑ v, w.H.degree v :=
    Finset.sum_congr rfl fun v _ => portDegree_eq w v
  have hedges := htree.card_edgeFinset
  rw [hsum, hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges]
  simp only [Fintype.card_fin] at hedges
  omega

/-- **The time of CHOOSE-NEXT on a synchronous tree variant is at most `2 (n - 1)`**: the
single depth-first traversal. -/
theorem cnTeam_time_le_two_n (axes : GraphAgentAxes) (htopo : axes.topology = .tree)
    (hfaults : axes.faults = .none) (hsync : axes.timing = .sync) (k : ℕ) (hk : 1 ≤ k)
    (w : GraphAgentInstance)
    (hw : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk) w) :
    (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).timeBounded (cnTeamAlgo axes k hk) w ∧
      (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).time (cnTeamAlgo axes k hk) w + 2 ≤
        2 * (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).size w := by
  obtain ⟨hb, hle⟩ := cnTeam_time_le axes htopo hfaults hsync k hk w hw
  have hc := card_dart_tree w (tree_of_instanceOk axes htopo hw.2)
  refine ⟨hb, ?_⟩
  show _ + 2 ≤ 2 * w.n
  omega

end syncTime

/-! ## Non-vacuity: admitted instances on which the agents must move -/

/-- The **two-node path with `k` agents on its node `0`**: a rooted instance of every team. -/
abbrev twoPathTeam (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := 2
  D := 1
  G := ComposeFacts.twoPathPortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0
  labelsVisible := true

/-- The underlying simple graph `⊤` of `twoPathTeam k hk` is a tree: it is connected and has `2 - 1` edges. Used by
`twoPathTeam_ok` and `cnTeam_admits_twoPath_n_agents`. -/
theorem twoPathTeam_tree (k : ℕ) (hk : 1 ≤ k) : (twoPathTeam k hk).H.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨?_, ?_⟩
  · exact SimpleGraph.connected_top
  · simp [twoPathTeam, Nat.card_eq_fintype_card]
    decide

/-- The two-node path with `k` rooted agents is well formed for the axes of a tree variant
with unique labels, no faults, the rooted start and the team `any`. -/
theorem twoPathTeam_ok (axes : GraphAgentAxes) (hcount : axes.count = .any)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (hinit : axes.initial = .rooted) (htopo : axes.topology = .tree)
    (hteam : axes.team = .any) (k : ℕ) (hk : 1 ≤ k)
    (hnode : axes.nodeIds = .labelled := by rfl) :
    (partsOf axes collaborativeExplorationGoal).instanceOk axes (twoPathTeam k hk) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _, ?_,
    LabelSpaceOk.of_zero _ _ rfl⟩
  · show (countOf axes.count).ok k 2
    rw [hcount]
    exact hk
  · show (idsOf axes.ids).admits _
    rw [hids]
    intro a b hab
    exact Fin.val_injective hab
  · intro i
    exact i.isLt
  · exact ⟨hk, le_rfl, fun _ => rfl⟩
  · show (initialOf axes.initial).ok _
    rw [hinit]
    intro _ _
    trivial
  · show (topologyOf axes.topology).ok _
    rw [htopo]
    exact twoPathTeam_tree k hk
  · intro _
    exact (twoPathTeam_tree k hk).connected
  · intro _ u v huv
    exact huv.symm
  · show (teamOf axes.team).ok k 2
    rw [hteam]
    exact hk
  · show (nodeIdsOf axes.nodeIds).ok _
    rw [hnode]
    rfl

/-- **Not vacuous (team `any`)**: for every `k ≥ 1`, the `k`-agent program is admitted on the
two-node path with its `k` agents on one node, and solves it; the other node is not the start,
so the agents have to move. -/
theorem cnTeam_admits_twoPath (axes : GraphAgentAxes) (hcount : axes.count = .any)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (hinit : axes.initial = .rooted) (htopo : axes.topology = .tree)
    (hteam : axes.team = .any) (k : ℕ) (hk : 1 ≤ k)
    (hnode : axes.nodeIds = .labelled := by rfl) :
    (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk)
        (twoPathTeam k hk) ∧
      (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).Solves (cnTeamAlgo axes k hk)
        (twoPathTeam k hk) ∧
      ∀ i, (twoPathTeam k hk).start i ≠ (⟨1, by decide⟩ : Fin 2) := by
  have hadm : (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).admits (cnTeamAlgo axes k hk)
      (twoPathTeam k hk) :=
    ⟨rfl, twoPathTeam_ok axes hcount hids hfaults hinit htopo hteam k hk hnode⟩
  exact ⟨hadm, cnTeam_solves axes htopo hfaults k hk _ hadm, fun _ h => by
    simp at h⟩

/-- **Not vacuous on `tree-n-agents`**: the two-agent program is admitted on the two-node
path with both agents on node `0` (`k = n = 2`), and solves it. -/
theorem cnTeam_admits_twoPath_n_agents :
    legacy_tree_n_agents.admits (cnTeamAlgo axes_tree_n_agents 2 (by decide))
        (twoPathTeam 2 (by decide)) ∧
      legacy_tree_n_agents.Solves (cnTeamAlgo axes_tree_n_agents 2 (by decide))
        (twoPathTeam 2 (by decide)) := by
  have hok : (partsOf axes_tree_n_agents collaborativeExplorationGoal).instanceOk
      axes_tree_n_agents (twoPathTeam 2 (by decide)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, partsOf_graphSize_ok _ _ _,
      rfl, LabelSpaceOk.of_zero _ _ rfl⟩
    · show 1 ≤ 2
      decide
    · show Graphs.UniqueIds _
      intro a b hab
      exact Fin.val_injective hab
    · intro i
      exact i.isLt
    · exact ⟨by decide, le_rfl, fun _ => rfl⟩
    · show Graphs.Rooted _
      intro _ _
      trivial
    · exact twoPathTeam_tree 2 (by decide)
    · intro _
      exact (twoPathTeam_tree 2 (by decide)).connected
    · intro _ u v huv
      exact huv.symm
    · show 2 = 2
      rfl
  have hadm : legacy_tree_n_agents.admits (cnTeamAlgo axes_tree_n_agents 2 (by decide))
      (twoPathTeam 2 (by decide)) := ⟨rfl, hok⟩
  exact ⟨hadm, cnTeam_solves axes_tree_n_agents rfl rfl 2 (by decide) _ hadm⟩

/-! ## Non-vacuity, variant by variant -/

/-- **Not vacuous** on the three variants with `team = any` that have a model: for every `k ≥ 1`, an admitted
instance on which the agents must move, solved by the `k`-agent program. -/
theorem cnTeam_not_vacuous_team_any (k : ℕ) (hk : 1 ≤ k) :
    (legacy_tree_global.admits (cnTeamAlgo axes_tree_global k hk) (twoPathTeam k hk) ∧
      legacy_tree_global.Solves (cnTeamAlgo axes_tree_global k hk) (twoPathTeam k hk)) ∧
    (legacy_tree_silent.admits (cnTeamAlgo axes_tree_silent k hk) (twoPathTeam k hk) ∧
      legacy_tree_silent.Solves (cnTeamAlgo axes_tree_silent k hk) (twoPathTeam k hk)) ∧
    (legacy_tree_async_global.admits (cnTeamAlgo axes_tree_async_global k hk)
        (twoPathTeam k hk) ∧
      legacy_tree_async_global.Solves (cnTeamAlgo axes_tree_async_global k hk)
        (twoPathTeam k hk)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cnTeam_admits_twoPath axes_tree_global rfl rfl rfl rfl rfl rfl k hk).imp_right
      And.left
  · exact (cnTeam_admits_twoPath axes_tree_silent rfl rfl rfl rfl rfl rfl k hk).imp_right
      And.left
  · exact (cnTeam_admits_twoPath axes_tree_async_global rfl rfl rfl rfl rfl rfl k hk).imp_right
      And.left

/-! ## The repaired time measure is not degenerate -/

/-- **The time of the witness is at least one round on the two-node path** (synchronous tree
variants with team `any` and no node memory): the agents start on node `0`, so the team has
not explored the path in round `0`.  Before the repair of `GraphAgentGoal.holdsAt` (5 Nov
2026) the time of every algorithm that meets the goal of the family was `0`. -/
theorem cnTeam_time_pos_twoPath (axes : GraphAgentAxes) (hcount : axes.count = .any)
    (hids : axes.ids = .unique) (hfaults : axes.faults = .none)
    (hinit : axes.initial = .rooted) (htopo : axes.topology = .tree)
    (hteam : axes.team = .any) (hsync : axes.timing = .sync)
    (hmem : axes.nodeMemory = .none) (k : ℕ) (hk : 1 ≤ k)
    (hnode : axes.nodeIds = .labelled := by rfl) :
    1 ≤ (compose axes collaborativeExplorationGoal false (partsOf axes collaborativeExplorationGoal)).time (cnTeamAlgo axes k hk)
      (twoPathTeam k hk) := by
  have hok := twoPathTeam_ok axes hcount hids hfaults hinit htopo hteam k hk hnode
  have h : (cnTeamAlgorithm k hk).program.agents = (twoPathTeam k hk).team := rfl
  have hgoal : collaborativeExplorationGoal.family ≠ .blackHoleSearch := by decide
  set E := (graphAgentExecution (twoPathTeam k hk) (cnTeamAlgorithm k hk).program
    ((partsOf axes collaborativeExplorationGoal).initialConf (twoPathTeam k hk)
      (cnTeamAlgorithm k hk).program h)).toRelaxed
  have hadm := syncExecution_admitted_silent axes collaborativeExplorationGoal
    (a := cnTeamAlgorithm k hk) h hsync hfaults hgoal (fun _ _ _ => rfl)
  obtain ⟨r₀, -, hr₀⟩ :=
    cnTeam_timeBound axes htopo hfaults hsync k hk _ hok h E hadm.1 hadm.2.1 hadm.2.2
  show 1 ≤ leastTime ((partsOf axes collaborativeExplorationGoal).TimeBound axes
    (cnTeamAlgorithm k hk) (twoPathTeam k hk))
  refine instanceTime_ge_of_sync_silent axes collaborativeExplorationGoal (cnTeamAlgorithm k hk)
    (twoPathTeam k hk) h hsync hfaults hmem hgoal ?_ r₀ hr₀ 1 ?_ (fun _ _ _ => rfl)
  · intro e e' r hconf hhold
    change Specs.TeamExploresBy (agentPosition e) r at hhold
    change Specs.TeamExploresBy (agentPosition e') r
    intro v
    obtain ⟨t, ht, a, hta⟩ := hhold v
    refine ⟨t, ht, a, ?_⟩
    change (e'.conf t a).1.1 = v
    rw [← hconf t]
    exact hta
  · intro r hr hhold
    have hr0 : r = 0 := by omega
    subst hr0
    change Specs.TeamExploresBy (agentPosition E) 0 at hhold
    obtain ⟨t, ht, a, hta⟩ := hhold ⟨1, by show 1 < 2; decide⟩
    have ht0 : t = 0 := by omega
    subst ht0
    change ((twoPathTeam k hk).start (Fin.cast h a)) = (⟨1, by decide⟩ : Fin 2) at hta
    simp at hta

/-! ## The time results, variant by variant -/

/-- On the three **synchronous** tree variants with a model, the `k`-agent CHOOSE-NEXT has a uniform time
bound on every admitted instance, of at most `2 (n - 1)` rounds. -/
theorem sync_tree_variants_time (k : ℕ) (hk : 1 ≤ k) :
    (∀ w, legacy_tree_global.admits (cnTeamAlgo axes_tree_global k hk) w →
      legacy_tree_global.timeBounded (cnTeamAlgo axes_tree_global k hk) w ∧
        legacy_tree_global.time (cnTeamAlgo axes_tree_global k hk) w + 2 ≤
          2 * legacy_tree_global.size w) ∧
    (∀ w, legacy_tree_silent.admits (cnTeamAlgo axes_tree_silent k hk) w →
      legacy_tree_silent.timeBounded (cnTeamAlgo axes_tree_silent k hk) w ∧
        legacy_tree_silent.time (cnTeamAlgo axes_tree_silent k hk) w + 2 ≤
          2 * legacy_tree_silent.size w) ∧
    (∀ w, legacy_tree_n_agents.admits (cnTeamAlgo axes_tree_n_agents k hk) w →
      legacy_tree_n_agents.timeBounded (cnTeamAlgo axes_tree_n_agents k hk) w ∧
        legacy_tree_n_agents.time (cnTeamAlgo axes_tree_n_agents k hk) w + 2 ≤
          2 * legacy_tree_n_agents.size w) :=
  ⟨cnTeam_time_le_two_n axes_tree_global rfl rfl rfl k hk,
    cnTeam_time_le_two_n axes_tree_silent rfl rfl rfl k hk,
    cnTeam_time_le_two_n axes_tree_n_agents rfl rfl rfl k hk⟩

/-- On `tree-global` and `tree-silent` the time measure of the witness is at least one round
on the two-node path: the repaired measure is not the junk `0`. -/
theorem sync_tree_variants_time_pos (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ legacy_tree_global.time (cnTeamAlgo axes_tree_global k hk) (twoPathTeam k hk) ∧
      1 ≤ legacy_tree_silent.time (cnTeamAlgo axes_tree_silent k hk) (twoPathTeam k hk) :=
  ⟨cnTeam_time_pos_twoPath axes_tree_global rfl rfl rfl rfl rfl rfl rfl rfl k hk,
    cnTeam_time_pos_twoPath axes_tree_silent rfl rfl rfl rfl rfl rfl rfl rfl k hk⟩

end MobilityMatters.Survey.CollaborativeExploration.TreeClaims
