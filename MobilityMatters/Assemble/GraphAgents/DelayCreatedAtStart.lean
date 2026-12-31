module

public import MobilityMatters.Assemble.GraphAgents.Delay

@[expose] public section

/-!
# Delayed start: an agent does not exist before its startup (hub task #1851)

An **additive** arm of the delayed-start rendezvous builders (`composeDelay`, `composeDelayAnon`,
`Delay.lean`), filed from finding M1 of hub task #310.  In those builders a dormant agent sits on its
start node in `e.conf` and the rendezvous goal (`Assumptions/Family/Rendezvous/Goal.lean`) counts a
meeting at any round, so an earlier agent may "meet" an agent that has not been created yet.  The
sources exclude this:

* [Dessmark2006Deterministic] §1.1, PDF p. 2: "we assume that agents are created at their startup time
  and not waiting in the node before it";
* [Kowalski2008Meet] §1, PDF p. 3: "each of them is created at its startup and begins executing its
  protocol and counting steps since then".

**The arm (approved by the coordinator, 4 Dec 2026).** A meeting counts only at rounds
`r ≥ execDelay e`, the first round by which every agent has been scheduled (`execDelay`, Core.lean),
i.e. when both agents exist (`Parts.readC`, `Parts.holdsAtC`).  The time is counted from that round, as
`Parts.TimeBoundD` already does (`Parts.TimeBoundC`, `Parts.instanceTimeC`).

**Changing the goal does not suffice (corrected 26 Dec 2026, hub task #7305).** The task forces `Silent`
programs (`GraphUniformProgram.Silent` / `GraphAgentProgram.Silent`, Core.lean) when the communication is
`none`.  `Silent` forgets the view's `others` field only.  The field `extra`, the number of agents at the
node, still counts dormant agents, so in this arm an earlier agent can detect a dormant one and stop on
it.  The model whose view hides dormant agents is `Survey.Rendezvous.Shared.Startup.composeStartup`; the
rows of the labelled variants are bound to it.  No row is bound to the builders of this file.

**Memory (ruling (b1), 4 Dec 2026).** The source agents count steps from their startup, so the registers
of the labelled algorithms grow with the delay `τ`.  The labelled task `Parts.taskC` therefore asks for
registers bounded per (instance, delay) (`Parts.RegBoundedOnC`).  The anonymous task `Parts.taskCAnon`
keeps the bound over all delays (`Parts.RegBoundedOnD`): [Czyzowicz2012Forget] has `O(log n)` memory for
any delay.  The memory **measure** of both builders stays `Parts.instanceBitsD` (over all delays); it is a
meaningful number only under `Parts.bitsBoundedC` (= `RegBoundedOnD`), which a memory row must read, as
time rows read `timeBounded`.  At the time of writing no labelled delayed-start rendezvous row states a
memory bound (all four labelled-family rows state memory as `-`), so no row reads the collapsed measure.

**Facts proved here.**
* delay `0` (e.g. fully synchronous runs): `readC`, `holdsAtC` agree with the old readings
  (`Parts.readC_iff_of_execDelay_zero`, `Parts.holdsAtC_iff_of_execDelay_zero`, `..._of_FSync`);
* strengthening: `readC` implies the old meeting reading, `TimeBoundC` implies `TimeBoundD`, and
  `instanceTimeD ≤ instanceTimeC` (so a lower bound on the old time transfers to the new one);
  `taskCAnon` implies `taskD` and `taskC`; `RegBoundedOnD` implies `RegBoundedOnC`; under a
  synchronous timing `taskC` implies the simultaneous-start `graphTask` (`Parts.taskC.toGraphTask`);
* satisfiability and non-triviality, on trajectories (`readC` is by definition the trajectory reading
  `MeetsFrom (execDelay e)` of the run's positions, `Parts.readC_eq`): the trajectory in which the
  earlier agent walks to the other's start and stays there meets after every delay; the trajectory in
  which the earlier agent walks to the dormant agent's start and leaves again before the wake-up
  (delay 3 on two nodes) satisfies the old reading and not the new one.

**Limits.** The builders `composeDelayC` / `composeDelayAnonC` are not yet emitted by the generator (a
coordinator 2b, posted with this task); no survey row is re-proved here.  The non-triviality witness is
stated on position trajectories, not on a constructed execution of a program.
-/

namespace MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Formalization MobilityMatters.Schedule MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgentsDelay
noncomputable section

/-! ## The reading on trajectories -/

/-- **Two agents meet at or after round `d`** on the trajectory `pos`. -/
def MeetsFrom {V ι : Type*} (d : ℕ) (pos : ℕ → ι → V) : Prop :=
  ∃ r, d ≤ r ∧ ∃ i j, i ≠ j ∧ pos r i = pos r j

theorem MeetsFrom.mono {V ι : Type*} {d d' : ℕ} {pos : ℕ → ι → V} (hd : d' ≤ d)
    (h : MeetsFrom d pos) : MeetsFrom d' pos := by
  obtain ⟨r, hr, i, j, hij, h⟩ := h
  exact ⟨r, le_trans hd hr, i, j, hij, h⟩

theorem MeetsFrom.meets {V ι : Type*} {d : ℕ} {pos : ℕ → ι → V} (h : MeetsFrom d pos) :
    ∃ t i j, i ≠ j ∧ pos t i = pos t j := by
  obtain ⟨r, _, i, j, hij, h⟩ := h
  exact ⟨r, i, j, hij, h⟩

theorem meetsFrom_zero_iff {V ι : Type*} {pos : ℕ → ι → V} :
    MeetsFrom 0 pos ↔ ∃ t i j, i ≠ j ∧ pos t i = pos t j := by
  simp [MeetsFrom]

/-! ## The readings of the arm -/

/-- **The rendezvous reading when agents are created at their startup**: the two agents are at the same
node at some round at which both exist (`r ≥ execDelay e`). -/
def Parts.readC (_X : Parts) (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (e : GraphAgentExecution a w) : Prop :=
  MeetsFrom (execDelay e) (fun t i => (e.conf t i).1.1)

theorem Parts.readC_eq (X : Parts) (a : GraphAgentAlgorithm) (w : GraphAgentInstance)
    (e : GraphAgentExecution a w) :
    X.readC a w e = MeetsFrom (execDelay e) (fun t i => (e.conf t i).1.1) := rfl

/-- **The goal in a round when agents are created at their startup**: the round is one at which both
agents exist, and the goal of the parts holds. -/
def Parts.holdsAtC (X : Parts) {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    (e : GraphAgentExecution a w) (r : ℕ) : Prop :=
  execDelay e ≤ r ∧ X.holdsAt e r

/-- The new reading implies the old meeting reading (the rendezvous family's `read`). -/
theorem Parts.readC_meets (X : Parts) {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} (h : X.readC a w e) :
    ∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1 :=
  MeetsFrom.meets h

theorem Parts.holdsAtC_holdsAt (X : Parts) {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {e : GraphAgentExecution a w} {r : ℕ} (h : X.holdsAtC e r) : X.holdsAt e r := h.2

/-- **Delay `0`**: the new reading is the old meeting reading. -/
theorem Parts.readC_iff_of_execDelay_zero (X : Parts) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {e : GraphAgentExecution a w} (hd : execDelay e = 0) :
    X.readC a w e ↔ ∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1 := by
  rw [Parts.readC_eq, hd]
  exact meetsFrom_zero_iff

/-- **Delay `0`**: the new goal in a round is the old one. -/
theorem Parts.holdsAtC_iff_of_execDelay_zero (X : Parts) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {e : GraphAgentExecution a w} (hd : execDelay e = 0) (r : ℕ) :
    X.holdsAtC e r ↔ X.holdsAt e r := by
  simp [Parts.holdsAtC, hd]

/-- **Simultaneous start**: on a fully synchronous run the new reading is the old one. -/
theorem Parts.readC_iff_of_FSync (X : Parts) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {e : GraphAgentExecution a w} (h : IsFSync e.sched) :
    X.readC a w e ↔ ∃ t i j, i ≠ j ∧ (e.conf t i).1.1 = (e.conf t j).1.1 :=
  X.readC_iff_of_execDelay_zero (execDelay_of_FSync e h)

/-- **Simultaneous start**: on a fully synchronous run the new goal in a round is the old one. -/
theorem Parts.holdsAtC_iff_of_FSync (X : Parts) {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {e : GraphAgentExecution a w} (h : IsFSync e.sched) (r : ℕ) :
    X.holdsAtC e r ↔ X.holdsAt e r :=
  X.holdsAtC_iff_of_execDelay_zero (execDelay_of_FSync e h) r

/-! ## Memory, per (instance, delay) -/

/-- The registers the agents hold on the delayed runs **of delay `τ`**. -/
def Parts.usedRegsC (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) (τ : ℕ) : Set p.Reg :=
  {r | ∃ (h : p.agents = w.team)
      (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
      (t : ℕ) (i : Fin p.agents),
      IsDelayedFSync (X.schedule e) ∧ execDelay e = τ ∧ e.conf 0 = X.initialConf w p h ∧
        X.execOk axes w h e ∧
        (∀ s < t, cond X.communication.glob ((e.viewAs true).FollowsStep s i) (e.FollowsStep s i)) ∧
        X.memoryHorizon e t ∧ (e.conf t i).1.2.reg = r}

theorem Parts.usedRegsC_subset (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) (τ : ℕ) : X.usedRegsC axes w p τ ⊆ X.usedRegsD axes w p := by
  rintro r ⟨h, e, t, i, h1, _, h2, h3, h4, h5, h6⟩
  exact ⟨h, e, t, i, h1, h2, h3, h4, h5, h6⟩

/-- **The register is bounded per (instance, delay)** (ruling (b1)): the source agents count steps from
their startup, so their registers grow with the delay. -/
def Parts.RegBoundedOnC (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Prop :=
  ∀ τ, BddAbove (p.regBits '' X.usedRegsC axes w p τ)

theorem Parts.RegBoundedOnD.toC {X : Parts} {axes : GraphAgentAxes} {w : GraphAgentInstance}
    {p : GraphAgentProgram} (h : X.RegBoundedOnD axes w p) : X.RegBoundedOnC axes w p :=
  fun τ => h.mono (Set.image_mono (X.usedRegsC_subset axes w p τ))

/-- **The guard of the memory measure.** `instanceBitsD` takes the supremum of the register sizes over
all delays; it is a meaningful number only when they are bounded over all delays.  A memory row of a
`composeDelayC` model must read this predicate (as time rows read `timeBounded`). -/
def Parts.bitsBoundedC (X : Parts) (axes : GraphAgentAxes) (w : GraphAgentInstance)
    (p : GraphAgentProgram) : Prop :=
  X.RegBoundedOnD axes w p

/-! ## The tasks -/

/-- **The task over the delayed runs, agents created at their startup**, with the register condition
`reg`. -/
def Parts.taskCWith (X : Parts) (axes : GraphAgentAxes) (reg : Prop)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : Prop :=
  a.program.agents = w.team ∧
    ((X.communication.isNone → a.program.Silent) ∧ reg) ∧
    (X.goal.isExploration → w.team = 1) ∧
    (X.goal.isRendezvous → w.team = 2) ∧
    ∀ (h : a.program.agents = w.team) (e : GraphAgentExecution a w),
      IsDelayedFSync e.sched →
        e.conf 0 = X.initialConf w a.program h →
        X.execOk axes w h e →
        X.readC a w e

/-- **The labelled task** (registers bounded per (instance, delay)). -/
def Parts.taskC (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) : Prop :=
  X.taskCWith axes (X.RegBoundedOnC axes w a.program) a w

/-- **The anonymous task** (registers bounded over all delays, [Czyzowicz2012Forget]). -/
def Parts.taskCAnon (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) : Prop :=
  X.taskCWith axes (X.RegBoundedOnD axes w a.program) a w

theorem Parts.taskCWith.mono {X : Parts} {axes : GraphAgentAxes} {reg reg' : Prop}
    {a : GraphAgentAlgorithm} {w : GraphAgentInstance} (hr : reg → reg')
    (h : X.taskCWith axes reg a w) : X.taskCWith axes reg' a w :=
  ⟨h.1, ⟨h.2.1.1, hr h.2.1.2⟩, h.2.2⟩

theorem Parts.taskCAnon.toC {X : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} (h : X.taskCAnon axes a w) : X.taskC axes a w :=
  Parts.taskCWith.mono Parts.RegBoundedOnD.toC h

/-- **The anonymous task is stronger than the old one**, for any old reading implied by `readC` (e.g. the
rendezvous family's meeting reading, `Parts.readC_meets`). -/
theorem Parts.taskCAnon.toD {X : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {read : GraphAgentExecution a w → Prop}
    (hr : ∀ e, X.readC a w e → read e) (h : X.taskCAnon axes a w) : X.taskD axes a w read :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun hh e h1 h2 h3 => hr e (h.2.2.2.2 hh e h1 h2 h3)⟩

/-! ## Transfer to the simultaneous-start task (lower bounds) -/

/-- **The synchronous runs are the runs of delay `0`**: when the timing allows only fully synchronous
schedules and the goal is not read on the live schedule, the registers of the synchronous task are
among those of the delayed runs of delay `0`. -/
theorem Parts.usedRegs_subset_usedRegsC_zero (X : Parts) (axes : GraphAgentAxes)
    (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ)
    (hlive : X.goal.live = false) :
    X.usedRegs axes w p ⊆ X.usedRegsC axes w p 0 := by
  rintro r ⟨h, e, t, i, hT, h0, hok, hf, hm, hr⟩
  have hs : X.schedule e = e.sched := by simp [Parts.schedule, hlive]
  have hF : IsFSync e.sched := hs ▸ hsync _ hT
  exact ⟨h, e, t, i, hs ▸ isDelayedFSync_of_FSync hF, execDelay_of_FSync e hF, h0, hok, hf, hm, hr⟩

/-- **A solver of the labelled task solves the simultaneous-start task** (the `taskD_task` of the
rendezvous proofs, for `taskC`): its registers are bounded on the runs of delay `0`, and its reading
implies the old one.  Lower bounds proved for simultaneous start therefore hold for `composeDelayC`. -/
theorem Parts.taskC.toGraphTask {X : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {read : GraphAgentExecution a w → Prop}
    (hsync : ∀ {ι : Type} (σ : RoundSchedule ι), X.timing.predicate σ → IsFSync σ)
    (hlive : X.goal.live = false) (hr : ∀ e, X.readC a w e → read e) (h : X.taskC axes a w) :
    X.graphTask axes a w read := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5, h6⟩ := h
  refine ⟨h1, ⟨h2, ?_⟩, h4, h5, fun h' e hT h0 hok => hr e (h6 h' e ?_ h0 hok)⟩
  · exact (h3 0).mono (Set.image_mono (X.usedRegs_subset_usedRegsC_zero axes w a.program hsync hlive))
  · exact isDelayedFSync_of_FSync (hsync _ hT)

/-! ## The time, from the start of the later agent -/

/-- **The uniform bound on the time**: on every delayed run both agents meet, while both exist, within
`t` rounds of the start of the later one. -/
def Parts.TimeBoundC (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ) : Prop :=
  ∀ (e : GraphAgentExecution a w),
    IsDelayedFSync e.sched →
    e.conf 0 = X.initialConf w a.program h →
    X.execOk axes w h e →
    ∃ r ≤ execDelay e + t, X.holdsAtC e r

/-- **The time**: the least uniform bound. -/
noncomputable def Parts.instanceTimeC (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) : ℕ := by
  classical
  exact
    if h : a.program.agents = w.team then
      if h2 : ∃ t : ℕ, X.TimeBoundC axes a w h t then Nat.find h2 else 0
      else 0

theorem Parts.TimeBoundC.toD {X : Parts} {axes : GraphAgentAxes} {a : GraphAgentAlgorithm}
    {w : GraphAgentInstance} {h : a.program.agents = w.team} {t : ℕ}
    (hb : X.TimeBoundC axes a w h t) : X.TimeBoundD axes a w h t := by
  intro e h1 h2 h3
  obtain ⟨r, hr, _, hh⟩ := hb e h1 h2 h3
  exact ⟨r, hr, hh⟩

/-- **Lower bounds transfer**: when the new time is a uniform bound, the old time is at most the new
one. -/
theorem Parts.instanceTimeD_le_instanceTimeC (X : Parts) (axes : GraphAgentAxes)
    (a : GraphAgentAlgorithm) (w : GraphAgentInstance) (h : a.program.agents = w.team)
    (ht : ∃ t, X.TimeBoundC axes a w h t) :
    X.instanceTimeD axes a w ≤ X.instanceTimeC axes a w := by
  classical
  have hD : ∃ t, X.TimeBoundD axes a w h t := ht.elim fun t ht => ⟨t, ht.toD⟩
  unfold Parts.instanceTimeD Parts.instanceTimeC
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true hD),
    dite_eq_left_of_eq_true (eq_true ht)]
  exact Nat.find_mono fun _ hb => hb.toD

/-! ## The builders -/

/-- **The labelled delayed-start builder, agents created at their startup.** As `composeDelay`, with the
goal `taskC` and the time from `TimeBoundC`.  The memory measure is `instanceBitsD`, guarded by
`Parts.bitsBoundedC`. -/
def composeDelayC (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { composeDelay axes goal X with
    goal := fun alg w => X.taskC axes alg.1 w
    Solves := fun alg w => X.taskC axes alg.1 w
    time := fun alg w => X.instanceTimeC axes alg.1 w
    timeBounded := fun alg w => ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundC axes alg.1 w h t }

/-- **The anonymous delayed-start builder, agents created at their startup.** As `composeDelayAnon`,
with the goal `taskCAnon` (registers bounded over all delays) and the time from `TimeBoundC`. -/
def composeDelayAnonC (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) : Model :=
  { composeDelayAnon axes goal X with
    goal := fun alg w => X.taskCAnon axes alg.1 w
    Solves := fun alg w => X.taskCAnon axes alg.1 w
    time := fun alg w => X.instanceTimeC axes alg.1 w
    timeBounded := fun alg w => ∃ h : alg.1.program.agents = w.team, ∃ t, X.TimeBoundC axes alg.1 w h t }

theorem composeDelayC_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    (composeDelayC axes goal X).admits = (composeDelay axes goal X).admits := rfl

theorem composeDelayC_bits (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    (composeDelayC axes goal X).bits = (composeDelay axes goal X).bits := rfl

theorem composeDelayAnonC_admits (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    (composeDelayAnonC axes goal X).admits = (composeDelayAnon axes goal X).admits := rfl

theorem composeDelayAnonC_bits (axes : GraphAgentAxes) (goal : GraphAgentGoal) (X : Parts) :
    (composeDelayAnonC axes goal X).bits = (composeDelayAnon axes goal X).bits := rfl

/-! ## Satisfiability and non-triviality, on trajectories (two nodes, agent `0` earlier) -/

/-- The earlier agent `0` walks from node `0` to the other agent's start `1` and stays there; agent `1`
never moves. -/
def walkAndStayPos : ℕ → Fin 2 → Fin 2 := fun t i => if i = 0 ∧ t = 0 then 0 else 1

/-- **Satisfiability**: the trajectory meets after every delay. -/
theorem walkAndStay_meetsFrom (d : ℕ) : MeetsFrom d walkAndStayPos :=
  ⟨d + 1, by omega, 0, 1, by decide, by simp [walkAndStayPos]⟩

/-- The earlier agent `0` walks to the dormant agent's start `1` at round `1` and leaves it at round
`2`; agent `1`, created at round `3`, never moves. -/
def dormantVisitPos : ℕ → Fin 2 → Fin 2 := fun t i => if i = 0 then (if t = 1 then 1 else 0) else 1

/-- **Non-triviality**: with delay `3`, the trajectory satisfies the old reading (a meeting with the
dormant agent at round `1`) and not the new one. -/
theorem dormantVisit_separates :
    (∃ t i j, i ≠ j ∧ dormantVisitPos t i = dormantVisitPos t j) ∧ ¬ MeetsFrom 3 dormantVisitPos := by
  refine ⟨⟨1, 0, 1, by decide, by decide⟩, ?_⟩
  rintro ⟨r, hr, i, j, hij, h⟩
  have hr1 : r ≠ 1 := by omega
  fin_cases i <;> fin_cases j <;> simp [dormantVisitPos, hr1] at h hij

end
end MobilityMatters.Assemble.GraphAgents.Compose
