module

public import MobilityMatters.Assemble.GraphAgents.MemoryFacts
public import MobilityMatters.Survey.Exploration.StopImpossibleParts
public import MobilityMatters.Common.FiniteControlCoverage
public import MobilityMatters.Formalization.BoundedKnowledge
public import MobilityMatters.Survey.Exploration.Models.KnownN

@[expose] public section

/-!
# Known-size exploration: the finite-control bridge

This file connects the generated `known-n` model to the common finite-control
coverage theorem.  The bound is pointwise in the actual instance: an algorithm
family may choose a different program for each announced bound, and the proof
uses only the program at the bound for the cycle under consideration.

The proof follows the engine's `uRun` on the oriented cycle.  The read-only
identifier is always `none`, so the internal state, entry port, and data form a
finite deterministic control.  Its displacement is determined by that control;
if the walk covers the cycle and stops, the finite-control theorem bounds the
cycle size by the number of controls.
-/

namespace MobilityMatters.Survey.Exploration.KnownMemoryBridge

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.Models
open MobilityMatters.Survey.Exploration.StopImpossible
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Goals
open MobilityMatters.Problems
open MobilityMatters.Schedule
open scoped Fin.CommRing

/-- The finite control seen on a lone agent's walk of a cycle: its internal state, its entry
port, its data and (6 Nov 2026) the number of its register, below `2 ^ B` -- the register of a
program whose register holds at most `B` bits on the cycle. -/
abbrev Control (p : GraphAgentProgram) (B : ℕ) :=
  Fin p.states × (Option (Fin 2) × Fin p.dataStates) × Fin (2 ^ B)

/-- A number, kept if it is below `2 ^ B` (it always is on the walk), `0` otherwise. -/
def clampReg (B n : ℕ) : Fin (2 ^ B) :=
  if h : n < 2 ^ B then ⟨n, h⟩ else ⟨0, Nat.two_pow_pos B⟩

/-- Forget the immutable anonymous label and encode the program's mutable memory. -/
def controlOf {p : GraphAgentProgram} (B : ℕ) (u : UState p) : Control p B :=
  (u.s, (u.l.mem.entry, u.l.mem.data), clampReg B (regCode p.usesReg u.l.reg))

/-- Reconstruct the light from its control, using the anonymous label. -/
def lightOf (p : GraphAgentProgram) (B : ℕ) (c : Control p B) : p.Mem 2 :=
  { mem := { entry := c.2.1.1, data := c.2.1.2 }, label := none,
    reg := regOf p.usesReg c.2.2 }

/-- The deterministic control update induced by `computeFixed`. -/
def nextControl (p : GraphAgentProgram) (B : ℕ) (c : Control p B) : Control p B :=
  let out := p.computeFixed 2 c.1 (uSnap p (lightOf p B c))
  (out.1, (out.2.1.mem.entry, out.2.1.mem.data), clampReg B (regCode p.usesReg out.2.1.reg))

/-- The displacement chosen by the same control update. -/
def controlDisplacement (p : GraphAgentProgram) (B : ℕ) (c : Control p B) : ℤ :=
  delta (p.computeFixed 2 c.1 (uSnap p (lightOf p B c))).2.2

/-!
The projection is faithful on reachable states.  The label is initialized to
`none` by the anonymous model and `computeFixed` keeps it read-only, and the register stays
below `2 ^ B` on the walk, so decoding the projected control recovers the actual input to the
next Compute phase.
-/

/-- The universal run never gains an identifier: it starts anonymous and every
round's fixed Compute phase preserves the label. -/
theorem uRun_label_none (p : GraphAgentProgram) (t : ℕ) :
    (uRun p t).l.label = none := by
  induction t with
  | zero => rfl
  | succ t ih =>
      exact ih

theorem lightOf_controlOf (p : GraphAgentProgram) (B : ℕ) (u : UState p)
    (hlabel : u.l.label = none) (hreg : regCode p.usesReg u.l.reg < 2 ^ B) :
    lightOf p B (controlOf B u) = u.l := by
  cases u with
  | mk s l d =>
    cases l with
    | mk mem label reg =>
      cases mem with
      | mk entry data =>
        simp only at hlabel hreg
        simp [controlOf, lightOf, clampReg, hreg, hlabel]

/-- The encoded control follows the deterministic update extracted from the
program, on every round of the universal run whose register is below `2 ^ B`. -/
theorem uRun_control_succ (p : GraphAgentProgram) (B t : ℕ)
    (hreg : regCode p.usesReg (uRun p t).l.reg < 2 ^ B) :
    controlOf B (uRun p (t + 1)) = nextControl p B (controlOf B (uRun p t)) := by
  change controlOf B (uStep p (uRun p t)) = nextControl p B (controlOf B (uRun p t))
  unfold nextControl
  rw [lightOf_controlOf p B (uRun p t) (uRun_label_none p t) hreg]
  rfl

/-- The displacement of the universal run is the action selected by its control. -/
theorem uRun_displacement_succ (p : GraphAgentProgram) (B t : ℕ)
    (hreg : regCode p.usesReg (uRun p t).l.reg < 2 ^ B) :
    (uRun p (t + 1)).d = (uRun p t).d +
      controlDisplacement p B (controlOf B (uRun p t)) := by
  change (uStep p (uRun p t)).d = _
  unfold controlDisplacement
  rw [lightOf_controlOf p B (uRun p t) (uRun_label_none p t) hreg]
  rfl

/-- A stopped, covering universal walk on `C_(m+3)` whose register stays below `2 ^ B`
requires at least `m+3` finite controls (state, entry port, carried data and register). -/
theorem finite_control_cycle_bound (p : GraphAgentProgram) (m B : ℕ)
    (hm : 1 ≤ m) (hreg : ∀ t, regCode p.usesReg (uRun p t).l.reg < 2 ^ B)
    (hwalk : ExploreStop
      (fun t => (((uRun p t).d : ℤ) : Fin (m + 3)))) :
    m + 3 ≤ Fintype.card (Control p B) := by
  let n := m + 3
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let ctl : ℕ → Control p B := fun t => controlOf B (uRun p t)
  let pos : ℕ → Fin n := fun t => (((uRun p t).d : ℤ) : Fin n)
  let disp : Control p B → Fin n := fun c => ((controlDisplacement p B c : ℤ) : Fin n)
  have hctl : ∀ t, ctl (t + 1) = nextControl p B (ctl t) := by
    intro t
    exact uRun_control_succ p B t (hreg t)
  have hpos : ∀ t, pos (t + 1) = pos t + disp (ctl t) := by
    intro t
    dsimp [pos, disp, ctl]
    rw [uRun_displacement_succ p B t (hreg t)]
    simp
  rcases hwalk with ⟨T, hcover, hhalt⟩
  have hstable : ∃ T, ∀ t, T ≤ t → pos t = pos T := by
    refine ⟨T, ?_⟩
    intro t ht
    exact hhalt t ht
  have hsurj : Function.Surjective pos := by
    intro v
    obtain ⟨t, _, ht⟩ := hcover v
    exact ⟨t, ht⟩
  have hcard := Common.FiniteControlCoverage.card_le_of_stopped_surjective
    (nextControl p B) disp ctl pos hctl hpos hstable hsurj
  simpa [n] using hcard

/-- The three choices for an entry port (none, zero, one) multiply the
internal and carried memory state counts by three, and the register by `2 ^ B`. -/
theorem finite_control_cycle_node_bound (p : GraphAgentProgram) (m B : ℕ)
    (hm : 1 ≤ m) (hreg : ∀ t, regCode p.usesReg (uRun p t).l.reg < 2 ^ B)
    (hwalk : ExploreStop (fun t => (((uRun p t).d : ℤ) : Fin (m + 3)))) :
    m + 3 ≤ 3 * p.states * p.dataStates * 2 ^ B := by
  have h := finite_control_cycle_bound p m B hm hreg hwalk
  simp only [Control, Fintype.card_prod, Fintype.card_fin, Fintype.card_option] at h
  linarith

/-! ## From the generated model to the universal walk -/

/-- A program admitted by the known-size axes is also admitted by the stop axes:
the two variants differ only in what the agent is told before starting. -/
def asStopAlgorithm (a : (Compose.compose axes_known_n familyGoal false parts_known_n).Algo) : model_stop.Algo :=
  ⟨a.1, a.2⟩

/-- Solving one cycle under the known-size axes gives the same execution goal
under the stop axes.  Knowledge is not used by the run, initial configuration,
or execution-admissibility predicates. -/
theorem solves_stop_of_solves_known
    (a : (Compose.compose axes_known_n familyGoal false parts_known_n).Algo) (m : ℕ)
    (hs : (Compose.compose axes_known_n familyGoal false parts_known_n).Solves a (cycInst m 1 le_rfl)) :
    model_stop.Solves (asStopAlgorithm a) (cycInst m 1 le_rfl) := by
  exact hs

/-- The `known-n` model is the assembled known-size model; this equation records
the exact generated model to which the pointwise bridge applies. -/
theorem model_known_n_eq_withBound :
    model_known_n = withBoundFixed (Compose.compose axes_known_n familyGoal true parts_known_n) := rfl

/-- On the actual generated `known-n` model, solving the admitted cycle of size
`m+3` requires at least `log₂(m+3)/3` bits.  The algorithm used at announced
bound `m+3` may be arbitrary; only that member of its bounded family is used. -/
theorem known_cycle_bits_lower_bound (f : model_known_n.Algo) (m : ℕ)
    (hm : 1 ≤ m)
    (hadmit : model_known_n.admits f (cycInst m 1 le_rfl, m + 3))
    (hsolve : model_known_n.Solves f (cycInst m 1 le_rfl, m + 3)) :
    Nat.log2 (m + 3) ≤ 3 * model_known_n.bits f (cycInst m 1 le_rfl, m + 3) := by
  let n := m + 3
  have hbaseadmit : (Compose.compose axes_known_n familyGoal false parts_known_n).admits (f.1 n)
      (cycInst m 1 le_rfl) := by
    change (withBoundFixed (Compose.compose axes_known_n familyGoal false parts_known_n)).admits f
      (cycInst m 1 le_rfl, n) at hadmit
    exact (withBoundFixed_admits (Compose.compose axes_known_n familyGoal false parts_known_n) f
      (cycInst m 1 le_rfl) n).mp hadmit |>.2
  have hagent : (f.1 n).1.program.agents = 1 := by
    change (cycInst m 1 le_rfl).team = (f.1 n).1.program.agents ∧ _ at hbaseadmit
    exact hbaseadmit.1.symm
  have hbase : (Compose.compose axes_known_n familyGoal false parts_known_n).Solves (f.1 n) (cycInst m 1 le_rfl) := by
    change (withBoundFixed (Compose.compose axes_known_n familyGoal false parts_known_n)).Solves f
      (cycInst m 1 le_rfl, n) at hsolve
    exact (withBoundFixed_solves (Compose.compose axes_known_n familyGoal false parts_known_n) f
      (cycInst m 1 le_rfl) n).mp hsolve
  have hstop : model_stop.Solves (asStopAlgorithm (f.1 n)) (cycInst m 1 le_rfl) :=
    solves_stop_of_solves_known (f.1 n) m hbase
  have hteam : (f.1 n).1.program.agents = 1 := hagent
  have hwalk : ExploreStop (fun t =>
      (((uRun (f.1 n).1.program t).d : ℤ) : Fin (m + 3))) :=
    solves_walk m (asStopAlgorithm (f.1 n)) hteam hstop
  -- the register (6 Nov 2026): bounded on the cycle, by `B` bits
  set p := (f.1 n).1.program with hp
  set B := parts_known_n.registerBits axes_known_n (cycInst m 1 le_rfl) p with hB
  have hbdd : parts_known_n.RegBoundedOn axes_known_n (cycInst m 1 le_rfl) p := hbase.2.1.2
  have hk : 0 < p.agents := by omega
  have hreg : ∀ t, regCode p.usesReg (uRun p t).l.reg < 2 ^ B := by
    intro t
    apply regCode_lt_of_regSize_le
    let e := (graphAgentExecution (cycInst m 1 le_rfl) p
      (parts_stop.initialConf (cycInst m 1 le_rfl) p hagent)).toRelaxed
    have hfair : parts_known_n.timing.predicate (parts_known_n.schedule e) := by
      change e.sched.Fair
      intro a t
      exact ⟨t, le_rfl, Set.mem_univ _⟩
    have hok : parts_known_n.execOk axes_known_n (cycInst m 1 le_rfl) hagent e := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · show ∃ F : Set (Fin p.agents), AtMostFaulty axes_known_n.crashes F ∧
          (∀ t i, i ∉ F → e.FollowsStep t i) ∧
            (∀ i ∈ F, i ∉ goodTeamOf (p := p) (w := cycInst m 1 le_rfl)) ∧
            (∀ t, ∀ i ∈ F, agentPosition e (t + 1) i = agentPosition e t i ∨
              (cycInst m 1 le_rfl).H.Adj (agentPosition e t i) (agentPosition e (t + 1) i))
        refine ⟨∅, AtMostFaulty.empty _, ?_, ?_, fun _ i hi => absurd hi (Set.notMem_empty i)⟩
        · intro t i _
          exact Execution.noFaults _ t i
        · intro i hi
          exact absurd hi (Set.notMem_empty i)
      · intro _ t v
        rfl
      · intro hstart
        exact absurd hstart (by decide)
      · intro hfam
        exact absurd hfam (by decide)
    have hmem : (uRun p t).l.reg ∈ parts_known_n.usedRegs axes_known_n (cycInst m 1 le_rfl) p := by
      refine ⟨hagent, e, t, ⟨0, hk⟩, hfair, rfl, hok, fun s _ => Execution.noFaults _ s _, ?_, ?_⟩
      · intro h
        exact absurd h.2 (by decide)
      · exact congrArg (fun l : p.Mem 2 => l.reg) (run_inv m p hagent t ⟨0, hk⟩).2.1
    exact parts_known_n.regBits_le_registerBits axes_known_n hbdd hmem
  have hcontrol := finite_control_cycle_bound p m B hm hreg hwalk
  have hcard : Fintype.card (Control p B) =
      3 * p.states * p.dataStates * 2 ^ B := by
    simp only [Control, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    ring
  have hstates : p.states ≤ 2 ^ Common.bits (S := Fin p.states) := by
    simpa using (Common.bits_le_iff (S := Fin p.states) _).mp le_rfl
  have hdata : p.dataStates ≤ 2 ^ Common.bits (S := Fin p.dataStates) := by
    simpa using (Common.bits_le_iff (S := Fin p.dataStates) _).mp le_rfl
  let b := Common.bits (S := Fin p.states) + Common.bits (S := Fin p.dataStates) + B
  have hsmall : 0 < b := by
    by_contra hb
    have hb0 : b = 0 := by omega
    have : m + 3 ≤ 3 := by
      rw [hcard] at hcontrol
      have hs0 : p.states = 1 := by
        have := (Common.bits_le_iff (S := Fin p.states) 0).mp
          (by dsimp [b] at hb0; omega : Common.bits (S := Fin p.states) ≤ 0)
        simp [Fintype.card_fin] at this
        have := p.hstates
        omega
      have hd0 : p.dataStates = 1 := by
        have := (Common.bits_le_iff (S := Fin p.dataStates) 0).mp
          (by dsimp [b] at hb0; omega : Common.bits (S := Fin p.dataStates) ≤ 0)
        simp [Fintype.card_fin] at this
        have := p.hdata
        omega
      have hB0 : B = 0 := by dsimp [b] at hb0; omega
      rw [hs0, hd0, hB0] at hcontrol
      simpa using hcontrol
    omega
  have hnum : m + 3 ≤ 3 * 2 ^ b := by
    rw [hcard] at hcontrol
    calc
      m + 3 ≤ 3 * (p.states * p.dataStates * 2 ^ B) := by
        nlinarith [hcontrol]
      _ ≤ 3 * (2 ^ Common.bits (S := Fin p.states) *
          2 ^ Common.bits (S := Fin p.dataStates) * 2 ^ B) := by
        exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ (Nat.mul_le_mul hstates hdata))
      _ = 3 * 2 ^ b := by simp [b, pow_add]
  have hpow : m + 3 ≤ 2 ^ (b + 2) := by
    calc
      m + 3 ≤ 3 * 2 ^ b := hnum
      _ ≤ 4 * 2 ^ b := by omega
      _ = 2 ^ (b + 2) := by simp [pow_add, Nat.mul_comm]
  have hltpow : m + 3 < 2 ^ (b + 3) := by
    have hp : 0 < 2 ^ (b + 2) := Nat.pow_pos (by omega)
    rw [pow_succ]
    omega
  have hlog : Nat.log2 (m + 3) ≤ b + 2 := by
    rw [Nat.log2_eq_log_two]
    have := Nat.log_lt_of_lt_pow (by omega : m + 3 ≠ 0) hltpow
    omega
  have hbits : model_known_n.bits f (cycInst m 1 le_rfl, m + 3) = b := by
    change (Compose.compose axes_known_n familyGoal false parts_known_n).bits (f.1 n) (cycInst m 1 le_rfl) = b
    rfl
  rw [hbits]
  omega

/-- At a fixed announced bound, a family solving every admitted instance at that
bound solves the admitted cycle of exactly that size and pays its memory bound.
This is a scoped endpoint in the generated model, not an exact source-halting
bridge. -/
theorem known_n_fixed_bound_cycle (N : ℕ) (hN : 4 ≤ N)
    (f : model_known_n.Algo)
    (hsolve : ∀ i, model_known_n.admits f (i, N) →
      model_known_n.Solves f (i, N)) :
    ∃ m : ℕ, 1 ≤ m ∧ m + 3 = N ∧
      model_known_n.admits f (cycInst m 1 le_rfl, N) ∧
      model_known_n.Solves f (cycInst m 1 le_rfl, N) ∧
      Nat.log2 N ≤ 3 * model_known_n.bits f (cycInst m 1 le_rfl, N) := by
  let m := N - 3
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmn : m + 3 = N := by dsimp [m]; omega
  let k := (f.1 N).1.program.agents
  have hk : 1 ≤ k := (f.1 N).1.program.hagents
  have hinst : parts_known_n.instanceOk axes_known_n (cycInst m k hk) := by
    exact (cycInst_ok m k hk)
  have hadmitk : model_known_n.admits f (cycInst m k hk, N) := by
    change (withBoundFixed (Compose.compose axes_known_n familyGoal false parts_known_n)).admits f
      (cycInst m k hk, N)
    refine ⟨by change m + 3 ≤ N; exact hmn.le, ?_⟩
    change (cycInst m k hk).team = (f.1 N).1.program.agents ∧ _
    exact ⟨rfl, hinst⟩
  have hs := hsolve (cycInst m k hk) hadmitk
  change (withBoundFixed (Compose.compose axes_known_n familyGoal false parts_known_n)).Solves f
    (cycInst m k hk, N) at hs
  have hsbase := (withBoundFixed_solves (Compose.compose axes_known_n familyGoal false parts_known_n) f
    (cycInst m k hk) N).mp hs
  change parts_known_n.graphTask axes_known_n (f.1 N).1 (cycInst m k hk) _ at hsbase
  rcases hsbase with ⟨hprog, -, hexplore, -, -⟩
  have hkone : k = 1 := by
    calc
      k = (f.1 N).1.program.agents := rfl
      _ = (cycInst m k hk).team := hprog
      _ = 1 := hexplore (by rfl)
  have hadmit : model_known_n.admits f (cycInst m 1 le_rfl, N) := by
    change (withBoundFixed (Compose.compose axes_known_n familyGoal false parts_known_n)).admits f
      (cycInst m 1 le_rfl, N)
    refine ⟨by change m + 3 ≤ N; exact hmn.le, ?_⟩
    change (cycInst m 1 le_rfl).team = (f.1 N).1.program.agents ∧ _
    exact ⟨hkone.symm, by
      exact (cycInst_ok m 1 le_rfl)⟩
  have hsolved := hsolve (cycInst m 1 le_rfl) hadmit
  have hbits := known_cycle_bits_lower_bound f m hm
    (by simpa [hmn] using hadmit) (by simpa [hmn] using hsolved)
  exact ⟨m, hm, hmn, hadmit, hsolved, by simpa [hmn] using hbits⟩

/-- Every universally solving bounded family has an admitted cycle witness above
any threshold; on that actual instance its mutable memory pays for `log₂ size`. -/
theorem known_n_admitted_cycle_witness (f : model_known_n.Algo)
    (hsolve : ∀ w, model_known_n.admits f w → model_known_n.Solves f w) (N : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ N ≤ m + 3 ∧
      model_known_n.admits f (cycInst m 1 le_rfl, m + 3) ∧
      Nat.log2 (m + 3) ≤ 3 * model_known_n.bits f (cycInst m 1 le_rfl, m + 3) := by
  let n := max N 4
  have hn : 4 ≤ n := le_max_right _ _
  obtain ⟨m, hm, hmn, hadmit, _, hbits⟩ :=
    known_n_fixed_bound_cycle n hn f (fun i hi => hsolve (i, n) hi)
  have hsize : N ≤ m + 3 := by
    rw [hmn]
    exact le_max_left _ _
  exact ⟨m, hm, hsize, by simpa [hmn] using hadmit,
    by simpa [hmn] using hbits⟩

/-- The survey's worst-case memory lower bound, with admitted cycle witnesses
provided by `known_n_admitted_cycle_witness`. -/
theorem known_n_needsOmega_bits :
    NeedsOmega model_known_n (fun f w => model_known_n.bits f w)
      (fun w => Nat.log2 (model_known_n.size w)) := by
  intro f hsolve
  refine ⟨3, by omega, ?_⟩
  intro N
  obtain ⟨m, _, hsize, hadm, hbits⟩ := known_n_admitted_cycle_witness f hsolve N
  exact ⟨(cycInst m 1 le_rfl, m + 3), hadm, hsize, Nat.le_add_right_of_le hbits⟩

end MobilityMatters.Survey.Exploration.KnownMemoryBridge
