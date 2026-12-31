module

public import MobilityMatters.Graphs.AgentsRound
public import MobilityMatters.Common.Faults

@[expose] public section

/-!
# Crashed agents that vanish (graph-agent finding GA-crash-vis, hub task #782)

Additive: no existing model, field or declaration changes.

**The finding** (audit #202 M1, #203 N3; engine finding GA-crash-vis, coordinator ruling of
19 Nov 2026). In the crash model of the engine (`Common/Faults.lean`, `CrashesAt`, `CrashData`,
used by `Assemble/GraphAgents/Assumptions/Model/Faults/Crash.meaning`) a crashed agent stays at
its node with its light and memory frozen, and the view of the graph-agent engine
(`Graphs/AgentsRound.agentSystem`, field `others`) keeps showing it to every co-located agent.

**The sources.** [Chand2023FaultTolerant] p.5: "once a robot crashes it immediately loses all
the information stored in itself, as if it was not present at all. Further, a crashed robot is
not visible or sensible to other robots"; its Thm 5.6 p.7: for every rooted initial
configuration of `k ≤ n` robots of which `f ≤ k` may crash at any time, dispersion in `O(k²)`
rounds with `O(log(k + Δ))` bits. [Pattanayak2021Tolerating] p.3: a crashed robot "stops
interaction ... giving the perception that it has now vanished"; its Thm 1.1 p.2: for every
rooted start, `f ≤ k` crashes, `O(min(m, kΔ)·f)` rounds with `O(log max(k, Δ))` bits.
[Banerjee2024UnorientedGrids] p.4 and [Banerjee2025OrientedGridsFT] p.5 read crashes the same
way; their rows are NOT STATED (#203), nothing is booked on them.

**What this file gives.**

* `Gone F tc t`: the agents of `F` crashed by round `t` (`tc i ≤ t`); the live agents of
  `Common.Live` are the scheduled ones minus these (`live_eq`).
* `hideCrashed gone s` and `vanishSystem G perceive gone`: the system `agentSystem G perceive`
  whose view does not show the agents of `gone` (moves unchanged). The view of round `t` in the
  sources is the one of `vanishSystem G perceive (Gone F tc t)`.
* A **separating execution** (`twoNodes`, `cfgHere`, `cfgThere`): agent `1` crashed at round
  `0`, at agent `0`'s node or at the other node. Agent `0`'s views differ in the engine
  (`engine_separates`) and are equal with vanishing agents (`vanish_same_view`).
* **The older reading recovered on its subcase**: when no agent at the node is crashed, the two
  views agree (`vanish_look_eq_of_no_gone`), in particular with no crash (`vanish_look_eq_empty`)
  and before every crash round (`vanish_look_eq_before`); the moves always agree.
* **The heartbeat reduction** (Lean-checked at the level of the view): under FSYNC, if the
  program flips a bit `hb` of the light in every activation, then an agent's bit is unchanged
  from round `t` to `t + 1` exactly when it has crashed by round `t` (`heartbeat_iff`, any crash
  data). So hiding the agents whose bit did not change gives exactly the view of the sources
  with the agents gone by round `t` (`heartbeat_hide_eq`), one round late: the agents that crash
  in round `t + 1` itself are still shown (`gone_succ`). The observer must have seen the agent in
  both rounds; that an algorithm of [Pattanayak2021Tolerating] or [Chand2023FaultTolerant]
  survives this lag is argued, not proved here.

**Affected builders.** `Graphs/AgentsRound.agentSystem` with `Common.CrashFaults` /
`Common.CrashData`, through `Assemble/GraphAgents/Assumptions/Model/Faults/Crash.meaning`; the
generated models `Survey/Dispersion/Models/Crash`, `CrashGrid`, `CrashGridOriented`. **No
source-side specialised builder** with vanishing robots exists (`Survey/Dispersion/IDDFSRun`
and `CrashRotorRun` are engine-side runs whose crashed agent stays visible, with a parity
heartbeat), so there is nothing to bridge. Nothing is wired into a generated model: that needs
coordinated generator scope.

| item | Lean | status |
|---|---|---|
| agents gone by round `t`, `Live` = scheduled minus gone | `Gone`, `live_eq`, `gone_mono`, `gone_succ` | PROVED |
| vanishing crashed agents | `hideCrashed`, `vanishSystem` | DEFINED |
| what the view shows | `vanish_look_others`, `shown_iff` | PROVED |
| separating execution | `engine_separates`, `vanish_same_view` | PROVED |
| older reading on its subcase | `vanish_look_eq_of_no_gone`, `vanish_look_eq_empty`, `vanish_look_eq_before`, `vanish_move` | PROVED |
| heartbeat detects the crashed agents one round late (FSYNC) | `heartbeat_iff`, `heartbeat_gone_eq`, `heartbeat_hide_eq` | PROVED |
| dispersion/crash rows `P21_0`, `C_1` | unchanged | STATED ONLY (transfer argued via the heartbeat) |
| dispersion/crash row `Spite_2` | unchanged (parity heartbeat, `IDDFSRun.probe_res`) | PROVED (declared deviation) |
| dispersion/crash lower rows (Kshemkalyani2019, Augustine2018) | unchanged; the engine's view is richer, so they are stronger | PROVED |
| crash-grid rows | none | NOT STATED (#203) |
-/

namespace MobilityMatters.Assemble.GraphAgents.CrashVisibility

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open Classical

noncomputable section

/-! ## The agents gone by a round -/

/-- The agents of `F` that have crashed by round `t`: in the sources they have vanished. -/
def Gone {ι : Type*} (F : Set ι) (tc : ι → ℕ) (t : ℕ) : Set ι :=
  {i | i ∈ F ∧ tc i ≤ t}

/-- Membership in `Gone F tc t` unfolds by definition: `i` is gone by round `t` exactly when `i ∈ F` and its crash round satisfies `tc i ≤ t`. -/
theorem mem_gone {ι : Type*} {F : Set ι} {tc : ι → ℕ} {t : ℕ} {i : ι} :
    i ∈ Gone F tc t ↔ i ∈ F ∧ tc i ≤ t := Iff.rfl

/-- The live agents of a round are the scheduled ones minus the agents gone by that round. -/
theorem live_eq {ι : Type*} {sys : Common.System ι} {S : Type*} {alg : Common.Algorithm sys S}
    (e : RelaxedExecution sys alg) (F : Set ι) (tc : ι → ℕ) (t : ℕ) :
    Live e F tc t = e.sched t \ Gone F tc t := rfl

/-- Gone agents stay gone. -/
theorem gone_mono {ι : Type*} (F : Set ι) (tc : ι → ℕ) {s t : ℕ} (h : s ≤ t) :
    Gone F tc s ⊆ Gone F tc t := fun _ hi => ⟨(mem_gone.1 hi).1, le_trans (mem_gone.1 hi).2 h⟩

/-- The agents gone by round `t + 1` are those gone by round `t` and those crashing at `t + 1`. -/
theorem gone_succ {ι : Type*} (F : Set ι) (tc : ι → ℕ) (t : ℕ) (i : ι) :
    i ∈ Gone F tc (t + 1) ↔ i ∈ Gone F tc t ∨ (i ∈ F ∧ tc i = t + 1) := by
  simp only [mem_gone]
  constructor
  · rintro ⟨hF, h⟩
    rcases Nat.lt_or_ge (tc i) (t + 1) with h' | h'
    · exact Or.inl ⟨hF, by omega⟩
    · exact Or.inr ⟨hF, by omega⟩
  · rintro (⟨hF, h⟩ | ⟨hF, h⟩)
    · exact ⟨hF, by omega⟩
    · exact ⟨hF, by omega⟩

/-- Nobody is gone when nobody crashes. -/
theorem gone_empty {ι : Type*} (tc : ι → ℕ) (t : ℕ) : Gone (∅ : Set ι) tc t = ∅ := by
  ext i
  simp [mem_gone]

/-- Nobody is gone before its crash round. -/
theorem not_gone_of_lt {ι : Type*} {F : Set ι} {tc : ι → ℕ} {t : ℕ} {i : ι} (h : t < tc i) :
    i ∉ Gone F tc t := by
  rw [mem_gone]
  omega

/-! ## Hiding the crashed agents -/

/-- The snapshot `s` with the agents of `gone` removed from the co-located agents. -/
def hideCrashed {ι Mem P W E : Type*} (gone : Set ι) (s : AgentSnap ι Mem P W E) :
    AgentSnap ι Mem P W E :=
  { s with others := fun a => if a ∈ gone then none else s.others a }

/-- Two snapshots with the same fields are equal. -/
theorem snap_ext {ι Mem P W E : Type*} {s t : AgentSnap ι Mem P W E} (h1 : s.entry = t.entry)
    (h2 : s.degree = t.degree) (h3 : s.arrival = t.arrival) (h4 : s.own = t.own)
    (h5 : s.others = t.others) (h6 : s.board = t.board) (h7 : s.extra = t.extra)
    (h8 : s.node = t.node) : s = t := by
  cases s; cases t
  simp only at h1 h2 h3 h4 h5 h6 h7 h8
  subst h1 h2 h3 h4 h5 h6 h7 h8
  rfl

/-- **The system with vanishing crashed agents**: `agentSystem G perceive`, where the view does
not show the agents of `gone`. -/
def vanishSystem {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
    (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (gone : Set ι) :
    Common.System ι :=
  { Pos := V
    Light := AgentMemory M (Fin D)
    Snap := AgentSnap ι (AgentMemory M (Fin D)) (Fin D) W E
    Act := AgentAct (Fin D)
    Adv := AgentEnv V W X
    look := fun env c i => hideCrashed gone ((agentSystem G perceive).look env c i)
    move := fun env c i a => (agentSystem G perceive).move env c i a }

section General

variable {V : Type*} {D : ℕ} {ι M W E X : Type*} (G : PortGraph V D)
  (perceive : X → (ι → V × AgentMemory M (Fin D)) → ι → E) (gone : Set ι)

/-- The engine's view of the co-located agents. -/
theorem engine_look_others (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i a : ι) :
    ((agentSystem G perceive).look env c i).others a =
      if a = i then none else if (c a).1 = (c i).1 then some (c a).2 else none := rfl

/-- The moves are the engine's. -/
theorem vanish_move (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i : ι)
    (a : AgentAct (Fin D)) :
    (vanishSystem G perceive gone).move env c i a = (agentSystem G perceive).move env c i a :=
  rfl

/-- **What the view shows**: the other agents at the node that are not gone. -/
theorem vanish_look_others (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i a : ι) :
    ((vanishSystem G perceive gone).look env c i).others a =
      if a = i then none else if (c a).1 = (c i).1 ∧ a ∉ gone then some (c a).2 else none := by
  show (if a ∈ gone then none else ((agentSystem G perceive).look env c i).others a) = _
  rw [engine_look_others]
  by_cases h1 : a = i <;> by_cases h2 : (c a).1 = (c i).1 <;> by_cases h3 : a ∈ gone <;>
    simp [h1, h2, h3]

/-- An agent is shown exactly when it is another agent, at the node, not gone. -/
theorem shown_iff (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i j : ι) :
    ((vanishSystem G perceive gone).look env c i).others j ≠ none ↔
      (j ≠ i ∧ j ∉ gone ∧ (c j).1 = (c i).1) := by
  rw [vanish_look_others]
  by_cases h1 : j = i <;> by_cases h2 : (c j).1 = (c i).1 <;> by_cases h3 : j ∈ gone <;>
    simp [h1, h2, h3]

/-- **The older reading on its subcase**: when no other agent at the node of `i` is gone, the
view is the engine's. -/
theorem vanish_look_eq_of_no_gone (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D))
    (i : ι) (h : ∀ a, a ≠ i → (c a).1 = (c i).1 → a ∉ gone) :
    (vanishSystem G perceive gone).look env c i = (agentSystem G perceive).look env c i := by
  apply snap_ext <;> try rfl
  funext a
  rw [vanish_look_others, engine_look_others]
  by_cases h1 : a = i
  · simp [h1]
  · by_cases h2 : (c a).1 = (c i).1
    · simp [h1, h2, h a h1 h2]
    · simp [h1, h2]

/-- With no crash, the view of every round is the engine's. -/
theorem vanish_look_eq_empty (tc : ι → ℕ) (t : ℕ) (env : AgentEnv V W X)
    (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    (vanishSystem G perceive (Gone ∅ tc t)).look env c i =
      (agentSystem G perceive).look env c i :=
  vanish_look_eq_of_no_gone G perceive _ env c i fun a _ _ => by
    rw [gone_empty]; simp

/-- Before every crash round, the view is the engine's. -/
theorem vanish_look_eq_before (F : Set ι) (tc : ι → ℕ) (t : ℕ) (ht : ∀ a, t < tc a)
    (env : AgentEnv V W X) (c : ι → V × AgentMemory M (Fin D)) (i : ι) :
    (vanishSystem G perceive (Gone F tc t)).look env c i =
      (agentSystem G perceive).look env c i :=
  vanish_look_eq_of_no_gone G perceive _ env c i fun a _ _ => not_gone_of_lt (ht a)

end General

/-! ## A separating execution -/

/-- Two nodes and no edges. -/
def twoNodes : PortGraph Bool 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ p => absurd p.2 (Nat.not_lt_zero _)
  rev := fun _ p => p
  rev_valid := fun _ p => absurd p.2 (Nat.not_lt_zero _)
  rev_spec := fun _ p => absurd p.2 (Nat.not_lt_zero _)

/-- The agents perceive nothing besides the port view. -/
def noExtra : Unit → (Fin 2 → Bool × AgentMemory Bool (Fin 0)) → Fin 2 → Unit :=
  fun _ _ _ => ()

/-- The environment: blank whiteboards. -/
def blankEnv : AgentEnv Bool Unit Unit := ⟨fun _ => (), ()⟩

/-- Agent `1` crashes at round `0`: it is gone from round `0` on. -/
def crashOne (t : ℕ) : Set (Fin 2) := Gone {1} (fun _ => 0) t

/-- Agent `0` at node `false`; the crashed agent `1` at the **same** node. -/
def cfgHere : Fin 2 → Bool × AgentMemory Bool (Fin 0) :=
  fun _ => (false, ⟨none, false⟩)

/-- Agent `0` at node `false`; the crashed agent `1` at the **other** node. -/
def cfgThere : Fin 2 → Bool × AgentMemory Bool (Fin 0) :=
  fun a => if a = 0 then (false, ⟨none, false⟩) else (true, ⟨none, false⟩)

/-- In the engine agent `0` sees the crashed agent `1`: the two views differ. -/
theorem engine_separates :
    (agentSystem twoNodes noExtra).look blankEnv cfgHere 0 ≠
      (agentSystem twoNodes noExtra).look blankEnv cfgThere 0 := by
  intro h
  have h1 := congrArg (fun s : AgentSnap (Fin 2) (AgentMemory Bool (Fin 0)) (Fin 0) Unit Unit =>
    s.others 1) h
  simp only [engine_look_others, cfgHere, cfgThere] at h1
  simp at h1

/-- With vanishing crashed agents, agent `0` has the same view in every round in both
configurations: a node holding a crashed agent is indistinguishable from an empty node. -/
theorem vanish_same_view (t : ℕ) :
    (vanishSystem twoNodes noExtra (crashOne t)).look blankEnv cfgHere 0 =
      (vanishSystem twoNodes noExtra (crashOne t)).look blankEnv cfgThere 0 := by
  apply snap_ext <;> try rfl
  funext a
  rw [vanish_look_others, vanish_look_others]
  have h1 : (1 : Fin 2) ∈ crashOne t := by
    simp [crashOne, mem_gone]
  fin_cases a
  · simp
  · simp [h1]

/-! ## The heartbeat reduction -/

section Heartbeat

variable {ι : Type*} {sys : Common.System ι} {S : Type*} {alg : Common.Algorithm sys S}

/-- **A heartbeat detects the crashed agents one round late.** Under FSYNC, if the program flips
the bit `hb` of the light in every activation, then the bit of an agent is unchanged from round
`t` to round `t + 1` exactly when the agent has crashed by round `t`. -/
theorem heartbeat_iff {e : RelaxedExecution sys alg} (d : CrashData e) (hb : sys.Light → Bool)
    (hsync : ∀ t, e.sched t = Set.univ)
    (hprog : ∀ (act : Set ι) (adv : sys.Adv) (c : Configuration sys S) (i : ι), i ∈ act →
      hb (step sys alg act adv c i).1.2 ≠ hb (c i).1.2)
    (t : ℕ) (a : ι) :
    hb (e.conf (t + 1) a).1.2 = hb (e.conf t a).1.2 ↔ a ∈ Gone d.crashed d.crashAt t := by
  rw [mem_gone]
  constructor
  · intro heq
    by_contra hng
    have hfol : e.FollowsStep t a := by
      by_cases hF : a ∈ d.crashed
      · exact d.follows_before hF (by by_contra hle; exact hng ⟨hF, by omega⟩)
      · exact d.correct t a hF
    have hfol' : e.conf (t + 1) a = step sys alg (e.sched t) (e.adv t) (e.conf t) a := hfol
    apply hprog (e.sched t) (e.adv t) (e.conf t) a (by rw [hsync]; trivial)
    rw [← hfol']
    exact heq
  · rintro ⟨hF, hle⟩
    rw [d.frozen_from hF hle]

/-- The agents whose heartbeat did not change are the agents gone by round `t`. -/
theorem heartbeat_gone_eq {e : RelaxedExecution sys alg} (d : CrashData e)
    (hb : sys.Light → Bool) (hsync : ∀ t, e.sched t = Set.univ)
    (hprog : ∀ (act : Set ι) (adv : sys.Adv) (c : Configuration sys S) (i : ι), i ∈ act →
      hb (step sys alg act adv c i).1.2 ≠ hb (c i).1.2)
    (t : ℕ) :
    {a | hb (e.conf (t + 1) a).1.2 = hb (e.conf t a).1.2} = Gone d.crashed d.crashAt t :=
  Set.ext fun a => heartbeat_iff d hb hsync hprog t a

/-- **The source view from the heartbeat**: hiding the agents whose heartbeat did not change
from round `t` to round `t + 1` hides exactly the agents gone by round `t`. -/
theorem heartbeat_hide_eq {Mem P W E : Type*} {e : RelaxedExecution sys alg} (d : CrashData e)
    (hb : sys.Light → Bool) (hsync : ∀ t, e.sched t = Set.univ)
    (hprog : ∀ (act : Set ι) (adv : sys.Adv) (c : Configuration sys S) (i : ι), i ∈ act →
      hb (step sys alg act adv c i).1.2 ≠ hb (c i).1.2)
    (t : ℕ) (s : AgentSnap ι Mem P W E) :
    hideCrashed {a | hb (e.conf (t + 1) a).1.2 = hb (e.conf t a).1.2} s =
      hideCrashed (Gone d.crashed d.crashAt t) s := by
  rw [heartbeat_gone_eq d hb hsync hprog t]

end Heartbeat

end

end MobilityMatters.Assemble.GraphAgents.CrashVisibility
