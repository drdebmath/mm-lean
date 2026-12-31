module

public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Assemble.GraphAgents.Compose

@[expose] public section

/-!
# The entry port as an input of the engine (hub task #357, F-a)

On the graph-agents engine the **entry port** of an agent (the port through which it entered its
current node) is a field of its light, `mem.entry`, and the program writes it: *Compute* returns the
whole new light (`GraphAgentProgram.compute`; `computeFixed` resets only the label), and the memory
of a program is charged for the `(state, data, entry)` triples its agents take (`Parts.usedMemory`,
`Parts.instanceBits` of `Compose.lean`).  In [Disser2019Pebbles] (§2.2.1 p.6) a finite automaton
reads the entry port as an **input** (`δ : Σ × ℕ × ℕ → …`): it is given by the engine and is not
part of the automaton's memory.

This file gives that reading as an **opt-in** layer, without changing `Core.lean` or `Compose.lean`
(every existing model is unchanged; coordinator ruling of 6 Dec 2026 on the Step-1 contract):

* `engineEntry v a`: the entry port the engine gives after the action `a` taken on the view `v`:
  the arrival port `v.arrival q` after leaving by `q`, the old entry otherwise;
* `GraphAgentProgram.EntryByEngine`: the program does not store anything in `entry`: the light it
  returns always carries `engineEntry` of its view and its action (the same for uniform programs,
  `GraphUniformProgram.EntryByEngine`, which the team builder transfers to the program a team
  runs, `GraphUniformProgram.runProgram_entryByEngine`);
* `GraphAgentProgram.entry_step_of_entryByEngine`: along a run, such an agent's `entry` is the
  engine's: after a round it either left by a port `q` and holds the port `G.rev v q` it entered by,
  or it stayed and keeps its entry;
* `withEngineEntry`: every program has an entry-by-engine version (so the predicate is not vacuous);
* `Parts.usedMemoryNoEntry`, `Parts.instanceBitsNoEntry`: the memory without the entry port;
* `Parts.readingsEntryFree`, `composeUEntryFree`, `composeTEntryFree`: the readings and the team
  builders of the entry-free reading (admissible: the old guard **and** `EntryByEngine`; bits:
  without the entry port).  Dropping the predicate and the bits gives back `Parts.readings`
  (`Parts.readingsEntryFree_drop`, by `rfl`); every other reading is the old one.

The generator routes a variant through `composeTEntryFree` only when its sources grant the entry
port as an input (collaborative-exploration `anonymous_small_team`; coordinator step 2b).

**Remaining deviation (D3, to note for R8).**  The co-located agents still see each other's whole
light, the entry port included, whereas [Disser2019Pebbles] §2.2.3 p.7 shows them the states only.
This gives the agents more information, so it is harmless for upper bounds and must be noted for
lower bounds.

Status: engine definitions; every lemma PROVED.  Naming: `entry`, as the collision-free E3 field of
tasks #186/#187 (engine state, never written by the algorithm).
-/

namespace MobilityMatters.Assemble.GraphAgents

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound

/-! ## The entry port the engine gives -/

/-- The **entry port the engine gives** after the action `a` on the view `v`: the port by which
the agent enters the neighbour when it leaves by `q` (`v.arrival q`), and the port it entered by
before when it stays or terminates. -/
def engineEntry {ι Mem W E : Type*} {D : ℕ} (v : AgentSnap ι Mem (Fin D) W E) :
    AgentAct (Fin D) → Option (Fin D)
  | .leave q => some (v.arrival q)
  | .stay => v.entry
  | .terminate => v.entry

/-- The entry port the engine gives, on an index-free view. -/
def uniformEngineEntry {Mem W E : Type} {D : ℕ} (v : GraphUniformView Mem (Fin D) W E) :
    AgentAct (Fin D) → Option (Fin D)
  | .leave q => some (v.arrival q)
  | .stay => v.entry
  | .terminate => v.entry

@[simp] theorem uniformEngineEntry_collapseView {k : ℕ} {Mem W E : Type} {D : ℕ}
    (v : AgentSnap (Fin k) Mem (Fin D) W E) (a : AgentAct (Fin D)) :
    uniformEngineEntry (collapseView v) a = engineEntry v a := by
  cases a <;> rfl

/-- **The entry port is the engine's** ([Disser2019Pebbles] §2.2.1 p.6): the light the program
returns carries, as its entry port, the one the engine gives; the program stores nothing there. -/
def GraphAgentProgram.EntryByEngine (p : GraphAgentProgram) : Prop :=
  ∀ (D : ℕ) (s : Fin p.states) (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ),
    (p.compute D s v).2.1.mem.entry = engineEntry v (p.compute D s v).2.2

/-- The same for an index-free program. -/
def GraphUniformProgram.EntryByEngine (u : GraphUniformProgram) : Prop :=
  ∀ (D : ℕ) (s : Fin u.states) (v : GraphUniformView (u.Mem D) (Fin D) ℕ ℕ),
    (u.compute D s v).2.1.mem.entry = uniformEngineEntry v (u.compute D s v).2.2

/-- The engine's normalisation of the label keeps the entry port the engine gives. -/
theorem GraphAgentProgram.computeFixed_entry_of_entryByEngine (p : GraphAgentProgram)
    (hp : p.EntryByEngine) (D : ℕ) (s : Fin p.states)
    (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) :
    (p.computeFixed D s v).2.1.mem.entry = engineEntry v (p.computeFixed D s v).2.2 :=
  hp D s v

/-- **The team builder keeps the entry port the engine's.** -/
theorem GraphUniformProgram.runProgram_entryByEngine (u : GraphUniformProgram)
    (hu : u.EntryByEngine) (k : ℕ) : (u.runProgram k).EntryByEngine := by
  intro D s v
  exact (hu D s (collapseView v)).trans (uniformEngineEntry_collapseView v _)

/-- **The entry port along a run.**  An agent of an entry-by-engine program that follows the
algorithm in round `t` either left by a port `q`, and then stands at `G.nbr v q` holding the port
`G.rev v q` by which it entered, or it stands where it stood and keeps its entry port, or it
tried to leave by a port `q ≥ degree v` (no such edge: engine finding of task #2389), stands where
it stood and holds `q`, the engine's arrival port at an invalid port. -/
theorem GraphAgentProgram.entry_step_of_entryByEngine {w : GraphAgentInstance}
    {p : GraphAgentProgram} (hp : p.EntryByEngine)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) {t : ℕ}
    {i : Fin p.agents} (hstep : e.FollowsStep t i) :
    (∃ q : Fin w.D, (e.conf (t + 1) i).1.1 = w.G.nbr (e.conf t i).1.1 q ∧
        (e.conf (t + 1) i).1.2.mem.entry = some (w.G.rev (e.conf t i).1.1 q)) ∨
      ((e.conf (t + 1) i).1.1 = (e.conf t i).1.1 ∧
        (e.conf (t + 1) i).1.2.mem.entry = (e.conf t i).1.2.mem.entry) ∨
      ((e.conf (t + 1) i).1.1 = (e.conf t i).1.1 ∧
        ∃ q : Fin w.D, ¬ q.val < w.G.degree (e.conf t i).1.1 ∧
          (e.conf (t + 1) i).1.2.mem.entry = some q) := by
  have hs : e.conf (t + 1) i = _ := hstep
  rw [hs]
  by_cases hi : i ∈ e.sched t
  · rw [Common.step_active_position _ _ _ _ _ hi, Common.step_active_light _ _ _ _ _ hi]
    have hE := hp w.D (e.conf t i).2
      ((graphAgentSystem w p).look (e.adv t) (fun j => (e.conf t j).1) i)
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
    revert hE
    generalize p.compute w.D (e.conf t i).2
      ((graphAgentSystem w p).look (e.adv t) (fun j => (e.conf t j).1) i) = A
    obtain ⟨s', l', a'⟩ := A
    intro hE
    cases a' with
    | stay => exact Or.inr (Or.inl ⟨rfl, hE⟩)
    | leave q =>
      have hm : (graphAgentSystem w p).move (e.adv t) (fun j => (e.conf t j).1) i (.leave q)
          = if q.val < w.G.degree (e.conf t i).1.1 then w.G.nbr (e.conf t i).1.1 q
            else (e.conf t i).1.1 := rfl
      have ha : ((graphAgentSystem w p).look (e.adv t) (fun j => (e.conf t j).1) i).arrival q
          = if q.val < w.G.degree (e.conf t i).1.1 then w.G.rev (e.conf t i).1.1 q else q := rfl
      by_cases hq : q.val < w.G.degree (e.conf t i).1.1
      · refine Or.inl ⟨q, ?_, ?_⟩
        · show (graphAgentSystem w p).move (e.adv t) (fun j => (e.conf t j).1) i (.leave q) = _
          rw [hm]; exact if_pos hq
        · rw [hE]; show some (((graphAgentSystem w p).look _ _ i).arrival q) = _
          rw [ha]; split <;> first | rfl | (exfalso; omega)
      · refine Or.inr (Or.inr ⟨?_, q, hq, ?_⟩)
        · show (graphAgentSystem w p).move (e.adv t) (fun j => (e.conf t j).1) i (.leave q) = _
          rw [hm]; exact if_neg hq
        · rw [hE]; show some (((graphAgentSystem w p).look _ _ i).arrival q) = _
          rw [ha]; split <;> first | rfl | (exfalso; omega)
    | terminate => exact Or.inr (Or.inl ⟨rfl, hE⟩)
  · rw [Common.step_inactive _ _ _ _ _ hi]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-! ## Every program has an entry-by-engine version -/

/-- The program with its entry port replaced by the engine's. -/
def GraphAgentProgram.withEngineEntry (p : GraphAgentProgram) : GraphAgentProgram :=
  { p with
    compute := fun D s v =>
      let o := p.compute D s v
      (o.1, { o.2.1 with mem := { o.2.1.mem with entry := engineEntry v o.2.2 } }, o.2.2) }

/-- For every program `p`, `p.withEngineEntry` is entry-by-engine: the light it returns carries `engineEntry` of its view and action, by `rfl`. So the predicate `EntryByEngine` is not vacuous. -/
theorem GraphAgentProgram.withEngineEntry_entryByEngine (p : GraphAgentProgram) :
    p.withEngineEntry.EntryByEngine := fun _ _ _ => rfl

/-- The index-free program with its entry port replaced by the engine's (its output unchanged). -/
def GraphUniformProgram.withEngineEntry (u : GraphUniformProgram) : GraphUniformProgram :=
  { u with
    compute := fun D s v =>
      let o := u.compute D s v
      (o.1, { o.2.1 with mem := { o.2.1.mem with entry := uniformEngineEntry v o.2.2 } }, o.2.2) }

/-- For every index-free program `u`, `u.withEngineEntry` is entry-by-engine (`GraphUniformProgram.EntryByEngine`), by `rfl`. -/
theorem GraphUniformProgram.withEngineEntry_entryByEngine (u : GraphUniformProgram) :
    u.withEngineEntry.EntryByEngine := fun _ _ _ => rfl

/-! ## The entry-free readings and builders -/

namespace Compose

noncomputable section

variable (X : Parts) (axes : GraphAgentAxes)

/-- The (state, data) pairs the agents take: `Parts.usedMemory` without the entry port. -/
def Parts.usedMemoryNoEntry (w : GraphAgentInstance) (p : GraphAgentProgram) :
    Finset (Fin p.states × Fin p.dataStates) := by
  classical
  exact (X.usedMemory axes w p).image fun x => (x.1, x.2.1)

/-- The memory in bits without the entry port: `Parts.instanceBits` with `usedMemoryNoEntry`. -/
def Parts.instanceBitsNoEntry (w : GraphAgentInstance) (p : GraphAgentProgram) : ℕ :=
  X.knowledge.control (programBits p) (X.usedMemoryNoEntry axes w p).card + X.registerBits axes w p

/-- The entry-free set of (state, data) pairs has at most as many elements as the set of (state, data, entry) triples `Parts.usedMemory`, since it is its image under dropping the entry port. -/
theorem Parts.usedMemoryNoEntry_card_le (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (X.usedMemoryNoEntry axes w p).card ≤ (X.usedMemory axes w p).card := by
  unfold Parts.usedMemoryNoEntry
  exact Finset.card_image_le

/-- With a control charge monotone in the number of memory contents, the entry-free memory is at
most the old one. -/
theorem Parts.instanceBitsNoEntry_le (w : GraphAgentInstance) (p : GraphAgentProgram)
    (hmono : Monotone (X.knowledge.control (programBits p))) :
    X.instanceBitsNoEntry axes w p ≤ X.instanceBits axes w p := by
  unfold Parts.instanceBitsNoEntry Parts.instanceBits
  have := hmono (X.usedMemoryNoEntry_card_le axes w p)
  omega

/-- The **entry-free readings**: the readings of the parts, where a program must take its entry
port from the engine (`EntryByEngine`) and is not charged for it. -/
def Parts.readingsEntryFree (goal : GraphAgentGoal) (epochs : Bool) : Readings :=
  { X.readings axes goal epochs with
    admissible := fun p => (X.readings axes goal epochs).admissible p ∧ p.EntryByEngine
    bits := fun w p => X.instanceBitsNoEntry axes w p }

/-- **Dropping the predicate and the entry-free bits gives back the current readings.** -/
theorem Parts.readingsEntryFree_drop (goal : GraphAgentGoal) (epochs : Bool) :
    { X.readingsEntryFree axes goal epochs with
      admissible := (X.readings axes goal epochs).admissible
      bits := (X.readings axes goal epochs).bits } = X.readings axes goal epochs := rfl

/-- A program is admissible for the entry-free readings iff it is admissible for `Parts.readings` and is entry-by-engine (`Iff.rfl`). -/
theorem Parts.readingsEntryFree_admissible (goal : GraphAgentGoal) (epochs : Bool)
    (p : GraphAgentProgram) :
    (X.readingsEntryFree axes goal epochs).admissible p ↔
      (X.readings axes goal epochs).admissible p ∧ p.EntryByEngine := Iff.rfl

/-- The entry-free readings charge `Parts.instanceBitsNoEntry` on instance `w` and program `p`, the memory without the entry port (`rfl`). -/
theorem Parts.readingsEntryFree_bits (goal : GraphAgentGoal) (epochs : Bool)
    (w : GraphAgentInstance) (p : GraphAgentProgram) :
    (X.readingsEntryFree axes goal epochs).bits w p = X.instanceBitsNoEntry axes w p := rfl

/-- The entry-free readings agree with `Parts.readings` on `instanceOk`, `task`, `time` and `timeBounded`: only the admissibility and the bits change (`rfl`). -/
theorem Parts.readingsEntryFree_rest (goal : GraphAgentGoal) (epochs : Bool) :
    (X.readingsEntryFree axes goal epochs).instanceOk = (X.readings axes goal epochs).instanceOk ∧
      (X.readingsEntryFree axes goal epochs).task = (X.readings axes goal epochs).task ∧
      (X.readingsEntryFree axes goal epochs).time = (X.readings axes goal epochs).time ∧
      (X.readingsEntryFree axes goal epochs).timeBounded =
        (X.readings axes goal epochs).timeBounded :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A uniform program is admissible for the entry-free reading: the old guard and the entry port
from the engine. -/
def Parts.uniformAdmissibleEntryFree (u : GraphUniformProgram) : Prop :=
  X.uniformAdmissible u ∧ u.EntryByEngine

/-- The **composed entry-free model with the team in the instance** (`composeU` of the entry-free
readings). -/
def composeUEntryFree (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    MobilityMatters.Formalization.Model :=
  modelOfU axes goal (X.readingsEntryFree axes goal epochs) X.uniformAdmissibleEntryFree
    (fun u k hu => ⟨runProgram_silent u hu.1 k, u.runProgram_entryByEngine hu.2 k⟩)

/-- The **composed entry-free model of the team builder** (`composeT` of the entry-free
readings). -/
def composeTEntryFree (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool) (X : Parts) :
    MobilityMatters.Formalization.Model :=
  cond X.knowledge.knowsBound
    { MobilityMatters.Formalization.withBoundFixed (composeUEntryFree axes goal epochs X) with
      teamAt := fun _ w => w.1.team
      coloursAt := fun a w => (composeUEntryFree axes goal epochs X).coloursAt (a.1 w.2) w.1 }
    (composeUEntryFree axes goal epochs X)

/-- In `composeUEntryFree` the team of an algorithm `u` on a world `w` is the model's team of `w`, independent of `u` (`rfl`). -/
theorem composeUEntryFree_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : (composeUEntryFree axes goal epochs X).Algo)
    (w : (composeUEntryFree axes goal epochs X).World) :
    (composeUEntryFree axes goal epochs X).teamAt u w =
      (composeUEntryFree axes goal epochs X).team w := rfl

/-- In `composeTEntryFree` the team of an algorithm `u` on a world `w` is the model's team of `w`; proved by cases on whether the knowledge axis knows the bound, in both branches by `rfl`. -/
theorem composeTEntryFree_teamAt (axes : GraphAgentAxes) (goal : GraphAgentGoal) (epochs : Bool)
    (X : Parts) (u : (composeTEntryFree axes goal epochs X).Algo)
    (w : (composeTEntryFree axes goal epochs X).World) :
    (composeTEntryFree axes goal epochs X).teamAt u w =
      (composeTEntryFree axes goal epochs X).team w := by
  revert u w
  let P : MobilityMatters.Formalization.Model → Prop := fun M => ∀ u w, M.teamAt u w = M.team w
  change P (composeTEntryFree axes goal epochs X)
  unfold composeTEntryFree
  generalize X.knowledge.knowsBound = b
  cases b <;> dsimp only [P, cond] <;> intros <;> rfl

/-- The entry-free model carries the assumptions of the variant, as `composeU`. -/
theorem composeUEntryFree_assumptions (axes : GraphAgentAxes) (goal : GraphAgentGoal)
    (epochs : Bool) (X : Parts) :
    (composeUEntryFree axes goal epochs X).assumptions = (composeU axes goal epochs X).assumptions :=
  rfl

end

end Compose

end MobilityMatters.Assemble.GraphAgents
