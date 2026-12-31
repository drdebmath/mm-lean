module

public import MobilityMatters.Survey.Dispersion.UniformRotorRun
public import MobilityMatters.Survey.Dispersion.Models.Global
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts

@[expose] public section

/-!
# A global-view dispersion program for `model_global` (hub task 1648, #362 F2)

Since hub task 362 the agents of `model_global` (`communication = global`) read **every other
agent's light, wherever it is** (`graphAgentSystemG true`), and the number of agents at their own
node (the `extra` of the view), but no longer which agents are co-located with them.  The handshake
rotor-router `UniformRotor.rotorProgram` reads the co-located agents, so it is not a program of the
global view.  This file gives a program `globalRotor` of the global view that **simulates the
rotor-router**, one agent per macro-step, in its register (`usesReg = true`, the record `GReg`):

* **node tags**: every agent keeps the tag `tagOf` of its node, the largest label among the agents
  at the node; two agents are co-located exactly when their tags agree (`tagOf_eq_iff`), so an
  agent reads its co-located agents off the global view (`Oview`);
* **pre-phase** (rounds `0 … 2k-1`): the agents probe in the order of their labels; a prober leaves
  by port `0` and comes back by the arrival port; the agents whose count drops while it is away
  were with it, and take its label into their tag;
* **macro-steps** (3 rounds each, the agents in turn by rank): the designated agent applies the
  rotor rule `UniformRotor.rule` to the co-located memories; if it leaves, the agents of the old
  node see their count drop and recompute their tag, the agents of the new node see their count
  rise and announce it, and the walker and they agree on the new tag (count `1`: an empty node).

`GRun` is the abstract run of the program on the global synchronous step (every agent active
every round, the view `gview`).  The proof that `globalRotor` solves every admitted instance of
`model_global` is in `UniformRotorGlobalSolver.lean` (`UniformRotorRows.solver_global`): the run sampled at the starts of
the macro-steps is a `RotorRun` (`GRun.toRotor`), so `RotorRun.disperses` applies.  It uses three
lemmas on `GRun`: the pre-phase (`GRun.prephase`), one macro-step (`GRun.macroStep`) and the
register bound (`GRun.reg_le`), each in its own file.

| Source | Lean | Status |
|---|---|---|
| global communication, [Kshemkalyani2022GlobalJ] §2 p. 4 | `globalRotor`, `GRun`, `gview` | definitions (the program and its global synchronous run) |
| the handshake rotor-router of `UniformRotor.lean` ([Kshemkalyani2025Almost] reading) | `Oview`, `tagOf_eq_iff` | the simulated co-located view; PROVED helper lemmas |
-/

namespace MobilityMatters.Survey.Dispersion.UniformRotorGlobal

open Classical
open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.UniformRotor

/-- The register of an agent: the clock of the protocol (`0 … 5k-1`), the tag of its node, its
count of the previous round, the return port of a probe, and two flags (moving, joined). -/
structure GReg where
  clock : ℕ
  tag : ℕ
  cnt : ℕ
  ret : ℕ
  mv : Bool
  joined : Bool

/-- Encode a register as one natural number by iterated `Nat.pair`, so that the register fits in the engine's single `ℕ` register slot. `GReg.dec` inverts it (`GReg.dec_enc`). -/
def GReg.enc (g : GReg) : ℕ :=
  Nat.pair g.clock (Nat.pair g.tag (Nat.pair g.cnt (Nat.pair g.ret
    (Nat.pair g.mv.toNat g.joined.toNat))))

/-- Decode a natural number into a `GReg` by reading the nested unpairs and turning the two flag components back into `Bool`s. It inverts `GReg.enc`. -/
def GReg.dec (x : ℕ) : GReg :=
  ⟨x.unpair.1, x.unpair.2.unpair.1, x.unpair.2.unpair.2.unpair.1,
    x.unpair.2.unpair.2.unpair.2.unpair.1,
    x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.1 != 0,
    x.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 != 0⟩

/-- Decoding an encoded register returns the register, so `GReg.enc` is injective and the packed register loses no information. -/
@[simp] theorem GReg.dec_enc (g : GReg) : GReg.dec g.enc = g := by
  cases g with
  | mk a b c d m j => cases m <;> cases j <;> simp [GReg.enc, GReg.dec]

/-- The initial register of every agent: clock `0`, tag `0`, previous count `0`, return port `0`, and both flags `false`. The initial state of `GRun` (`GRun.hlt0`) stores `GReg.init.enc`. -/
def GReg.init : GReg := ⟨0, 0, 0, 0, false, false⟩

abbrev GMem (D : ℕ) : Type := GraphAgentMem 5 D ℕ
abbrev GView (D : ℕ) : Type := GraphUniformView (GMem D) (Fin D) ℕ ℕ

def proj {D : ℕ} (m : GMem D) : Mem D := ⟨m.mem, m.label, ()⟩
def rg {D : ℕ} (m : GMem D) : GReg := GReg.dec m.reg
def gkey {D : ℕ} (m : GMem D) : ℕ := m.label.getD 0
def mkG {D : ℕ} (m : GMem D) (mem : AgentMemory (Fin 5) (Fin D)) (g : GReg) : GMem D :=
  ⟨mem, m.label, g.enc⟩

def vteam {D : ℕ} (v : GView D) : ℕ := Multiset.card v.others + 1
noncomputable def vrank {D : ℕ} (v : GView D) : ℕ :=
  Multiset.card (v.others.filter fun l => gkey l < gkey v.own)
noncomputable def mvKey {D : ℕ} (v : GView D) : ℕ :=
  ((v.others.filter fun l => (rg l).mv = true).map gkey).sup
def nextClock (k c : ℕ) : ℕ := if c + 1 < 5 * k then c + 1 else 2 * k
noncomputable def Oview {D : ℕ} (v : GView D) : Multiset (Mem D) :=
  (v.others.filter fun l => (rg l).tag = (rg v.own).tag).map proj
def isLeave {D : ℕ} : AgentAct (Fin D) → Bool
  | .leave _ => true
  | _ => false

/-- **The rule of the program**: the new memory (port register and role code of the rotor rule),
the new register and the action, from the global view (see the module docstring). -/
noncomputable def gcore (D : ℕ) (v : GView D) :
    AgentMemory (Fin 5) (Fin D) × GReg × AgentAct (Fin D) :=
  let g := rg v.own
  let k := vteam v
  let c := g.clock
  let base : GReg := { g with clock := nextClock k c, cnt := v.extra }
  if c < 2 * k then
    let g0 : GReg := if c = 0 then { base with tag := gkey v.own } else base
    if c % 2 = 0 then
      if vrank v = c / 2 then
        if h : 0 < v.degree ∧ 0 < D then
          (v.own.mem, { g0 with mv := true, ret := (v.arrival ⟨0, h.2⟩).val },
            .leave ⟨0, h.2⟩)
        else (v.own.mem, g0, .stay)
      else (v.own.mem, g0, .stay)
    else
      if vrank v = c / 2 then
        if g.mv then
          match toPort D g.ret with
          | some q => (v.own.mem, { g0 with mv := false }, .leave q)
          | none => (v.own.mem, { g0 with mv := false }, .stay)
        else (v.own.mem, g0, .stay)
      else if v.extra < g.cnt then
        (v.own.mem, { g0 with tag := max g.tag (mvKey v) }, .stay)
      else (v.own.mem, g0, .stay)
  else
    let m := (c - 2 * k) / 3
    let s := (c - 2 * k) % 3
    if vrank v = m then
      if s = 0 then
        ((rule D v.degree (proj v.own) (Oview v)).1.mem,
            { base with mv := isLeave (rule D v.degree (proj v.own) (Oview v)).2 },
          (rule D v.degree (proj v.own) (Oview v)).2)
      else if s = 1 then (v.own.mem, base, .stay)
      else
        if g.mv then
          (v.own.mem, { base with
              tag := if v.extra = 1 then gkey v.own
                else if ∃ l ∈ v.others, (rg l).joined = true then
                  max (((v.others.filter fun l => (rg l).joined = true).map
                    fun l => (rg l).tag).sup) (gkey v.own)
                else g.tag,
              mv := false }, .stay)
        else (v.own.mem, base, .stay)
    else
      if s = 1 then
        if v.extra < g.cnt then
          (v.own.mem, { base with
              tag := max (((v.others.filter fun l => (rg l).tag = g.tag ∧ (rg l).mv = false).map
                gkey).sup) (gkey v.own) }, .stay)
        else if g.cnt < v.extra then (v.own.mem, { base with joined := true }, .stay)
        else (v.own.mem, base, .stay)
      else if s = 2 then
        if g.joined then
          (v.own.mem, { base with tag := max g.tag (mvKey v), joined := false }, .stay)
        else (v.own.mem, base, .stay)
      else (v.own.mem, base, .stay)

noncomputable def gstep (D : ℕ) (v : GView D) : GMem D × AgentAct (Fin D) :=
  (mkG v.own (gcore D v).1 (gcore D v).2.1, (gcore D v).2.2)

theorem gstep_label (D : ℕ) (v : GView D) : (gstep D v).1.label = v.own.label := rfl

/-- **The uniform program of the global view.** -/
noncomputable def globalRotor : GraphUniformProgram where
  states := 1
  hstates := le_rfl
  dataStates := 5
  hdata := by norm_num
  usesReg := true
  init := 0
  initLight := fun _ => (⟨⟨none, 0⟩, none, GReg.init.enc⟩ : GMem _)
  compute := fun D s v => (s, gstep D v)
  output := fun _ => ⟨fun _ _ => noOutput⟩

/-- The view of the agent `i` in the global synchronous step: every other agent's light, and the
number of agents at its node. -/
noncomputable def gview {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) : GView D where
  entry := (lt i).mem.entry
  degree := G.degree (pos i)
  arrival := G.rev (pos i)
  own := lt i
  others := (Finset.univ.val.map fun a =>
    @ite _ (a = i) (Classical.propDecidable _) none (some (lt a))).filterMap id
  board := 0
  extra := (Finset.univ.filter fun a => pos a = pos i).card
  node := none

/-- **A run of the program on the global synchronous step** (every agent active every round), with
the facts of an admitted instance of `model_global` it needs. -/
structure GRun (n D k : ℕ) where
  G : PortGraph (Fin n) D
  pos : ℕ → Fin k → Fin n
  lt : ℕ → Fin k → GMem D
  hstep : ∀ t i,
    pos (t + 1) i = moveTo G (pos t i) (gstep D (gview G (pos t) (lt t) i)).2 ∧
    lt (t + 1) i = (gstep D (gview G (pos t) (lt t) i)).1
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  hlt0 : ∀ i, lt 0 i = ⟨⟨none, 0⟩, some (lab i), GReg.init.enc⟩
  hk : 1 ≤ k
  hkn : k ≤ n
  hdeg : ∀ v, k = 1 ∨ 0 < G.degree v
  hloop : ∀ v (q : Fin D), q.val < G.degree v → G.nbr v q ≠ v
  hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v

/-- The tag of the node of `i`: the largest label at it. -/
noncomputable def tagOf {n k : ℕ} (pos : Fin k → Fin n) (lab : Fin k → ℕ) (i : Fin k) : ℕ :=
  (Finset.univ.filter fun a => pos a = pos i).sup lab

namespace GRun
variable {n D k : ℕ} (R : GRun n D k)

noncomputable def rankOf (i : Fin k) : ℕ := (Finset.univ.filter fun a => R.lab a < R.lab i).card

/-- The state at the start of the macro-step `m`: clocks agree, no flag is up, and every tag is
the tag of the agent's node. -/
def Good (t m : ℕ) : Prop :=
  ∀ i, (rg (R.lt t i)).clock = 2 * k + 3 * m ∧ (rg (R.lt t i)).mv = false ∧
    (rg (R.lt t i)).joined = false ∧ (rg (R.lt t i)).tag = tagOf (R.pos t) R.lab i

theorem label_eq (t : ℕ) (i : Fin k) : (R.lt t i).label = some (R.lab i) := by
  induction t with
  | zero => rw [R.hlt0]
  | succ t ih => rw [(R.hstep t i).2, gstep_label]; exact ih

end GRun

theorem tagOf_eq_iff {n k : ℕ} {pos : Fin k → Fin n} {lab : Fin k → ℕ}
    (hlab : Function.Injective lab) (a i : Fin k) :
    tagOf pos lab a = tagOf pos lab i ↔ pos a = pos i := by
  constructor
  · intro h
    obtain ⟨b, hb, hb'⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun x => pos x = pos a) ⟨a, by simp⟩ lab
    obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_sup
      (Finset.univ.filter fun x => pos x = pos i) ⟨i, by simp⟩ lab
    unfold tagOf at h
    rw [hb', hc'] at h
    have := hlab h
    subst this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb hc
    rw [← hb, hc]
  · intro h
    unfold tagOf
    rw [h]

theorem mem_gview_others {n D k : ℕ} (G : PortGraph (Fin n) D) (pos : Fin k → Fin n)
    (lt : Fin k → GMem D) (i : Fin k) (l : GMem D) :
    l ∈ (gview G pos lt i).others ↔ ∃ a, a ≠ i ∧ lt a = l := by
  simp only [gview, Multiset.mem_filterMap, Multiset.mem_map, Finset.mem_val, Finset.mem_univ,
    true_and, id]
  constructor
  · rintro ⟨x, ⟨a, ha⟩, hx⟩
    subst ha
    by_cases h : a = i
    · simp [h] at hx
    · simp only [h, ↓reduceIte, Option.some.injEq] at hx
      exact ⟨a, h, hx⟩
  · rintro ⟨a, h, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, by simp [h]⟩

end MobilityMatters.Survey.Dispersion.UniformRotorGlobal
