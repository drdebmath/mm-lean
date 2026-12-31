module

public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel

@[expose] public section

/-!
# The degree reading of the graph-agent engine: the true maximum degree, programs not told `D`

Hub task #140 (Step-1 contract of 4 Dec 2026, approved by the coordinator ruling of 6 Dec 2026).
The file is **additive**: no engine file (`Core.lean`, `Compose.lean`, `Knowledge/*`) is edited.

**The defect** (confirmed at the contract's HEAD): `Compose.modelOf` sets `degree w := w.D`, the
adversarial *bound* on the degrees, and the programs (`GraphAgentProgram.initLight`, `compute`) are
indexed by `D` and run at `w.D`; so (i) a row that reads `Δ` reads the bound `D`, and (ii) a program
may branch on `D`, i.e. it is told a degree bound under every knowledge value.

**(A) Degree reading.** `withTrueDegree M deg` forwards every field of `Model` explicitly (each
with a `@[simp]` `rfl` lemma) except `degree := deg`.  `trueDegreeModel axes goal R` is
`withTrueDegree (modelOf axes goal R.blind) trueDelta`, with `trueDelta` the shared definition of
#141.  **Transfer direction**: `trueDelta w ≤ w.D` (`withTrueDegree_degree_le`), so for a monotone
`f` a *lower* bound stated in `D` transfers to `Δ` (`f D ≤ cost` gives `f Δ ≤ cost`), and an upper
bound stated in `Δ` gives one in `D`; an *upper* bound stated in `D` does **not** transfer to `Δ`.

**(B) Programs are not told `D`.** `liftLight h` and `liftAct h` embed the ports `Fin D → Fin D'`
(`Fin.castLE`).  `SnapRel h snap snap'` relates a view at bound `D` to a view at bound `D' ≥ D`:
the same degree (at most `D`), entry, own and co-located lights, board, count and node label, up to
the port embedding, and the same arrival ports **on the valid ports** (the engine's arrival on
invalid ports is junk; contract deviation: a relation instead of a function `liftSnap`).
`GraphAgentProgram.DegreeBlind p`: the initial light at `D'` is the lift of the one at `D`, and on
related views the program computes the same state and the lifted light and action.
`GraphAgentAlgorithm.DegreeBlind` adds the same naturality for the output channel.
`Readings.blind R` admits the blind programs of `R` only.  A program that stays, and a program that
returns through its entry port, are blind; a program that branches on `D` is not.

**(C) The meaning of "not told `D`".** `shrink w` is `w` re-indexed to the bound `D₀ := trueDelta w`
(contract deviation: not `max (trueDelta w) 1`, since `w.D` may be `0`; an invalid port is sent to
port `0`, which exists as soon as the port does): `nbr` copied through `Fin.castLE`, `rev` copied on
the valid ports.  Its well-formedness (`shrink_compat`, the `compat` field) shows that the invalid
ports create no edge (`shrink_adj_iff`).  For a blind program, one round on `w` from a lifted
configuration is the lift of one round on `shrink w` (`step_lift`); every relaxed run of `shrink w`
lifts to a run of `w` agent by agent (`run_lift`), and every fault-free run of `w` from a lifted
start is such a lift (`relaxed_lift`).  Hence every reading that is a predicate of the positions,
states, registers, labels, data, entry ports (as numbers), outputs, schedule and adversary of the
fault-free runs agrees on `w` and `shrink w` (`task_shrink_iff`, `exists_shrink_iff`).

## Status table (contract item → Lean name → status)

| Contract item | Lean name | Status |
|---|---|---|
| (A) degree = true maximum degree | `withTrueDegree`, `trueDegreeModel`, `trueDegreeModel_degree`, `trueDelta_attained` | PROVED |
| (A) transfer direction `Δ ≤ D` | `withTrueDegree_degree_le` | PROVED |
| (A) every field forwarded | `withTrueDegree_*` (`rfl`) | PROVED |
| (B) blind programs, readings | `GraphAgentProgram.DegreeBlind`, `GraphAgentAlgorithm.DegreeBlind`, `Readings.blind` | definitions |
| (B) examples | `stayProgram_degreeBlind`, `backtrackProgram_degreeBlind`, `toldProgram_not_degreeBlind` | PROVED |
| (B) general lemma of the contract (`degreeBlind_of_natural`: every `D`-polymorphic program is blind) | — | NOT FORMALISED (examples only) |
| (C) `Readings.instanceOk` preserved by `shrink`; `ids.visible` agreement for `initialConf_lift` | — | NOT FORMALISED (`initialConf_lift` takes the agreement as a hypothesis) |
| (C) model-level transfer (`Solves`, `time`, `bits` of `trueDegreeModel` on `w` and `shrink w`) | — | NOT FORMALISED (2b prerequisite) |
| (C) `w.shrink` and its InstanceOk | `shrink`, `shrink_compat`, `shrink_adj_iff`, `shrinkRev_invalid`, `shrink_trueDelta` | PROVED |
| (C) step commutation | `look_rel`, `computeFixed_lift`, `move_lift`, `step_lift` | PROVED |
| (C) `run_lift` | `run_lift` (every relaxed run), `relaxed_lift` (fault-free runs), `initialConf_lift` | PROVED |
| (C) `task_shrink_iff` | `task_shrink_iff`, `exists_shrink_iff` (fault-free runs, observable readings) | PROVED |
| (C) faulty runs of `w` are lifts | — | NOT FORMALISED (a Byzantine light may hold a port `≥ D₀`) |
| (C) `Parts.readings` agree on `w`, `shrink w` | — | NOT FORMALISED here (the meanings are abstract predicates of the instance; 2b obligation) |
| (D) generator wrap, `DegreeBlind` per program file | — | NOT in this file (coordinator 2b) |
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv PortGraph)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings modelOf Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel
  (trueDelta degree_le_trueDelta trueDelta_le_D)

noncomputable section

/-! ## (A) The degree reading -/

/-- **The model `M` whose degree measure is `deg`.**  Every other field of `Model` is forwarded
explicitly (no Framework default is used). -/
def withTrueDegree (M : Formalization.Model) (deg : M.World → ℕ) : Formalization.Model where
  assumptions := M.assumptions
  World := M.World
  Algo := M.Algo
  goal := M.goal
  Solves := M.Solves
  team := M.team
  size := M.size
  edges := M.edges
  degree := deg
  agents := M.agents
  colours := M.colours
  bits := M.bits
  time := M.time
  cost := M.cost
  admits := M.admits
  timeBounded := M.timeBounded
  teamAt := M.teamAt
  coloursAt := M.coloursAt
  diameter := M.diameter
  minLabel := M.minLabel
  labelSpace := M.labelSpace
  startDistance := M.startDistance
  knownBound := M.knownBound
  realParam := M.realParam
  moves := M.moves
  movesBounded := M.movesBounded

section withTrueDegree

variable (M : Formalization.Model) (deg : M.World → ℕ)

theorem withTrueDegree_World : (withTrueDegree M deg).World = M.World := rfl
theorem withTrueDegree_Algo : (withTrueDegree M deg).Algo = M.Algo := rfl
@[simp] theorem withTrueDegree_assumptions :
    (withTrueDegree M deg).assumptions = M.assumptions := rfl
@[simp] theorem withTrueDegree_goal (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).goal a w = M.goal a w := rfl
@[simp] theorem withTrueDegree_Solves (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).Solves a w = M.Solves a w := rfl
@[simp] theorem withTrueDegree_team (w : M.World) : (withTrueDegree M deg).team w = M.team w := rfl
@[simp] theorem withTrueDegree_size (w : M.World) : (withTrueDegree M deg).size w = M.size w := rfl
@[simp] theorem withTrueDegree_edges (w : M.World) :
    (withTrueDegree M deg).edges w = M.edges w := rfl
@[simp] theorem withTrueDegree_degree (w : M.World) : (withTrueDegree M deg).degree w = deg w := rfl
@[simp] theorem withTrueDegree_agents (a : M.Algo) :
    (withTrueDegree M deg).agents a = M.agents a := rfl
@[simp] theorem withTrueDegree_colours (a : M.Algo) :
    (withTrueDegree M deg).colours a = M.colours a := rfl
@[simp] theorem withTrueDegree_bits (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).bits a w = M.bits a w := rfl
@[simp] theorem withTrueDegree_time (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).time a w = M.time a w := rfl
@[simp] theorem withTrueDegree_cost (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).cost a w = M.cost a w := rfl
@[simp] theorem withTrueDegree_admits (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).admits a w = M.admits a w := rfl
@[simp] theorem withTrueDegree_timeBounded (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).timeBounded a w = M.timeBounded a w := rfl
@[simp] theorem withTrueDegree_teamAt (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).teamAt a w = M.teamAt a w := rfl
@[simp] theorem withTrueDegree_coloursAt (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).coloursAt a w = M.coloursAt a w := rfl
@[simp] theorem withTrueDegree_diameter (w : M.World) :
    (withTrueDegree M deg).diameter w = M.diameter w := rfl
@[simp] theorem withTrueDegree_minLabel (w : M.World) :
    (withTrueDegree M deg).minLabel w = M.minLabel w := rfl
@[simp] theorem withTrueDegree_labelSpace (w : M.World) :
    (withTrueDegree M deg).labelSpace w = M.labelSpace w := rfl
@[simp] theorem withTrueDegree_startDistance (w : M.World) :
    (withTrueDegree M deg).startDistance w = M.startDistance w := rfl
@[simp] theorem withTrueDegree_knownBound (w : M.World) :
    (withTrueDegree M deg).knownBound w = M.knownBound w := rfl
@[simp] theorem withTrueDegree_realParam (q : Formalization.RealParam) (w : M.World) :
    (withTrueDegree M deg).realParam q w = M.realParam q w := rfl
@[simp] theorem withTrueDegree_moves (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).moves a w = M.moves a w := rfl
@[simp] theorem withTrueDegree_movesBounded (a : M.Algo) (w : M.World) :
    (withTrueDegree M deg).movesBounded a w = M.movesBounded a w := rfl

end withTrueDegree

/-! ## (B) Programs that are not told the degree bound -/

/-- The **lift of a light** from the port bound `D` to `D' ≥ D`: the entry port is embedded, the
data, the label and the register are unchanged. -/
def liftLight {ds D D' : ℕ} {R : Type} (h : D ≤ D') (m : GraphAgentMem ds D R) :
    GraphAgentMem ds D' R :=
  { mem := { entry := m.mem.entry.map (Fin.castLE h), data := m.mem.data }
    label := m.label
    reg := m.reg }

/-- The **lift of an action**: leaving by the port `q` becomes leaving by the embedded port. -/
def liftAct {D D' : ℕ} (h : D ≤ D') : AgentAct (Fin D) → AgentAct (Fin D')
  | .stay => .stay
  | .leave q => .leave (Fin.castLE h q)
  | .terminate => .terminate

/-- **Related views** at the bounds `D ≤ D'`: the view `snap'` at `D'` is the view `snap` at `D`
with its ports embedded.  The degree is at most `D`; the arrival ports are related on the valid
ports only. -/
structure SnapRel {ι : Type} {ds D D' : ℕ} {R : Type} (h : D ≤ D')
    (s : AgentSnap ι (GraphAgentMem ds D R) (Fin D) ℕ ℕ)
    (s' : AgentSnap ι (GraphAgentMem ds D' R) (Fin D') ℕ ℕ) : Prop where
  entry : s'.entry = s.entry.map (Fin.castLE h)
  degree : s'.degree = s.degree
  degree_le : s.degree ≤ D
  arrival : ∀ q : Fin D, q.val < s.degree →
    s'.arrival (Fin.castLE h q) = Fin.castLE h (s.arrival q)
  own : s'.own = liftLight h s.own
  others : ∀ a, s'.others a = (s.others a).map (liftLight h)
  board : s'.board = s.board
  extra : s'.extra = s.extra
  node : s'.node = s.node

/-- **The program is not told the degree bound** (contract (B)): its initial light at `D'` is the
lift of its initial light at `D`, and on related views it computes the same state, the lifted light
and the lifted action. -/
structure _root_.MobilityMatters.Assemble.GraphAgents.GraphAgentProgram.DegreeBlind
    (p : GraphAgentProgram) : Prop where
  init : ∀ (D D' : ℕ) (h : D ≤ D'), p.initLight D' = liftLight h (p.initLight D)
  compute : ∀ (D D' : ℕ) (h : D ≤ D') (s : Fin p.states)
    (snap : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ)
    (snap' : AgentSnap (Fin p.agents) (p.Mem D') (Fin D') ℕ ℕ),
    SnapRel h snap snap' →
      p.compute D' s snap' =
        ((p.compute D s snap).1, liftLight h (p.compute D s snap).2.1,
          liftAct h (p.compute D s snap).2.2)

/-- **The algorithm is not told the degree bound**: its program is blind, and its output channel
produces the same output on related views. -/
structure _root_.MobilityMatters.Assemble.GraphAgents.GraphAgentAlgorithm.DegreeBlind
    (a : GraphAgentAlgorithm) : Prop where
  prog : a.program.DegreeBlind
  output : ∀ (D D' : ℕ) (h : D ≤ D') (s : Fin a.program.states)
    (snap : AgentSnap (Fin a.program.agents) (a.program.Mem D) (Fin D) ℕ ℕ)
    (snap' : AgentSnap (Fin a.program.agents) (a.program.Mem D') (Fin D') ℕ ℕ),
    SnapRel h snap snap' → (a.output D').produce s snap' = (a.output D).produce s snap

/-- **The readings restricted to the blind programs** (applied for every knowledge value: told
values reach a program only through #141's `withTold` / `withToldBound`, never through `D`). -/
def _root_.MobilityMatters.Assemble.GraphAgents.Compose.Readings.blind (R : Readings) :
    Readings where
  admissible p := R.admissible p ∧ p.DegreeBlind
  instanceOk := R.instanceOk
  task := R.task
  bits := R.bits
  time := R.time
  timeBounded := R.timeBounded

theorem blind_admissible_iff (R : Readings) (p : GraphAgentProgram) :
    R.blind.admissible p ↔ R.admissible p ∧ p.DegreeBlind := Iff.rfl

/-- **The graph-agent model with the true degree and the blind programs.** -/
def trueDegreeModel (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings) :
    Formalization.Model :=
  withTrueDegree (modelOf axes goal R.blind) (fun w => trueDelta w)

theorem trueDegreeModel_degree (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings)
    (w : GraphAgentInstance) : (trueDegreeModel axes goal R).degree w = trueDelta w := rfl

theorem trueDegreeModel_Algo (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings) :
    (trueDegreeModel axes goal R).Algo =
      { a : GraphAgentAlgorithm // R.admissible a.program ∧ a.program.DegreeBlind } := rfl

/-- **The transfer direction**: the true degree is at most the bound `D` the old model read. -/
theorem withTrueDegree_degree_le (axes : GraphAgentAxes) (goal : GraphAgentGoal) (R : Readings)
    (w : GraphAgentInstance) :
    (trueDegreeModel axes goal R).degree w ≤ (modelOf axes goal R).degree w :=
  trueDelta_le_D w

/-- The degree reading is the **maximum** degree: every node has degree at most it, and some node
attains it. -/
theorem trueDelta_attained (w : GraphAgentInstance) (hn : 0 < w.n) :
    ∃ v : Fin w.n, w.G.degree v = trueDelta w := by
  have : Nonempty (Fin w.n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun v => w.G.degree v)
  exact ⟨v, hv.symm⟩

/-! ### Examples: blind programs, and a program that is told `D` -/

/-- The program that stays where it is. -/
def stayProgram : GraphAgentProgram where
  agents := 1
  hagents := le_refl 1
  states := 1
  hstates := le_refl 1
  dataStates := 1
  hdata := le_refl 1
  init := 0
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun _ s snap => (s, snap.own, .stay)

theorem stayProgram_degreeBlind : stayProgram.DegreeBlind where
  init _ _ _ := rfl
  compute _ _ _ s _ _ hr := congrArg (fun m => (s, m, AgentAct.stay)) hr.own

/-- Return through the entry port (stay before the first move). -/
def backAct {D : ℕ} : Option (Fin D) → AgentAct (Fin D)
  | some q => .leave q
  | none => .stay

theorem backAct_map {D D' : ℕ} (h : D ≤ D') (x : Option (Fin D)) :
    backAct (x.map (Fin.castLE h)) = liftAct h (backAct x) := by
  cases x <;> rfl

/-- The program that returns through the port it entered by. -/
def backtrackProgram : GraphAgentProgram where
  agents := 1
  hagents := le_refl 1
  states := 1
  hstates := le_refl 1
  dataStates := 1
  hdata := le_refl 1
  init := 0
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun _ s snap => (s, snap.own, backAct snap.entry)

theorem backtrackProgram_degreeBlind : backtrackProgram.DegreeBlind where
  init _ _ _ := rfl
  compute _ _ h s snap snap' hr := by
    show (s, snap'.own, backAct snap'.entry) = (s, liftLight h snap.own, liftAct h (backAct snap.entry))
    rw [hr.own, hr.entry, backAct_map]

/-- A program **told the degree bound**: it terminates exactly when `D = 1`. -/
def toldProgram : GraphAgentProgram where
  agents := 1
  hagents := le_refl 1
  states := 1
  hstates := le_refl 1
  dataStates := 1
  hdata := le_refl 1
  init := 0
  initLight := fun _ => { mem := { entry := none, data := 0 }, label := none }
  compute := fun D s snap => (s, snap.own, if D = 1 then .terminate else .stay)

/-- **The restriction has bite**: a program that branches on `D` is not blind. -/
theorem toldProgram_not_degreeBlind : ¬ toldProgram.DegreeBlind := by
  intro hb
  have h12 : (1 : ℕ) ≤ 2 := by decide
  let snap : AgentSnap (Fin 1) (toldProgram.Mem 1) (Fin 1) ℕ ℕ :=
    { entry := none, degree := 0, arrival := id, own := toldProgram.initLight 1,
      others := fun _ => none, board := 0, extra := 0 }
  let snap' : AgentSnap (Fin 1) (toldProgram.Mem 2) (Fin 2) ℕ ℕ :=
    { entry := none, degree := 0, arrival := id, own := toldProgram.initLight 2,
      others := fun _ => none, board := 0, extra := 0 }
  have hr : SnapRel h12 snap snap' :=
    { entry := rfl, degree := rfl, degree_le := Nat.zero_le _,
      arrival := fun _ hq => absurd hq (Nat.not_lt_zero _), own := rfl, others := fun _ => rfl,
      board := rfl, extra := rfl, node := rfl }
  have h := hb.compute 1 2 h12 (0 : Fin 1) snap snap' hr
  have h3 : (AgentAct.stay : AgentAct (Fin 2)) = AgentAct.terminate := congrArg (fun x => x.2.2) h
  cases h3

/-! ## (C) The instance re-indexed to the true maximum degree -/

/-- The reverse port on the shrunk bound: copied on the valid ports, port `0` elsewhere. -/
def shrinkRev (w : GraphAgentInstance) (v : Fin w.n) (q : Fin (trueDelta w)) : Fin (trueDelta w) :=
  if hq : q.val < w.G.degree v then
    ⟨(w.G.rev v (Fin.castLE (trueDelta_le_D w) q)).val,
      lt_of_lt_of_le (w.G.rev_valid v _ hq) (degree_le_trueDelta w _)⟩
  else ⟨0, Fin.pos q⟩

theorem shrinkRev_val (w : GraphAgentInstance) (v : Fin w.n) (q : Fin (trueDelta w))
    (hq : q.val < w.G.degree v) :
    (shrinkRev w v q).val = (w.G.rev v (Fin.castLE (trueDelta_le_D w) q)).val := by
  unfold shrinkRev
  split
  · rfl
  · rename_i h; exact absurd hq h

theorem shrinkRev_invalid (w : GraphAgentInstance) (v : Fin w.n) (q : Fin (trueDelta w))
    (hq : ¬ q.val < w.G.degree v) : shrinkRev w v q = ⟨0, Fin.pos q⟩ := by
  unfold shrinkRev
  split
  · rename_i h; exact absurd h hq
  · rfl

theorem castLE_shrinkRev (w : GraphAgentInstance) (v : Fin w.n) (q : Fin (trueDelta w))
    (hq : q.val < w.G.degree v) :
    Fin.castLE (trueDelta_le_D w) (shrinkRev w v q) = w.G.rev v (Fin.castLE (trueDelta_le_D w) q) :=
  Fin.ext (shrinkRev_val w v q hq)

theorem castLE_inj {D D' : ℕ} (h : D ≤ D') {a b : Fin D} (hab : Fin.castLE h a = Fin.castLE h b) :
    a = b := by
  have hv : (Fin.castLE h a).val = (Fin.castLE h b).val := congrArg Fin.val hab
  exact Fin.ext hv

/-- The port graph of `w` on the bound `trueDelta w`. -/
def shrinkGraph (w : GraphAgentInstance) : PortGraph (Fin w.n) (trueDelta w) where
  degree := w.G.degree
  degree_le := degree_le_trueDelta w
  nbr v q := w.G.nbr v (Fin.castLE (trueDelta_le_D w) q)
  nbr_inj v q r hq hr hne :=
    w.G.nbr_inj v _ _ hq hr (fun h => hne (castLE_inj (trueDelta_le_D w) h))
  rev := shrinkRev w
  rev_valid v q hq := (shrinkRev_val w v q hq).trans_lt (w.G.rev_valid v _ hq)
  rev_spec v q hq := by
    show w.G.nbr (w.G.nbr v (Fin.castLE (trueDelta_le_D w) q))
      (Fin.castLE (trueDelta_le_D w) (shrinkRev w v q)) = v
    rw [castLE_shrinkRev w v q hq]
    exact w.G.rev_spec v _ hq

/-- **The InstanceOk proof of the shrunk instance**: the underlying graph is reached through the
valid ports of the shrunk port graph exactly as through those of `w`. -/
theorem shrink_compat (w : GraphAgentInstance) (v u : Fin w.n) :
    w.H.Adj v u ↔ ∃ q : Fin (trueDelta w), q.val < (shrinkGraph w).degree v ∧
      (shrinkGraph w).nbr v q = u := by
  rw [w.compat v u]
  constructor
  · rintro ⟨q, hq, hqu⟩
    exact ⟨⟨q.val, lt_of_lt_of_le hq (degree_le_trueDelta w v)⟩, hq, hqu⟩
  · rintro ⟨q, hq, hqu⟩
    exact ⟨Fin.castLE (trueDelta_le_D w) q, hq, hqu⟩

/-- **The instance `w` re-indexed to the bound `trueDelta w`**: every other field is `w`'s. -/
abbrev shrink (w : GraphAgentInstance) : GraphAgentInstance :=
  { w with
    D := trueDelta w
    G := shrinkGraph w
    compat := shrink_compat w }

theorem shrink_D_le (w : GraphAgentInstance) : (shrink w).D ≤ w.D := trueDelta_le_D w

theorem shrink_degree (w : GraphAgentInstance) (v : Fin w.n) :
    (shrink w).G.degree v = w.G.degree v := rfl

theorem shrink_nbr (w : GraphAgentInstance) (v : Fin w.n) (q : Fin (trueDelta w)) :
    (shrink w).G.nbr v q = w.G.nbr v (Fin.castLE (trueDelta_le_D w) q) := rfl

theorem shrink_trueDelta (w : GraphAgentInstance) : trueDelta (shrink w) = trueDelta w := rfl

/-- **The invalid ports create no edge**: the neighbours through valid ports are the same. -/
theorem shrink_adj_iff (w : GraphAgentInstance) (v u : Fin w.n) :
    (∃ q : Fin (trueDelta w), q.val < (shrink w).G.degree v ∧ (shrink w).G.nbr v q = u) ↔
      ∃ q : Fin w.D, q.val < w.G.degree v ∧ w.G.nbr v q = u :=
  (shrink_compat w v u).symm.trans (w.compat v u)

/-! ### Lifting configurations and rounds -/

/-- The lift of a light of the shrunk instance to `w`. -/
abbrev liftL (w : GraphAgentInstance) (p : GraphAgentProgram) (m : p.Mem (trueDelta w)) :
    p.Mem w.D :=
  liftLight (trueDelta_le_D w) m

/-- The lift of a configuration of the shrunk instance to `w`: the same positions and states,
the lifted lights. -/
def liftConf {w : GraphAgentInstance} {p : GraphAgentProgram}
    (c : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType) :
    Common.Configuration (graphAgentSystem w p) p.stateType :=
  fun i => (((c i).1.1, liftL w p (c i).1.2), (c i).2)

theorem map_castLE_inj {D D' : ℕ} (h : D ≤ D') {x y : Option (Fin D)}
    (hxy : x.map (Fin.castLE h) = y.map (Fin.castLE h)) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact absurd hxy (by simp)
  | some a =>
    cases y with
    | none => exact absurd hxy (by simp)
    | some b => exact congrArg some (castLE_inj h (Option.some.inj hxy))

theorem liftLight_inj {ds D D' : ℕ} {R : Type} (h : D ≤ D') {m m' : GraphAgentMem ds D R}
    (hm : liftLight h m = liftLight h m') : m = m' := by
  obtain ⟨⟨e1, d1⟩, l1, r1⟩ := m
  obtain ⟨⟨e2, d2⟩, l2, r2⟩ := m'
  simp only [liftLight, AgentLight.mk.injEq, AgentMemory.mk.injEq] at hm
  obtain ⟨⟨he, rfl⟩, rfl, rfl⟩ := hm
  rw [map_castLE_inj h he]

theorem liftConf_apply_inj {w : GraphAgentInstance} {p : GraphAgentProgram}
    {c c' : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType} {i : Fin p.agents}
    (h : liftConf c i = liftConf c' i) : c i = c' i := by
  have h1 : (c i).1.1 = (c' i).1.1 := congrArg (fun x => x.1.1) h
  have h2 : liftL w p (c i).1.2 = liftL w p (c' i).1.2 := congrArg (fun x => x.1.2) h
  have h3 : (c i).2 = (c' i).2 := congrArg (fun x => x.2) h
  exact Prod.ext (Prod.ext h1 (liftLight_inj _ h2)) h3

theorem liftConf_congr {w : GraphAgentInstance} {p : GraphAgentProgram}
    {c c' : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType} {i : Fin p.agents}
    (h : c i = c' i) : liftConf c i = liftConf c' i := by
  simp only [liftConf, h]

/-- **The views are related**: the view of an agent on `w` at a lifted configuration is related to
its view on the shrunk instance. -/
theorem look_rel (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType) (i : Fin p.agents) :
    SnapRel (ι := Fin p.agents) (ds := p.dataStates) (R := p.Reg) (trueDelta_le_D w)
      ((graphAgentSystem (shrink w) p).look env (fun j => (c j).1) i)
      ((graphAgentSystem w p).look env (fun j => (liftConf c j).1) i) where
  entry := rfl
  degree := rfl
  degree_le := degree_le_trueDelta w (c i).1.1
  arrival q hq :=
    ((if_pos hq).trans (castLE_shrinkRev w (c i).1.1 q hq).symm).trans
      (congrArg (Fin.castLE (trueDelta_le_D w)) (if_pos hq).symm)
  own := rfl
  others a := by
    dsimp only [graphAgentSystem, Graphs.AgentsRound.labelledAgentSystem, liftConf]
    split_ifs <;> rfl
  board := rfl
  extra := rfl
  node := rfl

/-- The engine's *Compute* (with the label kept) of a blind program commutes with the lift. -/
theorem computeFixed_lift {p : GraphAgentProgram} (hb : p.DegreeBlind) {D D' : ℕ} (h : D ≤ D')
    (s : Fin p.states) (snap : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ)
    (snap' : AgentSnap (Fin p.agents) (p.Mem D') (Fin D') ℕ ℕ) (hr : SnapRel h snap snap') :
    p.computeFixed D' s snap' =
      ((p.computeFixed D s snap).1, liftLight h (p.computeFixed D s snap).2.1,
        liftAct h (p.computeFixed D s snap).2.2) := by
  have hc := hb.compute D D' h s snap snap' hr
  have ho := hr.own
  simp only [GraphAgentProgram.computeFixed, hc, ho]
  try rfl

/-- The engine's *Move* of a lifted action from a lifted configuration. -/
theorem move_lift (w : GraphAgentInstance) (p : GraphAgentProgram)
    (env : (graphAgentSystem w p).Adv)
    (c : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType) (i : Fin p.agents)
    (a : AgentAct (Fin (trueDelta w))) :
    (graphAgentSystem w p).move env (fun j => (liftConf c j).1) i (liftAct (trueDelta_le_D w) a) =
      (graphAgentSystem (shrink w) p).move env (fun j => (c j).1) i a := by
  cases a <;> rfl

theorem step_apply_mem {ι : Type*} {S : Type*} (sys : Common.System ι)
    (alg : Common.Algorithm sys S) (active : Set ι) (adv : sys.Adv)
    (c : Common.Configuration sys S) {i : ι} (hi : i ∈ active) :
    Common.step sys alg active adv c i =
      ((sys.move adv (fun j => (c j).1) i
          (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).2.2,
        (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).2.1),
        (alg.compute (c i).2 (sys.look adv (fun j => (c j).1) i)).1) := by
  simp only [Common.step, ite_eq_left hi]

/-- **Step commutation**: one round of a blind program on `w` from a lifted configuration is the
lift of the same round on the shrunk instance. -/
theorem step_lift {w : GraphAgentInstance} {p : GraphAgentProgram} (hb : p.DegreeBlind)
    (act : Set (Fin p.agents)) (env : (graphAgentSystem w p).Adv)
    (c : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType) :
    Common.step (graphAgentSystem w p) (p.toAlgorithm w) act env (liftConf c) =
      liftConf (Common.step (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)) act env c) := by
  funext i
  by_cases hi : i ∈ act
  · have hc : (p.toAlgorithm w).compute (liftConf c i).2
          ((graphAgentSystem w p).look env (fun j => (liftConf c j).1) i) =
        (((p.toAlgorithm (shrink w)).compute (c i).2
            ((graphAgentSystem (shrink w) p).look env (fun j => (c j).1) i)).1,
          liftL w p ((p.toAlgorithm (shrink w)).compute (c i).2
            ((graphAgentSystem (shrink w) p).look env (fun j => (c j).1) i)).2.1,
          liftAct (trueDelta_le_D w) ((p.toAlgorithm (shrink w)).compute (c i).2
            ((graphAgentSystem (shrink w) p).look env (fun j => (c j).1) i)).2.2) :=
      computeFixed_lift hb (trueDelta_le_D w) (c i).2 _ _ (look_rel w p env c i)
    have e2 := step_apply_mem (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)) act env c hi
    rw [step_apply_mem _ _ _ _ _ hi, hc]
    refine Eq.trans ?_ (congrArg (fun x => ((x.1.1, liftL w p x.1.2), x.2)) e2).symm
    exact Prod.ext (Prod.ext (move_lift w p env c i _) rfl) rfl
  · have h2 := Common.step_inactive (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w))
      act env c hi
    rw [Common.step_inactive _ _ _ _ _ hi]
    exact liftConf_congr h2.symm

/-! ### Lifting runs -/

/-- **The lift of a run of the shrunk instance** to `w`: the lifted configurations, the same
schedule and the same adversary. -/
def liftRun {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w))) :
    Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w) where
  conf t := liftConf (e.conf t)
  sched := e.sched
  adv := e.adv

/-- **`run_lift`**: in the lift of any relaxed run of the shrunk instance, an agent follows the
step of `w` exactly when it follows the step of the shrunk instance. -/
theorem run_lift {w : GraphAgentInstance} {p : GraphAgentProgram} (hb : p.DegreeBlind)
    (e : Common.RelaxedExecution (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)))
    (t : ℕ) (i : Fin p.agents) :
    (liftRun e).FollowsStep t i ↔ e.FollowsStep t i := by
  show liftConf (e.conf (t + 1)) i =
      Common.step (graphAgentSystem w p) (p.toAlgorithm w) (e.sched t) (e.adv t)
        (liftConf (e.conf t)) i ↔
    e.conf (t + 1) i =
      Common.step (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)) (e.sched t) (e.adv t)
        (e.conf t) i
  have hs := congrFun (step_lift (w := w) hb (e.sched t) (e.adv t) (e.conf t)) i
  constructor
  · intro h
    exact liftConf_apply_inj (h.trans hs)
  · intro h
    exact (liftConf_congr h).trans hs.symm

/-- The run of the shrunk instance from `c0` under a schedule and an adversary. -/
def shrinkRun {w : GraphAgentInstance} {p : GraphAgentProgram}
    (c0 : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType)
    (sched : Schedule.RoundSchedule (Fin p.agents)) (adv : ℕ → (graphAgentSystem (shrink w) p).Adv) :
    ℕ → Common.Configuration (graphAgentSystem (shrink w) p) p.stateType
  | 0 => c0
  | t + 1 => Common.step (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)) (sched t)
      (adv t) (shrinkRun c0 sched adv t)

/-- **Every fault-free run of `w` from a lifted start is a lift** of a fault-free run of the shrunk
instance, with the same schedule and adversary. -/
theorem relaxed_lift {w : GraphAgentInstance} {p : GraphAgentProgram} (hb : p.DegreeBlind)
    (c0 : Common.Configuration (graphAgentSystem (shrink w) p) p.stateType)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w))
    (h0 : e.conf 0 = liftConf c0) (hf : ∀ t i, e.FollowsStep t i) :
    ∃ e' : Common.RelaxedExecution (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w)),
      (∀ t i, e'.FollowsStep t i) ∧ e'.conf 0 = c0 ∧ liftRun e' = e := by
  obtain ⟨conf, sched, adv⟩ := e
  refine ⟨⟨shrinkRun c0 sched adv, sched, adv⟩, fun t i => rfl, rfl, ?_⟩
  have hconf : ∀ t, liftConf (shrinkRun c0 sched adv t) = conf t := by
    intro t
    induction t with
    | zero => exact h0.symm
    | succ t ih =>
      funext i
      have hfi : conf (t + 1) i =
          Common.step (graphAgentSystem w p) (p.toAlgorithm w) (sched t) (adv t) (conf t) i :=
        hf t i
      show liftConf (Common.step (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w))
        (sched t) (adv t) (shrinkRun c0 sched adv t)) i = conf (t + 1) i
      rw [hfi, ← ih, step_lift hb]
  exact congrArg
    (fun c => (⟨c, sched, adv⟩ : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)))
    (funext hconf)

/-- **The initial configuration of the parts lifts** when the ids meaning reads the same label on
`w` and on the shrunk instance. -/
theorem initialConf_lift {w : GraphAgentInstance} {p : GraphAgentProgram} (hb : p.DegreeBlind)
    (X : Parts) (h : p.agents = w.team)
    (hv : ∀ i : Fin w.team, X.ids.visible (shrink w) i = X.ids.visible w i) :
    X.initialConf w p h = liftConf (X.initialConf (shrink w) p h) := by
  funext i
  have hi := hb.init (trueDelta w) w.D (trueDelta_le_D w)
  have hvi := hv (Fin.cast h i)
  simp only [Parts.initialConf, liftConf, liftL, liftLight, hi, hvi]
  try rfl

/-! ### What the readings see: the observables of a run -/

/-- **The observables of an agent** in a round: its node, state, register, label, data and the
number of its entry port. -/
abbrev Obs (w : GraphAgentInstance) (p : GraphAgentProgram) : Type :=
  Fin w.n × Fin p.states × p.Reg × Option ℕ × Fin p.dataStates × Option ℕ

/-- The observables of a run. -/
def obs {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)) (t : ℕ)
    (i : Fin p.agents) : Obs w p :=
  ((e.conf t i).1.1, (e.conf t i).2, (e.conf t i).1.2.reg, (e.conf t i).1.2.label,
    (e.conf t i).1.2.mem.data, (e.conf t i).1.2.mem.entry.map Fin.val)

theorem entry_map_val {D D' : ℕ} (h : D ≤ D') (x : Option (Fin D)) :
    (x.map (Fin.castLE h)).map Fin.val = x.map Fin.val := by
  cases x <;> rfl

/-- The lift of a run has the observables of the run. -/
theorem obs_liftRun {w : GraphAgentInstance} {p : GraphAgentProgram}
    (e : Common.RelaxedExecution (graphAgentSystem (shrink w) p) (p.toAlgorithm (shrink w))) :
    obs (liftRun e) = obs (w := shrink w) e := by
  funext t i
  exact congrArg (fun x => (((e.conf t i).1.1, (e.conf t i).2, (e.conf t i).1.2.reg,
      (e.conf t i).1.2.label, (e.conf t i).1.2.mem.data, x) : Obs w p))
    (entry_map_val (trueDelta_le_D w) (e.conf t i).1.2.mem.entry)

/-- The lift of a run has the outputs of the run, for a blind algorithm. -/
theorem algorithmOutput_liftRun {w : GraphAgentInstance} (a : GraphAgentAlgorithm)
    (hb : a.DegreeBlind)
    (e : Common.RelaxedExecution (graphAgentSystem (shrink w) a.program)
      (a.program.toAlgorithm (shrink w))) :
    algorithmOutput (a := a) (w := w) (liftRun e) = algorithmOutput (a := a) e := by
  funext t i
  exact hb.output (trueDelta w) w.D (trueDelta_le_D w) (e.conf t i).2 _ _
    (look_rel w a.program (e.adv t) (e.conf t) i)

/-- **`task_shrink_iff`**: for a blind algorithm, a property of the observables, outputs, schedule
and adversary holds of every fault-free run of `w` from the lifted start exactly when it holds of
every fault-free run of the shrunk instance from the start. -/
theorem task_shrink_iff {w : GraphAgentInstance} (a : GraphAgentAlgorithm) (hb : a.DegreeBlind)
    (c0 : Common.Configuration (graphAgentSystem (shrink w) a.program) a.program.stateType)
    (P : (ℕ → Fin a.program.agents → Obs w a.program) → (ℕ → Fin a.program.agents → AgentOutput) →
      Schedule.RoundSchedule (Fin a.program.agents) → (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop) :
    (∀ e : Common.RelaxedExecution (graphAgentSystem w a.program) (a.program.toAlgorithm w),
        e.conf 0 = liftConf c0 → (∀ t i, e.FollowsStep t i) →
          P (obs e) (algorithmOutput (a := a) e) e.sched e.adv) ↔
      (∀ e : Common.RelaxedExecution (graphAgentSystem (shrink w) a.program)
          (a.program.toAlgorithm (shrink w)),
        e.conf 0 = c0 → (∀ t i, e.FollowsStep t i) →
          P (obs (w := shrink w) e) (algorithmOutput (a := a) e) e.sched e.adv) := by
  constructor
  · intro H e' h0 hf
    have h1 := H (liftRun e') (by show liftConf (e'.conf 0) = liftConf c0; rw [h0])
      (fun t i => (run_lift hb.prog e' t i).2 (hf t i))
    rw [obs_liftRun, algorithmOutput_liftRun a hb e'] at h1
    exact h1
  · intro H e h0 hf
    obtain ⟨e', hf', h0', rfl⟩ := relaxed_lift hb.prog c0 e h0 hf
    have h1 := H e' h0' hf'
    rw [obs_liftRun, algorithmOutput_liftRun a hb e']
    exact h1

/-- **`task_shrink_iff`, existential form** (the shape of `usedRegs`). -/
theorem exists_shrink_iff {w : GraphAgentInstance} (a : GraphAgentAlgorithm) (hb : a.DegreeBlind)
    (c0 : Common.Configuration (graphAgentSystem (shrink w) a.program) a.program.stateType)
    (P : (ℕ → Fin a.program.agents → Obs w a.program) → (ℕ → Fin a.program.agents → AgentOutput) →
      Schedule.RoundSchedule (Fin a.program.agents) → (ℕ → AgentEnv (Fin w.n) ℕ Unit) → Prop) :
    (∃ e : Common.RelaxedExecution (graphAgentSystem w a.program) (a.program.toAlgorithm w),
        e.conf 0 = liftConf c0 ∧ (∀ t i, e.FollowsStep t i) ∧
          P (obs e) (algorithmOutput (a := a) e) e.sched e.adv) ↔
      (∃ e : Common.RelaxedExecution (graphAgentSystem (shrink w) a.program)
          (a.program.toAlgorithm (shrink w)),
        e.conf 0 = c0 ∧ (∀ t i, e.FollowsStep t i) ∧
          P (obs (w := shrink w) e) (algorithmOutput (a := a) e) e.sched e.adv) := by
  constructor
  · rintro ⟨e, h0, hf, hP⟩
    obtain ⟨e', hf', h0', rfl⟩ := relaxed_lift hb.prog c0 e h0 hf
    rw [obs_liftRun, algorithmOutput_liftRun a hb e'] at hP
    exact ⟨e', h0', hf', hP⟩
  · rintro ⟨e', h0, hf, hP⟩
    refine ⟨liftRun e', by show liftConf (e'.conf 0) = liftConf c0; rw [h0],
      fun t i => (run_lift hb.prog e' t i).2 (hf t i), ?_⟩
    rw [obs_liftRun, algorithmOutput_liftRun a hb e']
    exact hP

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
