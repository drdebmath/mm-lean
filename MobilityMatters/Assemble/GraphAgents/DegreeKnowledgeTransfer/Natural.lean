module

public import MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

@[expose] public section

/-!
# Degree-knowledge transfer (#2985): Natural

Piece of hub task #2985, accepted (Lean 1021d3103). See the parent file `DegreeKnowledgeTransfer.lean`.

Item 1 of #2985 (contract approved by the coordinator, 8 Dec 2026): a program (an algorithm)
given by one rule on the views with their ports read as numbers, independent of the degree
bound `D`, is not told `D` (`GraphAgentProgram.DegreeBlind`, `GraphAgentAlgorithm.DegreeBlind`
of `DegreeKnowledge.lean`, #140).  The proof: related views (`SnapRel`) have the same natural
view (`eraseView_of_snapRel`); erasing a lifted light/action/decision gives the erased one
(`eraseLight_liftLight`, `eraseAct_liftAct`); and erasing is injective at a fixed bound
(`eraseLight_inj`, `eraseAct_inj`, `eraseDecision_inj`).

## Status table (item → Lean name → status)

| Item | Lean name | Status |
|---|---|---|
| 1 (program) | `degreeBlind_of_natural` | PROVED |
| 1 (algorithm, output channel) | `GraphAgentAlgorithm.degreeBlind_of_natural` | PROVED |
| 1 (instance: stay) | `stayProgram_degreeBlind_of_natural` | PROVED |
| 1 (instance: backtrack) | `backtrackProgram_degreeBlind_of_natural` | PROVED |
| 1 (algorithm, silent output) | `stayAlgorithm_degreeBlind` | PROVED |
| 1 (algorithm, view-dependent output) | `backtrackAlgorithm_degreeBlind` | PROVED |

No survey row is booked by this file.  Faulty runs are not in its scope (see the parent file).
-/

namespace MobilityMatters.Assemble.GraphAgents.DegreeKnowledge

open MobilityMatters.Graphs.AgentsRound (AgentSnap AgentAct AgentLight AgentMemory AgentEnv)
open MobilityMatters.Assemble.GraphAgents.Compose (Readings Parts)
open MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Knowledge.MaxLabel (trueDelta)

noncomputable section

/-! ## The natural (port-number) form of a view, a light and a decision -/

/-- A light with its entry port read as a number. -/
abbrev NatLight (p : GraphAgentProgram) : Type :=
  AgentLight (Fin p.dataStates) ℕ (Option ℕ) p.Reg

/-- A decision with its ports read as numbers. -/
abbrev NatDecision (p : GraphAgentProgram) : Type :=
  Fin p.states × NatLight p × AgentAct ℕ

/-- A view with its ports read as numbers, and the arrival ports on the valid ports only. -/
structure NaturalView (p : GraphAgentProgram) where
  entry : Option ℕ
  degree : ℕ
  arrival : Fin degree → ℕ
  own : NatLight p
  others : Fin p.agents → Option (NatLight p)
  board : ℕ
  extra : ℕ
  node : Option ℕ

/-- Read the ports of a light as numbers. -/
def eraseLight {ds D : ℕ} {R : Type} (m : GraphAgentMem ds D R) : AgentLight (Fin ds) ℕ (Option ℕ) R :=
  { mem := { entry := m.mem.entry.map Fin.val, data := m.mem.data }
    label := m.label
    reg := m.reg }

/-- Read the port of an action as a number. -/
def eraseAct {D : ℕ} : AgentAct (Fin D) → AgentAct ℕ
  | .stay => .stay
  | .leave q => .leave q.val
  | .terminate => .terminate

/-- Read the ports of a decision as numbers. -/
def eraseDecision {p : GraphAgentProgram} {D : ℕ}
    (d : Fin p.states × p.Mem D × AgentAct (Fin D)) : NatDecision p :=
  (d.1, eraseLight d.2.1, eraseAct d.2.2)

/-- Read the ports of a view (of degree at most `D`) as numbers; the arrival ports on the valid
ports only. -/
def eraseView {p : GraphAgentProgram} {D : ℕ} (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ)
    (hv : v.degree ≤ D) : NaturalView p where
  entry := v.entry.map Fin.val
  degree := v.degree
  arrival j := (v.arrival ⟨j.val, lt_of_lt_of_le j.isLt hv⟩).val
  own := eraseLight v.own
  others a := (v.others a).map eraseLight
  board := v.board
  extra := v.extra
  node := v.node

/-! ## Erasing is natural in the bound and injective at a fixed bound -/

/-- Lifting a light from bound `D` to a bound `D'` with `D ≤ D'` (`liftLight`) does not change its natural form: `eraseLight (liftLight h m) = eraseLight m`. -/
theorem eraseLight_liftLight {ds D D' : ℕ} {R : Type} (h : D ≤ D') (m : GraphAgentMem ds D R) :
    eraseLight (liftLight h m) = eraseLight m := by
  obtain ⟨⟨e, d⟩, l, r⟩ := m
  cases e <;> rfl

/-- `eraseLight` is injective at a fixed bound: two lights of the same bound `D` with equal natural forms are equal. -/
theorem eraseLight_inj {ds D : ℕ} {R : Type} {m m' : GraphAgentMem ds D R}
    (hm : eraseLight m = eraseLight m') : m = m' := by
  obtain ⟨⟨e1, d1⟩, l1, r1⟩ := m
  obtain ⟨⟨e2, d2⟩, l2, r2⟩ := m'
  simp only [eraseLight, AgentLight.mk.injEq, AgentMemory.mk.injEq] at hm
  obtain ⟨⟨he, rfl⟩, rfl, rfl⟩ := hm
  rw [Option.map_injective Fin.val_injective he]

/-- Lifting an action from bound `D` to a bound `D'` with `D ≤ D'` (`liftAct`) does not change its natural form: `eraseAct (liftAct h a) = eraseAct a`. -/
theorem eraseAct_liftAct {D D' : ℕ} (h : D ≤ D') (a : AgentAct (Fin D)) :
    eraseAct (liftAct h a) = eraseAct a := by
  cases a <;> rfl

/-- `eraseAct` is injective at a fixed bound: two actions with equal natural forms are equal. -/
theorem eraseAct_inj {D : ℕ} {a a' : AgentAct (Fin D)} (h : eraseAct a = eraseAct a') :
    a = a' := by
  cases a <;> cases a' <;> simp only [eraseAct, AgentAct.leave.injEq] at h <;>
    first | rfl | exact congrArg AgentAct.leave (Fin.ext h) | cases h

/-- `eraseDecision` is injective at a fixed bound: two decisions with equal natural forms are equal. -/
theorem eraseDecision_inj {p : GraphAgentProgram} {D : ℕ}
    {x y : Fin p.states × p.Mem D × AgentAct (Fin D)} (h : eraseDecision x = eraseDecision y) :
    x = y := by
  obtain ⟨s1, m1, a1⟩ := x
  obtain ⟨s2, m2, a2⟩ := y
  simp only [eraseDecision, Prod.mk.injEq] at h
  obtain ⟨rfl, hm, ha⟩ := h
  rw [eraseLight_inj hm, eraseAct_inj ha]

/-- For `D ≤ D'`, erasing a decision lifted to the bound `D'` (state kept, light and action lifted) gives the same natural decision as erasing the original. -/
theorem eraseDecision_lift {p : GraphAgentProgram} {D D' : ℕ} (h : D ≤ D')
    (d : Fin p.states × p.Mem D × AgentAct (Fin D)) :
    eraseDecision (p := p) (D := D') (d.1, liftLight h d.2.1, liftAct h d.2.2) =
      eraseDecision d := by
  simp only [eraseDecision, eraseLight_liftLight, eraseAct_liftAct]

/-- Two natural views are equal when their fields agree, the arrival ports along the equality
of the degrees. -/
theorem naturalView_eq {p : GraphAgentProgram} {x y : NaturalView p}
    (he : x.entry = y.entry) (hd : x.degree = y.degree)
    (ha : ∀ j : Fin x.degree, x.arrival j = y.arrival (Fin.cast hd j))
    (ho : x.own = y.own) (hs : x.others = y.others) (hb : x.board = y.board)
    (hx : x.extra = y.extra) (hn : x.node = y.node) : x = y := by
  obtain ⟨e1, d1, a1, o1, s1, b1, x1, n1⟩ := x
  obtain ⟨e2, d2, a2, o2, s2, b2, x2, n2⟩ := y
  simp only at he hd ho hs hb hx hn
  subst hd he ho hs hb hx hn
  have : a1 = a2 := funext fun j => ha j
  subst this
  rfl

/-- **Related views have the same natural view.** -/
theorem eraseView_of_snapRel {p : GraphAgentProgram} {D D' : ℕ} (h : D ≤ D')
    {snap : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ}
    {snap' : AgentSnap (Fin p.agents) (p.Mem D') (Fin D') ℕ ℕ}
    (hr : SnapRel h snap snap') (hv : snap.degree ≤ D) (hv' : snap'.degree ≤ D') :
    eraseView snap' hv' = eraseView snap hv := by
  refine naturalView_eq ?_ hr.degree ?_ ?_ ?_ hr.board hr.extra hr.node
  · show snap'.entry.map Fin.val = snap.entry.map Fin.val
    rw [hr.entry]
    cases snap.entry <;> rfl
  · intro j
    have hj : j.val < snap.degree := hr.degree ▸ j.isLt
    exact congrArg Fin.val (hr.arrival ⟨j.val, lt_of_lt_of_le hj hv⟩ hj)
  · show eraseLight snap'.own = eraseLight snap.own
    rw [hr.own, eraseLight_liftLight]
  · funext a
    show (snap'.others a).map eraseLight = (snap.others a).map eraseLight
    rw [hr.others a]
    cases snap.others a with
    | none => rfl
    | some m => exact congrArg some (eraseLight_liftLight h m)

/-- If a view at bound `D` is related (`SnapRel`) to a view at a bound `D'` with `D ≤ D'`, the degree of the second view is at most `D'`. -/
theorem snapRel_degree_le {p : GraphAgentProgram} {D D' : ℕ} {h : D ≤ D'}
    {snap : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ}
    {snap' : AgentSnap (Fin p.agents) (p.Mem D') (Fin D') ℕ ℕ}
    (hr : SnapRel h snap snap') : snap'.degree ≤ D' :=
  hr.degree ▸ le_trans hr.degree_le h

/-! ## Item 1: `degreeBlind_of_natural` -/

/-- **A program given by one `D`-independent rule on the natural views is blind.** -/
theorem degreeBlind_of_natural (p : GraphAgentProgram)
    (I : NatLight p) (C : Fin p.states → NaturalView p → NatDecision p)
    (hi : ∀ D, eraseLight (p.initLight D) = I)
    (hc : ∀ D s (v : AgentSnap (Fin p.agents) (p.Mem D) (Fin D) ℕ ℕ) (hv : v.degree ≤ D),
      eraseDecision (p.compute D s v) = C s (eraseView v hv)) :
    p.DegreeBlind := by
  refine ⟨fun D D' h => ?_, fun D D' h s snap snap' hr => ?_⟩
  · exact eraseLight_inj (by rw [hi, eraseLight_liftLight, hi])
  · refine eraseDecision_inj ?_
    rw [eraseDecision_lift, hc D' s snap' (snapRel_degree_le hr),
      eraseView_of_snapRel h hr hr.degree_le, hc D s snap hr.degree_le]

/-- **An algorithm whose program is blind and whose output is one `D`-independent rule on the
natural views is blind.** -/
theorem _root_.MobilityMatters.Assemble.GraphAgents.GraphAgentAlgorithm.degreeBlind_of_natural
    (a : GraphAgentAlgorithm) (hp : a.program.DegreeBlind)
    (O : Fin a.program.states → NaturalView a.program → AgentOutput)
    (ho : ∀ D s (v : AgentSnap (Fin a.program.agents) (a.program.Mem D) (Fin D) ℕ ℕ)
      (hv : v.degree ≤ D), (a.output D).produce s v = O s (eraseView v hv)) :
    a.DegreeBlind := by
  refine ⟨hp, fun D D' h s snap snap' hr => ?_⟩
  rw [ho D' s snap' (snapRel_degree_le hr), eraseView_of_snapRel h hr hr.degree_le,
    ← ho D s snap hr.degree_le]

/-- The rule "return through the entry port" on numbers. -/
def natBackAct : Option ℕ → AgentAct ℕ
  | some q => .leave q
  | none => .stay

/-- Erasing the action "return through the entry port" (`backAct x`) gives `natBackAct` of the entry port read as a number. -/
theorem eraseAct_backAct {D : ℕ} (x : Option (Fin D)) :
    eraseAct (backAct x) = natBackAct (x.map Fin.val) := by
  cases x <;> rfl

/-- `stayProgram` is an instance of `degreeBlind_of_natural` (the rule keeps the light, stays). -/
theorem stayProgram_degreeBlind_of_natural : stayProgram.DegreeBlind :=
  degreeBlind_of_natural stayProgram (eraseLight (stayProgram.initLight 0))
    (fun s v => (s, v.own, .stay)) (fun _ => rfl) (fun _ _ _ _ => rfl)

/-- `backtrackProgram` is an instance of `degreeBlind_of_natural` (the rule keeps the light and
returns through the numerical entry port). -/
theorem backtrackProgram_degreeBlind_of_natural : backtrackProgram.DegreeBlind :=
  degreeBlind_of_natural backtrackProgram (eraseLight (backtrackProgram.initLight 0))
    (fun s v => (s, v.own, natBackAct v.entry)) (fun _ => rfl) (fun D s v _ => by
      show (s, eraseLight v.own, eraseAct (backAct v.entry)) =
        (s, eraseLight v.own, natBackAct (v.entry.map Fin.val))
      rw [eraseAct_backAct])

/-- The output that says nothing. -/
def silentOutput : AgentOutput := { bfs := none, mst := none, flag := none, count := none }

/-- The stay program with the output that says nothing. -/
def stayAlgorithm : GraphAgentAlgorithm where
  program := stayProgram
  output _ := { produce := fun _ _ => silentOutput }

/-- The backtrack program whose output flags whether the agent has moved (a view-dependent
output channel). -/
def backtrackAlgorithm : GraphAgentAlgorithm where
  program := backtrackProgram
  output _ := { produce := fun _ v => { silentOutput with flag := some v.entry.isSome } }

theorem stayAlgorithm_degreeBlind : stayAlgorithm.DegreeBlind :=
  stayAlgorithm.degreeBlind_of_natural stayProgram_degreeBlind_of_natural
    (fun _ _ => silentOutput) (fun _ _ _ _ => rfl)

theorem backtrackAlgorithm_degreeBlind : backtrackAlgorithm.DegreeBlind :=
  backtrackAlgorithm.degreeBlind_of_natural backtrackProgram_degreeBlind_of_natural
    (fun _ v => { silentOutput with flag := some v.entry.isSome }) (fun _ _ v _ => by
      show ({ silentOutput with flag := some v.entry.isSome } : AgentOutput) =
        { silentOutput with flag := some (v.entry.map Fin.val).isSome }
      rw [Option.isSome_map])

end

end MobilityMatters.Assemble.GraphAgents.DegreeKnowledge
