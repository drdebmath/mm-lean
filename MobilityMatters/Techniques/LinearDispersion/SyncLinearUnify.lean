module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearPhases

@[expose] public section

/-!
# Phase U of the staged rule: the two tours (hub task 7611)

`SyncLinearDesign` reduces general-start synchronous dispersion in `O(k)` rounds to eight named
obligations about the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1 p. 21
(Theorem 8.1; merging idea p. 20), never the printed algorithm**.  This file treats the second one,
`UnifyOk`: in phase U the settled robot with the root flag walks over its tree twice.  The first tour
counts the nodes and the unsettled robots and writes a new tree into the scratch pointers.  If it counts
`2N` robots, the component is frozen.  Otherwise the second tour commits the new tree, collects the
unsettled robots at the root, and the one with the least identifier becomes the leader; if there is no
unsettled robot, all robots of the component become neutral.

**`UnifyOk` is proved as it is stated** (`unifyOk`), for every synchronous run and every stage.  The proof
needs the clause on the roots, `Snap.RootTop`: the settled robot with the root flag has no parent pointer and
no link.  Since hub task 7729 it is the field `top` of `Snap.Forest`, so `StageInv` contains it and `Unified`
gives it back.  Without this clause the conclusion fails for a run of `core` from a snapshot with two robots
that satisfies every other clause of `StageInv` (`unified_fails_without_rootTop`).

## Status

| source | Lean name | status |
|---|---|---|
| obligation 2, `UnifyOk`, all stages | `unifyOk` | PROVED (no hypothesis; `UnifyOk` itself assumes a synchronous run and `StageInv` at the start of the stage) |
| the same for a run from any snapshot | `phaseU` | PROVED (hypotheses: `StageInv`, distinct identifiers) |
| the same, robot by robot; the root of an active tree has no sibling pointer, its leader no event | `phaseU_fate` (with `Fate`, `Act.topSib`, `Act.leadEv`) | PROVED (the same hypotheses) |
| obligation 2 in the first stage | `unify_zero` | PROVED (synchronous run, no other hypothesis) |
| the pointer invariant after phase U, with the clause on the roots | `forest'` | PROVED (hypotheses: `Forest` before, same graph, no leader before, `Fate` for every robot) |
| `StageInv` without the clause on the roots does not give `Unified` | `unified_fails_without_rootTop` | PROVED (one snapshot with two robots, `N = 1`; the snapshot is not claimed to occur in a run) |
| each component is a tree, depth-first tree of a tour | `Tr`, `Depth`, `RepE`, `Tr.exists_tour` | PROVED (hypothesis: `Forest`) |
| state at a slot boundary of the first and of the second tour | `A1`, `D1`, `A2` | DEFINED |
| the first tour | `Ctx.tour1` | PROVED (hypotheses in `Ctx`) |
| the second tour | `Ctx.tour2` | PROVED (hypotheses in `Ctx`) |
| one component at the end of phase U: frozen, neutral or active | `Ctx.outcome` | PROVED (hypotheses in `Ctx`, distinct identifiers) |
| components do not see each other | `separate` | PROVED (hypothesis: in the separated runs all robots stay on the nodes of their component) |
| the rule keeps the identifier | `core_id` | PROVED (no hypothesis) |

**How the proof goes.**  `CRun` is a run in which the robots of a set see only each other; the order of
the co-located lights is left open.  In such a run of one component the tours are followed by induction
on the depth-first tree (`Kids`), two slots for each node.  Then all robots stay on the nodes of their own
component, so the real run is the separated one (`separate`), and the pointer invariant is read off the
new child lists (`forest'`).

**Evidence before the proof** (not a proof).  `core` was run from random snapshots with the other clauses of
`StageInv`: with `RootTop` 3150 of 3150 ended in `Unified`; with a flagged leaf that has a pointer 179 of 200 did not.

**Not covered.**  Phases G and L, and whether a snapshot like `lowRoot` occurs in a run.

No survey row follows from this file.

Moved from `Survey/Dispersion/SyncLinearUnify.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

namespace MobilityMatters.Survey.Dispersion.SyncLinearUnify

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.LinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule (toAct)

variable {n D k : ℕ}

/-! ## One round of `core` -/

/-- The clock of a labelled robot set to `t`; a neutral robot has none. -/
def stamp (t : ℕ) (a : Reg) : Reg := if a.role = .neu then a else { a with T := t }

theorem stamp_role (t : ℕ) (a : Reg) : (stamp t a).role = a.role := by unfold stamp; split <;> rfl
theorem stamp_of (t : ℕ) (a : Reg) (h : a.role ≠ .neu) : stamp t a = { a with T := t } :=
  ite_eq_right h
theorem stamp_neu (t : ℕ) (a : Reg) (h : a.role = .neu) : stamp t a = a := ite_eq_left h
theorem stamp_proj {α : Type} (f : Reg → α) (hf : ∀ (a : Reg) t, f { a with T := t } = f a) (t : ℕ)
    (a : Reg) : f (stamp t a) = f a := by
  unfold stamp; split
  · rfl
  · exact hf a t

theorem tick_lt (a : Reg) (h : a.T + 1 < G0 a.N) : tick a = { a with T := a.T + 1 } := by
  have h1 : a.T + 1 ≠ SyncLinearDesign.LE a.N := by unfold SyncLinearDesign.LE L2 L1 L0; omega
  have h2 : a.T + 1 ≠ L0 a.N := by unfold L0; omega
  have h3 : a.T + 1 ≠ G0 a.N := by omega
  simp [tick, h1, h2, h3]

theorem tick_end (a : Reg) (h : a.T + 1 = G0 a.N) : tick a = SyncLinearDesign.norm { a with T := a.T + 1 } := by
  have h1 : a.T + 1 ≠ SyncLinearDesign.LE a.N := by unfold SyncLinearDesign.LE L2 L1 L0; omega
  have h1' : G0 a.N ≠ SyncLinearDesign.LE a.N := by omega
  simp [tick, h, h1']

/-- `core` for a labelled robot that does not begin the first tour in this round. -/
theorem core_reduce (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (hf : o.fresh = false)
    (hn : o.role ≠ .neu) (h2 : (o.T == 0 && o.role == .stl && o.rec0.root) = false) :
    core deg rv o co =
      (let x := match o.role with
        | .lead => leader deg rv o co (o.T % 8)
        | .free => freeStep deg rv o co (o.T % 8)
        | _ => if o.walk then walker rv o co (o.T % 8) else settler o co (o.T % 8)
      if x.1.role == .neu then x else (tick x.1, x.2)) := by
  have hn' : (o.role == .neu) = false := by simpa using hn
  unfold core
  simp only [hf, hn', h2, Bool.false_eq_true, ite_false]
  rfl

theorem core_of_free (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (hf : o.fresh = false)
    (hr : o.role = .free) (x : Out) (hx : freeStep deg rv o co (o.T % 8) = x)
    (hn : x.1.role ≠ .neu) : core deg rv o co = (tick x.1, x.2) := by
  rw [core_reduce deg rv o co hf (by rw [hr]; decide) (by simp [hr])]
  simp only [hr, hx]
  exact ite_eq_right (by simpa using hn)

theorem core_of_stl (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (hf : o.fresh = false)
    (hr : o.role = .stl) (h0 : o.T = 0 → o.rec0.root = false) (x : Out)
    (hx : (if o.walk then walker rv o co (o.T % 8) else settler o co (o.T % 8)) = x) :
    core deg rv o co = if x.1.role = .neu then x else (tick x.1, x.2) := by
  have h2 : (o.T == 0 && o.role == .stl && o.rec0.root) = false := by
    by_cases h3 : o.T = 0
    · simp [h0 h3]
    · simp [h3]
  rw [core_reduce deg rv o co hf (by rw [hr]; decide) h2]
  simp only [hr, hx]
  simp

/-- A settled robot at rest, with one home. -/
structure RestS (a : Reg) : Prop where
  role : a.role = .stl
  fresh : a.fresh = false
  walk : a.walk = false
  two : a.two = false
  trip : a.trip = 0
  cmd : a.cmd = .no
  here : a.here = 1

/-- An unsettled robot at rest. -/
structure RestF (a : Reg) : Prop where
  role : a.role = .free
  fresh : a.fresh = false
  walk : a.walk = false
  transit : a.transit = false
  probe : a.probe = 0
  claim : a.claim = 0
  trip : a.trip = 0
  cmd : a.cmd = .no

/-- A leader at rest. -/
structure RestL (a : Reg) : Prop where
  role : a.role = .lead
  fresh : a.fresh = false
  walk : a.walk = false
  mode : a.mode = .idle
  probe : a.probe = 0
  claim : a.claim = 0
  trip : a.trip = 0
  cmd : a.cmd = .no
  carry : a.carry = false
  mv : a.mv = none
  dmv : a.dmv = 0
  got : a.got = false

/-- A neutral robot. -/
structure RestN (a : Reg) : Prop where
  role : a.role = .neu
  fresh : a.fresh = false
  walk : a.walk = false
  trip : a.trip = 0
  cmd : a.cmd = .no

theorem find_none {l : List Reg} {p : Reg → Bool} (h : ∀ b ∈ l, p b = false) :
    l.find? p = none := List.find?_eq_none.2 fun b hb => by simp [h b hb]

theorem find_one {l : List Reg} {p : Reg → Bool} {W : Reg} (hW : W ∈ l) (hp : p W = true)
    (h : ∀ b ∈ l, p b = true → b = W) : l.find? p = some W := by
  cases hf : l.find? p with
  | none => exact absurd hp (by simpa using List.find?_eq_none.1 hf W hW)
  | some b => rw [h b (List.mem_of_find?_eq_some hf) (List.find?_some hf)]

variable (deg : ℕ) (rv : ℕ → ℕ)

theorem settlerRest_eq (o : Reg) (co : List Reg) (r : ℕ) (hT : o.T < L0 o.N)
    (hc : ∀ b ∈ co, b.trip = 0) : settlerRest o co r = (o, none) := by
  have h1 : (co.find? fun b => b.role == .stl && b.trip == 1 && b.lab == o.lab && b.here == 2)
      = none := find_none fun b hb => by simp [hc b hb]
  have h2 : ¬ L0 o.N ≤ o.T := by omega
  unfold settlerRest
  simp only [h2, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
  split
  · rename_i b hb
    split at hb
    · rw [h1] at hb; cases hb
    · cases hb
  · rfl

theorem core_stl (o : Reg) (co : List Reg) (h : RestS o) (h0 : o.T = 0 → o.rec0.root = false)
    (hT : o.T < L0 o.N) (hc : ∀ b ∈ co, b.trip = 0 ∧ b.cmd = .no) :
    core deg rv o co = (tick o, none) := by
  have h1 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == o.lab)) = none :=
    find_none fun b hb => by simp [(hc b hb).2]
  have h2 : (o.T == 0 && o.role == .stl && o.rec0.root) = false := by
    by_cases h3 : o.T = 0
    · simp [h0 h3]
    · simp [h3]
  rw [core_of_stl deg rv o co h.fresh h.role h0 (o, none)]
  · simp [h.role]
  · simp [h.walk, settler, h.two, h.trip, settlerOne, h1,
      settlerRest_eq o co _ hT fun b hb => (hc b hb).1, h.cmd]

/-- The commands of phase U. -/
def UCmd (c : Cmd) : Prop := c = .enter ∨ c = .f2 ∨ c = .commit ∨ c = .neut

theorem applyCmd_T (a L : Reg) (t : ℕ) (hL : UCmd L.cmd) (h : a.role ≠ .neu) :
    applyCmd (stamp t a) L = stamp t (applyCmd a L) := by
  rw [stamp_of _ _ h]
  rcases hL with h1 | h1 | h1 | h1 <;> simp only [applyCmd, h1, setRec, recHere]
  · by_cases h2 : a.here = 2 <;> simp [h2, stamp, h]
  · by_cases h2 : a.here = 2 <;> simp [h2, stamp, h]
  · by_cases h2 : a.here = 2 <;> simp [h2, stamp, h]
  · simp [neuReg, stamp]

theorem core_cmd (o W : Reg) (co : List Reg) (h : RestS o) (h0 : o.T ≠ 0)
    (hT : o.T < L0 o.N) (hW : W ∈ co) (hw : W.walk = true) (hu : UCmd W.cmd)
    (hc : ∀ b ∈ co, b.trip = 0 ∧ (b.cmd ≠ .no → b = W)) :
    core deg rv o co = (if (applyCmd o W).role = .neu then applyCmd o W else tick (applyCmd o W),
      none) := by
  have h1 : (co.find? fun b => (b.walk || b.role == .lead || b.role == .stl) && b.cmd != .no &&
      b.cmd != .take && b.cmd != .unpair && (b.walk || b.lab == o.lab)) = some W := by
    refine find_one hW ?_ fun b hb hp => (hc b hb).2 ?_
    · rcases hu with h1 | h1 | h1 | h1 <;> simp [hw, h1]
    · intro h2; simp [h2] at hp
  have h2 : (o.T == 0 && o.role == .stl && o.rec0.root) = false := by simp [h0]
  have h3 : (W.cmd == .pair) = false := by rcases hu with h1 | h1 | h1 | h1 <;> simp [h1]
  have hNT : (applyCmd o W).role ≠ .neu →
      (applyCmd o W).T = o.T ∧ (applyCmd o W).N = o.N ∧ (applyCmd o W).role = .stl := by
    intro h4
    rcases hu with h5 | h5 | h5 | h5 <;>
      simp_all [applyCmd, setRec, h.here, h.role, neuReg]
  by_cases h4 : (applyCmd o W).role = .neu
  · rw [core_of_stl deg rv o co h.fresh h.role (fun h => absurd h h0) (applyCmd o W, none)]
    · simp [h4]
    · simp [h.walk, settler, h.two, h.trip, settlerOne, h1, h3, h.cmd, h4]
  · obtain ⟨h5, h6, h7⟩ := hNT h4
    rw [core_of_stl deg rv o co h.fresh h.role (fun h => absurd h h0) (applyCmd o W, none)]
    · simp [h4]
    · simp [h.walk, settler, h.two, h.trip, settlerOne, h1, h3, h.cmd, h4,
        settlerRest_eq (applyCmd o W) co _ (by rw [h5, h6]; exact hT) fun b hb => (hc b hb).1]

theorem core_neu (o : Reg) (co : List Reg) (h : RestN o) (hc : ∀ b ∈ co, b.cmd ≠ .take) :
    core deg rv o co = (o, none) := by
  have h1 : (co.find? fun b => b.role == .lead && b.cmd == .take) = none :=
    find_none fun b hb => by simp [hc b hb]
  simp [core, h.fresh, h.role, neutralStep, h1]

/-- An unsettled robot at rest with no carrying walker beside it. -/
theorem core_free (o : Reg) (co : List Reg) (h : RestF o)
    (hc : ∀ b ∈ co, (b.walk = true → b.carry = false ∧ (o.T % 8 = 1 → b.fini = false)) ∧
      (b.role = .lead → RestL b)) :
    core deg rv o co = (tick o, none) := by
  have h1 : (if (o.T % 8 == 1) = true then
      co.find? fun b => b.walk && b.mode == .t2end && b.fini else none) = none := by
    split
    · rename_i h2
      refine find_none fun b hb => ?_
      by_cases h3 : b.walk = true
      · simp [((hc b hb).1 h3).2 (by simpa using h2)]
      · simp [h3]
    · rfl
  have key : freeStep deg rv o co (o.T % 8) = (o, none) := by
    unfold freeStep
    simp only [h.transit, h.probe, h1, Bool.false_eq_true, ite_false]
    cases hf : co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry) with
    | none => simp
    | some b =>
      have hb := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      have h2 : ¬ (b.walk = true ∧ b.carry = true) := fun h3 => by
        rw [((hc b hb).1 h3.1).1] at h3; exact absurd h3.2 (by simp)
      have h4 : b.role = .lead := by
        by_contra h5
        simp [h5] at hp
        exact h2 hp
      have h5 := (hc b hb).2 h4
      simp [h5.walk, follow, h5.cmd, h5.probe, h5.claim, h5.carry]
  exact core_of_free deg rv o co h.fresh h.role _ key (by rw [h.role]; decide)

/-- An unsettled robot follows a carrying walker. -/
theorem core_carry (o W : Reg) (co : List Reg) (h : RestF o) (hW : W ∈ co) (hw : W.walk = true)
    (hca : W.carry = true) (hf : W.mode ≠ .t2end)
    (hc : ∀ b ∈ co, b ≠ W → b.walk = false ∧ b.role ≠ .lead) :
    core deg rv o co = (tick { o with lab := W.lab }, if o.T % 8 = 7 then W.mv else none) := by
  have h1 : (if (o.T % 8 == 1) = true then
      co.find? fun b => b.walk && b.mode == .t2end && b.fini else none) = none := by
    split
    · refine find_none fun b hb => ?_
      by_cases h3 : b = W
      · subst h3; simp [hf]
      · simp [(hc b hb h3).1]
    · rfl
  have h2 : (co.find? fun b => (b.role == .lead && b.lab == o.lab) || (b.walk && b.carry))
      = some W := by
    refine find_one hW (by simp [hw, hca]) fun b hb hp => ?_
    by_contra h3
    simp [(hc b hb h3).1, (hc b hb h3).2] at hp
  refine core_of_free deg rv o co h.fresh h.role ({ o with lab := W.lab }, if o.T % 8 = 7 then W.mv else none) ?_
    (by simp [h.role])
  unfold freeStep
  simp only [h.transit, h.probe, h1, h2, Bool.false_eq_true, ite_false]
  by_cases h7 : o.T % 8 = 7 <;> simp [hw, h7]

/-- The unsettled robot with the least identifier becomes the leader. -/
theorem core_elect (o W : Reg) (co : List Reg) (h : RestF o) (hW : W ∈ co) (hw : W.walk = true)
    (hf : W.mode = .t2end) (hi : W.fini = true) (hT : o.T % 8 = 1)
    (hc : ∀ b ∈ co, b ≠ W → b.walk = false) :
    core deg rv o co = (tick (if (∃ b ∈ co, b.role = .free ∧ b.id < o.id) then
        { o with lab := W.lab } else
        { o with lab := W.lab, role := .lead, mode := .idle, s := W.cs + W.cf, t := W.cs }),
      none) := by
  have h1 : (co.find? fun b => b.walk && b.mode == .t2end && b.fini) = some W := by
    refine find_one hW (by simp [hw, hf, hi]) fun b hb hp => ?_
    by_contra h3
    simp [hc b hb h3] at hp
  have hT' : ¬ (5 ≤ o.T % 8) := by omega
  by_cases h4 : ∃ b ∈ co, b.role = .free ∧ b.id < o.id
  · have h5 : (co.any fun c => c.role == .free && decide (c.id < o.id)) = true := by
      simpa using h4
    rw [ite_eq_left h4]
    refine core_of_free deg rv o co h.fresh h.role ({ o with lab := W.lab }, none) ?_
      (by simp [h.role])
    simp [freeStep, h.transit, h.probe, hT, h1, h5]
  · have h5 : (co.any fun c => c.role == .free && decide (c.id < o.id)) = false := by
      rw [Bool.eq_false_iff]; intro h6; exact h4 (by simpa using h6)
    rw [ite_eq_right h4]
    refine core_of_free deg rv o co h.fresh h.role
      ({ o with lab := W.lab, role := .lead, mode := .idle, s := W.cs + W.cf, t := W.cs }, none) ?_
      (by simp)
    simp [freeStep, h.transit, h.probe, hT, h1, h5]

theorem core_lead (o : Reg) (co : List Reg) (h : RestL o) (hT : o.T < G0 o.N) :
    core deg rv o co = (tick o, none) := by
  have h1 : (o.T == G0 o.N) = false := by simp; omega
  have h2 : (o.T == L0 o.N) = false := by simp; unfold L0; omega
  have key : leader deg rv o co (o.T % 8) = (o, none) := by
    unfold leader
    by_cases h7 : o.T % 8 = 7
    · have h8 : ({ o with
          dep := newDep o
          claim := if o.claim == 1 then 3 else if o.claim == 2 then 4 else o.claim
          mv := none, cmd := .no, dmv := 0, got := false } : Reg) = o := by
        apply Reg.ext <;> simp [newDep, h.mv, h.claim, h.cmd, h.dmv, h.got]
      have h9 : (o.probe == 2) = false := by simp [h.probe]
      have h10 : (o.probe == 1) = false := by simp [h.probe]
      simp only [h9, h10, h7, h.mv, beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      exact congrArg (fun a => (a, (none : Option ℕ))) h8
    · simp [h.probe, h7, leadStart, h1, h2, h.claim, h.mode, linkStep]
  rw [core_reduce deg rv o co h.fresh (by rw [h.role]; decide) (by simp [h.role])]
  simp only [h.role, key]
  simp

/-- The walker does nothing in rounds 1 to 6. -/
theorem core_walk_mid (o : Reg) (co : List Reg) (hr : o.role = .stl) (hf : o.fresh = false)
    (hw : o.walk = true) (h0 : o.T % 8 ≠ 0) (h7 : o.T % 8 ≠ 7) :
    core deg rv o co = (tick o, none) := by
  rw [core_of_stl deg rv o co hf hr (fun h => absurd (by rw [h]) h0) (o, none)]
  · simp [hr]
  · simp [walker, h0, h7, hw]

/-- The register of the walker after its move. -/
def fin' (W : Reg) : Reg := { W with dep := newDep W, mv := none, cmd := .no, dmv := 0 }

theorem core_walk_end (o : Reg) (co : List Reg) (hr : o.role = .stl) (hf : o.fresh = false)
    (hw : o.walk = true) (h7 : o.T % 8 = 7) :
    core deg rv o co = (tick (fin' o), o.mv) := by
  rw [core_of_stl deg rv o co hf hr (fun h => by rw [h] at h7; simp at h7) (fin' o, o.mv)]
  · simp [hr, fin']
  · simp [walker, h7, hw, fin']

/-! ## Runs of one component

`CRun` is a run of `core` in which each robot of a set `C` sees only the robots of `C`.  The order of
the co-located lights is left open. -/

/-- The node after a move by the port `m`. -/
def go (G : PortGraph (Fin n) D) (v : Fin n) (m : Option ℕ) : Fin n := stepTo G v (toAct D m)

theorem go_none (G : PortGraph (Fin n) D) (v : Fin n) : go G v none = v := rfl

open Classical in
/-- The registers of the robots of `C` beside `i`. -/
noncomputable def besides (C : Fin k → Prop) (pos : Fin k → Fin n) (reg : Fin k → Reg) (i : Fin k) :
    Multiset Reg :=
  (Finset.univ.filter fun j => C j ∧ j ≠ i ∧ pos j = pos i).val.map reg

/-- A run of the rule in which the robots of `C` see only each other. -/
def CRun (G : PortGraph (Fin n) D) (C : Fin k → Prop) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) : Prop :=
  ∀ t i, C i → ∃ L : List Reg, (L : Multiset Reg) = besides C (pos t) (reg t) i ∧
    reg (t + 1) i = (core (G.degree (pos t i)) (revN (G.rev (pos t i))) (reg t i) L).1 ∧
    pos (t + 1) i =
      go G (pos t i) (core (G.degree (pos t i)) (revN (G.rev (pos t i))) (reg t i) L).2

theorem mem_besides {C : Fin k → Prop} {pos : Fin k → Fin n} {reg : Fin k → Reg} {i : Fin k}
    {L : List Reg} (hL : (L : Multiset Reg) = besides C pos reg i) (b : Reg) :
    b ∈ L ↔ ∃ j, C j ∧ j ≠ i ∧ pos j = pos i ∧ reg j = b := by
  rw [← Multiset.mem_coe, hL]
  simp [besides, and_assoc]

open Classical in
theorem count_besides {C : Fin k → Prop} {pos : Fin k → Fin n} {reg : Fin k → Reg} {i : Fin k}
    {L : List Reg} (hL : (L : Multiset Reg) = besides C pos reg i) (p : Reg → Bool) :
    (L.filter p).length =
      (Finset.univ.filter fun j => C j ∧ j ≠ i ∧ pos j = pos i ∧ p (reg j) = true).card := by
  have h1 : (L.filter p).length = Multiset.card (Multiset.filter (fun b => p b = true) (L : Multiset Reg)) := by
    simp
  rw [h1, hL, besides, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.filter_filter]
  exact congrArg Finset.card (Finset.filter_congr fun j _ => by simp [and_assoc])

/-- Robots at rest that are not leaders. -/
def Low (N : ℕ) (a : Reg) : Prop := (RestS a ∧ a.N = N) ∨ (RestF a ∧ a.N = N) ∨ RestN a

/-- Robots at rest. -/
def Rest (N : ℕ) (a : Reg) : Prop := Low N a ∨ (RestL a ∧ a.N = N)

theorem RestS.stamp {a : Reg} (h : RestS a) (t : ℕ) : RestS (stamp t a) := by
  rw [stamp_of _ _ (by rw [h.role]; decide)]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
theorem RestF.stamp {a : Reg} (h : RestF a) (t : ℕ) : RestF (stamp t a) := by
  rw [stamp_of _ _ (by rw [h.role]; decide)]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩
theorem RestL.stamp {a : Reg} (h : RestL a) (t : ℕ) : RestL (stamp t a) := by
  rw [stamp_of _ _ (by rw [h.role]; decide)]
  exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12⟩
theorem RestN.stamp {a : Reg} (h : RestN a) (t : ℕ) : RestN (stamp t a) := by
  rwa [stamp_neu _ _ h.role]

theorem Low.stamp {N : ℕ} {a : Reg} (h : Low N a) (t : ℕ) : Low N (stamp t a) := by
  rcases h with h | h | h
  · exact Or.inl ⟨h.1.stamp t, by rw [stamp_proj Reg.N (fun _ _ => rfl)]; exact h.2⟩
  · exact Or.inr (Or.inl ⟨h.1.stamp t, by rw [stamp_proj Reg.N (fun _ _ => rfl)]; exact h.2⟩)
  · exact Or.inr (Or.inr (h.stamp t))

theorem Rest.stamp {N : ℕ} {a : Reg} (h : Rest N a) (t : ℕ) : Rest N (stamp t a) := by
  rcases h with h | h
  · exact Or.inl (h.stamp t)
  · exact Or.inr ⟨h.1.stamp t, by rw [stamp_proj Reg.N (fun _ _ => rfl)]; exact h.2⟩

/-- What a robot at rest shows to the others. -/
theorem Low.calm {N : ℕ} {a : Reg} (h : Low N a) :
    a.walk = false ∧ a.role ≠ .lead ∧ a.trip = 0 ∧ a.cmd = .no := by
  rcases h with h | h | h
  · exact ⟨h.1.walk, by rw [h.1.role]; decide, h.1.trip, h.1.cmd⟩
  · exact ⟨h.1.walk, by rw [h.1.role]; decide, h.1.trip, h.1.cmd⟩
  · exact ⟨h.walk, by rw [h.role]; decide, h.trip, h.cmd⟩

theorem Rest.calm {N : ℕ} {a : Reg} (h : Rest N a) :
    a.walk = false ∧ (a.role = .lead → RestL a) ∧ a.trip = 0 ∧ a.cmd = .no := by
  rcases h with h | h
  · exact ⟨h.calm.1, fun h1 => absurd h1 h.calm.2.1, h.calm.2.2⟩
  · exact ⟨h.1.walk, fun _ => h.1, h.1.trip, h.1.cmd⟩

theorem tick_stamp {N u : ℕ} {a : Reg} (hr : a.role ≠ .neu) (hN : a.N = N) (hu : u + 1 < G0 N) :
    tick (stamp u a) = stamp (u + 1) a := by
  rw [stamp_of _ _ hr, stamp_of _ _ hr, tick_lt _ (by simpa [hN] using hu)]

theorem lt_L0 {u N : ℕ} (h : u < G0 N) : u < L0 N := by unfold L0; omega

/-- A robot at rest among robots at rest: only its clock changes. -/
theorem rest_core (deg : ℕ) (rv : ℕ → ℕ) {N u : ℕ} {a : Reg} {L : List Reg} (ha : Rest N a)
    (hu : u < G0 N) (h0 : u = 0 → a.role = .stl → a.rec0.root = false)
    (hL : ∀ b ∈ L, Rest N b) :
    core deg rv (stamp u a) L = (if a.role = .neu then a else tick (stamp u a), none) := by
  rcases ha with (h | h | h) | h
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_stl deg rv _ L (h.1.stamp u) _ _ fun b hb => (hL b hb).calm.2.2]
    · intro h1
      rw [stamp_of _ _ hr] at h1 ⊢
      exact h0 h1 h.1.role
    · rw [stamp_of _ _ hr]; simpa [h.2] using lt_L0 hu
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_free deg rv _ L (h.1.stamp u) fun b hb =>
      ⟨fun h1 => absurd h1 (by simp [(hL b hb).calm.1]), (hL b hb).calm.2.1⟩]
  · rw [ite_eq_left h.role, stamp_neu _ _ h.role, core_neu deg rv a L h fun b hb => by
      rw [(hL b hb).calm.2.2.2]; decide]
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_lead deg rv _ L (h.1.stamp u)
      (by rw [stamp_of _ _ hr]; simpa [h.2] using hu)]

/-- A walker during a slot. -/
structure GoodW (N : ℕ) (W : Reg) : Prop where
  role : W.role = .stl
  fresh : W.fresh = false
  walk : W.walk = true
  trip : W.trip = 0
  N : W.N = N
  cmd : W.cmd = .no ∨ UCmd W.cmd
  mode : W.mode ≠ .t2end
  fini : W.fini = false

theorem GoodW.stamp {N : ℕ} {W : Reg} (h : GoodW N W) (t : ℕ) : GoodW N (stamp t W) := by
  rw [stamp_of _ _ (by rw [h.role]; decide)]; exact ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩

/-- What the walker `W` does to a robot at rest on its node. -/
def eff (W b : Reg) : Reg :=
  if b.role = .neu then b else
  if b.role = .free then (if W.carry = true then { b with lab := W.lab } else b)
  else if W.cmd = .no then b else applyCmd b W

theorem applyCmd_cases {a W : Reg} (ha : RestS a) (hu : UCmd W.cmd) :
    applyCmd a W = neuReg a.id ∨ ∃ l R, applyCmd a W = { a with lab := l, rec0 := R } := by
  rcases hu with h1 | h1 | h1 | h1
  · exact Or.inr ⟨a.lab, _, by simp only [applyCmd, h1, setRec, ha.here]; rfl⟩
  · exact Or.inr ⟨a.lab, _, by simp only [applyCmd, h1, setRec, ha.here]; rfl⟩
  · exact Or.inr ⟨W.lab, _, by simp only [applyCmd, h1, setRec, ha.here]; rfl⟩
  · exact Or.inl (by simp only [applyCmd, h1])

theorem restN_neuReg (i : ℕ) : RestN (neuReg i) := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem eff_low {N : ℕ} {W a : Reg} (hW : GoodW N W) (h : Low N a) : Low N (eff W a) := by
  rcases h with ⟨h, hN⟩ | ⟨h, hN⟩ | h
  · unfold eff
    rw [ite_eq_right (by rw [h.role]; decide), ite_eq_right (by rw [h.role]; decide)]
    split
    · exact Or.inl ⟨h, hN⟩
    · rename_i h1
      rcases applyCmd_cases h (hW.cmd.resolve_left h1) with h2 | ⟨l, R, h2⟩
      · rw [h2]; exact Or.inr (Or.inr (restN_neuReg _))
      · rw [h2]; exact Or.inl ⟨⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, hN⟩
  · unfold eff
    rw [ite_eq_right (by rw [h.role]; decide), ite_eq_left h.role]
    split
    · exact Or.inr (Or.inl ⟨⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, hN⟩)
    · exact Or.inr (Or.inl ⟨h, hN⟩)
  · unfold eff
    rw [ite_eq_left h.role]; exact Or.inr (Or.inr h)

theorem eff_eff {N : ℕ} {W a : Reg} (hW : GoodW N W) (h : Low N a) :
    eff W (eff W a) = eff W a := by
  rcases h with ⟨h, hN⟩ | ⟨h, hN⟩ | h
  · by_cases h1 : W.cmd = .no
    · simp [eff, h.role, h1]
    · have h2 : eff W a = applyCmd a W := by simp [eff, h.role, h1]
      rw [h2]
      rcases hW.cmd.resolve_left h1 with h3 | h3 | h3 | h3 <;>
        simp [eff, applyCmd, h3, setRec, recHere, h.here, h.role, neuReg]
  · by_cases h1 : W.carry = true <;> simp [eff, h.role, h1]
  · simp [eff, h.role]

section Rounds

variable {G : PortGraph (Fin n) D} {C : Fin k → Prop} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

/-- Positions `π` and registers `ρ`, up to the clock, at time `t`. -/
def Is (C : Fin k → Prop) (pos : ℕ → Fin k → Fin n) (reg : ℕ → Fin k → Reg) (t : ℕ)
    (π : Fin k → Fin n) (ρ : Fin k → Reg) : Prop :=
  ∀ i, C i → pos t i = π i ∧ reg t i = stamp t (ρ i)

/-- One round in which everybody rests. -/
theorem round_rest (hR : CRun G C pos reg) {N u : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is C pos reg u π ρ) (hl : ∀ i, C i → Rest N (ρ i)) (hu : u < G0 N)
    (h0 : u = 0 → ∀ i, C i → (ρ i).role = .stl → (ρ i).rec0.root = false) (i : Fin k) (hi : C i) :
    pos (u + 1) i = π i ∧
      reg (u + 1) i = if (ρ i).role = .neu then ρ i else tick (stamp u (ρ i)) := by
  obtain ⟨L, hL, h1, h2⟩ := hR u i hi
  have hs : ∀ b ∈ L, Rest N b := by
    intro b hb
    obtain ⟨j, hj, -, -, rfl⟩ := (mem_besides hL b).1 hb
    rw [(h j hj).2]; exact (hl j hj).stamp u
  rw [(h i hi).2, rest_core _ _ (hl i hi) hu (fun h3 => h0 h3 i hi) hs] at h1 h2
  exact ⟨h2.trans (h i hi).1, h1⟩

theorem round_rest' (hR : CRun G C pos reg) {N u : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is C pos reg u π ρ) (hl : ∀ i, C i → Rest N (ρ i)) (hu : u + 1 < G0 N)
    (h0 : u = 0 → ∀ i, C i → (ρ i).role = .stl → (ρ i).rec0.root = false) :
    Is C pos reg (u + 1) π ρ := by
  intro i hi
  obtain ⟨h1, h2⟩ := round_rest hR h hl (by omega) h0 i hi
  refine ⟨h1, h2.trans ?_⟩
  by_cases h3 : (ρ i).role = .neu
  · rw [ite_eq_left h3, stamp_neu _ _ h3]
  · rw [ite_eq_right h3]
    have h4 : (ρ i).N = N := by
      rcases hl i hi with (h4 | h4 | h4) | h4
      · exact h4.2
      · exact h4.2
      · exact absurd h4.role h3
      · exact h4.2
    exact tick_stamp h3 h4 hu

/-- Rest lasts until the end of phase U, where `norm` cleans the registers. -/
theorem rest_end (hR : CRun G C pos reg) {N u : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is C pos reg u π ρ) (hl : ∀ i, C i → Rest N (ρ i)) (hu : u < G0 N) (h0 : u ≠ 0) :
    (∀ t, u ≤ t → t < G0 N → Is C pos reg t π ρ) ∧
    ∀ i, C i → pos (G0 N) i = π i ∧
      reg (G0 N) i = if (ρ i).role = .neu then ρ i else SyncLinearDesign.norm (stamp (G0 N) (ρ i)) := by
  have key : ∀ d, u + d < G0 N → Is C pos reg (u + d) π ρ := by
    intro d
    induction d with
    | zero => exact fun _ => h
    | succ d ih =>
      exact fun hd => round_rest' (N := N) (u := u + d) hR (ih (by omega)) hl (by omega) fun h1 => by exfalso; omega
  refine ⟨fun t h1 h2 => ?_, fun i hi => ?_⟩
  · have := key (t - u) (by omega)
    rwa [show u + (t - u) = t by omega] at this
  · have h1 := key (G0 N - 1 - u) (by omega)
    rw [show u + (G0 N - 1 - u) = G0 N - 1 by omega] at h1
    obtain ⟨h2, h3⟩ := round_rest (N := N) hR h1 hl (by omega) (fun h1 => by omega) i hi
    rw [show G0 N - 1 + 1 = G0 N by omega] at h2 h3
    refine ⟨h2, h3.trans ?_⟩
    by_cases h4 : (ρ i).role = .neu
    · simp [h4]
    · have h5 : (ρ i).N = N := by
        rcases hl i hi with (h5 | h5 | h5) | h5
        · exact h5.2
        · exact h5.2
        · exact absurd h5.role h4
        · exact h5.2
      rw [ite_eq_right h4, ite_eq_right h4, stamp_of _ _ h4, stamp_of _ _ h4,
        tick_end _ (by simp only [h5]; omega)]
      simp only [show G0 N - 1 + 1 = G0 N by omega]

/-- One round of a robot at rest beside a walker. -/
theorem round_low (hR : CRun G C pos reg) {N u : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is C pos reg u π ρ) {w : Fin k} (hw : C w) (hW : GoodW N (ρ w))
    (hl : ∀ i, C i → i ≠ w → Low N (ρ i)) (hu : u + 1 < G0 N) (h0 : u ≠ 0)
    (i : Fin k) (hi : C i) (hiw : i ≠ w) :
    pos (u + 1) i = (if π i = π w ∧ (ρ i).role = .free ∧ (ρ w).carry = true ∧ u % 8 = 7 then
        go G (π w) (ρ w).mv else π i) ∧
      reg (u + 1) i = stamp (u + 1) (if π i = π w then eff (ρ w) (ρ i) else ρ i) := by
  obtain ⟨L, hL, h1, h2⟩ := hR u i hi
  rw [(h i hi).2] at h1 h2
  rw [(h i hi).1] at h1 h2
  have hWr : (ρ w).role ≠ .neu := by rw [hW.role]; decide
  have hb : ∀ b ∈ L, (b = stamp u (ρ w) ∧ π i = π w) ∨ Low N b := by
    intro b hb
    obtain ⟨j, hj, -, h4, rfl⟩ := (mem_besides hL b).1 hb
    by_cases h3 : j = w
    · subst h3
      rw [(h j hj).1, (h i hi).1] at h4
      exact Or.inl ⟨(h j hj).2, h4.symm⟩
    · rw [(h j hj).2]; exact Or.inr ((hl j hj h3).stamp u)
  have hwL : π i = π w → stamp u (ρ w) ∈ L := fun h3 =>
    (mem_besides hL _).2 ⟨w, hw, hiw.symm, by rw [(h w hw).1, (h i hi).1, h3], (h w hw).2⟩
  have hsW := hW.stamp u
  have hTu : ∀ a : Reg, a.role ≠ .neu → (stamp u a).T = u := fun a ha => by rw [stamp_of _ _ ha]
  generalize G.degree (π i) = deg at h1 h2
  generalize revN (G.rev (π i)) = rv at h1 h2
  rcases hl i hi hiw with ⟨ha, hN⟩ | ⟨ha, hN⟩ | ha
  · -- a settled robot
    have hr : (ρ i).role ≠ .neu := by rw [ha.role]; decide
    have hNs : (stamp u (ρ i)).N = N := by rw [stamp_proj Reg.N (fun _ _ => rfl)]; exact hN
    have hnf : ¬ (ρ i).role = .free := by rw [ha.role]; decide
    simp only [hnf, false_and, and_false, ite_false]
    have hLT : (stamp u (ρ i)).T < L0 (stamp u (ρ i)).N := by
      rw [hTu _ hr, hNs]; exact lt_L0 (by omega)
    by_cases hc : π i = π w ∧ (ρ w).cmd ≠ .no
    · have hcs : (stamp u (ρ w)).cmd = (ρ w).cmd := stamp_proj Reg.cmd (fun _ _ => rfl) u _
      have huc : UCmd (stamp u (ρ w)).cmd := by
        rw [hcs]; exact hW.cmd.resolve_left hc.2
      have hap : ∀ a, applyCmd a (stamp u (ρ w)) = applyCmd a (ρ w) := by
        intro a; rw [stamp_of _ _ hWr]; rfl
      have hs : ∀ b ∈ L, b.trip = 0 ∧ (b.cmd ≠ .no → b = stamp u (ρ w)) := by
        intro b hb'
        rcases hb b hb' with h3 | h3
        · rw [h3.1]; exact ⟨hsW.trip, fun _ => rfl⟩
        · exact ⟨h3.calm.2.2.1, fun h4 => absurd h3.calm.2.2.2 h4⟩
      rw [core_cmd deg rv _ (stamp u (ρ w)) L (ha.stamp u) (by rw [hTu _ hr]; exact h0) hLT
        (hwL hc.1) hsW.walk huc hs, hap, applyCmd_T _ _ _ (by rwa [hcs] at huc) hr,
        stamp_role] at h1 h2
      · refine ⟨h2, h1.trans ?_⟩
        rw [ite_eq_left hc.1]
        have he : eff (ρ w) (ρ i) = applyCmd (ρ i) (ρ w) := by simp [eff, ha.role, hc.2]
        rw [he]
        split
        · rename_i h5
          rw [stamp_neu _ _ h5, stamp_neu _ _ h5]
        · rename_i h5
          refine tick_stamp h5 ?_ hu
          rcases applyCmd_cases ha (by rwa [hcs] at huc : UCmd (ρ w).cmd) with h6 | ⟨l, R, h6⟩
          · rw [h6] at h5; exact absurd rfl h5
          · rw [h6]; exact hN
    · have hs : ∀ b ∈ L, b.trip = 0 ∧ b.cmd = .no := by
        intro b hb'
        rcases hb b hb' with h3 | h3
        · refine ⟨by rw [h3.1]; exact hsW.trip, ?_⟩
          rw [h3.1, stamp_proj Reg.cmd (fun _ _ => rfl)]
          by_contra h4; exact hc ⟨h3.2, h4⟩
        · exact h3.calm.2.2
      rw [core_stl deg rv _ L (ha.stamp u) (fun h3 => absurd ((hTu _ hr).symm.trans h3) h0) hLT
        hs] at h1 h2
      · refine ⟨h2, h1.trans ?_⟩
        rw [tick_stamp hr hN hu]
        split
        · rename_i h3
          have h4 : (ρ w).cmd = .no := by by_contra h4; exact hc ⟨h3, h4⟩
          simp [eff, ha.role, h4]
        · rfl
  · -- an unsettled robot
    have hr : (ρ i).role ≠ .neu := by rw [ha.role]; decide
    by_cases hc : π i = π w ∧ (ρ w).carry = true
    · have hs : ∀ b ∈ L, b ≠ stamp u (ρ w) → b.walk = false ∧ b.role ≠ .lead := by
        intro b hb' h3
        rcases hb b hb' with h4 | h4
        · exact absurd h4.1 h3
        · exact ⟨h4.calm.1, h4.calm.2.1⟩
      rw [core_carry deg rv _ (stamp u (ρ w)) L (ha.stamp u) (hwL hc.1) hsW.walk
        (by rw [stamp_proj Reg.carry (fun _ _ => rfl)]; exact hc.2) hsW.mode hs] at h1 h2
      rw [hTu _ hr] at h2
      · have he : eff (ρ w) (ρ i) = { ρ i with lab := (ρ w).lab } := by simp [eff, ha.role, hc.2]
        refine ⟨?_, ?_⟩
        · rw [h2, hc.1]
          have h6 : (stamp u (ρ w)).mv = (ρ w).mv := stamp_proj Reg.mv (fun _ _ => rfl) u _
          by_cases h7 : u % 8 = 7
          · simp [h7, ha.role, hc.2, h6]
          · simp [h7, go_none]
        · have h5 : ({ stamp u (ρ i) with lab := (ρ w).lab } : Reg) =
              stamp u { ρ i with lab := (ρ w).lab } := by
            rw [stamp_of u _ hr, stamp_of u _ (by exact hr)]
          rw [ite_eq_left hc.1, he]
          refine h1.trans ?_
          have h6 : (stamp u (ρ w)).lab = (ρ w).lab := stamp_proj Reg.lab (fun _ _ => rfl) u _
          simp only [h6]
          rw [h5]
          exact tick_stamp (by exact hr) hN hu
    · have hs : ∀ b ∈ L, (b.walk = true → b.carry = false ∧
          ((stamp u (ρ i)).T % 8 = 1 → b.fini = false)) ∧ (b.role = .lead → RestL b) := by
        intro b hb'
        rcases hb b hb' with h3 | h3
        · refine ⟨fun _ => ⟨?_, fun _ => by rw [h3.1]; exact hsW.fini⟩, fun h4 => ?_⟩
          · rw [h3.1, stamp_proj Reg.carry (fun _ _ => rfl)]
            by_contra h4; exact hc ⟨h3.2, by simpa using h4⟩
          · rw [h3.1, hsW.role] at h4; exact absurd h4 (by decide)
        · exact ⟨fun h4 => absurd h4 (by simp [h3.calm.1]), fun h4 => absurd h4 h3.calm.2.1⟩
      rw [core_free deg rv _ L (ha.stamp u) hs] at h1 h2
      · refine ⟨?_, ?_⟩
        · rw [h2, ite_eq_right (fun h3 => hc ⟨h3.1, h3.2.2.1⟩)]; rfl
        · rw [h1, tick_stamp hr hN hu]
          split
          · rename_i h3
            have h4 : ¬ (ρ w).carry = true := fun h4 => hc ⟨h3, h4⟩
            simp [eff, ha.role, h4]
          · rfl
  · -- a neutral robot
    have hnf : ¬ (ρ i).role = .free := by rw [ha.role]; decide
    have he : (if π i = π w then eff (ρ w) (ρ i) else ρ i) = ρ i := by simp [eff, ha.role]
    rw [he]
    simp only [hnf, false_and, and_false, ite_false]
    have hs : ∀ b ∈ L, b.cmd ≠ .take := by
      intro b hb'
      rcases hb b hb' with h3 | h3
      · rcases hsW.cmd with h4 | h4 | h4 | h4 | h4 <;> rw [h3.1, h4] <;> decide
      · rw [h3.calm.2.2.2]; decide
    rw [stamp_neu _ _ ha.role, core_neu deg rv _ L ha hs] at h1 h2
    exact ⟨h2, h1.trans (stamp_neu _ _ ha.role).symm⟩

/-- The state after a slot in which the walker `w` decided on `W`. -/
def nextPos (G : PortGraph (Fin n) D) (w : Fin k) (W : Reg) (π : Fin k → Fin n) (ρ : Fin k → Reg)
    (i : Fin k) : Fin n :=
  if i = w ∨ (π i = π w ∧ (ρ i).role = .free ∧ W.carry = true) then go G (π w) W.mv else π i

/-- The registers after such a slot. -/
def nextReg (w : Fin k) (W : Reg) (π : Fin k → Fin n) (ρ : Fin k → Reg) (i : Fin k) : Reg :=
  if i = w then fin' W else if π i = π w then eff W (ρ i) else ρ i

theorem eff_role_free {N : ℕ} {W a : Reg} (hW : GoodW N W) (h : Low N a) :
    (eff W a).role = .free ↔ a.role = .free := by
  rcases h with ⟨h, hN⟩ | ⟨h, hN⟩ | h
  · by_cases h1 : W.cmd = .no
    · simp [eff, h.role, h1]
    · have h2 : eff W a = applyCmd a W := by simp [eff, h.role, h1]
      rw [h2]
      rcases applyCmd_cases h (hW.cmd.resolve_left h1) with h3 | ⟨l, R, h3⟩ <;>
        simp [h3, neuReg, h.role]
  · by_cases h1 : W.carry = true <;> simp [eff, h.role, h1]
  · simp [eff, h.role]

/-- **One slot of a walker.**  Round 0 is given by `hdec`; `W₀` is the register before. -/
theorem slot (hR : CRun G C pos reg) {N t : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is C pos reg t π ρ) {w : Fin k} (hw : C w) (ht : t % 8 = 0) (hu : t + 8 < G0 N)
    (hl : ∀ i, C i → i ≠ w → Low N (ρ i)) {W : Reg} (hW : GoodW N W)
    (hdec : pos (t + 1) w = π w ∧ reg (t + 1) w = stamp (t + 1) W)
    (h0 : (t ≠ 0 ∧ GoodW N (ρ w) ∧ (ρ w).cmd = .no ∧
        ((ρ w).carry = true → W.carry = true ∧ W.lab = (ρ w).lab)) ∨
      (t = 0 ∧ RestS (ρ w) ∧ (ρ w).N = N ∧
        ∀ i, C i → i ≠ w → (ρ i).role = .stl → (ρ i).rec0.root = false)) :
    Is C pos reg (t + 8) (nextPos G w W π ρ) (nextReg w W π ρ) ∧
      ∀ m ≤ 7, ∀ i, C i → pos (t + m) i = π i := by
  -- after round 0
  have h1 : ∀ i, C i → i ≠ w → pos (t + 1) i = π i ∧ ∃ a, reg (t + 1) i = stamp (t + 1) a ∧
      (a = ρ i ∨ (π i = π w ∧ a = eff W (ρ i))) := by
    intro i hi hiw
    rcases h0 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h2', h3⟩
    · obtain ⟨h5, h6⟩ := round_low (N := N) hR h hw h2 hl (by omega) h1 i hi hiw
      rw [ite_eq_right (fun h7 => by omega)] at h5
      refine ⟨h5, _, h6, ?_⟩
      by_cases h7 : π i = π w
      · rw [ite_eq_left h7]
        by_cases h8 : (ρ i).role = .free ∧ (ρ w).carry = true
        · refine Or.inr ⟨h7, ?_⟩
          simp [eff, h8.1, h8.2, (h4 h8.2).1, (h4 h8.2).2]
        · refine Or.inl ?_
          unfold eff
          by_cases h9 : (ρ i).role = .free
          · simp [h9, show ¬ (ρ w).carry = true from fun h => h8 ⟨h9, h⟩]
          · simp [h9, h3]
      · exact Or.inl (ite_eq_right h7)
    · subst h1
      obtain ⟨L, hL, h5, h6⟩ := hR 0 i hi
      have hrest : ∀ j, C j → Rest N (ρ j) := fun j hj => by
        by_cases h7 : j = w
        · rw [h7]; exact Or.inl (Or.inl ⟨h2, h2'⟩)
        · exact Or.inl (hl j hj h7)
      have hs : ∀ b ∈ L, Rest N b := by
        intro b hb
        obtain ⟨j, hj, -, -, rfl⟩ := (mem_besides hL b).1 hb
        rw [(h j hj).2]; exact (hrest j hj).stamp 0
      have hu0 : 0 < G0 N := by omega
      rw [(h i hi).2, rest_core _ _ (hrest i hi) hu0 (fun _ => h3 i hi hiw) hs] at h5 h6
      refine ⟨h6.trans (h i hi).1, ρ i, h5.trans ?_, Or.inl rfl⟩
      by_cases h7 : (ρ i).role = .neu
      · rw [ite_eq_left h7, stamp_neu _ _ h7]
      · rw [ite_eq_right h7]
        refine tick_stamp (N := N) h7 ?_ (by omega)
        rcases hl i hi hiw with h8 | h8 | h8
        · exact h8.2
        · exact h8.2
        · exact absurd h8.role h7
  -- rounds 1 to 6
  have hWr : W.role ≠ .neu := by rw [hW.role]; decide
  have hTW : ∀ u, (stamp u W).T = u := fun u => by rw [stamp_of _ _ hWr]
  have h2 : ∀ m, m ≤ 6 → ∃ ρ', Is C pos reg (t + 1 + m) π ρ' ∧ ρ' w = W ∧
      ∀ i, C i → i ≠ w → Low N (ρ' i) ∧
        (ρ' i = (if π i = π w then eff W (ρ i) else ρ i) ∨
          (m = 0 ∧ (ρ' i = ρ i ∨ (π i = π w ∧ ρ' i = eff W (ρ i))))) := by
    intro m
    induction m with
    | zero =>
      intro _
      classical
      have : Nonempty Reg := ⟨{}⟩
      choose! f hf using fun i hi hiw => (h1 i hi hiw).2
      refine ⟨fun i => if i = w then W else f i, fun i hi => ?_, by simp, fun i hi hiw => ?_⟩
      · by_cases h3 : i = w
        · subst h3; simpa using hdec
        · simpa [h3] using ⟨(h1 i hi h3).1, (hf i hi h3).1⟩
      · simp only [hiw, ite_false]
        refine ⟨?_, Or.inr ⟨by trivial, (hf i hi hiw).2⟩⟩
        rcases (hf i hi hiw).2 with h4 | h4
        · rw [h4]; exact hl i hi hiw
        · rw [h4.2]; exact eff_low hW (hl i hi hiw)
    | succ m ih =>
      intro hm
      obtain ⟨ρ', h3, h4, h5⟩ := ih (by omega)
      have hW' : GoodW N (ρ' w) := by rw [h4]; exact hW
      have h8 : (t + 1 + m) % 8 = m + 1 := by omega
      refine ⟨fun i => if i = w then W else if π i = π w then eff W (ρ i) else ρ i,
        fun i hi => ?_, by simp, fun i hi hiw => ?_⟩
      · by_cases h6 : i = w
        · subst h6
          obtain ⟨L, hL, h9, h10⟩ := hR (t + 1 + m) i hi
          have h11 := hW.stamp (t + 1 + m)
          rw [(h3 i hi).2, h4, core_walk_mid _ _ _ L h11.role h11.fresh h11.walk
            (by rw [hTW]; omega) (by rw [hTW]; omega)] at h9 h10
          simp only [ite_true]
          exact ⟨h10.trans (h3 i hi).1, h9.trans (tick_stamp hWr hW.N (by omega))⟩
        · obtain ⟨h9, h10⟩ := round_low (N := N) hR h3 hw hW' (fun i hi hiw => (h5 i hi hiw).1) (by omega)
            (by omega) i hi h6
          rw [ite_eq_right (fun h11 => by omega)] at h9
          refine ⟨h9, h10.trans (congrArg _ ?_)⟩
          simp only [h6, ite_false, h4]
          by_cases h7 : π i = π w
          · simp only [h7, ite_true] at h5 ⊢
            have h12 := (h5 i hi h6).2
            rw [ite_eq_left h7] at h12
            rcases h12 with h12 | ⟨-, h12 | h12⟩
            · rw [h12, eff_eff hW (hl i hi h6)]
            · rw [h12]
            · rw [h12.2, eff_eff hW (hl i hi h6)]
          · simp only [h7, ite_false]
            have h12 := (h5 i hi h6).2
            rw [ite_eq_right h7] at h12
            rcases h12 with h12 | ⟨-, h12 | h12⟩
            · exact h12
            · exact h12
            · exact absurd h12.1 h7
      · simp only [hiw, ite_false]
        refine ⟨?_, Or.inl (by trivial)⟩
        split
        · exact eff_low hW (hl i hi hiw)
        · exact hl i hi hiw
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ', h3, h4, h5⟩ := h2 6 le_rfl
    have hW' : GoodW N (ρ' w) := by rw [h4]; exact hW
    have h5' : ∀ i, C i → i ≠ w → ρ' i = (if π i = π w then eff W (ρ i) else ρ i) := by
      intro i hi hiw
      rcases (h5 i hi hiw).2 with h6 | h6
      · exact h6
      · exact absurd h6.1 (by decide)
    have h8 : t + 1 + 6 + 1 = t + 8 := by omega
    intro i hi
    by_cases h6 : i = w
    · subst h6
      obtain ⟨L, hL, h9, h10⟩ := hR (t + 1 + 6) i hi
      have h11 := hW.stamp (t + 1 + 6)
      rw [(h3 i hi).2, h4, core_walk_end _ _ _ L h11.role h11.fresh h11.walk
        (by rw [hTW]; omega)] at h9 h10
      rw [h8] at h9 h10
      rw [(h3 i hi).1, stamp_proj Reg.mv (fun _ _ => rfl)] at h10
      refine ⟨by simpa [nextPos] using h10, h9.trans ?_⟩
      have h12 : (fin' W).role ≠ .neu := hWr
      have h13 : fin' (stamp (t + 1 + 6) W) = stamp (t + 1 + 6) (fin' W) := by
        rw [stamp_of _ _ hWr, stamp_of _ _ h12]; rfl
      rw [h13, tick_stamp h12 hW.N (by omega), h8]
      simp [nextReg]
    · obtain ⟨h9, h10⟩ := round_low (N := N) hR h3 hw hW' (fun i hi hiw => (h5 i hi hiw).1) (by omega)
        (by omega) i hi h6
      rw [h8] at h9 h10
      rw [h4] at h9 h10
      refine ⟨h9.trans ?_, h10.trans (congrArg _ ?_)⟩
      · have h14 : (t + 1 + 6) % 8 = 7 := by omega
        have h15 : π i = π w → ((ρ' i).role = .free ↔ (ρ i).role = .free) := fun h7 => by
          rw [h5' i hi h6, ite_eq_left h7]; exact eff_role_free hW (hl i hi h6)
        unfold nextPos
        by_cases h7 : π i = π w
        · simp only [h14, h7, h15 h7, h6, false_or, and_true]
        · simp [h7, h6]
      · unfold nextReg
        rw [ite_eq_right h6, h5' i hi h6]
        by_cases h7 : π i = π w
        · simp only [h7, ite_true]; exact eff_eff hW (hl i hi h6)
        · simp only [h7, ite_false]
  · intro m hm i hi
    rcases Nat.eq_zero_or_pos m with h3 | h3
    · subst h3; exact (h i hi).1
    · obtain ⟨ρ', h4, -⟩ := h2 (m - 1) (by omega)
      have := (h4 i hi).1
      rwa [show t + 1 + (m - 1) = t + m by omega] at this

end Rounds

/-! ## The edges of a component -/

section Tree

variable (S : Snap n D k)

/-- The port at `v` of the pointer `e` (its own port, or the port at the other end). -/
def pt (v : Fin k) (e : Fin k × Bool) : Option ℕ :=
  if e.1 = v then upPort (S.reg v) e.2
  else (upPort (S.reg e.1) e.2).map (revN (S.G.rev (S.pos e.1)))

/-- The pointer `e` joins `v` and `c`. -/
def Ends (e : Fin k × Bool) (v c : Fin k) : Prop :=
  (e.1 = v ∧ S.Points v e.2 c) ∨ (e.1 = c ∧ S.Points c e.2 v)

variable {S}

theorem Ends.symm {e : Fin k × Bool} {v c : Fin k} (h : Ends S e v c) : Ends S e c v := Or.symm h

theorem hop_some {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) :
    ∃ hp : p < D, p < S.G.degree v ∧ S.G.nbr v ⟨p, hp⟩ = u := by
  unfold Snap.hop at h
  split at h
  · rename_i h1
    split at h
    · rename_i h2; exact ⟨h1, h2, by simpa using h⟩
    · cases h
  · cases h

theorem hop_go {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) : go S.G v (some p) = u := by
  obtain ⟨h1, h2, h3⟩ := hop_some h
  simp [go, toAct, h1, stepTo, h3]

theorem hop_rev {v u : Fin n} {p : ℕ} (h : S.hop v p = some u) :
    S.hop u (revN (S.G.rev v) p) = some v ∧ revN (S.G.rev u) (revN (S.G.rev v) p) = p := by
  obtain ⟨h1, h2, rfl⟩ := hop_some h
  have h3 : revN (S.G.rev v) p = (S.G.rev v ⟨p, h1⟩).val := by simp [revN, h1]
  have h4 := S.G.rev_valid v ⟨p, h1⟩ h2
  have h5 := S.G.rev_spec v ⟨p, h1⟩ h2
  refine ⟨by simp [Snap.hop, h3, h4, h5], ?_⟩
  rw [h3]
  have h6 : revN (S.G.rev (S.G.nbr v ⟨p, h1⟩)) (S.G.rev v ⟨p, h1⟩).val =
      (S.G.rev (S.G.nbr v ⟨p, h1⟩) (S.G.rev v ⟨p, h1⟩)).val := by simp [revN]
  rw [h6]
  by_contra h7
  have h8 := S.G.rev_valid _ _ h4
  have h9 := S.G.rev_spec _ _ h4
  rw [h5] at h8 h9
  exact S.G.nbr_inj v _ ⟨p, h1⟩ h8 h2 (fun h => h7 (congrArg Fin.val h)) h9

variable (hF : S.Forest)
include hF

theorem stl_inj {i j : Fin k} (hi : S.role i = .stl) (hj : S.role j = .stl) (h : S.pos i = S.pos j) :
    i = j := by
  by_contra h1; exact hF.apart i j h1 (Or.inl hi) (Or.inl hj) h

theorem points_unique {i j j' : Fin k} {b : Bool} (h : S.Points i b j) (h' : S.Points i b j') :
    j = j' := by
  obtain ⟨-, h1, p, h2, h3⟩ := h
  obtain ⟨-, h1', p', h2', h3'⟩ := h'
  rw [h2] at h2'; cases h2'
  rw [h3] at h3'
  exact stl_inj hF h1 h1' (by simpa using h3')

omit hF in
theorem Ends.stl {e : Fin k × Bool} {v c : Fin k} (h : Ends S e v c) :
    S.role v = .stl ∧ S.role c = .stl := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨h.1, h.2.1⟩
  · exact ⟨h.2.1, h.1⟩

omit hF in
theorem Ends.same {e : Fin k × Bool} {v c : Fin k} (h : Ends S e v c) : S.Same v c := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact .rel _ _ (Or.inl ⟨_, h⟩)
  · exact Snap.Same.symm (.rel _ _ (Or.inl ⟨_, h⟩))

/-- Two pairs of ends of one pointer are equal up to order. -/
theorem Ends.pair {e : Fin k × Bool} {v c v' c' : Fin k} (h : Ends S e v c) (h' : Ends S e v' c') :
    (v = v' ∧ c = c') ∨ (v = c' ∧ c = v') := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · exact Or.inl ⟨rfl, points_unique hF h h'⟩
  · exact Or.inr ⟨rfl, points_unique hF h h'⟩
  · exact Or.inr ⟨points_unique hF h h', rfl⟩
  · exact Or.inl ⟨points_unique hF h h', rfl⟩

omit hF in
/-- The ports of a pointer that joins two different nodes. -/
theorem Ends.port {e : Fin k × Bool} {v c : Fin k} (h : Ends S e v c) (hne : v ≠ c) :
    ∃ p, pt S v e = some p ∧ S.hop (S.pos v) p = some (S.pos c) ∧
      pt S c e = some (revN (S.G.rev (S.pos v)) p) := by
  rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
  · obtain ⟨-, -, p, h2, h3⟩ := h
    exact ⟨p, by simp [pt, h1, h2], h3, by simp [pt, h1, hne, h2]⟩
  · obtain ⟨-, -, p, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := hop_rev h3
    exact ⟨_, by simp [pt, h1, hne.symm, h2], h4, by simp [pt, h1, h2, h5]⟩

open Classical in
/-- The settled robot on the node of `a`. -/
noncomputable def hm (S : Snap n D k) (a : Fin k) : Fin k :=
  if h : ∃ j, S.role j = .stl ∧ S.pos a = S.pos j then h.choose else a

theorem hm_eq {a j : Fin k} (hj : S.role j = .stl) (h : S.pos a = S.pos j) : hm S a = j := by
  have h1 : ∃ j, S.role j = .stl ∧ S.pos a = S.pos j := ⟨j, hj, h⟩
  unfold hm
  rw [dite_eq_left h1]
  exact stl_inj hF h1.choose_spec.1 hj (h1.choose_spec.2.symm.trans h)

theorem same_conn {a b : Fin k} (h : S.Same a b) :
    Relation.ReflTransGen (fun u v => ∃ e, Ends S e u v) (hm S a) (hm S b) := by
  induction h with
  | rel a b h =>
    rcases h with ⟨b', h⟩ | ⟨-, h1, h2⟩
    · rw [hm_eq hF h.1 rfl, hm_eq hF h.2.1 rfl]
      exact .single ⟨(a, b'), Or.inl ⟨rfl, h⟩⟩
    · rw [hm_eq hF h1 h2, hm_eq hF h1 rfl]
  | refl a => exact .refl
  | symm a b _ ih =>
    generalize hm S a = x, hm S b = y at ih
    induction ih with
    | refl => exact .refl
    | tail _ h ih => obtain ⟨e, h⟩ := h; exact .head ⟨e, h.symm⟩ ih
  | trans a b c _ _ h1 h2 => exact h1.trans h2

/-- `v` is `m` pointers away from `w`. -/
def Reach (S : Snap n D k) (w : Fin k) : ℕ → Fin k → Prop
  | 0, v => v = w
  | m + 1, v => ∃ u, Reach S w m u ∧ ∃ e, Ends S e u v

/-- Depth `d`, parent `pa` and edge to the parent `ue` in the tree of the root `w`. -/
structure Depth (S : Snap n D k) (w : Fin k) (d : Fin k → ℕ) (pa : Fin k → Fin k)
    (ue : Fin k → Fin k × Bool) : Prop where
  root : d w = 0
  edge : ∀ v e c, S.Same w v → Ends S e v c →
    (d c = d v + 1 ∧ ue c = e ∧ pa c = v) ∨ (d v = d c + 1 ∧ ue v = e ∧ pa v = c)
  up : ∀ v, S.Same w v → S.role v = .stl → v ≠ w → Ends S (ue v) v (pa v) ∧ d v = d (pa v) + 1

/-- **A component with one pointer less than nodes is a tree**: it has a depth function. -/
theorem exists_depth {w : Fin k} (hw : S.role w = .stl) : ∃ d pa ue, Depth S w d pa ue := by
  classical
  let R : ℕ → Fin k → Prop := Reach S w
  have hR : ∀ v, S.Same w v → S.role v = .stl → ∃ m, R m v := by
    intro v h1 h2
    have h3 := same_conn hF h1
    rw [hm_eq hF hw rfl, hm_eq hF h2 rfl] at h3
    clear h1 h2
    induction h3 with
    | refl => exact ⟨0, rfl⟩
    | tail _ h4 ih =>
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + 1, _, hm, h4⟩
  let d : Fin k → ℕ := fun v => if h : ∃ m, R m v then Nat.find (p := fun m => R m v) h else 0
  have hd : ∀ v, (h : ∃ m, R m v) → R (d v) v ∧ ∀ m, R m v → d v ≤ m := by
    intro v h
    have h1 : d v = Nat.find (p := fun m => R m v) h := by simp only [d]; exact dite_eq_left h
    rw [h1]
    exact ⟨Nat.find_spec (p := fun m => R m v) h, fun m hm => Nat.find_min' (p := fun m => R m v) h hm⟩
  have hd0 : d w = 0 := Nat.le_zero.1 ((hd w ⟨0, rfl⟩).2 0 rfl)
  have hup : ∀ v, S.Same w v → S.role v = .stl → v ≠ w →
      ∃ x : Fin k × (Fin k × Bool), Ends S x.2 v x.1 ∧ d v = d x.1 + 1 := by
    intro v h1 h2 h3
    obtain ⟨h4, h5⟩ := hd v (hR v h1 h2)
    cases hv : d v with
    | zero => rw [hv] at h4; exact absurd h4 h3
    | succ m =>
      rw [hv] at h4
      obtain ⟨u, h6, e, h7⟩ := h4
      obtain ⟨h8, h9⟩ := hd u ⟨m, h6⟩
      have h10 := h9 m h6
      have h11 := h5 (d u + 1) ⟨u, h8, e, h7⟩
      exact ⟨(u, e), h7.symm, by simp only; omega⟩
  have : Nonempty (Fin k × (Fin k × Bool)) := ⟨(w, (w, true))⟩
  choose! f hf using hup
  have hinj : ∀ v ∈ (S.settled w).erase w, ∀ v' ∈ (S.settled w).erase w,
      (f v).2 = (f v').2 → v = v' := by
    intro v hv v' hv' h
    simp only [Finset.mem_erase, Snap.settled, Finset.mem_filter, Snap.mem_team] at hv hv'
    obtain ⟨h1, h2⟩ := hf v hv.2.1 hv.2.2 hv.1
    obtain ⟨h1', h2'⟩ := hf v' hv'.2.1 hv'.2.2 hv'.1
    rw [h] at h1
    rcases h1.pair hF h1' with h3 | h3
    · exact h3.1
    · exfalso; rw [h3.2] at h2; rw [← h3.1] at h2'; omega
  have hsub : ((S.settled w).erase w).image (fun v => (f v).2) ⊆ S.edges w := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    simp only [Finset.mem_erase, Snap.settled, Finset.mem_filter, Snap.mem_team] at hv
    obtain ⟨h1, -⟩ := hf v hv.2.1 hv.2.2 hv.1
    have h2 := h1.same
    simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · obtain ⟨-, -, p, h5, -⟩ := id h4
      rw [h3]; exact ⟨hv.2.1, h4.1, by rw [h5]; simp⟩
    · obtain ⟨-, -, p, h5, -⟩ := id h4
      rw [h3]; exact ⟨hv.2.1.trans h2, h4.1, by rw [h5]; simp⟩
  have hwm : w ∈ S.settled w := by
    simp [Snap.settled, Snap.mem_team, hw, Snap.Same.refl]
  have hcard := hF.tree w (by rw [hw]; decide)
  have himg := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injOn (fun v hv v' hv' h => hinj v hv v' hv' h),
      Finset.card_erase_of_mem hwm]; omega)
  refine ⟨d, fun v => (f v).1, fun v => (f v).2, hd0, ?_, fun v h1 h2 h3 => hf v h1 h2 h3⟩
  intro v e c h1 h2
  have h3 : e ∈ S.edges w := by
    simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and]
    have h4 := h1.trans h2.same
    rcases h2 with ⟨h3, h5⟩ | ⟨h3, h5⟩
    · obtain ⟨-, -, p, h6, -⟩ := id h5
      rw [h3]; exact ⟨h1, h5.1, by rw [h6]; simp⟩
    · obtain ⟨-, -, p, h6, -⟩ := id h5
      rw [h3]; exact ⟨h4, h5.1, by rw [h6]; simp⟩
  rw [← himg] at h3
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h3
  simp only [Finset.mem_erase, Snap.settled, Finset.mem_filter, Snap.mem_team] at hx
  obtain ⟨h4, h5⟩ := hf x hx.2.1 hx.2.2 hx.1
  rcases h4.pair hF h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨h5, rfl, rfl⟩
  · exact Or.inl ⟨h5, rfl, rfl⟩

/-- The child list of a settled robot. -/
theorem exists_kl : ∃ kl : Fin k → List (Fin k × Bool), ∀ j, S.role j = .stl →
    (kl j).Nodup ∧ (∀ x, x ∈ kl j ↔ S.Points x.1 x.2 j) ∧ S.Chained (S.reg j).rec0.kid (kl j) := by
  classical
  choose! f hf using hF.kids
  exact ⟨f, hf⟩

end Tree

/-- The pointers at `v` in the order of the tour: child list, parent, link. -/
def el (S : Snap n D k) (kl : Fin k → List (Fin k × Bool)) (v : Fin k) : List (Fin k × Bool) :=
  kl v ++ ((if (S.reg v).rec0.par = none then [] else [(v, true)]) ++
    (if (S.reg v).rec0.link = none then [] else [(v, false)]))

/-- What is known of the tree of `w`. -/
structure Tr (S : Snap n D k) (w : Fin k) (kl : Fin k → List (Fin k × Bool)) (d : Fin k → ℕ)
    (pa : Fin k → Fin k) (ue : Fin k → Fin k × Bool) : Prop where
  forest : S.Forest
  root : S.role w = .stl
  kids : ∀ j, S.role j = .stl → (kl j).Nodup ∧ (∀ x, x ∈ kl j ↔ S.Points x.1 x.2 j) ∧
    S.Chained (S.reg j).rec0.kid (kl j)
  depth : Depth S w d pa ue

namespace Tr

variable {S : Snap n D k} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} (hT : Tr S w kl d pa ue)
include hT

theorem ne {v c : Fin k} {e : Fin k × Bool} (hv : S.Same w v) (h : Ends S e v c) : v ≠ c := by
  rintro rfl
  rcases hT.depth.edge v e v hv h with h1 | h1 <;> omega

theorem mem_el {v : Fin k} (hv : S.role v = .stl) (e : Fin k × Bool) :
    e ∈ el S kl v ↔ ∃ c, Ends S e v c := by
  unfold el
  simp only [List.mem_append, (hT.kids v hv).2.1]
  constructor
  · rintro (h | h | h)
    · exact ⟨e.1, Or.inr ⟨rfl, h⟩⟩
    · split at h
      · simp at h
      · rename_i h1
        obtain rfl := List.mem_singleton.1 h
        obtain ⟨j, hj⟩ := hT.forest.ups v true hv h1
        exact ⟨j, Or.inl ⟨rfl, hj⟩⟩
    · split at h
      · simp at h
      · rename_i h1
        obtain rfl := List.mem_singleton.1 h
        obtain ⟨j, hj⟩ := hT.forest.ups v false hv h1
        exact ⟨j, Or.inl ⟨rfl, hj⟩⟩
  · rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨a, b⟩ := e
      subst h1
      obtain ⟨-, -, p, h3, -⟩ := h2
      cases b
      · exact Or.inr (Or.inr (by rw [show (S.reg a).rec0.link = some p from h3]; simp))
      · exact Or.inr (Or.inl (by rw [show (S.reg a).rec0.par = some p from h3]; simp))
    · subst h1; exact Or.inl h2

theorem kl_ne {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {e : Fin k × Bool}
    (h : e ∈ kl v) : e.1 ≠ v := by
  have h1 : Ends S e v e.1 := Or.inr ⟨rfl, ((hT.kids v hs).2.1 e).1 h⟩
  exact (hT.ne hv h1).symm

theorem nodup_el {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) : (el S kl v).Nodup := by
  unfold el
  rw [List.nodup_append]
  refine ⟨(hT.kids v hs).1, by split <;> split <;> simp, fun a ha b hb h => ?_⟩
  subst h
  have h1 := hT.kl_ne hv hs ha
  simp only [List.mem_append] at hb
  rcases hb with hb | hb <;> split at hb <;> simp at hb <;> simp [hb] at h1

theorem ends_unique {v c c' : Fin k} {e : Fin k × Bool} (hv : S.Same w v) (h : Ends S e v c)
    (h' : Ends S e v c') : c = c' := by
  rcases h.pair hT.forest h' with h1 | h1
  · exact h1.2
  · exact absurd h1.1 (hT.ne hv h')

/-- Different pointers at a node have different ports. -/
theorem pt_inj {v : Fin k} (hv : S.Same w v) {e e' : Fin k × Bool} {c c' : Fin k}
    (h : Ends S e v c) (h' : Ends S e' v c') (hp : pt S v e = pt S v e') : e = e' := by
  obtain ⟨p, h1, h2, -⟩ := h.port (hT.ne hv h)
  obtain ⟨p', h1', h2', -⟩ := h'.port (hT.ne hv h')
  rw [h1, h1'] at hp; cases hp
  rw [h2] at h2'
  have h3 : c = c' := stl_inj hT.forest h.stl.2 h'.stl.2 (by simpa using h2')
  subst h3
  rcases hT.depth.edge v e c hv h with h4 | h4 <;> rcases hT.depth.edge v e' c hv h' with h5 | h5
  · exact h4.2.1.symm.trans h5.2.1
  · omega
  · omega
  · exact h4.2.1.symm.trans h5.2.1

end Tr

/-! ## The depth-first tree of the tour -/

/-- `τ` is the depth-first tree of the pointers `l` at `v`, in this order; the pointers at a node are
taken in the cyclic order that begins after the one to its parent. -/
def RepE (S : Snap n D k) (kl : Fin k → List (Fin k × Bool)) :
    Fin k → List (Fin k × Bool) → Kids (Fin k) → Prop
  | _, l, .nil => l = []
  | v, l, .node c a b => ∃ e l', l = e :: l' ∧ Ends S e v c ∧
      (∃ X Y, el S kl c = X ++ e :: Y ∧ RepE S kl c (Y ++ X) a) ∧ RepE S kl v l' b

namespace Tr

variable {S : Snap n D k} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} (hT : Tr S w kl d pa ue)

/-- The pointers of `l` lead from `v` to children of `v`. -/
def Kid (S : Snap n D k) (d : Fin k → ℕ) (pa : Fin k → Fin k) (ue : Fin k → Fin k × Bool)
    (v : Fin k) (l : List (Fin k × Bool)) : Prop :=
  ∀ e ∈ l, ∃ c, Ends S e v c ∧ d c = d v + 1 ∧ ue c = e ∧ pa c = v

include hT

theorem kid_child {v c : Fin k} {e : Fin k × Bool} (hv : S.Same w v) (h : Ends S e v c)
    (hd : d c = d v + 1) {X Y : List (Fin k × Bool)} (hel : el S kl c = X ++ e :: Y) :
    Kid S d pa ue c (Y ++ X) := by
  intro e' he'
  have hc : S.Same w c := hv.trans h.same
  have h1 : e' ∈ el S kl c := by
    rw [hel]; simp only [List.mem_append, List.mem_cons] at he' ⊢; tauto
  obtain ⟨c', h2⟩ := (hT.mem_el h.stl.2 e').1 h1
  have hue : ue c = e := by
    rcases hT.depth.edge v e c hv h with h3 | h3
    · exact h3.2.1
    · omega
  have hne : e' ≠ e := by
    rintro rfl
    have h3 := hT.nodup_el hc h.stl.2
    rw [hel, List.nodup_middle] at h3
    have := (List.nodup_cons.1 h3).1
    simp only [List.mem_append] at this he'
    tauto
  rcases hT.depth.edge c e' c' hc h2 with h3 | h3
  · exact ⟨c', h2, h3⟩
  · exact absurd (h3.2.1.symm.trans hue) hne

theorem kid_root : Kid S d pa ue w (el S kl w) := by
  intro e he
  obtain ⟨c, h⟩ := (hT.mem_el hT.root e).1 he
  rcases hT.depth.edge w e c (Snap.Same.refl w) h with h1 | h1
  · exact ⟨c, h, h1⟩
  · rw [hT.depth.root] at h1; omega

theorem exists_rep {B : ℕ} (hB : ∀ v, d v ≤ B) (m : ℕ) : ∀ v l, S.Same w v → B + 1 ≤ d v + m →
    Kid S d pa ue v l → ∃ τ, RepE S kl v l τ := by
  induction m with
  | zero => intro v l _ h1; have := hB v; omega
  | succ m ih =>
    intro v l hv h1 h2
    induction l with
    | nil => exact ⟨.nil, rfl⟩
    | cons e l ihl =>
      obtain ⟨b, hb⟩ := ihl fun e' he' => h2 e' (List.mem_cons_of_mem _ he')
      obtain ⟨c, h3, h4, h5, h6⟩ := h2 e List.mem_cons_self
      obtain ⟨X, Y, h7⟩ := List.append_of_mem ((hT.mem_el h3.stl.2 e).2 ⟨v, h3.symm⟩)
      obtain ⟨a, ha⟩ := ih c (Y ++ X) (hv.trans h3.same) (by omega) (hT.kid_child hv h3 h4 h7)
      exact ⟨.node c a b, e, l, rfl, h3, ⟨X, Y, h7, ha⟩, hb⟩

/-- The sites of a depth-first tree. -/
theorem rep_sites (τ : Kids (Fin k)) : ∀ v l, RepE S kl v l τ → l.Nodup → S.Same w v →
    Kid S d pa ue v l →
    (∀ x ∈ τ.sites, S.Same w x ∧ S.role x = .stl ∧
      ∃ c, ue c ∈ l ∧ pa c = v ∧ d c = d v + 1 ∧ ∃ m, pa^[m] x = c ∧ d x = d c + m) ∧
    τ.sites.Nodup ∧ (∀ c, ue c ∈ l → pa c = v → Ends S (ue c) v c → c ∈ τ.sites) ∧
    ∀ y ∈ τ.sites, ∀ c, S.Same w c → S.role c = .stl → c ≠ w → pa c = y → c ∈ τ.sites := by
  induction τ with
  | nil =>
    rintro v l rfl - - -
    simp [Kids.sites]
  | node c a b iha ihb =>
    rintro v l ⟨e, l, rfl, h1, ⟨X, Y, h2, h3⟩, h4⟩ hn hv hk
    obtain ⟨c', h5, h6, h7, h8⟩ := hk e List.mem_cons_self
    obtain rfl := hT.ends_unique hv h1 h5
    have hc := hv.trans h1.same
    have hka := hT.kid_child hv h1 h6 h2
    have hna : (Y ++ X).Nodup := by
      have h9 := hT.nodup_el hc h1.stl.2
      rw [h2, List.nodup_middle] at h9
      exact List.nodup_append_comm.1 (List.nodup_cons.1 h9).2
    obtain ⟨a1, a2, a3, a4⟩ := iha c (Y ++ X) h3 hna hc hka
    obtain ⟨b1, b2, b3, b4⟩ := ihb v l h4 (List.nodup_cons.1 hn).2 hv
      fun e' he' => hk e' (List.mem_cons_of_mem _ he')
    have a1' : ∀ x ∈ a.sites, ∃ m, pa^[m + 1] x = c ∧ d x = d c + (m + 1) := by
      intro x hx
      obtain ⟨-, -, c', -, h10, h11, m, h12, h13⟩ := a1 x hx
      exact ⟨m, by rw [Function.iterate_succ_apply', h12, h10], by omega⟩
    have hdis : ∀ x m, pa^[m] x = c → d x = d c + m → x ∉ b.sites := by
      intro x m h9 h10 hx
      obtain ⟨-, -, c', h11, -, h13, m', h14, h15⟩ := b1 x hx
      have : m = m' := by omega
      subst this
      rw [h9] at h14; subst h14
      rw [h7] at h11
      exact (List.nodup_cons.1 hn).1 h11
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Kids.sites, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact ⟨hc, h1.stl.2, x, by rw [h7]; exact List.mem_cons_self, h8, h6, 0, rfl, rfl⟩
      · obtain ⟨m, h9, h10⟩ := a1' x hx
        exact ⟨(a1 x hx).1, (a1 x hx).2.1, c, by rw [h7]; exact List.mem_cons_self, h8, h6, _, h9, h10⟩
      · obtain ⟨h9, h10, c', h11, h12⟩ := b1 x hx
        exact ⟨h9, h10, c', List.mem_cons_of_mem _ h11, h12⟩
    · simp only [Kids.sites, List.nodup_cons, List.mem_append, List.nodup_append]
      refine ⟨?_, a2, b2, ?_⟩
      · rintro (h9 | h9)
        · obtain ⟨m, -, h10⟩ := a1' c h9; omega
        · exact hdis c 0 rfl rfl h9
      · rintro x hx y hy rfl
        obtain ⟨m, h9, h10⟩ := a1' x hx
        exact hdis x _ h9 h10 hy
    · intro x h9 h10 h11
      simp only [Kids.sites, List.mem_cons, List.mem_append]
      rcases List.mem_cons.1 h9 with h12 | h12
      · rw [h12] at h11; exact Or.inl (hT.ends_unique hv h11 h1)
      · exact Or.inr (Or.inr (b3 x h12 h10 h11))
    · intro y hy x h9 h10 h11 h12
      simp only [Kids.sites, List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | hy | hy
      · right; left
        obtain ⟨h13, h14⟩ := hT.depth.up x h9 h10 h11
        rw [h12] at h13 h14
        refine a3 x ?_ h12 h13.symm
        have h15 := (hT.mem_el h1.stl.2 (ue x)).2 ⟨x, h13.symm⟩
        rw [h2] at h15
        simp only [List.mem_append, List.mem_cons] at h15 ⊢
        rcases h15 with h15 | h15 | h15
        · exact Or.inr h15
        · exfalso
          rw [h15] at h13
          have := hT.ends_unique hc h13.symm h1.symm
          subst this; omega
        · exact Or.inl h15
      · exact Or.inr (Or.inl (a4 y hy x h9 h10 h11 h12))
      · exact Or.inr (Or.inr (b4 y hy x h9 h10 h11 h12))

/-- **The tour of the component**: a depth-first tree with every settled robot once. -/
theorem exists_tour : ∃ τ, RepE S kl w (el S kl w) τ ∧ τ.sites.Nodup ∧ w ∉ τ.sites ∧
    ∀ x, (S.Same w x ∧ S.role x = .stl) ↔ x = w ∨ x ∈ τ.sites := by
  have hB : ∀ v, d v ≤ Finset.univ.sup d := fun v => Finset.le_sup (Finset.mem_univ v)
  obtain ⟨τ, hτ⟩ := hT.exists_rep hB (Finset.univ.sup d + 1) w (el S kl w) (Snap.Same.refl w)
    (by omega) hT.kid_root
  obtain ⟨h1, h2, h3, h4⟩ := hT.rep_sites τ w _ hτ (hT.nodup_el (Snap.Same.refl w) hT.root)
    (Snap.Same.refl w) hT.kid_root
  refine ⟨τ, hτ, h2, fun h => ?_, fun x => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨-, -, c, -, -, h5, m, -, h6⟩ := h1 w h
    rw [hT.depth.root] at h6; omega
  · have key : ∀ m x, d x = m → S.Same w x → S.role x = .stl → x = w ∨ x ∈ τ.sites := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro x h5 h6 h7
        by_cases h8 : x = w
        · exact Or.inl h8
        · right
          obtain ⟨h9, h10⟩ := hT.depth.up x h6 h7 h8
          rcases ih (d (pa x)) (by omega) (pa x) rfl (h6.trans h9.same) h9.stl.2 with h11 | h11
          · rw [h11] at h9
            exact h3 x ((hT.mem_el hT.root _).2 ⟨x, h9.symm⟩) h11 h9.symm
          · exact h4 _ h11 x h6 h7 h8 rfl
    exact key _ x rfl h.1 h.2
  · rintro (rfl | h)
    · exact ⟨Snap.Same.refl x, hT.root⟩
    · exact ⟨(h1 x h).1, (h1 x h).2.1⟩

end Tr

/-! ## The next edge of the tour -/

/-- The pointers of two records are the same (the scratch fields may differ). -/
def Mn (r r' : NodeRec) : Prop :=
  r'.par = r.par ∧ r'.kid = r.kid ∧ r'.sib = r.sib ∧ r'.link = r.link ∧ r'.lsib = r.lsib ∧
    r'.door = r.door ∧ r'.minIn = r.minIn ∧ r'.root = r.root

/-- The port of the first pointer of a list. -/
def hp (S : Snap n D k) (v : Fin k) (l : List (Fin k × Bool)) : Option ℕ := l.head?.bind (pt S v)

/-- A walker that came to `v` by the pointer `e` knows the next entry of the child list. -/
def NxOk (S : Snap n D k) (v : Fin k) (e : Fin k × Bool) (nx : Option ℕ) : Prop :=
  e.1 ≠ v → nx = nextPort (S.reg e.1) e.2

/-- The order `l` in which the tour takes the pointers at `v`; `q` is the port to the node before. -/
def Ord (S : Snap n D k) (kl : Fin k → List (Fin k × Bool)) (w v : Fin k) (q : Option ℕ)
    (l : List (Fin k × Bool)) : Prop :=
  (v = w ∧ l = el S kl w) ∨
    (v ≠ w ∧ ∃ X e Y, el S kl v = X ++ e :: Y ∧ q = pt S v e ∧ l = Y ++ X)

namespace Tr

variable {S : Snap n D k} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} (hT : Tr S w kl d pa ue)
include hT

theorem pt_some {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {e : Fin k × Bool}
    (h : e ∈ el S kl v) : ∃ p, pt S v e = some p := by
  obtain ⟨c, h1⟩ := (hT.mem_el hs e).1 h
  obtain ⟨p, h2, -⟩ := h1.port (hT.ne hv h1)
  exact ⟨p, h2⟩

theorem hp_append {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) (A B : List (Fin k × Bool))
    (hA : ∀ e ∈ A, e ∈ el S kl v) : hp S v (A ++ B) = (hp S v A).or (hp S v B) := by
  cases A with
  | nil => simp [hp]
  | cons e A =>
    obtain ⟨p, h⟩ := hT.pt_some hv hs (hA e List.mem_cons_self)
    simp [hp, h]

theorem kid_eq {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) :
    (S.reg v).rec0.kid = hp S v (kl v) := by
  have h := (hT.kids v hs).2.2
  cases hk : kl v with
  | nil => rw [hk] at h; exact h
  | cons e l =>
    rw [hk] at h
    have h1 := hT.kl_ne hv hs (by rw [hk]; exact List.mem_cons_self : e ∈ kl v)
    rw [h.1]; simp [hp, pt, h1]

omit hT in
theorem chained_tail {o : Option ℕ} {A B : List (Fin k × Bool)} {e : Fin k × Bool}
    (h : S.Chained o (A ++ e :: B)) : S.Chained (nextPort (S.reg e.1) e.2) B := by
  induction A generalizing o with
  | nil => exact h.2
  | cons a A ih => exact ih h.2

theorem next_eq {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {e : Fin k × Bool}
    {A B : List (Fin k × Bool)} (h : kl v = A ++ e :: B) :
    nextPort (S.reg e.1) e.2 = hp S v B := by
  have h1 := (hT.kids v hs).2.2
  rw [h] at h1
  have h2 := chained_tail h1
  cases B with
  | nil => exact h2
  | cons e' B =>
    have h3 := hT.kl_ne hv hs (by rw [h]; simp : e' ∈ kl v)
    rw [h2.1]; simp [hp, pt, h3]

omit hT in
theorem par_eq (v : Fin k) : (S.reg v).rec0.par =
    hp S v (if (S.reg v).rec0.par = none then [] else [(v, true)]) := by
  split
  · rename_i h; rw [h]; rfl
  · simp [hp, pt, upPort]

omit hT in
theorem link_eq (v : Fin k) : (S.reg v).rec0.link =
    hp S v (if (S.reg v).rec0.link = none then [] else [(v, false)]) := by
  split
  · rename_i h; rw [h]; rfl
  · simp [hp, pt, upPort]

omit hT in
theorem nodup_split {α : Type} {A A' B B' : List α} {e : α} (h : (A ++ e :: B).Nodup)
    (h' : A ++ e :: B = A' ++ e :: B') : A = A' ∧ B = B' := by
  induction A generalizing A' with
  | nil =>
    cases A' with
    | nil => simpa using h'
    | cons a A' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp at h
  | cons a A ih =>
    cases A' with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      simp at h
    | cons a' A' =>
      simp only [List.cons_append, List.cons.injEq, List.nodup_cons] at h' h
      obtain ⟨rfl, h'⟩ := h'
      obtain ⟨rfl, rfl⟩ := ih h.2 h'
      exact ⟨rfl, rfl⟩

/-- The edge after the pointer `e`: the next one in the list, and then the first one again. -/
theorem after_eq {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {R : NodeRec}
    (hR : Mn (S.reg v).rec0 R) {e : Fin k × Bool} {A B : List (Fin k × Bool)}
    (h : el S kl v = A ++ e :: B) {nx : Option ℕ} (hn : NxOk S v e nx) (b : Bool) :
    (if pt S v e == R.par then afterPar R b else if pt S v e == R.link then wrapEdge R b
      else nx.or (afterKids R b)) = (hp S v B).or (if b then none else hp S v (el S kl v)) := by
  have hnd := hT.nodup_el hv hs
  have hL : hp S v (el S kl v) = R.kid.or (R.par.or R.link) := by
    change hp S v (kl v ++ (_ ++ _)) = _
    rw [hT.hp_append hv hs _ _ fun e he => by unfold el; simp [he],
      hT.hp_append hv hs _ _ fun e he => by unfold el; simp only [List.mem_append]; tauto,
      ← hT.kid_eq hv hs, ← par_eq v, ← link_eq v, hR.2.1, hR.1, hR.2.2.2.1]
  have hw : wrapEdge R b = if b then none else hp S v (el S kl v) := by
    rw [hL]; rfl
  have he : e ∈ el S kl v := by rw [h]; simp
  obtain ⟨c, hc⟩ := (hT.mem_el hs e).1 he
  -- a pointer with the port of the parent is the parent pointer
  have hpar : pt S v e = R.par → e = (v, true) := by
    intro h1
    obtain ⟨p, h2⟩ := hT.pt_some hv hs he
    have h3 : (S.reg v).rec0.par ≠ none := by rw [← hR.1, ← h1, h2]; simp
    obtain ⟨j, hj⟩ := hT.forest.ups v true hs h3
    refine hT.pt_inj hv hc (Or.inl ⟨rfl, hj⟩ : Ends S (v, true) v j) (h1.trans ?_)
    simp [pt, upPort, hR.1]
  have hlink : pt S v e = R.link → e = (v, false) := by
    intro h1
    obtain ⟨p, h2⟩ := hT.pt_some hv hs he
    have h3 : (S.reg v).rec0.link ≠ none := by rw [← hR.2.2.2.1, ← h1, h2]; simp
    obtain ⟨j, hj⟩ := hT.forest.ups v false hs h3
    refine hT.pt_inj hv hc (Or.inl ⟨rfl, hj⟩ : Ends S (v, false) v j) (h1.trans ?_)
    simp [pt, upPort, hR.2.2.2.1]
  have hmemA : ∀ M : List (Fin k × Bool), (∀ e ∈ M, e ∈ el S kl v) →
    ∀ M', hp S v (M ++ M') = (hp S v M).or (hp S v M') := fun M hM M' => hT.hp_append hv hs M M' hM
  have hin : e ∈ kl v ∨ e = (v, true) ∨ e = (v, false) := by
    have h1 := he
    unfold el at h1
    simp only [List.mem_append] at h1
    rcases h1 with h1 | h1 | h1
    · exact Or.inl h1
    · split at h1 <;> simp at h1; exact Or.inr (Or.inl h1)
    · split at h1 <;> simp at h1; exact Or.inr (Or.inr h1)
  rcases hin with h1 | h1 | h1
  · -- a child
    have h2 := hT.kl_ne hv hs h1
    have h3 : (pt S v e == R.par) = false := by
      rw [beq_eq_false_iff_ne]; intro h4; rw [hpar h4] at h2; exact h2 rfl
    have h4 : (pt S v e == R.link) = false := by
      rw [beq_eq_false_iff_ne]; intro h4; rw [hlink h4] at h2; exact h2 rfl
    obtain ⟨A', B', h5⟩ := List.append_of_mem h1
    have h6 : B = B' ++ ((if (S.reg v).rec0.par = none then [] else [(v, true)]) ++
        (if (S.reg v).rec0.link = none then [] else [(v, false)])) := by
      have h7 : el S kl v = A' ++ e :: (B' ++ ((if (S.reg v).rec0.par = none then [] else [(v, true)])
          ++ (if (S.reg v).rec0.link = none then [] else [(v, false)]))) := by
        unfold el; rw [h5]; simp
      rw [h] at h7 hnd
      exact (nodup_split hnd h7).2
    simp only [h3, h4, Bool.false_eq_true, ite_false, afterKids, afterPar, hw]
    rw [h6, hmemA, hmemA, ← par_eq v, ← link_eq v, hn h2, hT.next_eq hv hs h5, hR.1, hR.2.2.2.1]
    · simp only [Option.or_assoc]
    · intro e' he'; unfold el; simp only [List.mem_append]; tauto
    · intro e' he'; unfold el; rw [h5]; simp [he']
  · -- the parent
    have h2 : (pt S v e == R.par) = true := by
      rw [h1, hR.1]; simp [pt, upPort]
    have h3 : (S.reg v).rec0.par ≠ none := by
      intro h3
      obtain ⟨p, h4⟩ := hT.pt_some hv hs he
      rw [h1] at h4; simp [pt, upPort, h3] at h4
    have h6 : B = (if (S.reg v).rec0.link = none then [] else [(v, false)]) := by
      have h7 : el S kl v = kl v ++ e :: (if (S.reg v).rec0.link = none then [] else [(v, false)]) := by
        unfold el; simp [h3, h1]
      rw [h] at h7 hnd
      exact (nodup_split hnd h7).2
    simp only [h2, ite_true, afterPar, hw]
    rw [h6, ← link_eq v, hR.2.2.2.1]
  · -- the link
    have h2 : (pt S v e == R.par) = false := by
      rw [beq_eq_false_iff_ne]; intro h4; have := hpar h4; rw [h1] at this; simp at this
    have h2' : (pt S v e == R.link) = true := by
      rw [h1, hR.2.2.2.1]; simp [pt, upPort]
    have h3 : (S.reg v).rec0.link ≠ none := by
      intro h3
      obtain ⟨p, h4⟩ := hT.pt_some hv hs he
      rw [h1] at h4; simp [pt, upPort, h3] at h4
    have h6 : B = [] := by
      have h7 : el S kl v = (kl v ++ (if (S.reg v).rec0.par = none then [] else [(v, true)])) ++
          e :: [] := by
        unfold el; simp [h3, h1]
      rw [h] at h7 hnd
      exact (nodup_split hnd h7).2
    simp only [h2, h2', Bool.false_eq_true, ite_false, ite_true, hw, h6]
    simp [hp]

/-- The sibling pointer that the walker takes along when it leaves `u` by the pointer `e`. -/
theorem sibOf_ok {u v : Fin k} (hu : S.Same w u) {e : Fin k × Bool} (h : Ends S e u v) {R : NodeRec}
    (hR : Mn (S.reg u).rec0 R) : NxOk S v e (sibOf R (pt S u e)) := by
  intro h1
  have h2 : e.1 = u := by rcases h with h | h; exacts [h.1, absurd h.1 h1]
  obtain ⟨a, b⟩ := e
  simp only at h2; subst h2
  cases b
  · have h3 : (pt S a (a, false) == R.par) = false := by
      rw [beq_eq_false_iff_ne]; intro h3
      obtain ⟨p, h4, -⟩ := h.port (hT.ne hu h)
      have h5 : (S.reg a).rec0.par ≠ none := by rw [← hR.1, ← h3, h4]; simp
      obtain ⟨j, hj⟩ := hT.forest.ups a true h.stl.1 h5
      have := hT.pt_inj hu h (Or.inl ⟨rfl, hj⟩ : Ends S (a, true) a j)
        (h3.trans (by simp [pt, upPort, hR.1]))
      simp at this
    have h4 : (pt S a (a, false) == R.link) = true := by simp [pt, upPort, hR.2.2.2.1]
    simp [sibOf, h3, h4, nextPort, hR.2.2.2.2.1]
  · have h4 : (pt S a (a, true) == R.par) = true := by simp [pt, upPort, hR.1]
    simp [sibOf, h4, nextPort, hR.2.2.1]

omit hT in
theorem nextEdge_eq (o : Reg) (R : NodeRec) (q : Option ℕ) : nextEdge o R q =
    (let c := if o.down then (if o.dep == 0 then R.kid else
        if q == R.par then afterPar R (o.dep == 0) else if q == R.link then wrapEdge R (o.dep == 0)
          else o.nx.or (afterKids R (o.dep == 0)))
      else if o.fr == R.par then afterPar R (o.dep == 0) else if o.fr == R.link then
        wrapEdge R (o.dep == 0) else o.nx.or (afterKids R (o.dep == 0))
    if !(o.dep == 0) && c == q then none else c) := rfl

theorem hp_ne {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {e e' : Fin k × Bool}
    (he : e ∈ el S kl v) (he' : e' ∈ el S kl v) (h : e ≠ e') : pt S v e ≠ pt S v e' := by
  obtain ⟨c, hc⟩ := (hT.mem_el hs e).1 he
  obtain ⟨c', hc'⟩ := (hT.mem_el hs e').1 he'
  exact fun h1 => h (hT.pt_inj hv hc hc' h1)

omit hT in
theorem root_el (hp0 : (S.reg w).rec0.par = none) (hl0 : (S.reg w).rec0.link = none) :
    el S kl w = kl w := by simp [el, hp0, hl0]

/-- On the way down the tour goes on with the first pointer of the order. -/
theorem next_down (hp0 : (S.reg w).rec0.par = none) (hl0 : (S.reg w).rec0.link = none)
    {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {R : NodeRec}
    (hR : Mn (S.reg v).rec0 R) {W : Reg} (hd : W.down = true) (hdep : W.dep = 0 ↔ v = w)
    {q : Option ℕ} {l : List (Fin k × Bool)} (hl : Ord S kl w v q l)
    (hn : ∀ e ∈ el S kl v, q = pt S v e → NxOk S v e W.nx) : nextEdge W R q = hp S v l := by
  rw [nextEdge_eq]
  rcases hl with ⟨rfl, rfl⟩ | ⟨h1, X, e, Y, h2, rfl, rfl⟩
  · have h3 : (W.dep == 0) = true := by simp [hdep]
    simp only [hd, h3, ite_true]
    rw [root_el hp0 hl0, ← hT.kid_eq hv hs, hR.2.1]
    simp
  · have h3 : (W.dep == 0) = false := by simp [hdep, h1]
    have he : e ∈ el S kl v := by rw [h2]; simp
    simp only [hd, h3, ite_true, Bool.false_eq_true, ite_false]
    rw [hT.after_eq hv hs hR h2 (hn e he rfl) false]
    have h4 : (hp S v Y).or (if false = true then none else hp S v (el S kl v)) =
        hp S v (Y ++ X ++ [e]) := by
      simp only [Bool.false_eq_true, ite_false]
      rw [← hT.hp_append hv hs Y _ (fun e' he' => by rw [h2]; simp [he']), h2]
      cases Y <;> cases X <;> simp [hp]
    rw [h4]
    have hnd := hT.nodup_el hv hs
    rw [h2, List.nodup_middle] at hnd
    cases hYX : Y ++ X with
    | nil => simp [hp]
    | cons e' l =>
      have h5 : e' ∈ Y ++ X := by rw [hYX]; exact List.mem_cons_self
      have h6 : e' ≠ e := by
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 (by simp only [List.mem_append] at h5 ⊢; tauto)
      have h7 := hT.hp_ne hv hs (by rw [h2]; simp only [List.mem_append, List.mem_cons] at h5 ⊢; tauto)
        he h6
      simp [hp, h7]

/-- On the way back the tour goes on with the pointer after the one it came back by. -/
theorem next_up (hp0 : (S.reg w).rec0.par = none) (hl0 : (S.reg w).rec0.link = none)
    {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {R : NodeRec}
    (hR : Mn (S.reg v).rec0 R) {W : Reg} (hd : W.down = false) (hdep : W.dep = 0 ↔ v = w)
    {q : Option ℕ} {P l : List (Fin k × Bool)} {e : Fin k × Bool}
    (hl : Ord S kl w v q (P ++ e :: l)) (hf : W.fr = pt S v e) (hn : NxOk S v e W.nx) :
    nextEdge W R q = hp S v l := by
  rw [nextEdge_eq]
  rcases hl with ⟨rfl, h2⟩ | ⟨h1, X, e₀, Y, h2, rfl, h3⟩
  · have h3 : (W.dep == 0) = true := by simp [hdep]
    simp only [hd, h3, Bool.false_eq_true, ite_false, hf]
    rw [hT.after_eq hv hs hR h2.symm hn true]
    simp
  · have h4 : (W.dep == 0) = false := by simp [hdep, h1]
    have he0 : e₀ ∈ el S kl v := by rw [h2]; simp
    simp only [hd, h4, Bool.false_eq_true, ite_false, hf]
    have key : ∃ A B, el S kl v = A ++ e :: B ∧ hp S v (B ++ el S kl v) = hp S v (l ++ [e₀]) := by
      rcases List.append_eq_append_iff.1 h3 with ⟨Q, h5, h6⟩ | ⟨Q, h5, h6⟩
      · cases Q with
        | nil =>
          simp only [List.nil_append, List.append_nil] at h5 h6
          refine ⟨[], l ++ e₀ :: Y, by rw [h2, ← h6]; simp, ?_⟩
          cases l <;> simp [hp]
        | cons e' Q =>
          simp only [List.cons_append, List.cons.injEq] at h6
          obtain ⟨rfl, rfl⟩ := h6
          refine ⟨X ++ e₀ :: P, Q, by rw [h2, h5]; simp, ?_⟩
          rw [h2]
          cases Q <;> cases X <;> simp [hp]
      · refine ⟨Q, l ++ e₀ :: Y, by rw [h2, h6]; simp, ?_⟩
        cases l <;> simp [hp]
    obtain ⟨A, B, h5, h6⟩ := key
    rw [hT.after_eq hv hs hR h5 hn false]
    simp only [Bool.false_eq_true, ite_false]
    rw [← hT.hp_append hv hs B _ (fun e' he' => by rw [h5]; simp [he']), h6]
    have hnd := hT.nodup_el hv hs
    rw [h2, List.nodup_middle] at hnd
    cases l with
    | nil => simp [hp]
    | cons e' l =>
      have h7 : e' ∈ Y ++ X := by rw [← h3]; simp
      have h8 : e' ≠ e₀ := by
        rintro rfl
        exact (List.nodup_cons.1 hnd).1 (by simp only [List.mem_append] at h7 ⊢; tauto)
      have h9 := hT.hp_ne hv hs (by rw [h2]; simp only [List.mem_append, List.mem_cons] at h7 ⊢; tauto)
        he0 h8
      simp [hp, h9]

end Tr

/-! ## The first tour: what the walker decides -/

/-- The record of the node of the walker, once `enter` has been obeyed. -/
def V1 (o : Reg) (R : NodeRec) : NodeRec :=
  if o.down then { R with par2 := o.q, sib2 := o.pf, kid2 := none } else R

/-- The numbers of nodes and of unsettled robots counted so far. -/
def cs1 (o : Reg) : ℕ := if o.down then o.cs + 1 else o.cs
/-- See `cs1`. -/
def cf1 (o : Reg) (nf : ℕ) : ℕ := if o.down then o.cf + nf else o.cf

section Decide

variable (rv : ℕ → ℕ) (o : Reg) (R : NodeRec) (nf : ℕ)

theorem t1_next (hr : o.role = .stl) (hh : o.here = 1) (h0 : o.dep = 0 → o.rec0 = R)
    (hs : ¬ (o.down = true ∧ 2 * o.N ≤ cs1 o + cf1 o nf)) {p : ℕ}
    (hn : nextEdge o R (V1 o R).par2 = some p) : ∃ z1 z2 z3, walkT1 rv o R nf =
      { o with
        cs := cs1 o, cf := cf1 o nf
        cmd := if o.dep = 0 then .no else if o.down then .enter else .f2
        a1 := if o.dep = 0 then z1 else if o.down then o.q else some p
        a2 := if o.dep = 0 then z2 else if o.down then o.pf else z2
        a3 := if o.dep = 0 then z3 else if o.down then some p else z3
        rec0 := if o.dep = 0 then { V1 o R with kid2 := some p } else o.rec0
        pf := (V1 o R).kid2, q := some (rv p), down := true, mv := some p, dmv := 1
        nx := sibOf R (some p) } := by
  cases hd : o.down
  · simp only [V1, cs1, cf1, hd, Bool.false_eq_true, ite_false] at hn hs ⊢
    refine ⟨some p, none, none, ?_⟩
    by_cases h1 : o.dep = 0
    · simp [walkT1, hd, hn, selfCmd, issue, h1, applyCmd, setRec, hh, recHere, h0 h1, hr]
    · simp [walkT1, hd, hn, selfCmd, issue, h1]
  · simp only [V1, cs1, cf1, hd, ite_true, true_and] at hn hs ⊢
    refine ⟨o.q, o.pf, some p, ?_⟩
    by_cases h1 : o.dep = 0
    · simp [walkT1, hd, hn, selfCmd, issue, h1, applyCmd, setRec, hh, recHere, h0 h1, hr, hs]
    · simp [walkT1, hd, hn, selfCmd, issue, h1, hs]

theorem t1_back (hc : o.cmd = .no) (hs : ¬ (o.down = true ∧ 2 * o.N ≤ cs1 o + cf1 o nf))
    (h1 : o.dep ≠ 0) (hn : nextEdge o R (V1 o R).par2 = none) : ∃ z1 z2 z3, walkT1 rv o R nf =
      { o with
        cs := cs1 o, cf := cf1 o nf, cmd := if o.down then .enter else .no
        a1 := if o.down then o.q else z1, a2 := if o.down then o.pf else z2
        a3 := if o.down then none else z3
        nx := sibOf R (V1 o R).par2, fr := (V1 o R).par2.map rv, down := false
        mv := (V1 o R).par2, dmv := 2 } := by
  cases hd : o.down
  · simp only [V1, cs1, cf1, hd, Bool.false_eq_true, ite_false] at hn hs ⊢
    refine ⟨o.a1, o.a2, o.a3, ?_⟩
    simp [walkT1, hd, hn, selfCmd, h1, hc]
  · simp only [V1, cs1, cf1, hd, ite_true, true_and] at hn hs ⊢
    refine ⟨none, none, none, ?_⟩
    simp [walkT1, hd, hn, selfCmd, issue, h1, hs]

theorem t1_root (hr : o.role = .stl) (hh : o.here = 1) (hc : o.cmd = .no) (h0 : o.rec0 = R)
    (hs : ¬ (o.down = true ∧ 2 * o.N ≤ cs1 o + cf1 o nf))
    (h1 : o.dep = 0) (hn : nextEdge o R (V1 o R).par2 = none) : ∃ z1 z2 z3, walkT1 rv o R nf =
      { o with
        cs := cs1 o, cf := cf1 o nf, cmd := .no, a1 := z1, a2 := z2, a3 := z3
        rec0 := V1 o R, mode := .t2, down := true, carry := true, q := none } := by
  cases hd : o.down
  · simp only [V1, cs1, cf1, hd, Bool.false_eq_true, ite_false] at hn hs ⊢
    refine ⟨o.a1, o.a2, o.a3, ?_⟩
    simp [walkT1, hd, hn, selfCmd, h1, hc, h0]
  · simp only [V1, cs1, cf1, hd, ite_true, true_and] at hn hs ⊢
    refine ⟨o.q, o.pf, none, ?_⟩
    simp [walkT1, hd, hn, selfCmd, issue, h1, applyCmd, setRec, hh, recHere, h0, hr, hs]

theorem t1_abort (hs : o.down = true ∧ 2 * o.N ≤ cs1 o + cf1 o nf) (h1 : o.dep ≠ 0) :
    walkT1 rv o R nf =
      { o with
        cs := cs1 o, cf := cf1 o nf, cmd := .enter, a1 := o.q, a2 := o.pf, a3 := none
        mode := .abort, mv := o.q, dmv := 2 } := by
  obtain ⟨hd, hs⟩ := hs
  simp only [cs1, cf1, hd, ite_true] at hs ⊢
  simp [walkT1, hd, selfCmd, issue, h1, hs]

theorem t1_abort0 (hr : o.role = .stl) (hh : o.here = 1) (h0 : o.rec0 = R)
    (hs : o.down = true ∧ 2 * o.N ≤ cs1 o + cf1 o nf) (h1 : o.dep = 0) :
    walkT1 rv o R nf =
      { o with
        cs := cs1 o, cf := cf1 o nf, cmd := .no, a1 := o.q, a2 := o.pf, a3 := none
        rec0 := V1 o R, walk := false, mode := .idle } := by
  obtain ⟨hd, hs⟩ := hs
  simp only [V1, cs1, cf1, hd, ite_true] at hs ⊢
  simp [walkT1, hd, selfCmd, issue, h1, hs, applyCmd, setRec, hh, recHere, h0, hr]

end Decide

/-! ## The state of a component in phase U -/

/-- A component, its tree, and a run of it from the start of a stage. -/
structure Ctx (S : Snap n D k) (N : ℕ) (w : Fin k) (kl : Fin k → List (Fin k × Bool))
    (d : Fin k → ℕ) (pa : Fin k → Fin k) (ue : Fin k → Fin k × Bool) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) : Prop where
  tr : Tr S w kl d pa ue
  regs : ∀ i, StageReg N (S.reg i)
  par0 : (S.reg w).rec0.par = none
  link0 : (S.reg w).rec0.link = none
  rootf : (S.reg w).rec0.root = true
  run : CRun S.G (S.Same w) pos reg
  init : ∀ i, S.Same w i → pos 0 i = S.pos i ∧ reg 0 i = S.reg i

theorem same_neu {S : Snap n D k} {a b : Fin k} (h : S.Same a b)
    (h1 : S.role a = .neu ∨ S.role b = .neu) : a = b := by
  induction h with
  | rel a b h =>
    exfalso
    rcases h with ⟨c, h⟩ | ⟨h2, h3, -⟩
    · have h2 := h.1; have h3 := h.2.1; rw [h2, h3] at h1; simp at h1
    · rw [h3] at h1; rcases h2 with h2 | h2 <;> rw [h2] at h1 <;> simp at h1
  | refl a => rfl
  | symm a b _ ih => exact (ih h1.symm).symm
  | trans a b c _ _ ih1 ih2 =>
    rcases h1 with h1 | h1
    · have h2 := ih1 (Or.inl h1); subst h2; exact ih2 (Or.inl h1)
    · have h2 := ih2 (Or.inr h1); subst h2; exact ih1 (Or.inr h1)

theorem stageReg_stl {N : ℕ} {a : Reg} (h : StageReg N a) (hr : a.role = .stl) :
    a = stlReg a.id a.lab N 0 a.rec0 ∧ a.rec0.door = none ∧ a.rec0.minIn = none := by
  rcases h with h | ⟨lab, r, h, h1, h2⟩ | ⟨lab, h⟩
  · rw [h] at hr; cases hr
  · rw [h]; exact ⟨rfl, h1, h2⟩
  · rw [h] at hr; cases hr

theorem stageReg_free {N : ℕ} {a : Reg} (h : StageReg N a) (hr : a.role = .free) :
    a = freeReg a.id a.lab N 0 := by
  rcases h with h | ⟨lab, r, h, h1, h2⟩ | ⟨lab, h⟩
  · rw [h] at hr; cases hr
  · rw [h] at hr; cases hr
  · rw [h]; rfl

theorem stageReg_role {N : ℕ} {a : Reg} (h : StageReg N a) :
    a.role = .neu ∨ a.role = .stl ∨ a.role = .free := by
  rcases h with h | ⟨lab, r, h, h1, h2⟩ | ⟨lab, h⟩ <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

open Classical in
/-- The number of unsettled robots on the node of `v`. -/
noncomputable def nf (S : Snap n D k) (w v : Fin k) : ℕ :=
  (Finset.univ.filter fun i => S.Same w i ∧ S.role i = .free ∧ S.pos i = S.pos v).card

/-- Every robot of the component is on a node of the component. -/
def Ok (S : Snap n D k) (w : Fin k) (pos : ℕ → Fin k → Fin n) (u : ℕ) : Prop :=
  ∀ i, S.Same w i → ∃ h, S.Same w h ∧ S.role h = .stl ∧ pos u i = S.pos h

/-- The walker between two slots. -/
structure WB (N : ℕ) (W : Reg) (m : Mode) (ca : Bool) : Prop where
  role : W.role = .stl
  fresh : W.fresh = false
  walk : W.walk = true
  two : W.two = false
  trip : W.trip = 0
  here : W.here = 1
  N : W.N = N
  cmd : W.cmd = .no
  mode : W.mode = m
  mv : W.mv = none
  fini : W.fini = false
  carry : W.carry = ca

theorem WB.good {N : ℕ} {W : Reg} {m : Mode} {ca : Bool} (h : WB N W m ca) (hm : m ≠ .t2end) :
    GoodW N W :=
  ⟨h.role, h.fresh, h.walk, h.trip, h.N, Or.inl h.cmd, by rw [h.mode]; exact hm, h.fini⟩

namespace Ctx

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg} (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem roles {i : Fin k} (hi : S.Same w i) : S.role i = .stl ∨ S.role i = .free := by
  rcases stageReg_role (hC.regs i) with h | h | h
  · have := same_neu hi (Or.inr h)
    subst this; exact Or.inl hC.tr.root
  · exact Or.inl h
  · exact Or.inr h

theorem home_ok {i : Fin k} (hi : S.Same w i) :
    ∃ h, S.Same w h ∧ S.role h = .stl ∧ S.pos i = S.pos h := by
  rcases hC.roles hi with h | h
  · exact ⟨i, hi, h, rfl⟩
  · obtain ⟨j, h1, h2⟩ := hC.tr.forest.home i (Or.inl h)
    exact ⟨j, hi.trans (.rel _ _ (Or.inr ⟨Or.inl h, h1, h2⟩)), h1, h2⟩

theorem restS {i : Fin k} (hs : S.role i = .stl) (r : NodeRec) (l : ℕ) :
    RestS { S.reg i with rec0 := r, lab := l } ∧ (S.reg i).N = N := by
  have h := (stageReg_stl (hC.regs i) hs).1
  rw [h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem restF {i : Fin k} (hs : S.role i = .free) (l : ℕ) :
    RestF { S.reg i with lab := l } ∧ (S.reg i).N = N := by
  have h := stageReg_free (hC.regs i) hs
  rw [h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The record that the walker reads. -/
theorem find_x {t : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is (S.Same w) pos reg t π ρ) {x : Fin k} (hx : S.Same w x) (hxw : x ≠ w)
    (hs : S.role x = .stl) (hr : RestS (ρ x)) (hπ : π w = S.pos x) (hπx : π x = S.pos x)
    (hst : ∀ i, S.Same w i → i ≠ w → (ρ i).role = .stl → S.role i = .stl ∧ π i = S.pos i)
    {L : List Reg} (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    (L.find? holder).map (·.rec0) = some (ρ x).rec0 := by
  have h1 : L.find? holder = some (stamp t (ρ x)) := by
    refine find_one ((mem_besides hL _).2 ⟨x, hx, hxw, ?_, (h x hx).2⟩) ?_ fun b hb hp => ?_
    · rw [(h x hx).1, (h w (Snap.Same.refl w)).1, hπ, hπx]
    · have := hr.stamp t; simp [holder, this.role, this.walk, this.here]
    · obtain ⟨j, hj, hjw, h2, rfl⟩ := (mem_besides hL b).1 hb
      rw [(h j hj).1, (h w (Snap.Same.refl w)).1, hπ] at h2
      have h3 : (ρ j).role = .stl := by
        rw [(h j hj).2] at hp
        simp only [holder, stamp_role, Bool.and_eq_true, beq_iff_eq] at hp
        exact hp.1.1
      obtain ⟨h4, h5⟩ := hst j hj hjw h3
      rw [stl_inj hC.tr.forest h4 hs (h5.symm.trans h2)] at *
      exact (h x hx).2
  rw [h1]; simp [stamp_proj Reg.rec0 (fun _ _ => rfl)]

open Classical in
/-- The number of unsettled robots that the walker sees in the first tour. -/
theorem count_x {t : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is (S.Same w) pos reg t π ρ) {x : Fin k} (hπ : π w = S.pos x)
    (hst : ∀ i, S.Same w i → i ≠ w → (ρ i).role = S.role i ∧ π i = S.pos i)
    {L : List Reg} (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    (L.filter fun b => b.role == .free || b.role == .lead).length = nf S w x := by
  rw [count_besides hL, nf]
  refine congrArg Finset.card (Finset.filter_congr fun j _ => ?_)
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨h5, h6⟩ := hst j h1 h2
    rw [(h j h1).1, (h w (Snap.Same.refl w)).1, hπ, h6] at h3
    rw [(h j h1).2, stamp_role, h5] at h4
    refine ⟨h1, ?_, h3⟩
    rcases hC.roles h1 with h7 | h7
    · rw [h7] at h4; simp at h4
    · exact h7
  · rintro ⟨h1, h2, h3⟩
    have h4 : j ≠ w := by rintro rfl; rw [hC.tr.root] at h2; cases h2
    obtain ⟨h5, h6⟩ := hst j h1 h4
    refine ⟨h1, h4, ?_, ?_⟩
    · rw [(h j h1).1, (h w (Snap.Same.refl w)).1, hπ, h6, h3]
    · rw [(h j h1).2, stamp_role, h5, h2]; rfl

end Ctx

/-- Positions in the first tour: the walker is at the home of `x`. -/
def pi1 (S : Snap n D k) (w x : Fin k) (i : Fin k) : Fin n := if i = w then S.pos x else S.pos i

/-- Registers in the first tour. -/
def rho1 (S : Snap n D k) (w : Fin k) (W : Reg) (rc : Fin k → NodeRec) (i : Fin k) : Reg :=
  if i = w then W else if S.role i = .stl then { S.reg i with rec0 := rc i } else S.reg i

/-- The register with which the robot of the root begins the first tour. -/
def begin1 (a : Reg) : Reg := { a with walk := true, mode := .t1, down := true }

/-- **The state in the first tour** at the beginning of a slot: walker `W` at `x`, records `rc`. -/
structure A1 (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n) (reg : ℕ → Fin k → Reg)
    (m : Mode) (t : ℕ) (x : Fin k) (W : Reg) (rc : Fin k → NodeRec) : Prop where
  is : Is (S.Same w) pos reg t (pi1 S w x) (rho1 S w (if t = 0 then S.reg w else W) rc)
  t8 : t % 8 = 0
  zero : t = 0 → W = begin1 (S.reg w)
  wb : WB N W m false
  id : W.id = (S.reg w).id ∧ W.lab = (S.reg w).lab
  rcw : W.rec0 = rc w
  main : ∀ h, Mn (S.reg h).rec0 (rc h)
  dep : W.dep = d x
  mem : S.Same w x
  stl : S.role x = .stl

theorem core_begin (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) (L : List Reg) (hf : a.fresh = false)
    (hr : a.role = .stl) (hT : a.T = 0) (h0 : a.rec0.root = true) :
    core deg rv a L = if (walker rv (begin1 a) L 0).1.role = .neu then walker rv (begin1 a) L 0
      else (tick (walker rv (begin1 a) L 0).1, (walker rv (begin1 a) L 0).2) := by
  cases a
  simp only at hf hr hT h0
  subst hf hr hT
  unfold core
  simp only [Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_self, ite_true, h0, begin1,
    show (Role.stl == Role.neu) = false from rfl, Nat.zero_mod]
  split
  · rename_i h; exact (ite_eq_left (beq_iff_eq.1 h)).symm
  · rename_i h; exact (ite_eq_right (fun h' => h (beq_iff_eq.2 h'))).symm

/-- The first round of a slot, for the walker. -/
theorem walk_zero {G : PortGraph (Fin n) D} {C : Fin k → Prop} {pos : ℕ → Fin k → Fin n}
    {reg : ℕ → Fin k → Reg} (hR : CRun G C pos reg) {w : Fin k} (hw : C w) {t N : ℕ} {a W : Reg}
    (ht : t % 8 = 0) (hu : t + 1 < G0 N) (ha : reg t w = stamp t a)
    (haW : (t ≠ 0 ∧ a = W ∧ W.role = .stl ∧ W.fresh = false ∧ W.walk = true) ∨
      (t = 0 ∧ W = begin1 a ∧ a.role = .stl ∧ a.fresh = false ∧ a.rec0.root = true)) :
    ∃ L : List Reg, (L : Multiset Reg) = besides C (pos t) (reg t) w ∧
      ∀ W1 : Reg, walker (revN (G.rev (pos t w))) (stamp t W) L 0 = (stamp t W1, none) →
        W1.role ≠ .neu → W1.N = N →
        pos (t + 1) w = pos t w ∧ reg (t + 1) w = stamp (t + 1) W1 := by
  obtain ⟨L, hL, h1, h2⟩ := hR t w hw
  refine ⟨L, hL, fun W1 h3 h4 h5 => ?_⟩
  have key : core (G.degree (pos t w)) (revN (G.rev (pos t w))) (stamp t a) L =
      (tick (stamp t W1), none) := by
    rcases haW with ⟨h6, rfl, h7, h8, h9⟩ | ⟨rfl, rfl, h7, h8, h9⟩
    · have hr : a.role ≠ .neu := by rw [h7]; decide
      rw [core_of_stl _ _ _ L (by rw [stamp_of _ _ hr]; exact h8) (by rw [stamp_role]; exact h7)
        (fun h => absurd (by rw [stamp_of _ _ hr] at h; exact h) h6) (stamp t W1, none)]
      · rw [ite_eq_right (by rw [stamp_role]; exact h4)]
      · have h10 : (stamp t a).walk = true := by rw [stamp_of _ _ hr]; exact h9
        have h11 : (stamp t a).T % 8 = 0 := by rw [stamp_of _ _ hr]; exact ht
        rw [ite_eq_left h10, h11]; exact h3
    · have hr : a.role ≠ .neu := by rw [h7]; decide
      have h10 : stamp 0 (begin1 a) = begin1 (stamp 0 a) := by
        rw [stamp_of _ _ hr, stamp_of _ _ (by exact hr)]; rfl
      rw [h10] at h3
      have h11 : (stamp 0 a).fresh = false := by rw [stamp_of _ _ hr]; exact h8
      have h12 : (stamp 0 a).T = 0 := by rw [stamp_of _ _ hr]
      have h13 : (stamp 0 a).rec0.root = true := by rw [stamp_of _ _ hr]; exact h9
      have h14 : (stamp 0 a).role = .stl := by rw [stamp_role]; exact h7
      have h15 : (stamp 0 W1).role ≠ .neu := by rw [stamp_role]; exact h4
      rw [core_begin _ _ _ L h11 h14 h12 h13, h3]
      exact ite_eq_right h15
  rw [ha, key] at h1 h2
  exact ⟨h2, h1.trans (tick_stamp h4 h5 hu)⟩

theorem Tr.dep_zero {S : Snap n D k} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
    {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} (hT : Tr S w kl d pa ue) {x : Fin k}
    (hx : S.Same w x) (hs : S.role x = .stl) : d x = 0 ↔ x = w := by
  constructor
  · intro h; by_contra h1
    have := (hT.depth.up x hx hs h1).2; omega
  · rintro rfl; exact hT.depth.root

/-- All robots of the component are on its nodes from time `t` to time `t'`. -/
def OkI (S : Snap n D k) (w : Fin k) (pos : ℕ → Fin k → Fin n) (t t' : ℕ) : Prop :=
  ∀ u, t ≤ u → u ≤ t' → Ok S w pos u

theorem OkI.trans {S : Snap n D k} {w : Fin k} {pos : ℕ → Fin k → Fin n} {t t' t'' : ℕ}
    (h : OkI S w pos t t') (h' : OkI S w pos t' t'') : OkI S w pos t t'' := fun u h1 h2 => by
  rcases Nat.le_total u t' with h3 | h3
  exacts [h u h1 h3, h' u h3 h2]

section Tour1

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

theorem rho1_ne (W : Reg) (rc : Fin k → NodeRec) {i : Fin k} (h : i ≠ w) :
    rho1 S w W rc i = if S.role i = .stl then { S.reg i with rec0 := rc i } else S.reg i :=
  ite_eq_right h

theorem rho1_role (W : Reg) (rc : Fin k → NodeRec) {i : Fin k} (h : i ≠ w) :
    (rho1 S w W rc i).role = S.role i := by
  rw [rho1_ne W rc h]; split <;> rfl

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem rho1_low (W : Reg) (rc : Fin k → NodeRec) {i : Fin k} (hi : S.Same w i) (h : i ≠ w) :
    Low N (rho1 S w W rc i) := by
  rw [rho1_ne W rc h]
  rcases hC.roles hi with h1 | h1
  · rw [ite_eq_left h1]; exact Or.inl (hC.restS h1 _ _)
  · rw [ite_eq_right (by rw [h1]; decide)]; exact Or.inr (Or.inl (hC.restF h1 _))

theorem ok_pi1 {t x} (hx : S.Same w x) (hs : S.role x = .stl)
    (h : ∀ i, S.Same w i → pos t i = pi1 S w x i) : Ok S w pos t := by
  intro i hi
  rw [h i hi]; unfold pi1
  split
  · exact ⟨x, hx, hs, rfl⟩
  · exact hC.home_ok hi

/-- One slot from a state of the first tour. -/
theorem slotA {m : Mode} (hm : m ≠ .t2end) {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t x W rc) (hu : t + 8 < G0 N) {W1 : Reg} (hW1 : GoodW N W1)
    (hdec : ∀ L : List Reg, (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w →
      walker (revN (S.G.rev (S.pos x))) (stamp t W) L 0 = (stamp t W1, none)) :
    Is (S.Same w) pos reg (t + 8)
      (nextPos S.G w W1 (pi1 S w x) (rho1 S w (if t = 0 then S.reg w else W) rc))
      (nextReg w W1 (pi1 S w x) (rho1 S w (if t = 0 then S.reg w else W) rc)) ∧
    ∀ u, t ≤ u → u ≤ t + 7 → Ok S w pos u := by
  have hw := Snap.Same.refl (S := S) w
  have hroot := stageReg_stl (hC.regs w) hC.tr.root
  have hpw : pos t w = S.pos x := by rw [(hA.is w hw).1]; simp [pi1]
  have h1 := slot hC.run hA.is hw hA.t8 hu (fun i hi hiw => hC.rho1_low _ rc hi hiw) hW1 ?_ ?_
  · refine ⟨h1.1, fun u h2 h3 => ?_⟩
    have h4 := h1.2 (u - t) (by omega)
    rw [show t + (u - t) = u by omega] at h4
    exact hC.ok_pi1 hA.mem hA.stl h4
  · obtain ⟨L, hL, h2⟩ := walk_zero (N := N) (W := W) hC.run hw hA.t8 (by omega) (hA.is w hw).2 (by
      have hrw : rho1 S w (if t = 0 then S.reg w else W) rc w = if t = 0 then S.reg w else W :=
        ite_eq_left rfl
      rw [hrw]
      by_cases h3 : t = 0
      · rw [ite_eq_left h3]
        exact Or.inr ⟨h3, hA.zero h3, hC.tr.root, by rw [hroot.1]; rfl, hC.rootf⟩
      · rw [ite_eq_right h3]
        exact Or.inl ⟨h3, rfl, hA.wb.role, hA.wb.fresh, hA.wb.walk⟩)
    rw [hpw] at h2
    have h3 := h2 W1 (hdec L hL) (by rw [hW1.role]; decide) hW1.N
    exact ⟨h3.1.trans (by simp [pi1]), h3.2⟩
  · have hrw : rho1 S w (if t = 0 then S.reg w else W) rc w = if t = 0 then S.reg w else W :=
      ite_eq_left rfl
    rw [hrw]
    by_cases h3 : t = 0
    · rw [ite_eq_left h3]
      refine Or.inr ⟨h3, ?_, ?_, fun i hi hiw h4 => ?_⟩
      · exact (hC.restS hC.tr.root _ _).1
      · rw [hroot.1]; rfl
      · rw [rho1_role _ _ hiw] at h4
        rw [rho1_ne _ _ hiw, ite_eq_left h4]
        change (rc i).root = false
        rw [(hA.main i).2.2.2.2.2.2.2]
        by_contra h5
        obtain ⟨r, -, h6⟩ := hC.tr.forest.root w (by rw [hC.tr.root]; decide)
        exact hiw ((h6 i ⟨hi, h4, by simpa using h5⟩).trans (h6 w ⟨hw, hC.tr.root, hC.rootf⟩).symm)
    · rw [ite_eq_right h3]
      exact Or.inl ⟨h3, hA.wb.good hm, hA.wb.cmd, fun h4 => absurd h4 (by rw [hA.wb.carry]; simp)⟩

/-- A slot in which nobody is carried. -/
theorem slotB {m : Mode} (hm : m ≠ .t2end) {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t x W rc) (hu : t + 8 < G0 N) {W1 : Reg} (hW1 : GoodW N W1)
    (hdec : ∀ L : List Reg, (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w →
      walker (revN (S.G.rev (S.pos x))) (stamp t W) L 0 = (stamp t W1, none))
    (hca : W1.carry = false) (hf : W1.fini = false) (htw : W1.two = false ∧ W1.here = 1)
    (hid : W1.id = W.id ∧ W1.lab = W.lab) {R : NodeRec}
    (hR0 : W1.rec0 = if x = w then R else rc w)
    (heff : x ≠ w → eff W1 { S.reg x with rec0 := rc x } = { S.reg x with rec0 := R })
    (hRm : Mn (rc x) R) {c : Fin k} (hgo : go S.G (S.pos x) W1.mv = S.pos c) (hc : S.Same w c)
    (hcs : S.role c = .stl) (hdep : newDep W1 = d c) :
    A1 S N w d pos reg W1.mode (t + 8) c (fin' W1) (Function.update rc x R) ∧
      OkI S w pos t (t + 8) := by
  obtain ⟨h1, h2⟩ := hC.slotA hm hA hu hW1 hdec
  have h3 : ∀ i, S.Same w i →
      nextPos S.G w W1 (pi1 S w x) (rho1 S w (if t = 0 then S.reg w else W) rc) i = pi1 S w c i := by
    intro i hi
    unfold nextPos pi1
    by_cases h4 : i = w
    · simp [h4, hgo]
    · simp [h4, hca]
  have hA' : A1 S N w d pos reg W1.mode (t + 8) c (fin' W1) (Function.update rc x R) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hdep, hc, hcs⟩
    · intro i hi
      refine ⟨(h1 i hi).1.trans (h3 i hi), (h1 i hi).2.trans (congrArg _ ?_)⟩
      rw [ite_eq_right (show ¬ (t + 8 = 0) by omega)]
      unfold nextReg
      by_cases h4 : i = w
      · simp [h4, rho1]
      · rw [ite_eq_right h4, rho1_ne _ _ h4, rho1_ne _ _ h4]
        have h5 : pi1 S w x i = S.pos i := ite_eq_right h4
        have h6 : pi1 S w x w = S.pos x := ite_eq_left rfl
        rw [h5, h6]
        rcases hC.roles hi with h7 | h7
        · simp only [h7, ite_true]
          by_cases h8 : i = x
          · subst h8
            simp only [ite_true, Function.update_self]
            exact heff h4
          · have h9 : S.pos i ≠ S.pos x := fun h9 => h8 (stl_inj hC.tr.forest h7 hA.stl h9)
            rw [ite_eq_right h9, Function.update_of_ne h8]
        · have h8 : ¬ S.role i = .stl := by rw [h7]; decide
          simp only [h8, ite_false]
          split
          · have h9 : (S.reg i).role = .free := h7
            simp [eff, h9, hca]
          · rfl
    · have := hA.t8; omega
    · intro h; omega
    · exact ⟨hW1.role, hW1.fresh, hW1.walk, htw.1, hW1.trip, htw.2, hW1.N, rfl, rfl, rfl, hf, hca⟩
    · exact ⟨hid.1.trans hA.id.1, hid.2.trans hA.id.2⟩
    · change W1.rec0 = _
      rw [hR0]
      by_cases h4 : x = w
      · subst h4; simp
      · rw [ite_eq_right h4, Function.update_of_ne (Ne.symm h4)]
    · intro h
      by_cases h4 : h = x
      · subst h4
        rw [Function.update_self]
        have := hA.main h
        unfold Mn at this hRm ⊢
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := this
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hRm
        exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
          b7.trans a7, b8.trans a8⟩
      · rw [Function.update_of_ne h4]; exact hA.main h
  refine ⟨hA', fun u h4 h5 => ?_⟩
  rcases Nat.lt_or_ge u (t + 8) with h6 | h6
  · exact h2 u h4 (by omega)
  · rw [show u = t + 8 by omega]
    exact hC.ok_pi1 hc hcs fun i hi => (hA'.is i hi).1

/-- What the walker reads in the first tour. -/
theorem read1 {m : Mode} {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t x W rc) {L : List Reg}
    (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    (if (stamp t W).dep == 0 then some (stamp t W).rec0 else (L.find? holder).map (·.rec0)) =
      some (rc x) ∧
    (L.filter fun b => b.role == .free || b.role == .lead).length = nf S w x := by
  have hd : (stamp t W).dep = d x := by rw [stamp_proj Reg.dep (fun _ _ => rfl)]; exact hA.dep
  refine ⟨?_, ?_⟩
  · by_cases h1 : x = w
    · subst h1
      rw [hd, hC.tr.depth.root, stamp_proj Reg.rec0 (fun _ _ => rfl), hA.rcw]; simp
    · have h2 : d x ≠ 0 := fun h => h1 ((hC.tr.dep_zero hA.mem hA.stl).1 h)
      have h3 : ((stamp t W).dep == 0) = false := by rw [hd]; simpa using h2
      rw [h3]
      simp only [Bool.false_eq_true, ite_false]
      have h4 := hC.find_x hA.is hA.mem h1 hA.stl (by
        rw [rho1_ne _ _ h1, ite_eq_left hA.stl]; exact (hC.restS hA.stl _ _).1)
        (ite_eq_left rfl) (ite_eq_right h1) (fun i hi hiw h => ⟨by
          rwa [rho1_role _ _ hiw] at h, ite_eq_right hiw⟩) hL
      rw [h4, rho1_ne _ _ h1, ite_eq_left hA.stl]
  · exact hC.count_x hA.is (ite_eq_left rfl) (fun i _ hiw => ⟨rho1_role _ _ hiw, ite_eq_right hiw⟩) hL

theorem read_t1 {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg .t1 t x W rc) (rv : ℕ → ℕ) {L : List Reg}
    (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    walker rv (stamp t W) L 0 = (walkT1 rv (stamp t W) (rc x) (nf S w x), none) := by
  obtain ⟨h1, h2⟩ := hC.read1 hA hL
  have h3 : (stamp t W).mode = .t1 := (stamp_proj Reg.mode (fun _ _ => rfl) t W).trans hA.wb.mode
  unfold walker
  simp only [beq_self_eq_true, ite_true, h1, h2, h3]

theorem read_abort {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg .abort t x W rc) (rv : ℕ → ℕ) {L : List Reg}
    (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    walker rv (stamp t W) L 0 = (stamp t (if W.dep = 0 then
      { W with walk := false, mode := .idle, mv := none } else
      { W with mv := (rc x).par2, dmv := 2 }), none) := by
  obtain ⟨h1, h2⟩ := hC.read1 hA hL
  have hWr : W.role ≠ .neu := by rw [hA.wb.role]; decide
  have h3 : (stamp t W).mode = .abort :=
    (stamp_proj Reg.mode (fun _ _ => rfl) t W).trans hA.wb.mode
  have h4 : (stamp t W).dep = W.dep := stamp_proj Reg.dep (fun _ _ => rfl) t W
  unfold walker
  simp only [beq_self_eq_true, ite_true, h1, h3]
  rw [h4]
  by_cases h5 : W.dep = 0
  · simp only [h5, beq_self_eq_true, ite_true]
    rw [stamp_of _ _ hWr, stamp_of _ _ (by exact hWr)]
  · have h6 : (W.dep == 0) = false := by simpa using h5
    simp only [h5, h6, Bool.false_eq_true, ite_false]
    have h7 : stamp t { W with mv := (rc x).par2, dmv := 2 } =
        { ({ W with mv := (rc x).par2, dmv := 2 } : Reg) with T := t } := stamp_of _ _ hWr
    rw [h7, stamp_of t W hWr]
    simp only [hA.wb.mode]

/-- One slot on the way back of a walker that has counted `2N` robots. -/
theorem abort_step {t : ℕ} {x c : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg .abort t x W rc) (hu : t + 8 < G0 N) {e : Fin k × Bool}
    (he : Ends S e x c) (hd : d x = d c + 1) (hp : (rc x).par2 = pt S x e) :
    ∃ W', A1 S N w d pos reg .abort (t + 8) c W' rc ∧ OkI S w pos t (t + 8) := by
  obtain ⟨p, h1, h2, -⟩ := he.port (hC.tr.ne hA.mem he)
  have h0 : W.dep ≠ 0 := by rw [hA.dep]; omega
  have hWr : W.role ≠ .neu := by rw [hA.wb.role]; decide
  have hb := hA.wb
  have h3 := hC.slotB (m := .abort) (by decide) hA hu
    (W1 := { W with mv := (rc x).par2, dmv := 2 }) (R := rc x) (c := c)
    ⟨hb.role, hb.fresh, hb.walk, hb.trip, hb.N, Or.inl hb.cmd, by simp [hb.mode], hb.fini⟩
    (fun L hL => by rw [hC.read_abort hA _ hL, ite_eq_right h0]) hb.carry hb.fini
    ⟨hb.two, hb.here⟩ ⟨rfl, rfl⟩ (by
      by_cases h4 : x = w
      · rw [ite_eq_left h4]; subst h4; exact hA.rcw
      · rw [ite_eq_right h4]; exact hA.rcw)
    (fun _ => by
      have h5 : (S.reg x).role = .stl := hA.stl
      simp [eff, h5, hb.cmd]) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    (by rw [show ({ W with mv := (rc x).par2, dmv := 2 } : Reg).mv = some p from hp.trans h1]
        exact hop_go h2) (hA.mem.trans he.same) he.stl.2
    (by simp only [newDep, hp, h1]; simp [hA.dep, hd])
  rw [Function.update_eq_self] at h3
  exact ⟨_, by simpa [hb.mode] using h3.1, h3.2⟩

end Ctx

/-- **The walker is about to decide at `x`** in the first tour: `V` is the record of `x` after `enter`,
`cs` and `cf` are the counts with `x`, and `l` are the pointers still to take. -/
structure D1 (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) (t : ℕ) (x : Fin k) (W : Reg) (rc : Fin k → NodeRec) (V : NodeRec)
    (cs cf : ℕ) (l : List (Fin k × Bool)) : Prop where
  a : A1 S N w d pos reg .t1 t x W rc
  hV : V = V1 W (rc x)
  hcs : cs = cs1 W
  hcf : cf = cf1 W (nf S w x)
  lt : cs + cf < 2 * N
  nxt : nextEdge W (rc x) V.par2 = hp S x l
  time : t + 8 * d x + 16 = 16 * cs

theorem nextEdge_stamp (t : ℕ) (W : Reg) (R : NodeRec) (q : Option ℕ) :
    nextEdge (stamp t W) R q = nextEdge W R q := by unfold stamp; split <;> rfl
theorem V1_stamp (t : ℕ) (W : Reg) (R : NodeRec) : V1 (stamp t W) R = V1 W R := by
  unfold stamp; split <;> rfl
theorem cs1_stamp (t : ℕ) (W : Reg) : cs1 (stamp t W) = cs1 W := by unfold stamp; split <;> rfl
theorem cf1_stamp (t : ℕ) (W : Reg) (m : ℕ) : cf1 (stamp t W) m = cf1 W m := by
  unfold stamp; split <;> rfl

theorem V1_mn (W : Reg) (R : NodeRec) : Mn R (V1 W R) := by
  unfold V1; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem G0_eq (N : ℕ) : G0 N = 128 * N + 64 := by unfold G0; ring

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

/-- The walker goes down to a child. -/
theorem go_next {t : ℕ} {x c : Fin k} {W : Reg} {rc : Fin k → NodeRec} {V : NodeRec} {cs cf : ℕ}
    {e : Fin k × Bool} {l : List (Fin k × Bool)}
    (hD : D1 S N w d pos reg t x W rc V cs cf (e :: l)) (he : Ends S e x c) (hd : d c = d x + 1) :
    ∃ W', A1 S N w d pos reg .t1 (t + 8) c W' (Function.update rc x { V with kid2 := pt S x e }) ∧
      W'.down = true ∧ W'.q = pt S c e ∧ W'.pf = V.kid2 ∧ NxOk S c e W'.nx ∧ W'.cs = cs ∧ W'.cf = cf ∧
      OkI S w pos t (t + 8) := by
  obtain ⟨hA, hV, hcs, hcf, hlt, hnxt, htime⟩ := hD
  have hu : t + 8 < G0 N := by rw [G0_eq]; omega
  obtain ⟨p, h1, h2, h3⟩ := he.port (hC.tr.ne hA.mem he)
  have hb := hA.wb
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  have hst := stamp_of t W hWr
  have hnxt' : nextEdge (stamp t W) (rc x) (V1 (stamp t W) (rc x)).par2 = some p := by
    rw [nextEdge_stamp, V1_stamp, ← hV, hnxt]; simp [hp, h1]
  have hd0 : W.dep = 0 ↔ x = w := by rw [hA.dep]; exact hC.tr.dep_zero hA.mem hA.stl
  obtain ⟨z1, z2, z3, h4⟩ := t1_next (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x)
    (by rw [stamp_role]; exact hb.role) (by rw [hst]; exact hb.here)
    (fun h => by
      rw [stamp_proj Reg.dep (fun _ _ => rfl)] at h
      rw [stamp_proj Reg.rec0 (fun _ _ => rfl), hA.rcw, hd0.1 h])
    (by rw [cs1_stamp, cf1_stamp, ← hcs, ← hcf, stamp_proj Reg.N (fun _ _ => rfl), hb.N]; omega) hnxt'
  rw [cs1_stamp, cf1_stamp, V1_stamp, ← hV, ← hcs, ← hcf] at h4
  let W1 : Reg := { W with
        cs := cs, cf := cf
        cmd := if W.dep = 0 then .no else if W.down then .enter else .f2
        a1 := if W.dep = 0 then z1 else if W.down then W.q else some p
        a2 := if W.dep = 0 then z2 else if W.down then W.pf else z2
        a3 := if W.dep = 0 then z3 else if W.down then some p else z3
        rec0 := if W.dep = 0 then { V with kid2 := some p } else W.rec0
        pf := V.kid2, q := some (revN (S.G.rev (S.pos x)) p), down := true, mv := some p, dmv := 1
        nx := sibOf (rc x) (some p) }
  have h5 : walkT1 (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x) = stamp t W1 := by
    rw [h4, hst, stamp_of t W1 (by exact hWr)]
  have h6 := hC.slotB (m := .t1) (by decide) hA hu (W1 := W1) (R := { V with kid2 := pt S x e }) (c := c)
    ⟨hb.role, hb.fresh, hb.walk, hb.trip, hb.N, by
      change (if W.dep = 0 then Cmd.no else if W.down = true then .enter else .f2) = .no ∨
        UCmd (if W.dep = 0 then Cmd.no else if W.down = true then .enter else .f2)
      by_cases h7 : W.dep = 0 <;> cases W.down <;> simp [UCmd, h7], by simp [W1, hb.mode], hb.fini⟩
    (fun L hL => by rw [hC.read_t1 hA _ hL, h5]) hb.carry hb.fini ⟨hb.two, hb.here⟩ ⟨rfl, rfl⟩
    (by
      simp only [W1, hd0, h1, hA.rcw])
    (fun hxw => by
      have h7 : (S.reg x).role = .stl := hA.stl
      have h8 : (S.reg x).here = 1 := (hC.restS hA.stl (S.reg x).rec0 (S.reg x).lab).1.here
      have h9 : W.dep ≠ 0 := fun h => hxw (hd0.1 h)
      subst hV
      cases hdn : W.down <;>
        simp [eff, W1, h7, h8, h9, hdn, applyCmd, setRec, recHere, V1, h1])
    (by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := V1_mn W (rc x)
      rw [← hV] at a1 a2 a3 a4 a5 a6 a7 a8
      exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩)
    (hop_go h2) (hA.mem.trans he.same) he.stl.2
    (by simp [newDep, W1, hA.dep, hd])
  refine ⟨fin' W1, by simpa [W1, hb.mode] using h6.1, rfl, h3.symm, rfl, ?_, rfl, rfl, h6.2⟩
  have h7 := hC.tr.sibOf_ok hA.mem he (hA.main x)
  rw [h1] at h7; exact h7

/-- The walker goes back to the node before. -/
theorem go_back {t : ℕ} {x c : Fin k} {W : Reg} {rc : Fin k → NodeRec} {V : NodeRec} {cs cf : ℕ}
    {e : Fin k × Bool}
    (hD : D1 S N w d pos reg t x W rc V cs cf []) (he : Ends S e x c) (hd : d x = d c + 1)
    (hpar : V.par2 = pt S x e) :
    ∃ W', A1 S N w d pos reg .t1 (t + 8) c W' (Function.update rc x V) ∧
      W'.down = false ∧ W'.fr = pt S c e ∧ NxOk S c e W'.nx ∧ W'.cs = cs ∧ W'.cf = cf ∧
      OkI S w pos t (t + 8) := by
  obtain ⟨hA, hV, hcs, hcf, hlt, hnxt, htime⟩ := hD
  have hu : t + 8 < G0 N := by rw [G0_eq]; omega
  obtain ⟨p, h1, h2, h3⟩ := he.port (hC.tr.ne hA.mem he)
  have hb := hA.wb
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  have hst := stamp_of t W hWr
  have hd0 : W.dep ≠ 0 := by rw [hA.dep]; omega
  have hxw : x ≠ w := fun h => hd0 (by rw [hA.dep]; exact (hC.tr.dep_zero hA.mem hA.stl).2 h)
  obtain ⟨z1, z2, z3, h4⟩ := t1_back (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x)
    (by rw [hst]; exact hb.cmd)
    (by rw [cs1_stamp, cf1_stamp, ← hcs, ← hcf, stamp_proj Reg.N (fun _ _ => rfl), hb.N]; omega)
    (by rw [stamp_proj Reg.dep (fun _ _ => rfl)]; exact hd0)
    (by rw [nextEdge_stamp, V1_stamp, ← hV, hnxt]; rfl)
  rw [cs1_stamp, cf1_stamp, V1_stamp, ← hV, ← hcs, ← hcf] at h4
  let W1 : Reg := { W with
        cs := cs, cf := cf, cmd := if W.down then .enter else .no
        a1 := if W.down then W.q else z1, a2 := if W.down then W.pf else z2
        a3 := if W.down then none else z3
        nx := sibOf (rc x) V.par2, fr := V.par2.map (revN (S.G.rev (S.pos x))), down := false
        mv := V.par2, dmv := 2 }
  have h5 : walkT1 (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x) = stamp t W1 := by
    rw [h4, hst, stamp_of t W1 (by exact hWr)]
  have h6 := hC.slotB (m := .t1) (by decide) hA hu (W1 := W1) (R := V) (c := c)
    ⟨hb.role, hb.fresh, hb.walk, hb.trip, hb.N, by
      change (if W.down = true then Cmd.enter else .no) = .no ∨
        UCmd (if W.down = true then Cmd.enter else .no)
      cases W.down <;> simp [UCmd], by simp [W1, hb.mode], hb.fini⟩
    (fun L hL => by rw [hC.read_t1 hA _ hL, h5]) hb.carry hb.fini ⟨hb.two, hb.here⟩ ⟨rfl, rfl⟩
    (by rw [ite_eq_right hxw]; exact hA.rcw)
    (fun hxw => by
      have h7 : (S.reg x).role = .stl := hA.stl
      have h8 : (S.reg x).here = 1 := (hC.restS hA.stl (S.reg x).rec0 (S.reg x).lab).1.here
      subst hV
      cases hdn : W.down <;>
        simp [eff, W1, h7, h8, hdn, applyCmd, setRec, recHere, V1])
    (hV ▸ V1_mn W (rc x))
    (by rw [show W1.mv = some p from hpar.trans h1]; exact hop_go h2) (hA.mem.trans he.same) he.stl.2
    (by simp [newDep, W1, hA.dep, hd, hpar, h1])
  refine ⟨fin' W1, by simpa [W1, hb.mode] using h6.1, rfl, ?_, ?_, rfl, rfl, h6.2⟩
  · change V.par2.map _ = _
    rw [hpar, h1, h3]; rfl
  · have h7 := hC.tr.sibOf_ok hA.mem he (hA.main x)
    rw [← hpar] at h7; exact h7

/-- The walker counts `2N` robots at a new node and goes back. -/
theorem go_abort {t : ℕ} {x c : Fin k} {W : Reg} {rc : Fin k → NodeRec} (hu : t + 8 < G0 N)
    (hA : A1 S N w d pos reg .t1 t x W rc) (hdn : W.down = true)
    (hs : 2 * N ≤ cs1 W + cf1 W (nf S w x)) {e : Fin k × Bool} (he : Ends S e x c)
    (hd : d x = d c + 1) (hpar : W.q = pt S x e) :
    ∃ W' rc', A1 S N w d pos reg .abort (t + 8) c W' rc' ∧ (∀ h, h ≠ x → rc' h = rc h) ∧
      OkI S w pos t (t + 8) := by
  obtain ⟨p, h1, h2, h3⟩ := he.port (hC.tr.ne hA.mem he)
  have hb := hA.wb
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  have hst := stamp_of t W hWr
  have hd0 : W.dep ≠ 0 := by rw [hA.dep]; omega
  have hxw : x ≠ w := fun h => hd0 (by rw [hA.dep]; exact (hC.tr.dep_zero hA.mem hA.stl).2 h)
  have h4 := t1_abort (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x)
    ⟨by rw [hst]; exact hdn, by
      rw [cs1_stamp, cf1_stamp, stamp_proj Reg.N (fun _ _ => rfl), hb.N]; exact hs⟩
    (by rw [stamp_proj Reg.dep (fun _ _ => rfl)]; exact hd0)
  rw [cs1_stamp, cf1_stamp] at h4
  let W1 : Reg := { W with
        cs := cs1 W, cf := cf1 W (nf S w x), cmd := .enter, a1 := W.q, a2 := W.pf, a3 := none
        mode := .abort, mv := W.q, dmv := 2 }
  have h5 : walkT1 (revN (S.G.rev (S.pos x))) (stamp t W) (rc x) (nf S w x) = stamp t W1 := by
    rw [h4, hst, stamp_of t W1 (by exact hWr)]
  have h6 := hC.slotB (m := .t1) (by decide) hA hu (W1 := W1) (R := V1 W (rc x)) (c := c)
    ⟨hb.role, hb.fresh, hb.walk, hb.trip, hb.N, Or.inr (Or.inl rfl), by simp [W1], hb.fini⟩
    (fun L hL => by rw [hC.read_t1 hA _ hL, h5]) hb.carry hb.fini ⟨hb.two, hb.here⟩ ⟨rfl, rfl⟩
    (by rw [ite_eq_right hxw]; exact hA.rcw)
    (fun hxw => by
      have h7 : (S.reg x).role = .stl := hA.stl
      have h8 : (S.reg x).here = 1 := (hC.restS hA.stl (S.reg x).rec0 (S.reg x).lab).1.here
      simp [eff, W1, h7, h8, hdn, applyCmd, setRec, recHere, V1])
    (V1_mn W (rc x))
    (by rw [show W1.mv = some p from hpar.trans h1]; exact hop_go h2) (hA.mem.trans he.same) he.stl.2
    (by simp [newDep, W1, hA.dep, hd, hpar, h1])
  exact ⟨fin' W1, _, h6.1, fun h hh => Function.update_of_ne hh _ _, h6.2⟩

end Ctx

end Tour1

/-! ## The first tour -/

/-- Append the children in `τ`, taken in this order and each put in front, to the child list `acc`. -/
def revapp {α : Type} : Kids α → Kids α → Kids α
  | .nil, acc => acc
  | .node c a b, acc => revapp b (.node c (revapp a .nil) acc)

theorem revapp_perm {α : Type} (τ : Kids α) : ∀ acc : Kids α,
    (revapp τ acc).sites.Perm (τ.sites ++ acc.sites) := by
  induction τ with
  | nil => intro acc; exact .refl _
  | node c a b iha ihb =>
    intro acc
    refine (ihb _).trans ?_
    simp only [Kids.sites, List.cons_append]
    refine List.perm_middle.trans (List.Perm.cons c ?_)
    have h := iha .nil
    simp only [Kids.sites, List.append_nil] at h
    refine ((h.append_right _).append_left _).trans ?_
    rw [← List.append_assoc]
    exact (List.perm_append_comm.append_right _)

/-- The new pointers `par2`, `kid2`, `sib2` hold the child list `τ` of `v`, from the port `o` on. -/
def Rep2 (S : Snap n D k) (d : Fin k → ℕ) (rc : Fin k → NodeRec) : Fin k → Option ℕ → Kids (Fin k) → Prop
  | _, o, .nil => o = none
  | v, o, .node c a b => ∃ p, o = some p ∧ (S.hop (S.pos v) p = some (S.pos c) ∧ S.Same v c ∧ S.role c = .stl ∧
        d c = d v + 1) ∧
      (rc c).par2 = some (revN (S.G.rev (S.pos v)) p) ∧ Rep2 S d rc c (rc c).kid2 a ∧
      Rep2 S d rc v (rc c).sib2 b

theorem Rep2.congr {S : Snap n D k} {d : Fin k → ℕ} {rc rc' : Fin k → NodeRec} (τ : Kids (Fin k)) :
    ∀ v o, (∀ h ∈ τ.sites, rc' h = rc h) → Rep2 S d rc v o τ → Rep2 S d rc' v o τ := by
  induction τ with
  | nil => intro v o _ h; exact h
  | node c a b iha ihb =>
    rintro v o h ⟨p, h1, h2, h3, h4, h5⟩
    have hc := h c (by simp [Kids.sites])
    refine ⟨p, h1, h2, by rw [hc]; exact h3, ?_, ?_⟩
    · rw [hc]; exact iha c _ (fun x hx => h x (by simp [Kids.sites, hx])) h4
    · rw [hc]; exact ihb v _ (fun x hx => h x (by simp [Kids.sites, hx])) h5

section Tour1b

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem ord_mem {v : Fin k} (hv : S.Same w v) (hs : S.role v = .stl) {q : Option ℕ}
    {l : List (Fin k × Bool)} (h : Ord S kl w v q l) {e : Fin k × Bool} (he : e ∈ l) :
    ∃ c, Ends S e v c := by
  refine (hC.tr.mem_el hs e).1 ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨-, X, e', Y, h1, -, rfl⟩
  · exact he
  · rw [h1]; simp only [List.mem_append, List.mem_cons] at he ⊢; tauto

open Classical in
/-- The counts of a set of nodes never exceed the size of the component. -/
theorem count_le (vis : Finset (Fin k)) (h : ∀ x ∈ vis, S.Same w x ∧ S.role x = .stl) :
    vis.card + ∑ x ∈ vis, nf S w x ≤ (S.team w).card := by
  have h1 : (vis.biUnion fun x => Finset.univ.filter fun i =>
      S.Same w i ∧ S.role i = .free ∧ S.pos i = S.pos x).card = ∑ x ∈ vis, nf S w x := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun x _ => by unfold nf; congr
    · intro x hx y hy hxy
      refine Finset.disjoint_left.2 ?_
      intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      exact hxy (stl_inj hC.tr.forest (h x hx).2 (h y hy).2 (hi.2.2.symm.trans hi'.2.2))
  rw [← h1, ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun i hi => S.mem_team.2 ?_
    rcases Finset.mem_union.1 hi with h2 | h2
    · exact (h i h2).1
    · obtain ⟨x, -, h3⟩ := Finset.mem_biUnion.1 h2
      exact (Finset.mem_filter.1 h3).2.1
  · rw [Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨x, -, h3⟩ := Finset.mem_biUnion.1 hi'
    have h4 := (Finset.mem_filter.1 h3).2.2.1
    rw [(h i hi).2] at h4; cases h4

/-- What the first tour of the subtrees `τ` at `v` leaves behind. -/
def Done1 (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) (t : ℕ) (v : Fin k) (rc : Fin k → NodeRec) (V : NodeRec)
    (vis : Finset (Fin k)) (τ acc : Kids (Fin k)) : Prop :=
  ∃ t' W' rc' V', t ≤ t' ∧ D1 S N w d pos reg t' v W' rc' V' (vis ∪ τ.sites.toFinset).card
      (∑ x ∈ vis ∪ τ.sites.toFinset, nf S w x) [] ∧
    V'.par2 = V.par2 ∧ V'.sib2 = V.sib2 ∧ (∀ h, h ≠ v → h ∉ τ.sites → rc' h = rc h) ∧
    Rep2 S d rc' v V'.kid2 (revapp τ acc) ∧ OkI S w pos t t'

/-- The walker has counted `2N` robots and is back at `v`. -/
def Fail1 (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) (t : ℕ) (v : Fin k) (rc : Fin k → NodeRec) (V : NodeRec)
    (τ : Kids (Fin k)) : Prop :=
  ∃ t' W' rc', t ≤ t' ∧ A1 S N w d pos reg .abort t' v W' rc' ∧ (rc' v).par2 = V.par2 ∧
    (∀ h, h ≠ v → h ∉ τ.sites → rc' h = rc h) ∧ t' + 8 * d v ≤ 32 * N ∧
    2 * N ≤ (S.team w).card ∧ OkI S w pos t t'

/-- **The first tour**, by induction on the depth-first tree. -/
theorem tour1 (τ : Kids (Fin k)) : ∀ (v : Fin k) (P l : List (Fin k × Bool)) (t : ℕ) (W : Reg)
    (rc : Fin k → NodeRec) (V : NodeRec) (vis : Finset (Fin k)) (acc : Kids (Fin k)),
    RepE S kl v l τ → Tr.Kid S d pa ue v l → Ord S kl w v V.par2 (P ++ l) → τ.sites.Nodup →
    (∀ x ∈ τ.sites, x ∉ vis) → v ∈ vis → (∀ x ∈ vis, S.Same w x ∧ S.role x = .stl) →
    D1 S N w d pos reg t v W rc V vis.card (∑ x ∈ vis, nf S w x) l →
    Rep2 S d rc v V.kid2 acc → (∀ x ∈ acc.sites, x ∈ vis ∧ x ≠ v) →
    Done1 S N w d pos reg t v rc V vis τ acc ∨ Fail1 S N w d pos reg t v rc V τ := by
  classical
  induction τ with
  | nil =>
    intro v P l t W rc V vis acc hr _ _ _ _ _ _ hD hacc _
    have hr' : l = [] := hr
    subst hr'
    refine Or.inl ⟨t, W, rc, V, le_rfl, ?_, rfl, rfl, fun _ _ _ => rfl, hacc, fun u h1 h2 => ?_⟩
    · simpa [Kids.sites] using hD
    · rw [show u = t by omega]
      exact hC.ok_pi1 hD.a.mem hD.a.stl fun i hi => (hD.a.is i hi).1
  | node c a b iha ihb =>
    rintro v P l t W rc V vis acc ⟨e, l, rfl, he, ⟨X, Y, hel, hra⟩, hrb⟩ hk hord hnd hdis hvv hvis hD
      hacc hacc'
    have hv := (hvis v hvv).1
    have hvs := (hvis v hvv).2
    obtain ⟨c', h1, hdc, h2, h3⟩ := hk e List.mem_cons_self
    obtain rfl := hC.tr.ends_unique hv he h1
    clear h1
    have hcm : S.Same w c := hv.trans he.same
    have hcs := he.stl.2
    have hvc : v ≠ c := hC.tr.ne hv he
    have hcw : c ≠ w := by
      rintro rfl; rw [hC.tr.depth.root] at hdc; omega
    have hcvis : c ∉ vis := hdis c (by simp [Kids.sites])
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd
    obtain ⟨⟨hca, hcb⟩, hnda, hndb, hab⟩ := hnd
    have hvts : v ∉ a.sites ∧ v ∉ b.sites :=
      ⟨fun h => hdis v (by simp [Kids.sites, h]) hvv, fun h => hdis v (by simp [Kids.sites, h]) hvv⟩
    -- down to `c`
    obtain ⟨W1, hA1, hdn, hq, hpf, hnx, hcs1, hcf1, hok1⟩ := hC.go_next hD he hdc
    obtain ⟨p, hp1, hp2, hp3⟩ := he.port hvc
    have hins : (insert c vis).card = vis.card + 1 := Finset.card_insert_of_notMem hcvis
    have hsum : ∑ x ∈ insert c vis, nf S w x = nf S w c + ∑ x ∈ vis, nf S w x :=
      Finset.sum_insert hcvis
    have hc1 : cs1 W1 = (insert c vis).card := by simp only [cs1, hdn, ite_true, hcs1]; omega
    have hc2 : cf1 W1 (nf S w c) = ∑ x ∈ insert c vis, nf S w x := by
      simp only [cf1, hdn, ite_true, hcf1]; omega
    have hvis' : ∀ x ∈ insert c vis, S.Same w x ∧ S.role x = .stl := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨hcm, hcs⟩
      · exact hvis x hx
    have ht := hD.time
    have hlt := hD.lt
    set rc1 := Function.update rc v { V with kid2 := pt S v e } with hrc1
    have hrc1v : rc1 v = { V with kid2 := pt S v e } := Function.update_self _ _ _
    by_cases hbig : 2 * N ≤ cs1 W1 + cf1 W1 (nf S w c)
    · -- too many robots
      right
      obtain ⟨W2, rc2, hA2, hfr, hok2⟩ := hC.go_abort (by rw [G0_eq]; omega) hA1 hdn hbig he.symm hdc hq
      refine ⟨_, W2, rc2, by omega, hA2, ?_, ?_, by omega, ?_, hok1.trans hok2⟩
      · rw [hfr v hvc, hrc1v]
      · intro h hh1 hh2
        rw [hfr h (fun h' => hh2 (by simp [Kids.sites, h'])), hrc1, Function.update_of_ne hh1]
      · have := hC.count_le _ hvis'
        omega
    · -- the subtree of `c`
      have hV1 : V1 W1 (rc1 c) = { rc1 c with par2 := W1.q, sib2 := W1.pf, kid2 := none } := by
        simp [V1, hdn]
      have hordc : Ord S kl w c W1.q (Y ++ X) := Or.inr ⟨hcw, X, e, Y, hel, hq, rfl⟩
      have hecl : e ∈ el S kl c := by rw [hel]; simp
      have hDc : D1 S N w d pos reg (t + 8) c W1 rc1 (V1 W1 (rc1 c)) (insert c vis).card
          (∑ x ∈ insert c vis, nf S w x) (Y ++ X) := by
        refine ⟨hA1, rfl, hc1.symm, hc2.symm, by omega, ?_, by omega⟩
        rw [hV1]
        refine hC.tr.next_down hC.par0 hC.link0 hcm hcs (hA1.main c) hdn ?_ hordc fun e' he' h => ?_
        · rw [hA1.dep]; exact hC.tr.dep_zero hcm hcs
        · by_cases h4 : e' = e
          · rw [h4]; exact hnx
          · rw [hq] at h; exact absurd h.symm (hC.tr.hp_ne hcm hcs he' hecl h4)
      have hka := hC.tr.kid_child hv he hdc hel
      rcases iha c [] (Y ++ X) (t + 8) W1 rc1 _ (insert c vis) .nil hra hka (by rw [hV1]; exact hordc)
        hnda (fun x hx h => by
          rcases Finset.mem_insert.1 h with rfl | h
          · exact hca hx
          · exact hdis x (by simp [Kids.sites, hx]) h) (Finset.mem_insert_self _ _) hvis' hDc
        (by rw [hV1]; exact rfl) (fun x hx => by simp [Kids.sites] at hx) with hdone | hfail
      · obtain ⟨t2, W2, rc2, V2, ht2, hD2, hpar2, hsib2, hfr2, hrep2, hok2⟩ := hdone
        rw [hV1] at hpar2 hsib2
        have hD2lt := hD2.lt
        have hD2t := hD2.time
        obtain ⟨W3, hA3, hup, hfr3, hnx3, hcs3, hcf3, hok3⟩ :=
          hC.go_back hD2 he.symm hdc (hpar2.trans hq)
        set vis3 := insert c vis ∪ a.sites.toFinset with hvis3
        set rc3 := Function.update rc2 c V2 with hrc3
        have hrc3c : rc3 c = V2 := Function.update_self _ _ _
        have hfr3' : ∀ h, h ≠ c → h ∉ a.sites → rc3 h = rc1 h := fun h h4 h5 => by
          rw [hrc3, Function.update_of_ne h4]; exact hfr2 h h4 h5
        have hrc3v : rc3 v = { V with kid2 := pt S v e } := by
          rw [hfr3' v hvc hvts.1, hrc1v]
        have hrc3o : ∀ h, h ≠ v → h ≠ c → h ∉ a.sites → rc3 h = rc h := fun h h4 h5 h6 => by
          rw [hfr3' h h5 h6, hrc1, Function.update_of_ne h4]
        have hsa : ∀ x ∈ a.sites, S.Same w x ∧ S.role x = .stl := by
          have h4 : (Y ++ X).Nodup := by
            have h9 := hC.tr.nodup_el hcm hcs
            rw [hel, List.nodup_middle] at h9
            exact List.nodup_append_comm.1 (List.nodup_cons.1 h9).2
          intro x hx
          have := (hC.tr.rep_sites a c _ hra h4 hcm hka).1 x hx
          exact ⟨this.1, this.2.1⟩
        have hvis3' : ∀ x ∈ vis3, S.Same w x ∧ S.role x = .stl := by
          intro x hx
          rcases Finset.mem_union.1 hx with hx | hx
          · exact hvis' x hx
          · exact hsa x (List.mem_toFinset.1 hx)
        have hV3 : V1 W3 (rc3 v) = { V with kid2 := pt S v e } := by simp [V1, hup, hrc3v]
        have hDv : D1 S N w d pos reg (t2 + 8) v W3 rc3 { V with kid2 := pt S v e } vis3.card
            (∑ x ∈ vis3, nf S w x) l := by
          refine ⟨hA3, hV3.symm, by simp [cs1, hup, hcs3], by simp [cf1, hup, hcf3], hD2lt, ?_, by omega⟩
          refine hC.tr.next_up hC.par0 hC.link0 hv hvs (hA3.main v) hup ?_ hord hfr3 hnx3
          rw [hA3.dep]; exact hC.tr.dep_zero hv hvs
        have hacc3 : Rep2 S d rc3 v (pt S v e) (.node c (revapp a .nil) acc) := by
          refine ⟨p, hp1, ⟨hp2, he.same, hcs, hdc⟩, ?_, ?_, ?_⟩
          · rw [hrc3c, hpar2, hq, hp3]
          · rw [hrc3c]
            refine hrep2.congr _ _ _ fun h hh => Function.update_of_ne ?_ _ _
            rintro rfl
            have := (revapp_perm a .nil).mem_iff.1 hh
            simp only [Kids.sites, List.append_nil] at this
            exact hca this
          · rw [hrc3c, hsib2, hpf]
            refine hacc.congr _ _ _ fun h hh => ?_
            obtain ⟨h4, h5⟩ := hacc' h hh
            exact hrc3o h h5 (fun h' => hcvis (h' ▸ h4))
              (fun h' => hdis h (by simp [Kids.sites, h']) h4)
        have hset : vis3 ∪ b.sites.toFinset = vis ∪ (Kids.node c a b).sites.toFinset := by
          ext x; simp [hvis3, Kids.sites]
        rcases ihb v (P ++ [e]) l (t2 + 8) W3 rc3 _ vis3 (.node c (revapp a .nil) acc) hrb
          (fun e' he' => hk e' (List.mem_cons_of_mem _ he')) (by simpa using hord) hndb (fun x hx h => by
            simp only [hvis3, Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at h
            rcases h with (rfl | h) | h
            · exact hcb hx
            · exact hdis x (by simp [Kids.sites, hx]) h
            · exact hab x h x hx rfl) (by simp [hvis3, hvv]) hvis3' hDv hacc3 (fun x hx => by
            simp only [Kids.sites, List.mem_cons, List.mem_append] at hx
            simp only [hvis3, Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
            rcases hx with rfl | hx | hx
            · exact ⟨by simp, hvc.symm⟩
            · have := (revapp_perm a .nil).mem_iff.1 hx
              simp only [Kids.sites, List.append_nil] at this
              exact ⟨by simp [this], fun h => hvts.1 (h ▸ this)⟩
            · exact ⟨by simp [(hacc' x hx).1], (hacc' x hx).2⟩) with hdone | hfail
        · left
          obtain ⟨t4, W4, rc4, V4, ht4, hD4, hpar4, hsib4, hfr4, hrep4, hok4⟩ := hdone
          rw [hset] at hD4
          refine ⟨t4, W4, rc4, V4, by omega, hD4, hpar4, hsib4, fun h h4 h5 => ?_, hrep4,
            ((hok1.trans hok2).trans hok3).trans hok4⟩
          simp only [Kids.sites, List.mem_cons, List.mem_append, not_or] at h5
          rw [hfr4 h h4 h5.2.2, hrc3o h h4 h5.1 h5.2.1]
        · right
          obtain ⟨t4, W4, rc4, ht4, hA4, hpar4, hfr4, htt, hN, hok4⟩ := hfail
          refine ⟨t4, W4, rc4, by omega, hA4, hpar4, fun h h4 h5 => ?_, htt, hN,
            ((hok1.trans hok2).trans hok3).trans hok4⟩
          simp only [Kids.sites, List.mem_cons, List.mem_append, not_or] at h5
          rw [hfr4 h h4 h5.2.2, hrc3o h h4 h5.1 h5.2.1]
      · right
        obtain ⟨t2, W2, rc2, ht2, hA2, hpar2, hfr2, htt, hN, hok2⟩ := hfail
        rw [hV1] at hpar2
        obtain ⟨W3, hA3, hok3⟩ := hC.abort_step hA2 (by rw [G0_eq]; omega) he.symm hdc (hpar2.trans hq)
        refine ⟨_, W3, rc2, by omega, hA3, ?_, fun h h4 h5 => ?_, by omega, hN,
          (hok1.trans hok2).trans hok3⟩
        · rw [hfr2 v hvc hvts.1, hrc1v]
        · simp only [Kids.sites, List.mem_cons, List.mem_append, not_or] at h5
          rw [hfr2 h h5.1 h5.2.1, hrc1, Function.update_of_ne h4]

end Ctx

end Tour1b

/-! ## The second tour -/

/-- What the second tour reads next at a node with record `R`. -/
def nx2 (W : Reg) (R : NodeRec) : Option ℕ := if W.down then R.kid2 else W.nx

/-- The record after `commit`. -/
def cm (R : NodeRec) (b : Bool) : NodeRec :=
  { par := R.par2, kid := R.kid2, sib := R.sib2, root := b, par2 := R.par2, kid2 := R.kid2,
    sib2 := R.sib2 }

theorem t2_down (o : Reg) (R : NodeRec) {p : ℕ} (h : nx2 o R = some p) :
    walkT2 o R = { o with mv := some p, dmv := 1, down := true } := by
  unfold walkT2; unfold nx2 at h; rw [h]

theorem t2_up (o : Reg) (R : NodeRec) (h : nx2 o R = none) (h1 : o.dep ≠ 0) :
    walkT2 o R = { o with
      nx := R.sib2, cmd := if o.cf = 0 then .neut else .commit, a1 := none, a2 := none, a3 := none
      mv := R.par2, dmv := 2, down := false } := by
  unfold walkT2; unfold nx2 at h; rw [h]
  by_cases h2 : o.cf = 0 <;> simp [h1, h2, issue]

theorem t2_neut (o : Reg) (R : NodeRec) (h : nx2 o R = none) (h1 : o.dep = 0) (h2 : o.cf = 0) :
    walkT2 o R = neuReg o.id := by
  unfold walkT2; unfold nx2 at h; rw [h]
  simp [h1, h2, issue, selfCmd, applyCmd, neuReg]

theorem t2_commit (o : Reg) (R : NodeRec) (hr : o.role = .stl) (hh : o.here = 1) (h0 : o.rec0 = R)
    (h : nx2 o R = none) (h1 : o.dep = 0) (h2 : o.cf ≠ 0) :
    walkT2 o R = { o with
      nx := R.sib2, cmd := .no, a1 := some 1, a2 := none, a3 := none, rec0 := cm R true
      mode := .t2end, fini := true, carry := false, mv := none } := by
  unfold walkT2; unfold nx2 at h; rw [h]
  simp [h1, h2, issue, selfCmd, applyCmd, setRec, hh, recHere, h0, hr, cm]

/-- The home of `i` is one of the nodes `vs`. -/
def At (S : Snap n D k) (vs : Finset (Fin k)) (i : Fin k) : Prop := ∃ h ∈ vs, S.pos i = S.pos h

theorem at_insert {S : Snap n D k} {vs : Finset (Fin k)} {x i : Fin k} :
    At S (insert x vs) i ↔ S.pos i = S.pos x ∨ At S vs i := by simp [At]

/-- The register of a settled robot after the second tour has left it. -/
def done2 (a : Reg) (cf L : ℕ) (R : NodeRec) : Reg :=
  if cf = 0 then neuReg a.id else { a with lab := L, rec0 := cm R false }

open Classical in
/-- Positions in the second tour: the walker at `x` carries the unsettled robots of the nodes `vs`. -/
noncomputable def pi2 (S : Snap n D k) (w : Fin k) (vs : Finset (Fin k)) (x i : Fin k) : Fin n :=
  if i = w ∨ (S.role i = .free ∧ At S vs i) then S.pos x else S.pos i

open Classical in
/-- Registers in the second tour: the settled robots `ds` have obeyed `commit` or `neut`. -/
noncomputable def rho2 (S : Snap n D k) (w : Fin k) (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) (i : Fin k) : Reg :=
  if i = w then W else if S.role i = .stl then
    (if i ∈ ds then done2 (S.reg i) cf (S.reg w).lab (rc i) else { S.reg i with rec0 := rc i })
  else if At S vs i then { S.reg i with lab := (S.reg w).lab } else S.reg i

theorem pi2_w {S : Snap n D k} {w : Fin k} (vs : Finset (Fin k)) (x : Fin k) :
    pi2 S w vs x w = S.pos x := ite_eq_left (Or.inl rfl)

theorem pi2_stl {S : Snap n D k} {w i : Fin k} (vs : Finset (Fin k)) (x : Fin k) (hi : i ≠ w)
    (h : S.role i = .stl) : pi2 S w vs x i = S.pos i :=
  ite_eq_right (by rintro (h' | ⟨h', -⟩); exacts [hi h', by rw [h] at h'; cases h'])

theorem pi2_at {S : Snap n D k} {w i : Fin k} (vs : Finset (Fin k)) (x : Fin k)
    (h : S.role i = .free) (ha : At S vs i) : pi2 S w vs x i = S.pos x := ite_eq_left (Or.inr ⟨h, ha⟩)

theorem pi2_off {S : Snap n D k} {w i : Fin k} (vs : Finset (Fin k)) (x : Fin k) (hi : i ≠ w)
    (ha : ¬ At S vs i) : pi2 S w vs x i = S.pos i :=
  ite_eq_right (by rintro (h' | ⟨-, h'⟩); exacts [hi h', ha h'])

theorem rho2_w {S : Snap n D k} {w : Fin k} (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) : rho2 S w cf vs ds W rc w = W := ite_eq_left rfl

theorem rho2_in {S : Snap n D k} {w i : Fin k} (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) (hi : i ≠ w) (h : S.role i = .stl) (hd : i ∈ ds) :
    rho2 S w cf vs ds W rc i = done2 (S.reg i) cf (S.reg w).lab (rc i) := by
  unfold rho2; rw [ite_eq_right hi, ite_eq_left h, ite_eq_left hd]

theorem rho2_out {S : Snap n D k} {w i : Fin k} (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) (hi : i ≠ w) (h : S.role i = .stl) (hd : i ∉ ds) :
    rho2 S w cf vs ds W rc i = { S.reg i with rec0 := rc i } := by
  unfold rho2; rw [ite_eq_right hi, ite_eq_left h, ite_eq_right hd]

theorem rho2_at {S : Snap n D k} {w i : Fin k} (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) (hi : i ≠ w) (h : S.role i = .free) (ha : At S vs i) :
    rho2 S w cf vs ds W rc i = { S.reg i with lab := (S.reg w).lab } := by
  unfold rho2; rw [ite_eq_right hi, ite_eq_right (by rw [h]; decide), ite_eq_left ha]

theorem rho2_off {S : Snap n D k} {w i : Fin k} (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg)
    (rc : Fin k → NodeRec) (hi : i ≠ w) (h : S.role i = .free) (ha : ¬ At S vs i) :
    rho2 S w cf vs ds W rc i = S.reg i := by
  unfold rho2; rw [ite_eq_right hi, ite_eq_right (by rw [h]; decide), ite_eq_right ha]

/-- **The state in the second tour** at the beginning of a slot. -/
structure A2 (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) (cs cf : ℕ) (vs ds : Finset (Fin k)) (t : ℕ) (x : Fin k) (W : Reg)
    (rc : Fin k → NodeRec) : Prop where
  is : Is (S.Same w) pos reg t (pi2 S w vs x) (rho2 S w cf vs ds W rc)
  t8 : t % 8 = 0
  pos : t ≠ 0
  wb : WB N W .t2 true
  id : W.id = (S.reg w).id ∧ W.lab = (S.reg w).lab
  rcw : W.rec0 = rc w
  dep : W.dep = d x
  mem : S.Same w x
  stl : S.role x = .stl
  cs : W.cs = cs
  cf : W.cf = cf

section Tour2

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem rho2_low (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg) (rc : Fin k → NodeRec) {i : Fin k}
    (hi : S.Same w i) (h : i ≠ w) : Low N (rho2 S w cf vs ds W rc i) := by
  unfold rho2
  rw [ite_eq_right h]
  rcases hC.roles hi with h1 | h1
  · rw [ite_eq_left h1]
    split
    · unfold done2; split
      · exact Or.inr (Or.inr (restN_neuReg _))
      · exact Or.inl (hC.restS h1 _ _)
    · exact Or.inl (hC.restS h1 _ _)
  · rw [ite_eq_right (by rw [h1]; decide)]
    split <;> exact Or.inr (Or.inl (hC.restF h1 _))

theorem rho2_free (cf : ℕ) (vs ds : Finset (Fin k)) (W : Reg) (rc : Fin k → NodeRec) {i : Fin k}
    (hi : S.Same w i) (h : i ≠ w) :
    (rho2 S w cf vs ds W rc i).role = .free ↔ S.role i = .free := by
  unfold rho2
  rw [ite_eq_right h]
  rcases hC.roles hi with h1 | h1
  · have h2 : (S.reg i).role = .stl := h1
    rw [ite_eq_left h1, h1]
    split
    · unfold done2; split <;> simp [neuReg, h2]
    · simp [h2]
  · have h2 : (S.reg i).role = .free := h1
    rw [ite_eq_right (by rw [h1]; decide), h1]
    split <;> simp [h2]

theorem ok_pi2 {t x} {vs : Finset (Fin k)} (hx : S.Same w x) (hs : S.role x = .stl)
    (h : ∀ i, S.Same w i → pos t i = pi2 S w vs x i) : Ok S w pos t := by
  intro i hi
  rw [h i hi]; unfold pi2
  split
  · exact ⟨x, hx, hs, rfl⟩
  · exact hC.home_ok hi

/-- The register `find? holder` returns, in the second tour. -/
theorem read2 {cs cf t : ℕ} {vs ds : Finset (Fin k)} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A2 S N w d pos reg cs cf vs ds t x W rc) (hx : x ∉ ds) (rv : ℕ → ℕ) {L : List Reg}
    (hL : (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w) :
    walker rv (stamp t W) L 0 = (walkT2 (stamp t W) (rc x), none) := by
  have hd : (stamp t W).dep = d x := by rw [stamp_proj Reg.dep (fun _ _ => rfl)]; exact hA.dep
  have h1 : (if (stamp t W).dep == 0 then some (stamp t W).rec0 else
      (L.find? holder).map (·.rec0)) = some (rc x) := by
    by_cases h1 : x = w
    · subst h1
      rw [hd, hC.tr.depth.root, stamp_proj Reg.rec0 (fun _ _ => rfl), hA.rcw]; simp
    · have h2 : d x ≠ 0 := fun h => h1 ((hC.tr.dep_zero hA.mem hA.stl).1 h)
      have h3 : ((stamp t W).dep == 0) = false := by rw [hd]; simpa using h2
      have h5 : rho2 S w cf vs ds W rc x = { S.reg x with rec0 := rc x } := by
        unfold rho2; rw [ite_eq_right h1, ite_eq_left hA.stl, ite_eq_right hx]
      have h6 : ∀ i, i ≠ w → S.role i = .stl → pi2 S w vs x i = S.pos i := fun i hi hs => by
        unfold pi2; rw [ite_eq_right]; rintro (h | ⟨h, -⟩)
        · exact hi h
        · rw [hs] at h; cases h
      rw [h3]
      simp only [Bool.false_eq_true, ite_false]
      have h4 := hC.find_x hA.is hA.mem h1 hA.stl (by rw [h5]; exact (hC.restS hA.stl _ _).1)
        (by unfold pi2; rw [ite_eq_left (Or.inl rfl)]) (h6 x h1 hA.stl) (fun i hi hiw h => by
          have h7 : S.role i = .stl := by
            rcases hC.roles hi with h8 | h8
            · exact h8
            · rw [(hC.rho2_free cf vs ds W rc hi hiw).2 h8] at h; cases h
          exact ⟨h7, h6 i hiw h7⟩) hL
      rw [h4, h5]
  have h3 : (stamp t W).mode = .t2 := (stamp_proj Reg.mode (fun _ _ => rfl) t W).trans hA.wb.mode
  unfold walker
  simp only [beq_self_eq_true, ite_true, h1, h3]

/-- One slot of the second tour. -/
theorem slotC {cs cf t : ℕ} {vs ds ds' : Finset (Fin k)} {x c : Fin k} {W : Reg}
    {rc : Fin k → NodeRec} (hA : A2 S N w d pos reg cs cf vs ds t x W rc) (hx : x ∉ ds)
    (hu : t + 8 < G0 N) {W1 : Reg}
    (hdec : walkT2 (stamp t W) (rc x) = stamp t W1)
    (h1W : W1.cmd = .no ∨ UCmd W1.cmd) (hs : W1 = { W with
      cmd := W1.cmd, mv := W1.mv, dmv := W1.dmv, down := W1.down, nx := W1.nx, a1 := W1.a1
      a2 := W1.a2, a3 := W1.a3 })
    (heff : x ≠ w → eff W1 { S.reg x with rec0 := rc x } =
      if x ∈ ds' then done2 (S.reg x) cf (S.reg w).lab (rc x) else { S.reg x with rec0 := rc x })
    (hds : ∀ i, i ≠ x → (i ∈ ds' ↔ i ∈ ds))
    (hgo : go S.G (S.pos x) W1.mv = S.pos c) (hc : S.Same w c)
    (hcs : S.role c = .stl) (hdep : newDep W1 = d c) :
    A2 S N w d pos reg cs cf (insert x vs) ds' (t + 8) c (fin' W1) rc ∧ OkI S w pos t (t + 8) := by
  have hb := hA.wb
  have hw := Snap.Same.refl (S := S) w
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩ :
      W1.role = W.role ∧ W1.fresh = W.fresh ∧ W1.walk = W.walk ∧ W1.trip = W.trip ∧ W1.N = W.N ∧
      W1.mode = W.mode ∧ W1.fini = W.fini ∧ W1.carry = W.carry ∧ W1.lab = W.lab ∧ W1.id = W.id ∧
      W1.rec0 = W.rec0 ∧ W1.cs = W.cs ∧ W1.cf = W.cf ∧ W1.two = W.two ∧ W1.here = W.here := by
    rw [hs]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hG : GoodW N W1 := ⟨r1.trans hb.role, r2.trans hb.fresh, r3.trans hb.walk, r4.trans hb.trip,
    r5.trans hb.N, h1W, by rw [r6, hb.mode]; decide, r7.trans hb.fini⟩
  have hca : W1.carry = true := r8.trans hb.carry
  have hrw : rho2 S w cf vs ds W rc w = W := by unfold rho2; rw [ite_eq_left rfl]
  have hpw : pi2 S w vs x w = S.pos x := by unfold pi2; rw [ite_eq_left (Or.inl rfl)]
  have hsl := slot hC.run hA.is hw hA.t8 hu
    (fun i hi hiw => hC.rho2_low cf vs ds W rc hi hiw) hG (by
      obtain ⟨L, hL, h2⟩ := walk_zero (N := N) (W := W) hC.run hw hA.t8 (by omega) (hA.is w hw).2
        (by rw [hrw]; exact Or.inl ⟨hA.pos, rfl, hb.role, hb.fresh, hb.walk⟩)
      have h3 := h2 W1 (by rw [(hA.is w hw).1, hpw, hC.read2 hA hx _ hL, hdec])
        (by rw [hG.role]; decide) hG.N
      exact ⟨h3.1.trans (hA.is w hw).1, h3.2⟩)
    (Or.inl ⟨hA.pos, by rw [hrw]; exact hb.good (by decide), by rw [hrw]; exact hb.cmd,
      fun _ => ⟨hca, by rw [hrw]; exact r9⟩⟩)
  clear hs
  have hwx : ∀ i, i ≠ w → S.role i = .free →
      (pi2 S w vs x i = S.pos x ↔ At S (insert x vs) i) := fun i hi hf => by
    rw [at_insert]
    by_cases h : At S vs i
    · simp [pi2_at vs x hf h, h]
    · simp [pi2_off vs x hi h, h]
  have hpi : ∀ i, S.Same w i → nextPos S.G w W1 (pi2 S w vs x) (rho2 S w cf vs ds W rc) i =
      pi2 S w (insert x vs) c i := by
    intro i hi
    unfold nextPos
    rw [hpw, hgo]
    by_cases h4 : i = w
    · rw [ite_eq_left (Or.inl h4), h4, pi2_w]
    · have h5 := hC.rho2_free cf vs ds W rc hi h4
      rcases hC.roles hi with h6 | h6
      · rw [ite_eq_right, pi2_stl _ _ h4 h6, pi2_stl _ _ h4 h6]
        rintro (h7 | ⟨-, h7, -⟩)
        · exact h4 h7
        · rw [h5, h6] at h7; cases h7
      · by_cases h7 : At S (insert x vs) i
        · rw [ite_eq_left (Or.inr ⟨(hwx i h4 h6).2 h7, h5.2 h6, hca⟩), pi2_at _ _ h6 h7]
        · rw [ite_eq_right, pi2_off _ _ h4 h7, pi2_off _ _ h4]
          · exact fun h8 => h7 (at_insert.2 (Or.inr h8))
          · rintro (h8 | ⟨h8, -⟩)
            · exact h4 h8
            · exact h7 ((hwx i h4 h6).1 h8)
  have hA' : A2 S N w d pos reg cs cf (insert x vs) ds' (t + 8) c (fin' W1) rc := by
    refine ⟨fun i hi => ⟨(hsl.1 i hi).1.trans (hpi i hi), (hsl.1 i hi).2.trans (congrArg _ ?_)⟩, ?_,
      by omega, ⟨hG.role, hG.fresh, hG.walk, r14.trans hb.two, hG.trip, r15.trans hb.here, hG.N, rfl,
        r6.trans hb.mode, rfl, hG.fini, hca⟩, ⟨r10.trans hA.id.1, r9.trans hA.id.2⟩,
      r11.trans hA.rcw, hdep, hc, hcs, r12.trans hA.cs, r13.trans hA.cf⟩
    · unfold nextReg
      rw [hpw]
      by_cases h4 : i = w
      · rw [ite_eq_left h4, h4, rho2_w]
      · rw [ite_eq_right h4]
        rcases hC.roles hi with h7 | h7
        · rw [pi2_stl _ _ h4 h7]
          by_cases h8 : i = x
          · rw [ite_eq_left (by rw [h8])]
            subst h8
            rw [rho2_out _ _ _ _ _ h4 h7 hx, heff h4]
            by_cases h9 : i ∈ ds'
            · rw [ite_eq_left h9, rho2_in _ _ _ _ _ h4 h7 h9]
            · rw [ite_eq_right h9, rho2_out _ _ _ _ _ h4 h7 h9]
          · rw [ite_eq_right fun h9 => h8 (stl_inj hC.tr.forest h7 hA.stl h9)]
            by_cases h9 : i ∈ ds
            · rw [rho2_in _ _ _ _ _ h4 h7 h9, rho2_in _ _ _ _ _ h4 h7 ((hds i h8).2 h9)]
            · rw [rho2_out _ _ _ _ _ h4 h7 h9, rho2_out _ _ _ _ _ h4 h7 fun h => h9 ((hds i h8).1 h)]
        · have h9 : (S.reg i).role = .free := h7
          have h10 : W1.lab = (S.reg w).lab := r9.trans hA.id.2
          by_cases h11 : At S (insert x vs) i
          · rw [ite_eq_left ((hwx i h4 h7).2 h11), rho2_at _ _ _ _ _ h4 h7 h11]
            by_cases h12 : At S vs i
            · rw [rho2_at _ _ _ _ _ h4 h7 h12]; simp [eff, h9, hca, h10]
            · rw [rho2_off _ _ _ _ _ h4 h7 h12]; simp [eff, h9, hca, h10]
          · have h12 : ¬ At S vs i := fun h => h11 (at_insert.2 (Or.inr h))
            rw [ite_eq_right fun h => h11 ((hwx i h4 h7).1 h), rho2_off _ _ _ _ _ h4 h7 h12,
              rho2_off _ _ _ _ _ h4 h7 h11]
    · have := hA.t8; omega
  refine ⟨hA', fun u h4 h5 => ?_⟩
  rcases Nat.lt_or_ge u (t + 8) with h6 | h6
  · have h7 := hsl.2 (u - t) (by omega)
    rw [show t + (u - t) = u by omega] at h7
    exact hC.ok_pi2 hA.mem hA.stl h7
  · rw [show u = t + 8 by omega]
    exact hC.ok_pi2 hc hcs fun i hi => (hA'.is i hi).1

/-- The walker goes down in the second tour. -/
theorem down2 {cs cf t : ℕ} {vs ds : Finset (Fin k)} {x c : Fin k} {W : Reg}
    {rc : Fin k → NodeRec} (hA : A2 S N w d pos reg cs cf vs ds t x W rc) (hx : x ∉ ds)
    (hu : t + 8 < G0 N) {p : ℕ} (hn : nx2 W (rc x) = some p)
    (hp : S.hop (S.pos x) p = some (S.pos c)) (hc : S.Same w c) (hcs : S.role c = .stl)
    (hd : d c = d x + 1) :
    ∃ W', A2 S N w d pos reg cs cf (insert x vs) ds (t + 8) c W' rc ∧ W'.down = true ∧
      OkI S w pos t (t + 8) := by
  have hWr : W.role ≠ .neu := by rw [hA.wb.role]; decide
  have h := hC.slotC (ds' := ds) hA hx hu (W1 := { W with mv := some p, dmv := 1, down := true })
    (c := c) (by
      rw [t2_down (p := p) _ _ (by rw [stamp_of _ _ hWr]; exact hn), stamp_of _ _ hWr]
      rw [stamp_of t ({ W with mv := some p, dmv := 1, down := true } : Reg) hWr])
    (Or.inl hA.wb.cmd) rfl (fun _ => by
      have h1 : (S.reg x).role = .stl := hA.stl
      simp [eff, h1, hA.wb.cmd, hx]) (fun _ _ => Iff.rfl) (hop_go hp) hc hcs
    (by simp [newDep, hA.dep, hd])
  exact ⟨_, h.1, rfl, h.2⟩

/-- The walker commits a node and goes back. -/
theorem up2 {cs cf t : ℕ} {vs ds : Finset (Fin k)} {x c : Fin k} {W : Reg}
    {rc : Fin k → NodeRec} (hA : A2 S N w d pos reg cs cf vs ds t x W rc) (hx : x ∉ ds)
    (hu : t + 8 < G0 N) (hn : nx2 W (rc x) = none) {q : ℕ} (hq : (rc x).par2 = some q)
    (hp : S.hop (S.pos x) q = some (S.pos c)) (hc : S.Same w c) (hcs : S.role c = .stl)
    (hd : d x = d c + 1) :
    ∃ W', A2 S N w d pos reg cs cf (insert x vs) (insert x ds) (t + 8) c W' rc ∧
      W'.down = false ∧ W'.nx = (rc x).sib2 ∧ OkI S w pos t (t + 8) := by
  have hWr : W.role ≠ .neu := by rw [hA.wb.role]; decide
  have hd0 : W.dep ≠ 0 := by rw [hA.dep]; omega
  have h := hC.slotC (ds' := insert x ds) hA hx hu (W1 := { W with
      nx := (rc x).sib2, cmd := if W.cf = 0 then .neut else .commit
      a1 := none, a2 := none, a3 := none, mv := (rc x).par2, dmv := 2, down := false })
    (c := c) (by
      rw [t2_up _ _ (by rw [stamp_of _ _ hWr]; exact hn) (by rw [stamp_of _ _ hWr]; exact hd0),
        stamp_of _ _ hWr]
      rw [stamp_of t ({ W with
        nx := (rc x).sib2, cmd := if W.cf = 0 then .neut else .commit
        a1 := none, a2 := none, a3 := none, mv := (rc x).par2, dmv := 2, down := false } : Reg) hWr])
    (Or.inr (by by_cases h : W.cf = 0 <;> simp [h, UCmd])) rfl (fun _ => by
      have h1 : (S.reg x).role = .stl := hA.stl
      have h2 : (S.reg x).here = 1 := (hC.restS hA.stl (S.reg x).rec0 (S.reg x).lab).1.here
      have h3 := hA.cf
      by_cases h4 : cf = 0 <;>
        simp [eff, h1, h2, h3, h4, applyCmd, done2, setRec, recHere, cm, hA.id.2])
    (fun i hi => by simp [hi]) (by rw [hq]; exact hop_go hp) hc hcs
    (by simp [newDep, hA.dep, hd, hq])
  exact ⟨_, h.1, rfl, rfl, h.2⟩

/-- **The second tour**, by induction on the new tree. -/
theorem tour2 {cs cf : ℕ} {rc : Fin k → NodeRec} (τ : Kids (Fin k)) :
    ∀ (v : Fin k) (t : ℕ) (W : Reg) (vs ds : Finset (Fin k)),
    A2 S N w d pos reg cs cf vs ds t v W rc → Rep2 S d rc v (nx2 W (rc v)) τ → τ.sites.Nodup →
    (∀ x ∈ τ.sites, x ∉ ds) → v ∉ ds → v ∉ τ.sites → t + 16 * τ.sites.length < G0 N →
    ∃ W' vs', A2 S N w d pos reg cs cf vs' (ds ∪ τ.sites.toFinset) (t + 16 * τ.sites.length) v W' rc ∧
      nx2 W' (rc v) = none ∧ vs ⊆ vs' ∧ (∀ x ∈ τ.sites, x ∈ vs') ∧
      OkI S w pos t (t + 16 * τ.sites.length) := by
  induction τ with
  | nil =>
    intro v t W vs ds hA hr _ _ _ _ _
    refine ⟨W, vs, by simpa [Kids.sites] using hA, hr, Finset.Subset.refl _, by simp [Kids.sites], ?_⟩
    intro u h1 h2
    simp only [Kids.sites, List.length_nil] at h2
    rw [show u = t by omega]
    exact hC.ok_pi2 hA.mem hA.stl fun i hi => (hA.is i hi).1
  | node c a b iha ihb =>
    rintro v t W vs ds hA ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ hnd hdis hv hvt ht
    simp only [Kids.sites, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at hnd
    simp only [Kids.sites, List.mem_cons, List.mem_append, not_or] at hvt
    simp only [Kids.sites, List.length_cons, List.length_append] at ht
    obtain ⟨⟨hca, hcb⟩, hnda, hndb, hab⟩ := hnd
    have hcd : c ∉ ds := hdis c (by simp [Kids.sites])
    have hcm := hA.mem.trans h3
    obtain ⟨W1, hA1, hd1, ho1⟩ := hC.down2 hA hv (by omega) h1 h2 hcm h4 h5
    obtain ⟨W2, vs2, hA2, hn2, hs2, hm2, ho2⟩ := iha c _ W1 _ ds hA1
      (by unfold nx2; rw [hd1]; exact h7) hnda (fun x hx => hdis x (by simp [Kids.sites, hx])) hcd hca
      (by omega)
    have hback : S.hop (S.pos c) (revN (S.G.rev (S.pos v)) p) = some (S.pos v) := (hop_rev h2).1
    obtain ⟨W3, hA3, hd3, hx3, ho3⟩ := hC.up2 hA2 (by simp [hcd, hca]) (by omega) hn2 h6 hback
      hA.mem hA.stl h5
    obtain ⟨W4, vs4, hA4, hn4, hs4, hm4, ho4⟩ := ihb v _ W3 _ _ hA3
      (by unfold nx2; rw [hd3, hx3]; exact h8) hndb (fun x hx h => by
        simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at h
        rcases h with rfl | h | h
        · exact hcb hx
        · exact hdis x (by simp [Kids.sites, hx]) h
        · exact hab x h x hx rfl) (by simp [hvt, hv]) hvt.2.2 (by omega)
    have e1 : t + 8 + 16 * a.sites.length + 8 + 16 * b.sites.length =
        t + 16 * (Kids.node c a b).sites.length := by
      simp only [Kids.sites, List.length_cons, List.length_append]; omega
    have e2 : insert c (ds ∪ a.sites.toFinset) ∪ b.sites.toFinset =
        ds ∪ (Kids.node c a b).sites.toFinset := by
      ext x; simp only [Kids.sites, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
        List.mem_cons, List.mem_append]; tauto
    rw [e1, e2] at hA4
    rw [e1] at ho4
    refine ⟨W4, vs4, hA4, hn4, fun x hx => hs4 ?_, fun x hx => ?_, ((ho1.trans ho2).trans ho3).trans ho4⟩
    · exact Finset.mem_insert_of_mem (hs2 (Finset.mem_insert_of_mem hx))
    · simp only [Kids.sites, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | hx | hx
      · exact hs4 (Finset.mem_insert_self _ _)
      · exact hs4 (Finset.mem_insert_of_mem (hm2 x hx))
      · exact hm4 x hx

end Ctx

end Tour2

/-! ## How phase U ends for one component -/

section Finish

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

theorem pi1_w (w i : Fin k) : pi1 S w w i = S.pos i := by
  unfold pi1; split
  · rename_i h; rw [h]
  · rfl

/-- A robot at rest beside robots at rest and a walker that commands and carries nobody. -/
theorem core_passive (deg : ℕ) (rv : ℕ → ℕ) {N u : ℕ} {a : Reg} {L : List Reg} (ha : Rest N a)
    (hu : u < G0 N) (h0 : u ≠ 0) (hf : a.role = .free → u % 8 ≠ 1)
    (hL : ∀ b ∈ L, Rest N b ∨ (b.role = .stl ∧ b.trip = 0 ∧ b.cmd = .no ∧ b.carry = false)) :
    core deg rv (stamp u a) L = (if a.role = .neu then a else tick (stamp u a), none) := by
  have hc : ∀ b ∈ L, b.trip = 0 ∧ b.cmd = .no := fun b hb => by
    rcases hL b hb with h | h
    exacts [h.calm.2.2, ⟨h.2.1, h.2.2.1⟩]
  rcases ha with (h | h | h) | h
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_stl deg rv _ L (h.1.stamp u) _ _ hc]
    · intro h1; rw [stamp_of _ _ hr] at h1; exact absurd h1 h0
    · rw [stamp_of _ _ hr]; simpa [h.2] using lt_L0 hu
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_free deg rv _ L (h.1.stamp u) fun b hb => ?_]
    rcases hL b hb with h1 | h1
    · exact ⟨fun h2 => absurd h2 (by simp [h1.calm.1]), h1.calm.2.1⟩
    · refine ⟨fun _ => ⟨h1.2.2.2, fun h2 => absurd ?_ (hf h.1.role)⟩, fun h2 => ?_⟩
      · rw [stamp_of _ _ hr] at h2; exact h2
      · rw [h1.1] at h2; cases h2
  · rw [ite_eq_left h.role, stamp_neu _ _ h.role, core_neu deg rv a L h fun b hb => by
      rw [(hc b hb).2]; decide]
  · have hr : a.role ≠ .neu := by rw [h.1.role]; decide
    rw [ite_eq_right hr, core_lead deg rv _ L (h.1.stamp u)
      (by rw [stamp_of _ _ hr]; simpa [h.2] using hu)]

theorem Rest.stageN {N : ℕ} {a : Reg} (h : Rest N a) (hr : a.role ≠ .neu) : a.N = N := by
  rcases h with (h | h | h) | h
  exacts [h.2, h.2, absurd h.role hr, h.2]

theorem tick_rest {N u : ℕ} {a : Reg} (h : Rest N a) (hu : u + 1 < G0 N) :
    (if a.role = .neu then a else tick (stamp u a)) = stamp (u + 1) a := by
  by_cases h3 : a.role = .neu
  · rw [ite_eq_left h3, stamp_neu _ _ h3]
  · rw [ite_eq_right h3, tick_stamp h3 (h.stageN h3) hu]

/-- One round of a robot beside a walker that has finished. -/
theorem round_passive {G : PortGraph (Fin n) D} {C : Fin k → Prop} (hR : CRun G C pos reg) {u : ℕ}
    {π : Fin k → Fin n} {ρ : Fin k → Reg} (h : Is C pos reg u π ρ)
    (hW : (ρ w).role = .stl ∧ (ρ w).trip = 0 ∧ (ρ w).cmd = .no ∧ (ρ w).carry = false)
    (hl : ∀ i, C i → i ≠ w → Rest N (ρ i)) (hu : u + 1 < G0 N) (h0 : u ≠ 0) {i : Fin k} (hi : C i)
    (hiw : i ≠ w) (hf : (ρ i).role = .free → u % 8 ≠ 1) :
    pos (u + 1) i = π i ∧ reg (u + 1) i = stamp (u + 1) (ρ i) := by
  obtain ⟨L, hL, h1, h2⟩ := hR u i hi
  have hs : ∀ b ∈ L, Rest N b ∨ (b.role = .stl ∧ b.trip = 0 ∧ b.cmd = .no ∧ b.carry = false) := by
    intro b hb
    obtain ⟨j, hj, -, -, rfl⟩ := (mem_besides hL b).1 hb
    rw [(h j hj).2]
    by_cases h3 : j = w
    · subst h3
      rw [stamp_of _ _ (by rw [hW.1]; decide)]; exact Or.inr hW
    · exact Or.inl ((hl j hj h3).stamp u)
  rw [(h i hi).2, core_passive _ _ (hl i hi hiw) (by omega) h0 hf hs] at h1 h2
  exact ⟨h2.trans (h i hi).1, h1.trans (tick_rest (hl i hi hiw) hu)⟩

/-- **Frozen**: the component has at least `2N` robots, and nothing has changed but the scratch
pointers. -/
def Frozen (S : Snap n D k) (N : ℕ) (w : Fin k) (pos : ℕ → Fin k → Fin n) (reg : ℕ → Fin k → Reg) :
    Prop :=
  2 * N ≤ (S.team w).card ∧ ∃ rc : Fin k → NodeRec, (∀ h, Mn (S.reg h).rec0 (rc h)) ∧
    ∀ i, S.Same w i → pos (G0 N) i = S.pos i ∧ reg (G0 N) i =
      if S.role i = .stl then stlReg (S.reg i).id (S.reg i).lab N (G0 N) (rc i)
      else freeReg (S.reg i).id (S.reg i).lab N (G0 N)

/-- **Neutral**: the component had no unsettled robot, and all its robots are neutral now. -/
def Neutral (S : Snap n D k) (N : ℕ) (w : Fin k) (pos : ℕ → Fin k → Fin n) (reg : ℕ → Fin k → Reg) :
    Prop :=
  ∀ i, S.Same w i → S.role i = .stl ∧ pos (G0 N) i = S.pos i ∧ reg (G0 N) i = neuReg (S.reg i).id

/-- **Active**: the new tree is committed, all unsettled robots are at the root, and one of them, `ld`,
leads. -/
def Active (S : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (pos : ℕ → Fin k → Fin n)
    (reg : ℕ → Fin k → Reg) : Prop :=
  (S.team w).card < 2 * N ∧ ∃ (rc : Fin k → NodeRec) (τ : Kids (Fin k)) (ld : Fin k),
    Rep2 S d rc w (rc w).kid2 τ ∧ τ.sites.Nodup ∧ w ∉ τ.sites ∧
    (∀ x, (S.Same w x ∧ S.role x = .stl) ↔ x = w ∨ x ∈ τ.sites) ∧ (rc w).par2 = none ∧
    (rc w).sib2 = none ∧ S.Same w ld ∧ S.role ld = .free ∧
    ∀ i, S.Same w i → (S.role i = .stl → pos (G0 N) i = S.pos i ∧
        reg (G0 N) i = stlReg (S.reg i).id (S.reg w).lab N (G0 N) (cm (rc i) (decide (i = w)))) ∧
      (S.role i = .free → pos (G0 N) i = S.pos w ∧ reg (G0 N) i =
        if i = ld then leadReg (S.reg i).id (S.reg w).lab N (G0 N) (S.team w).card
          (S.settled w).card (S.reg i).ev
        else freeReg (S.reg i).id (S.reg w).lab N (G0 N))

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem start1 : A1 S N w d pos reg .t1 0 w (begin1 (S.reg w)) (fun i => (S.reg i).rec0) := by
  have hw := (stageReg_stl (hC.regs w) hC.tr.root).1
  refine ⟨fun i hi => ⟨(hC.init i hi).1.trans (pi1_w w i).symm, (hC.init i hi).2.trans ?_⟩, rfl,
    fun _ => rfl, ?_, ⟨rfl, rfl⟩, rfl, fun h => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_,
    Snap.Same.refl w, hC.tr.root⟩
  · have h1 : rho1 S w (if (0 : ℕ) = 0 then S.reg w else begin1 (S.reg w))
        (fun i => (S.reg i).rec0) i = S.reg i := by
      unfold rho1
      by_cases h : i = w
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right h]; split <;> rfl
    rw [h1]
    rcases hC.roles hi with h2 | h2
    · rw [stamp_of _ _ (by have : (S.reg i).role = .stl := h2; rw [this]; decide)]
      rw [(stageReg_stl (hC.regs i) h2).1]; rfl
    · rw [stamp_of _ _ (by have : (S.reg i).role = .free := h2; rw [this]; decide)]
      rw [stageReg_free (hC.regs i) h2]; rfl
  · rw [hw]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [hC.tr.depth.root, hw]; rfl

/-- After the walker has stopped, everybody rests until the end of phase U. -/
theorem rest_ok {u : ℕ} {π : Fin k → Fin n} {ρ : Fin k → Reg}
    (h : Is (S.Same w) pos reg u π ρ) (hl : ∀ i, S.Same w i → Rest N (ρ i)) (hu : u < G0 N)
    (h0 : u ≠ 0) (hπ : ∀ i, S.Same w i → ∃ h, S.Same w h ∧ S.role h = .stl ∧ π i = S.pos h) :
    OkI S w pos u (G0 N) ∧ ∀ i, S.Same w i → pos (G0 N) i = π i ∧
      reg (G0 N) i = if (ρ i).role = .neu then ρ i else SyncLinearDesign.norm (stamp (G0 N) (ρ i)) := by
  obtain ⟨h1, h2⟩ := rest_end hC.run h hl hu h0
  refine ⟨fun v h3 h4 i hi => ?_, h2⟩
  rcases Nat.lt_or_ge v (G0 N) with h5 | h5
  · rw [(h1 v h3 h5 i hi).1]; exact hπ i hi
  · rw [show v = G0 N by omega, (h2 i hi).1]; exact hπ i hi

/-- One round of the others in the first tour, whatever the walker decides. -/
theorem others1 {m : Mode} (hm : m ≠ .t2end) {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t x W rc) (hu : t + 1 < G0 N) {i : Fin k} (hi : S.Same w i)
    (hiw : i ≠ w) : pos (t + 1) i = S.pos i ∧ reg (t + 1) i = stamp (t + 1) (rho1 S w W rc i) := by
  have hw := Snap.Same.refl (S := S) w
  have hroot := stageReg_stl (hC.regs w) hC.tr.root
  have hpi : pi1 S w x i = S.pos i := ite_eq_right hiw
  by_cases h0 : t = 0
  · subst h0
    have his := hA.is
    simp only [ite_true] at his
    have hrest : ∀ j, S.Same w j → Rest N (rho1 S w (S.reg w) rc j) := fun j hj => by
      by_cases h7 : j = w
      · rw [h7]; unfold rho1; rw [ite_eq_left rfl]
        exact Or.inl (Or.inl (hC.restS hC.tr.root _ _))
      · exact Or.inl (hC.rho1_low _ rc hj h7)
    obtain ⟨L, hL, h5, h6⟩ := hC.run 0 i hi
    have hs : ∀ b ∈ L, Rest N b := by
      intro b hb
      obtain ⟨j, hj, -, -, rfl⟩ := (mem_besides hL b).1 hb
      rw [(his j hj).2]; exact (hrest j hj).stamp 0
    have h7 : (rho1 S w (S.reg w) rc i).role = .stl →
        (rho1 S w (S.reg w) rc i).rec0.root = false := fun h4 => by
      rw [rho1_role _ _ hiw] at h4
      rw [rho1_ne _ _ hiw, ite_eq_left h4]
      change (rc i).root = false
      rw [(hA.main i).2.2.2.2.2.2.2]
      by_contra h5
      obtain ⟨r, -, h6⟩ := hC.tr.forest.root w (by rw [hC.tr.root]; decide)
      exact hiw ((h6 i ⟨hi, h4, by simpa using h5⟩).trans (h6 w ⟨hw, hC.tr.root, hC.rootf⟩).symm)
    rw [(his i hi).2, rest_core _ _ (hrest i hi) (by omega) (fun _ => h7) hs] at h5 h6
    refine ⟨(h6.trans (his i hi).1).trans hpi, h5.trans ((tick_rest (hrest i hi) hu).trans ?_)⟩
    rw [rho1_ne _ _ hiw, rho1_ne _ _ hiw]
  · have his := hA.is
    simp only [h0, ite_false] at his
    have hrw : rho1 S w W rc w = W := ite_eq_left rfl
    obtain ⟨h1, h2⟩ := round_low (N := N) hC.run his hw (by rw [hrw]; exact hA.wb.good hm)
      (fun j hj hjw => hC.rho1_low W rc hj hjw) hu h0 i hi hiw
    rw [ite_eq_right (by rw [hrw, hA.wb.carry]; simp)] at h1
    refine ⟨h1.trans hpi, h2.trans (congrArg _ ?_)⟩
    split
    · rw [hrw]; unfold eff; rw [hA.wb.carry, hA.wb.cmd]; simp
    · rfl

/-- The walker stops at the root: the component is frozen. -/
theorem stop1 {m : Mode} (hm : m ≠ .t2end) {t : ℕ} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t w W rc) (hu : t + 1 < G0 N) {W1 : Reg} (hW1 : RestS W1)
    (hdec : ∀ L : List Reg, (L : Multiset Reg) = besides (S.Same w) (pos t) (reg t) w →
      walker (revN (S.G.rev (S.pos w))) (stamp t W) L 0 = (stamp t W1, none))
    (hN : W1.N = N) (hid : W1.id = W.id ∧ W1.lab = W.lab) (hMn : Mn (rc w) W1.rec0)
    (hbig : 2 * N ≤ (S.team w).card) : Frozen S N w pos reg ∧ OkI S w pos t (G0 N) := by
  have hw := Snap.Same.refl (S := S) w
  have hroot := stageReg_stl (hC.regs w) hC.tr.root
  have hpw : pos t w = S.pos w := by rw [(hA.is w hw).1, pi1_w]
  obtain ⟨L, hL, h2⟩ := walk_zero (N := N) (W := W) hC.run hw hA.t8 hu (hA.is w hw).2 (by
    have hrw : rho1 S w (if t = 0 then S.reg w else W) rc w = if t = 0 then S.reg w else W :=
      ite_eq_left rfl
    rw [hrw]
    by_cases h3 : t = 0
    · rw [ite_eq_left h3]
      exact Or.inr ⟨h3, hA.zero h3, hC.tr.root, by rw [hroot.1]; rfl, hC.rootf⟩
    · rw [ite_eq_right h3]
      exact Or.inl ⟨h3, rfl, hA.wb.role, hA.wb.fresh, hA.wb.walk⟩)
  rw [hpw] at h2
  have h3 := h2 W1 (hdec L hL) (by rw [hW1.role]; decide) hN
  have his : Is (S.Same w) pos reg (t + 1) S.pos (rho1 S w W1 rc) := by
    intro i hi
    by_cases h : i = w
    · subst h; exact ⟨h3.1, h3.2.trans (congrArg _ (ite_eq_left rfl).symm)⟩
    · have h4 := hC.others1 hm hA hu hi h
      rw [rho1_ne _ _ h] at h4 ⊢; exact h4
  have hrest : ∀ i, S.Same w i → Rest N (rho1 S w W1 rc i) := fun i hi => by
    by_cases h : i = w
    · rw [h]; unfold rho1; rw [ite_eq_left rfl]; exact Or.inl (Or.inl ⟨hW1, hN⟩)
    · exact Or.inl (hC.rho1_low _ rc hi h)
  obtain ⟨h4, h5⟩ := hC.rest_ok his hrest hu (by omega) fun i hi => hC.home_ok hi
  refine ⟨⟨hbig, Function.update rc w W1.rec0, fun h => ?_, fun i hi => ⟨(h5 i hi).1, ?_⟩⟩, ?_⟩
  · by_cases h6 : h = w
    · subst h6
      rw [Function.update_self]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hA.main h
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hMn
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
        b7.trans a7, b8.trans a8⟩
    · rw [Function.update_of_ne h6]; exact hA.main h
  · rw [(h5 i hi).2]
    by_cases h6 : i = w
    · subst h6
      have h7 : rho1 S i W1 rc i = W1 := ite_eq_left rfl
      have h8 : W1.role ≠ .neu := by rw [hW1.role]; decide
      rw [h7, ite_eq_right h8, ite_eq_left hC.tr.root, Function.update_self, stamp_of _ _ h8]
      simp [SyncLinearDesign.norm, hW1.role, hN, hid.1, hid.2, hA.id.1, hA.id.2]
    · rw [rho1_ne _ _ h6, Function.update_of_ne h6]
      rcases hC.roles hi with h7 | h7
      · have h8 : (S.reg i).role = .stl := h7
        have h9 := (hC.restS h7 (S.reg i).rec0 (S.reg i).lab).2
        simp only [h7, ite_true]
        rw [ite_eq_right (by simp [h8]), stamp_of _ _ (by simp [h8])]
        simp [SyncLinearDesign.norm, h8, h9]
      · have h8 : (S.reg i).role = .free := h7
        have h9 := (hC.restF h7 (S.reg i).lab).2
        simp only [h7, reduceCtorEq, ite_false]
        rw [ite_eq_right (by simp [h8]), stamp_of _ _ (by simp [h8])]
        simp [SyncLinearDesign.norm, h8, h9]
  · intro u h6 h7
    rcases Nat.lt_or_ge u (t + 1) with h8 | h8
    · rw [show u = t by omega]
      exact hC.ok_pi1 hw hC.tr.root fun i hi => (hA.is i hi).1
    · exact h4 u h8 h7

end Ctx

end Finish

section Finish2

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

/-- The register of the new leader. -/
def elect (a : Reg) (s t : ℕ) : Reg := { a with role := .lead, mode := .idle, s := s, t := t }

/-- The register of the walker after its last command. -/
def last2 (W : Reg) (R : NodeRec) : Reg :=
  { W with
    nx := R.sib2, cmd := .no, a1 := some 1, a2 := none, a3 := none, rec0 := cm R true
    mode := .t2end, fini := true, carry := false, mv := none }

/-- In the round after the last slot the walker rests again. -/
theorem core_settle (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (L : List Reg) (hr : o.role = .stl)
    (hf : o.fresh = false) (hw : o.walk = true) (hm : o.mode = .t2end) (h0 : o.dep = 0)
    (h8 : o.T % 8 = 0) (hT : o.T ≠ 0) :
    core deg rv o L = (tick (stlReg o.id o.lab o.N o.T o.rec0), none) := by
  rw [core_of_stl _ _ _ L hf hr (fun h => absurd h hT) (stlReg o.id o.lab o.N o.T o.rec0, none)]
  · exact ite_eq_right (show ¬ Role.stl = Role.neu by decide)
  · rw [ite_eq_left hw, h8]
    unfold walker
    simp [h0, hm, becomeSet]

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

/-- Round 0 of a slot of the second tour, for the robots beside the walker. -/
theorem others2 {cs cf t : ℕ} {vs ds : Finset (Fin k)} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A2 S N w d pos reg cs cf vs ds t x W rc) (hu : t + 1 < G0 N) {i : Fin k}
    (hi : S.Same w i) (hiw : i ≠ w) (hv : S.role i = .free → At S vs i) :
    pos (t + 1) i = pi2 S w vs x i ∧ reg (t + 1) i = stamp (t + 1) (rho2 S w cf vs ds W rc i) := by
  obtain ⟨h1, h2⟩ := round_low (N := N) hC.run hA.is (Snap.Same.refl w)
    (by rw [rho2_w]; exact hA.wb.good (by decide)) (fun j hj hjw => hC.rho2_low cf vs ds W rc hj hjw)
    hu hA.pos i hi hiw
  rw [ite_eq_right (by have := hA.t8; omega)] at h1
  refine ⟨h1, h2.trans (congrArg _ ?_)⟩
  split
  · rw [rho2_w]
    rcases hC.roles hi with h7 | h7
    · have h8 : (rho2 S w cf vs ds W rc i).role ≠ .free := fun h => by
        rw [hC.rho2_free cf vs ds W rc hi hiw, h7] at h; cases h
      unfold eff; rw [hA.wb.cmd]; simp [h8]
    · have h9 : (S.reg i).role = .free := h7
      rw [rho2_at _ _ _ _ _ hiw h7 (hv h7)]
      simp [eff, h9, hA.wb.carry, hA.id.2]
  · rfl

/-- The tour ends at the root and there was no unsettled robot: everybody becomes neutral. -/
theorem end_neutral {cs t : ℕ} {vs ds : Finset (Fin k)} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A2 S N w d pos reg cs 0 vs ds t w W rc) (hw : w ∉ ds) (hu : t + 1 < G0 N)
    (hn : nx2 W (rc w) = none) (hall : ∀ i, S.Same w i → i ≠ w → S.role i = .stl ∧ i ∈ ds) :
    Neutral S N w pos reg ∧ OkI S w pos t (G0 N) := by
  have hww := Snap.Same.refl (S := S) w
  have hWr : W.role ≠ .neu := by rw [hA.wb.role]; decide
  have his : Is (S.Same w) pos reg (t + 1) S.pos (fun i => neuReg (S.reg i).id) := by
    intro i hi
    rw [show stamp (t + 1) (neuReg (S.reg i).id) = neuReg (S.reg i).id from stamp_neu _ _ rfl]
    by_cases h : i = w
    · subst h
      obtain ⟨L, hL, h1, h2⟩ := hC.run t i hww
      have hp : pos t i = S.pos i := by rw [(hA.is i hww).1, pi2_w]
      have h3 := hC.read2 hA hw (revN (S.G.rev (S.pos i))) hL
      rw [t2_neut _ _ (by rw [stamp_of _ _ hWr]; exact hn)
        (by rw [stamp_of _ _ hWr]; exact hA.dep.trans hC.tr.depth.root)
        (by rw [stamp_of _ _ hWr]; exact hA.cf)] at h3
      have h4 : (stamp t W).id = (S.reg i).id := by rw [stamp_of _ _ hWr]; exact hA.id.1
      rw [h4] at h3
      rw [(hA.is i hww).2, rho2_w, hp, core_of_stl _ _ _ L (by rw [stamp_of _ _ hWr]; exact hA.wb.fresh)
        (by rw [stamp_role]; exact hA.wb.role)
        (fun h => absurd (by rw [stamp_of _ _ hWr] at h; exact h) hA.pos)
        (neuReg (S.reg i).id, none) (by
          rw [ite_eq_left (by rw [stamp_of _ _ hWr]; exact hA.wb.walk),
            show (stamp t W).T % 8 = 0 by rw [stamp_of _ _ hWr]; exact hA.t8]
          exact h3)] at h1 h2
      exact ⟨h2, h1⟩
    · obtain ⟨h1, h2⟩ := hall i hi h
      obtain ⟨h3, h4⟩ := hC.others2 hA hu hi h (fun h => by rw [h1] at h; cases h)
      rw [pi2_stl _ _ h h1] at h3
      rw [rho2_in _ _ _ _ _ h h1 h2] at h4
      exact ⟨h3, h4.trans (stamp_neu _ _ rfl)⟩
  obtain ⟨h4, h5⟩ := hC.rest_ok (N := N) his (fun i _ => Or.inl (Or.inr (Or.inr (restN_neuReg _)))) hu
    (by omega) fun i hi => hC.home_ok hi
  refine ⟨fun i hi => ⟨?_, (h5 i hi).1, (h5 i hi).2.trans (ite_eq_left rfl)⟩, fun u h6 h7 => ?_⟩
  · by_cases h : i = w
    · rw [h]; exact hC.tr.root
    · exact (hall i hi h).1
  · rcases Nat.lt_or_ge u (t + 1) with h8 | h8
    · rw [show u = t by omega]
      exact hC.ok_pi2 hww hC.tr.root fun i hi => (hA.is i hi).1
    · exact h4 u h8 h7

/-- Registers while the walker finishes. -/
def rho3 (S : Snap n D k) (w ld : Fin k) (rc : Fin k → NodeRec) (cs cf : ℕ) (W : Reg) (i : Fin k) :
    Reg :=
  if i = w then W
  else if S.role i = .stl then { S.reg i with lab := (S.reg w).lab, rec0 := cm (rc i) false }
  else if i = ld then elect { S.reg i with lab := (S.reg w).lab } (cs + cf) cs
  else { S.reg i with lab := (S.reg w).lab }

/-- Positions while the walker finishes. -/
def pi3 (S : Snap n D k) (w i : Fin k) : Fin n := if S.role i = .free then S.pos w else S.pos i

/-- The tour ends at the root: the tree is committed and a leader is elected. -/
theorem end_active {cs cf t : ℕ} {vs ds : Finset (Fin k)} {W : Reg} {rc : Fin k → NodeRec}
    (hid : ∀ i j, S.Same w i → S.Same w j → (S.reg i).id = (S.reg j).id → i = j)
    (hA : A2 S N w d pos reg cs cf vs ds t w W rc) (hcf : cf ≠ 0) (hw : w ∉ ds)
    (hu : t + 16 < G0 N) (hn : nx2 W (rc w) = none)
    (hds : ∀ i, S.Same w i → i ≠ w → S.role i = .stl → i ∈ ds)
    (hvs : ∀ i, S.Same w i → S.role i = .free → At S vs i)
    (hfr : ∃ i, S.Same w i ∧ S.role i = .free) :
    ∃ ld, S.Same w ld ∧ S.role ld = .free ∧ OkI S w pos t (G0 N) ∧
      ∀ i, S.Same w i → (S.role i = .stl → pos (G0 N) i = S.pos i ∧
        reg (G0 N) i = stlReg (S.reg i).id (S.reg w).lab N (G0 N) (cm (rc i) (decide (i = w)))) ∧
      (S.role i = .free → pos (G0 N) i = S.pos w ∧ reg (G0 N) i =
        if i = ld then leadReg (S.reg i).id (S.reg w).lab N (G0 N) (cs + cf) cs (S.reg i).ev
        else freeReg (S.reg i).id (S.reg w).lab N (G0 N)) := by
  classical
  have hww := Snap.Same.refl (S := S) w
  have hb := hA.wb
  have ht8 := hA.t8
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  -- the robot with the least identifier
  obtain ⟨ld, hld, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun i => S.Same w i ∧ S.role i = .free) (fun i => (S.reg i).id)
    (by obtain ⟨i, h⟩ := hfr; exact ⟨i, by simpa using h⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hld hmin
  have hldw : ld ≠ w := by rintro rfl; rw [hC.tr.root] at hld; cases hld.2
  let W2 := last2 W (rc w)
  have hW2 : W2.role = .stl ∧ W2.trip = 0 ∧ W2.cmd = .no ∧ W2.carry = false :=
    ⟨hb.role, hb.trip, rfl, rfl⟩
  have hW2r : W2.role ≠ .neu := hWr
  have hW2T : ∀ u, (stamp u W2).T = u := fun u => by rw [stamp_of _ _ hW2r]
  have hSt : ∀ i, S.Same w i → S.role i = .stl →
      Rest N { S.reg i with lab := (S.reg w).lab, rec0 := cm (rc i) false } := fun i _ h =>
    Or.inl (Or.inl (hC.restS h _ _))
  have hFr : ∀ i, S.Same w i → S.role i = .free →
      RestF { S.reg i with lab := (S.reg w).lab } ∧ (S.reg i).N = N := fun i _ h => hC.restF h _
  have hEl : ∀ i, S.Same w i → S.role i = .free →
      Rest N (elect { S.reg i with lab := (S.reg w).lab } (cs + cf) cs) := fun i _ h => by
    refine Or.inr ⟨?_, (hC.restF h (S.reg i).lab).2⟩
    rw [stageReg_free (hC.regs i) h]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrho : ∀ V : Reg, ∀ i, S.Same w i → i ≠ w → Rest N (rho3 S w ld rc cs cf V i) := by
    intro V i hi hiw
    unfold rho3
    rw [ite_eq_right hiw]
    rcases hC.roles hi with h | h
    · rw [ite_eq_left h]; exact hSt i hi h
    · rw [ite_eq_right (by rw [h]; decide)]
      split
      · exact hEl i hi h
      · exact Or.inl (Or.inr (Or.inl (hFr i hi h)))
  -- after round 0
  let ρ1 : Fin k → Reg := fun i => if i = w then W2
    else if S.role i = .stl then { S.reg i with lab := (S.reg w).lab, rec0 := cm (rc i) false }
    else { S.reg i with lab := (S.reg w).lab }
  have hπ2 : ∀ i, S.Same w i → pi2 S w vs w i = pi3 S w i := fun i hi => by
    unfold pi3
    rcases hC.roles hi with h | h
    · rw [ite_eq_right (by rw [h]; decide)]
      by_cases h1 : i = w
      · rw [h1, pi2_w]
      · exact pi2_stl _ _ h1 h
    · rw [ite_eq_left h]; exact pi2_at _ _ h (hvs i hi h)
  have hp3 : pi3 S w w = S.pos w := by unfold pi3; split <;> rfl
  have his1 : Is (S.Same w) pos reg (t + 1) (pi3 S w) ρ1 := by
    intro i hi
    by_cases h : i = w
    · subst h
      obtain ⟨L, hL, h2⟩ := walk_zero (N := N) (W := W) hC.run hi ht8 (by omega) (hA.is i hi).2
        (by rw [rho2_w]; exact Or.inl ⟨hA.pos, rfl, hb.role, hb.fresh, hb.walk⟩)
      have hp : pos t i = S.pos i := by rw [(hA.is i hi).1, pi2_w]
      have h3 := h2 W2 (by
        rw [hC.read2 hA hw _ hL, t2_commit _ _ (by rw [stamp_role]; exact hb.role)
          (by rw [stamp_of _ _ hWr]; exact hb.here) (by rw [stamp_of _ _ hWr]; exact hA.rcw)
          (by rw [stamp_of _ _ hWr]; exact hn)
          (by rw [stamp_of _ _ hWr]; exact hA.dep.trans hC.tr.depth.root)
          (by rw [stamp_of _ _ hWr]; exact fun h => hcf (hA.cf.symm.trans h)),
          stamp_of _ _ hWr, stamp_of _ _ hW2r]; rfl) hW2r hb.N
      exact ⟨(h3.1.trans hp).trans hp3.symm, h3.2.trans (congrArg _ (ite_eq_left rfl).symm)⟩
    · obtain ⟨h3, h4⟩ := hC.others2 hA (by omega) hi h (hvs i hi)
      refine ⟨h3.trans (hπ2 i hi), h4.trans (congrArg _ ?_)⟩
      simp only [ρ1, h, ite_false]
      rcases hC.roles hi with h5 | h5
      · rw [rho2_in _ _ _ _ _ h h5 (hds i hi h h5), ite_eq_left h5]
        unfold done2; rw [ite_eq_right hcf]
      · rw [rho2_at _ _ _ _ _ h h5 (hvs i hi h5), ite_eq_right (by rw [h5]; decide)]
  have hρ1w : ρ1 w = W2 := ite_eq_left rfl
  have hρ1 : ∀ i, S.Same w i → i ≠ w → Rest N (ρ1 i) := by
    intro i hi hiw
    simp only [ρ1, hiw, ite_false]
    rcases hC.roles hi with h | h
    · rw [ite_eq_left h]; exact hSt i hi h
    · rw [ite_eq_right (by rw [h]; decide)]; exact Or.inl (Or.inr (Or.inl (hFr i hi h)))
  -- round 1: the election
  have his2 : Is (S.Same w) pos reg (t + 2) (pi3 S w) (rho3 S w ld rc cs cf W2) := by
    intro i hi
    by_cases h : i = w
    · subst h
      obtain ⟨L, hL, h9, h10⟩ := hC.run (t + 1) i hi
      rw [(his1 i hi).2, hρ1w, core_walk_mid _ _ _ L (by rw [stamp_role]; exact hb.role)
        (by rw [stamp_of _ _ hW2r]; exact hb.fresh) (by rw [stamp_of _ _ hW2r]; exact hb.walk)
        (by rw [hW2T]; omega) (by rw [hW2T]; omega)] at h9 h10
      exact ⟨h10.trans (his1 i hi).1, (h9.trans (tick_stamp hW2r hb.N (by omega))).trans
        (congrArg _ (ite_eq_left rfl).symm)⟩
    · rcases hC.roles hi with h5 | h5
      · have h6 : ρ1 i = rho3 S w ld rc cs cf W2 i := by simp [ρ1, rho3, h, h5]
        rw [← h6]
        have h7 : (S.reg i).role = .stl := h5
        exact round_passive hC.run his1 (by rw [hρ1w]; exact hW2) hρ1 (by omega) (by omega) hi h
          (fun h8 => by simp [ρ1, h, h5, h7] at h8)
      · have h6 : (S.reg i).role = .free := h5
        let a : Reg := { S.reg i with lab := (S.reg w).lab }
        have ha : ρ1 i = a := by simp [ρ1, h, h5, a]
        have har : a.role ≠ .neu := by simp [a, h6]
        obtain ⟨hF, hFN⟩ := hFr i hi h5
        obtain ⟨L, hL, h9, h10⟩ := hC.run (t + 1) i hi
        have hmem : stamp (t + 1) W2 ∈ L := (mem_besides hL _).2 ⟨w, hww, Ne.symm h, by
          rw [(his1 w hww).1, (his1 i hi).1, hp3]; unfold pi3; rw [ite_eq_left h5], by
          rw [(his1 w hww).2, hρ1w]⟩
        have hcond : (∃ b ∈ L, b.role = .free ∧ b.id < (stamp (t + 1) a).id) ↔ i ≠ ld := by
          rw [stamp_of _ _ har]
          constructor
          · rintro ⟨b, hb1, hb2, hb3⟩ rfl
            obtain ⟨j, hj, hji, -, rfl⟩ := (mem_besides hL b).1 hb1
            rw [(his1 j hj).2] at hb2 hb3
            rw [stamp_role] at hb2
            have hjw : j ≠ w := by
              rintro rfl; rw [hρ1w] at hb2; exact absurd (hb.role.symm.trans hb2) (by decide)
            have hjf : S.role j = .free := by
              rcases hC.roles hj with h7 | h7
              · have h8 : (S.reg j).role = .stl := h7
                simp [ρ1, hjw, h7, h8] at hb2
              · exact h7
            have h8 : (S.reg j).role = .free := hjf
            have h7 := hmin j ⟨hj, hjf⟩
            rw [stamp_proj Reg.id (fun _ _ => rfl)] at hb3
            simp only [ρ1, hjw, hjf, a, reduceCtorEq, ite_false] at hb3
            omega
          · intro h7
            have h8 : (S.reg ld).role = .free := hld.2
            refine ⟨stamp (t + 1) (ρ1 ld), (mem_besides hL _).2 ⟨ld, hld.1, Ne.symm h7, ?_,
              (his1 ld hld.1).2⟩, ?_, ?_⟩
            · rw [(his1 ld hld.1).1, (his1 i hi).1]; unfold pi3
              rw [ite_eq_left hld.2, ite_eq_left h5]
            · rw [stamp_role]; simp [ρ1, hldw, hld.2, h8]
            · rw [stamp_proj Reg.id (fun _ _ => rfl)]
              simp only [ρ1, hldw, hld.2, a, reduceCtorEq, ite_false]
              exact lt_of_le_of_ne (hmin i ⟨hi, h5⟩) fun h9 => h7 (hid i ld hi hld.1 h9.symm)
        rw [(his1 i hi).2, ha, core_elect _ _ _ (stamp (t + 1) W2) L (hF.stamp _) hmem
          (by rw [stamp_of _ _ hW2r]; exact hb.walk) (by rw [stamp_of _ _ hW2r]; rfl)
          (by rw [stamp_of _ _ hW2r]; rfl) (by rw [stamp_of _ _ har]; change (t + 1) % 8 = 1; omega)
          (fun b hb1 hb2 => by
            obtain ⟨j, hj, -, -, rfl⟩ := (mem_besides hL b).1 hb1
            rw [(his1 j hj).2] at hb2 ⊢
            have hjw : j ≠ w := by rintro rfl; exact hb2 (by rw [hρ1w])
            exact ((hρ1 j hj hjw).stamp _).calm.1)] at h9 h10
        refine ⟨h10.trans (his1 i hi).1, h9.trans ?_⟩
        have hlab : (stamp (t + 1) W2).lab = (S.reg w).lab := by
          rw [stamp_of _ _ hW2r]; exact hA.id.2
        have hcs : (stamp (t + 1) W2).cs = cs := by rw [stamp_of _ _ hW2r]; exact hA.cs
        have hcf' : (stamp (t + 1) W2).cf = cf := by rw [stamp_of _ _ hW2r]; exact hA.cf
        rw [hlab, hcs, hcf']
        by_cases h7 : i = ld
        · rw [ite_eq_right (fun h8 => hcond.1 h8 h7)]
          have h8 : rho3 S w ld rc cs cf W2 i = elect a (cs + cf) cs := by
            simp [rho3, h7, hld.2, hldw, a]
          have h9 : (elect a (cs + cf) cs).role ≠ .neu := show Role.lead ≠ Role.neu by decide
          rw [h8, ← tick_stamp (N := N) h9 hFN (by omega)]
          rw [stamp_of _ _ har, stamp_of _ _ h9]; rfl
        · rw [ite_eq_left (hcond.2 h7)]
          have h8 : rho3 S w ld rc cs cf W2 i = a := by simp [rho3, h, h5, h7, a]
          rw [h8]
          refine Eq.trans ?_ (tick_stamp (u := t + 1) (N := N) har hFN (by omega))
          rw [stamp_of _ _ har]
  have hρ3w : ∀ V, rho3 S w ld rc cs cf V w = V := fun V => ite_eq_left rfl
  have hρ3 : ∀ V i, i ≠ w → rho3 S w ld rc cs cf V i = rho3 S w ld rc cs cf W2 i := fun V i h => by
    unfold rho3; rw [ite_eq_right h, ite_eq_right h]
  -- rounds 2 to 6
  have hmid : ∀ m ≤ 5, Is (S.Same w) pos reg (t + 2 + m) (pi3 S w) (rho3 S w ld rc cs cf W2) := by
    intro m
    induction m with
    | zero => exact fun _ => his2
    | succ m ih =>
      intro hm i hi
      have h1 := ih (by omega)
      by_cases h : i = w
      · subst h
        obtain ⟨L, hL, h9, h10⟩ := hC.run (t + 2 + m) i hi
        rw [(h1 i hi).2, hρ3w, core_walk_mid _ _ _ L (by rw [stamp_role]; exact hb.role)
          (by rw [stamp_of _ _ hW2r]; exact hb.fresh) (by rw [stamp_of _ _ hW2r]; exact hb.walk)
          (by rw [hW2T]; omega) (by rw [hW2T]; omega)] at h9 h10
        exact ⟨h10.trans (h1 i hi).1, (h9.trans (tick_stamp hW2r hb.N (by omega))).trans
          (congrArg _ (hρ3w W2).symm)⟩
      · exact round_passive hC.run h1 (by rw [hρ3w]; exact hW2) (hrho W2) (by omega) (by omega) hi h
          (fun _ => by omega)
  -- round 7
  have hf2 : (fin' W2).role ≠ .neu := hW2r
  have his8 : Is (S.Same w) pos reg (t + 8) (pi3 S w) (rho3 S w ld rc cs cf (fin' W2)) := by
    intro i hi
    have h1 := hmid 5 le_rfl
    by_cases h : i = w
    · subst h
      obtain ⟨L, hL, h9, h10⟩ := hC.run (t + 2 + 5) i hi
      rw [(h1 i hi).2, hρ3w, core_walk_end _ _ _ L (by rw [stamp_role]; exact hb.role)
        (by rw [stamp_of _ _ hW2r]; exact hb.fresh) (by rw [stamp_of _ _ hW2r]; exact hb.walk)
        (by rw [hW2T]; omega)] at h9 h10
      have h13 : fin' (stamp (t + 2 + 5) W2) = stamp (t + 2 + 5) (fin' W2) := by
        rw [stamp_of _ _ hW2r, stamp_of _ _ hf2]; rfl
      rw [h13, tick_stamp hf2 hb.N (by omega)] at h9
      have h14 : (stamp (t + 2 + 5) W2).mv = none := by rw [stamp_of _ _ hW2r]; rfl
      rw [h14] at h10
      exact ⟨h10.trans (h1 i hi).1, h9.trans (show stamp (t + 8) (fin' W2) = _ by rw [hρ3w])⟩
    · rw [hρ3 _ i h]
      exact round_passive hC.run h1 (by rw [hρ3w]; exact hW2) (hrho W2) (by omega) (by omega) hi h
          (fun _ => by omega)
  -- the walker rests again
  let V := stlReg (S.reg w).id (S.reg w).lab N 0 (cm (rc w) true)
  have his9 : Is (S.Same w) pos reg (t + 9) (pi3 S w) (rho3 S w ld rc cs cf V) := by
    intro i hi
    by_cases h : i = w
    · subst h
      obtain ⟨L, hL, h9, h10⟩ := hC.run (t + 8) i hi
      rw [(his8 i hi).2, hρ3w, core_settle _ _ _ L (by rw [stamp_role]; exact hb.role)
        (by rw [stamp_of _ _ hf2]; exact hb.fresh) (by rw [stamp_of _ _ hf2]; exact hb.walk)
        (by rw [stamp_of _ _ hf2]; rfl)
        (by rw [stamp_of _ _ hf2]; exact hA.dep.trans hC.tr.depth.root)
        (by rw [stamp_of _ _ hf2]; change (t + 8) % 8 = 0; omega)
        (by rw [stamp_of _ _ hf2]; change t + 8 ≠ 0; omega)] at h9 h10
      refine ⟨h10.trans (his8 i hi).1, ?_⟩
      have hVr : V.role ≠ .neu := by simp [V, stlReg]
      rw [h9, hρ3w, ← tick_stamp (u := t + 8) (N := N) hVr rfl (by omega), stamp_of _ _ hf2,
        stamp_of _ _ hVr]
      simp [V, stlReg, fin', W2, last2, hA.id.1, hA.id.2, hb.N]
    · rw [hρ3 _ i h, ← hρ3 (fin' W2) i h]
      exact round_passive hC.run his8 (by rw [hρ3w]; exact hW2) (hrho _) (by omega) (by omega) hi h
          (fun _ => by omega)
  have hπok : ∀ i, S.Same w i → ∃ h, S.Same w h ∧ S.role h = .stl ∧ pi3 S w i = S.pos h := by
    intro i hi; unfold pi3; split
    · exact ⟨w, hww, hC.tr.root, rfl⟩
    · exact hC.home_ok hi
  obtain ⟨h4, h5⟩ := hC.rest_ok (N := N) his9 (fun i hi => by
    by_cases h : i = w
    · rw [h, hρ3w]; exact Or.inl (Or.inl ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩)
    · exact hrho V i hi h) (by omega) (by omega) hπok
  refine ⟨ld, hld.1, hld.2, fun u h6 h7 => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_ge u (t + 9) with h8 | h8
    · intro i hi
      have h9 : pos u i = pi3 S w i := by
        rcases Nat.lt_or_ge u (t + 2) with h9 | h9
        · rcases Nat.lt_or_ge u (t + 1) with h10 | h10
          · rw [show u = t by omega, (hA.is i hi).1, hπ2 i hi]
          · rw [show u = t + 1 by omega, (his1 i hi).1]
        · rcases Nat.lt_or_ge u (t + 8) with h10 | h10
          · have := hmid (u - (t + 2)) (by omega) i hi
            rw [show t + 2 + (u - (t + 2)) = u by omega] at this; exact this.1
          · rw [show u = t + 8 by omega, (his8 i hi).1]
      rw [h9]; exact hπok i hi
    · exact h4 u h8 h7
  · obtain ⟨h6, h7⟩ := h5 i hi
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · have h9 : (S.reg i).role = .stl := h8
      refine ⟨h6.trans (ite_eq_right (by rw [h8]; decide)), h7.trans ?_⟩
      by_cases h : i = w
      · subst h
        rw [hρ3w, ite_eq_right (by simp [V, stlReg]), stamp_of _ _ (by simp [V, stlReg])]
        simp [V, stlReg, SyncLinearDesign.norm]
      · have h10 := (hC.restS h8 (S.reg i).rec0 (S.reg i).lab).2
        simp [rho3, h, h8, h9, stamp, SyncLinearDesign.norm, h10]
    · have h9 : (S.reg i).role = .free := h8
      have h : i ≠ w := by rintro rfl; rw [hC.tr.root] at h8; cases h8
      have h10 := (hC.restF h8 (S.reg i).lab).2
      refine ⟨h6.trans (ite_eq_left h8), h7.trans ?_⟩
      by_cases h11 : i = ld
      · subst h11
        rw [ite_eq_left rfl]
        simp [rho3, hldw, h8, elect, stamp, SyncLinearDesign.norm, h10]
      · rw [ite_eq_right h11]
        simp [rho3, h, h8, h9, h11, stamp, SyncLinearDesign.norm, h10]

end Ctx

end Finish2

section Outcome

variable {S : Snap n D k} {N : ℕ} {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ}
  {pa : Fin k → Fin k} {ue : Fin k → Fin k × Bool} {pos : ℕ → Fin k → Fin n}
  {reg : ℕ → Fin k → Reg}

namespace Ctx

variable (hC : Ctx S N w kl d pa ue pos reg)
include hC

theorem count_ge (vis : Finset (Fin k)) (h : ∀ x, S.Same w x ∧ S.role x = .stl → x ∈ vis) :
    (S.team w).card ≤ vis.card + ∑ x ∈ vis, nf S w x := by
  classical
  have h1 : S.team w ⊆ vis ∪ (vis.biUnion fun x => Finset.univ.filter fun i =>
      S.Same w i ∧ S.role i = .free ∧ S.pos i = S.pos x) := by
    intro i hi
    have hi' := S.mem_team.1 hi
    rcases hC.roles hi' with h2 | h2
    · exact Finset.mem_union_left _ (h i ⟨hi', h2⟩)
    · obtain ⟨x, h3, h4, h5⟩ := hC.home_ok hi'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, h x ⟨h3, h4⟩, by simp [hi', h2, h5]⟩)
  refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (le_of_eq ?_)) _
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold nf; congr

omit hC in
theorem stop_reg {m : Mode} {t : ℕ} {x : Fin k} {W : Reg} {rc : Fin k → NodeRec}
    (hA : A1 S N w d pos reg m t x W rc) {W1 : Reg}
    (h : W1.role = W.role ∧ W1.fresh = W.fresh ∧ W1.walk = false ∧ W1.two = W.two ∧ W1.trip = W.trip ∧
      W1.cmd = .no ∧ W1.here = W.here) : RestS W1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hb := hA.wb
  exact ⟨h1.trans hb.role, h2.trans hb.fresh, h3, h4.trans hb.two, h5.trans hb.trip, h6,
    h7.trans hb.here⟩

/-- The first tour ends at the root, and the second begins. -/
theorem turn {t : ℕ} {W : Reg} {rc : Fin k → NodeRec} {V : NodeRec} {cs cf : ℕ}
    (hD : D1 S N w d pos reg t w W rc V cs cf []) :
    ∃ W', A2 S N w d pos reg cs cf {w} ∅ (t + 8) w W' (Function.update rc w V) ∧ W'.down = true ∧
      OkI S w pos t (t + 8) := by
  obtain ⟨hA, hV, hcs, hcf, hlt, hnxt, htime⟩ := hD
  have hw := Snap.Same.refl (S := S) w
  have hu : t + 8 < G0 N := by rw [G0_eq]; omega
  have hb := hA.wb
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  have hst := stamp_of t W hWr
  have hd0 : W.dep = 0 := hA.dep.trans hC.tr.depth.root
  obtain ⟨z1, z2, z3, h4⟩ := t1_root (revN (S.G.rev (S.pos w))) (stamp t W) (rc w) (nf S w w)
    (by rw [stamp_role]; exact hb.role) (by rw [hst]; exact hb.here) (by rw [hst]; exact hb.cmd)
    (by rw [hst]; exact hA.rcw)
    (by rw [cs1_stamp, cf1_stamp, ← hcs, ← hcf, stamp_proj Reg.N (fun _ _ => rfl), hb.N]; omega)
    (by rw [hst]; exact hd0) (by rw [nextEdge_stamp, V1_stamp, ← hV, hnxt]; rfl)
  rw [cs1_stamp, cf1_stamp, V1_stamp, ← hV, ← hcs, ← hcf] at h4
  let W1 : Reg := { W with
        cs := cs, cf := cf, cmd := .no, a1 := z1, a2 := z2, a3 := z3
        rec0 := V, mode := .t2, down := true, carry := true, q := none }
  have h5 : walkT1 (revN (S.G.rev (S.pos w))) (stamp t W) (rc w) (nf S w w) = stamp t W1 := by
    rw [h4, hst, stamp_of t W1 (by exact hWr)]
  obtain ⟨h1, h2⟩ := hC.slotA (m := .t1) (by decide) hA hu (W1 := W1)
    ⟨hb.role, hb.fresh, hb.walk, hb.trip, hb.N, Or.inl rfl, by simp [W1], hb.fini⟩
    (fun L hL => by rw [hC.read_t1 hA _ hL, h5])
  have hgo : go S.G (pi1 S w w w) W1.mv = S.pos w := by
    rw [show W1.mv = none from hb.mv, go_none, pi1_w]
  have hA' : A2 S N w d pos reg cs cf {w} ∅ (t + 8) w (fin' W1) (Function.update rc w V) := by
    refine ⟨fun i hi => ⟨(h1 i hi).1.trans ?_, (h1 i hi).2.trans (congrArg _ ?_)⟩, ?_, by omega,
      ⟨hb.role, hb.fresh, hb.walk, hb.two, hb.trip, hb.here, hb.N, rfl, rfl, rfl, hb.fini, rfl⟩,
      hA.id, by rw [Function.update_self]; rfl, ?_, hw, hC.tr.root, rfl, rfl⟩
    · unfold nextPos
      rw [hgo, pi1_w, pi1_w]
      by_cases h6 : i = w
      · rw [ite_eq_left (Or.inl h6), h6, pi2_w]
      · rw [rho1_role _ _ h6]
        rcases hC.roles hi with h7 | h7
        · rw [ite_eq_right (by simp [h6, h7]), pi2_stl _ _ h6 h7]
        · by_cases h8 : S.pos i = S.pos w
          · rw [ite_eq_left (Or.inr ⟨h8, h7, rfl⟩), pi2_at _ _ h7 (by simp [At, h8])]
          · rw [ite_eq_right (by simp [h6, h8]), pi2_off _ _ h6 (by simp [At, h8])]
    · unfold nextReg
      rw [pi1_w, pi1_w]
      by_cases h6 : i = w
      · rw [ite_eq_left h6, h6, rho2_w]
      · rw [ite_eq_right h6, rho1_ne _ _ h6]
        rcases hC.roles hi with h7 | h7
        · have h8 : (S.reg i).role = .stl := h7
          rw [ite_eq_left h7, rho2_out _ _ _ _ _ h6 h7 (by simp), Function.update_of_ne h6]
          split
          · simp [eff, h8, W1]
          · rfl
        · have h8 : (S.reg i).role = .free := h7
          rw [ite_eq_right (show ¬ S.role i = .stl by rw [h7]; decide)]
          by_cases h9 : S.pos i = S.pos w
          · rw [ite_eq_left h9, rho2_at _ _ _ _ _ h6 h7 (by simp [At, h9])]
            simp [eff, h8, W1, hA.id.2]
          · rw [ite_eq_right h9, rho2_off _ _ _ _ _ h6 h7 (by simp [At, h9])]
    · have := hA.t8; omega
    · change newDep W1 = _
      simp [newDep, W1, hb.mv, hA.dep]
  refine ⟨_, hA', rfl, fun u h4 h5 => ?_⟩
  rcases Nat.lt_or_ge u (t + 8) with h6 | h6
  · exact h2 u h4 (by omega)
  · rw [show u = t + 8 by omega]
    exact hC.ok_pi2 hw hC.tr.root fun i hi => (hA'.is i hi).1

/-- **Phase U for one component**: it ends frozen, neutral or active, and no robot leaves the nodes of
the component on the way. -/
theorem outcome
    (hid : ∀ i j, S.Same w i → S.Same w j → (S.reg i).id = (S.reg j).id → i = j) :
    OkI S w pos 0 (G0 N) ∧
      (Frozen S N w pos reg ∨ Neutral S N w pos reg ∨ Active S N w d pos reg) := by
  classical
  have hw := Snap.Same.refl (S := S) w
  have hs := hC.tr.root
  have hreg := (stageReg_stl (hC.regs w) hs).1
  have hA := hC.start1
  have hb := hA.wb
  set W := begin1 (S.reg w) with hWdef
  set rc : Fin k → NodeRec := fun i => (S.reg i).rec0 with hrc
  have hWr : W.role ≠ .neu := by rw [hb.role]; decide
  have hdn : W.down = true := rfl
  have hWcs : W.cs = 0 := by rw [hWdef, hreg]; rfl
  have hWcf : W.cf = 0 := by rw [hWdef, hreg]; rfl
  have hWq : W.q = none := by rw [hWdef, hreg]; rfl
  have hWpf : W.pf = none := by rw [hWdef, hreg]; rfl
  have hd0 : W.dep = 0 := hA.dep.trans hC.tr.depth.root
  have hc1 : cs1 W = 1 := by simp [cs1, hdn, hWcs]
  have hc2 : cf1 W (nf S w w) = nf S w w := by simp [cf1, hdn, hWcf]
  have hvis : ∀ x ∈ ({w} : Finset (Fin k)), S.Same w x ∧ S.role x = .stl := by
    intro x hx; rw [Finset.mem_singleton.1 hx]; exact ⟨hw, hs⟩
  have hG := G0_eq N
  by_cases hbig : 2 * N ≤ cs1 W + cf1 W (nf S w w)
  · have h1 := hC.count_le _ hvis
    simp only [Finset.card_singleton, Finset.sum_singleton] at h1
    have h4 := t1_abort0 (revN (S.G.rev (S.pos w))) (stamp 0 W) (rc w) (nf S w w)
      (by rw [stamp_role]; exact hb.role) (by rw [stamp_of _ _ hWr]; exact hb.here)
      (by rw [stamp_of _ _ hWr]; exact hA.rcw)
      ⟨by rw [stamp_of _ _ hWr]; exact hdn, by
        rw [cs1_stamp, cf1_stamp, stamp_proj Reg.N (fun _ _ => rfl), hb.N]; exact hbig⟩
      (by rw [stamp_of _ _ hWr]; exact hd0)
    rw [cs1_stamp, cf1_stamp, V1_stamp] at h4
    let W1 : Reg := { W with
        cs := cs1 W, cf := cf1 W (nf S w w), cmd := .no, a1 := W.q, a2 := W.pf, a3 := none
        rec0 := V1 W (rc w), walk := false, mode := .idle }
    have h5 : walkT1 (revN (S.G.rev (S.pos w))) (stamp 0 W) (rc w) (nf S w w) = stamp 0 W1 := by
      rw [h4, stamp_of _ _ hWr, stamp_of 0 W1 (by exact hWr)]
    obtain ⟨h6, h7⟩ := hC.stop1 (m := .t1) (by decide) hA (by omega) (W1 := W1)
      (Ctx.stop_reg hA ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun L hL => by rw [hC.read_t1 hA _ hL, h5]) hb.N ⟨rfl, rfl⟩ (V1_mn W (rc w)) (by omega)
    exact ⟨h7, Or.inl h6⟩
  · obtain ⟨τ, hτ, hnd, hwτ, hall⟩ := hC.tr.exists_tour
    have hV : V1 W (rc w) = { rc w with par2 := none, sib2 := none, kid2 := none } := by
      simp [V1, hdn, hWq, hWpf]
    have hD : D1 S N w d pos reg 0 w W rc (V1 W (rc w)) ({w} : Finset (Fin k)).card
        (∑ x ∈ ({w} : Finset (Fin k)), nf S w x) (el S kl w) := by
      refine ⟨hA, rfl, by simp [hc1], by simp [hc2], ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton, Finset.sum_singleton]; omega
      · refine hC.tr.next_down hC.par0 hC.link0 hw hs (hA.main w) hdn ?_ (Or.inl ⟨rfl, rfl⟩)
          fun e he h => ?_
        · simp [hd0]
        · obtain ⟨p, h1⟩ := hC.tr.pt_some hw hs he
          rw [hV, h1] at h; cases h
      · rw [hC.tr.depth.root, Finset.card_singleton]
    have hroot := hC.tr.kid_root
    rcases hC.tour1 τ w [] (el S kl w) 0 W rc _ {w} .nil hτ hroot (Or.inl ⟨rfl, rfl⟩) hnd
      (fun x hx h => hwτ (Finset.mem_singleton.1 h ▸ hx)) (Finset.mem_singleton_self w) hvis hD
      (by rw [hV]; exact rfl) (fun x hx => by simp [Kids.sites] at hx) with h | h
    · -- the second tour
      obtain ⟨t', W', rc', V', -, hD', hpar, hsib, -, hrep, hok⟩ := h
      have hset : ∀ x, x ∈ {w} ∪ τ.sites.toFinset ↔ S.Same w x ∧ S.role x = .stl := by
        intro x; rw [hall x]; simp
      have hcard : ({w} ∪ τ.sites.toFinset).card = τ.sites.length + 1 := by
        rw [Finset.card_union_of_disjoint (by simpa using hwτ), Finset.card_singleton,
          List.toFinset_card_of_nodup hnd]; omega
      have hteam : (S.team w).card = ({w} ∪ τ.sites.toFinset).card +
          ∑ x ∈ {w} ∪ τ.sites.toFinset, nf S w x :=
        le_antisymm (hC.count_ge _ fun x hx => (hset x).2 hx) (hC.count_le _ fun x hx => (hset x).1 hx)
      have hsettled : (S.settled w).card = ({w} ∪ τ.sites.toFinset).card := by
        congr 1; ext x; rw [hset]; simp [Snap.settled, S.mem_team]
      have htime := hD'.time
      have hlt := hD'.lt
      rw [hC.tr.depth.root] at htime
      set cs := ({w} ∪ τ.sites.toFinset).card with hcs
      set cf := ∑ x ∈ {w} ∪ τ.sites.toFinset, nf S w x with hcf
      have hperm := revapp_perm τ .nil
      simp only [Kids.sites, List.append_nil] at hperm
      set σ := revapp τ .nil with hσ
      obtain ⟨W2, hA2, hdn2, hok2⟩ := hC.turn hD'
      set rc2 := Function.update rc' w V' with hrc2
      have hrc2w : rc2 w = V' := Function.update_self _ _ _
      have hwσ : w ∉ σ.sites := fun h => hwτ (hperm.mem_iff.1 h)
      have hrep2 : Rep2 S d rc2 w (rc2 w).kid2 σ := by
        rw [hrc2w]
        exact hrep.congr _ _ _ fun h hh => Function.update_of_ne (by rintro rfl; exact hwσ hh) _ _
      have hlen : σ.sites.length = τ.sites.length := hperm.length_eq
      obtain ⟨W3, vs, hA3, hn3, hs3, hm3, hok3⟩ := hC.tour2 σ w _ W2 _ _ hA2
        (by unfold nx2; rw [hdn2]; exact hrep2) (hperm.nodup_iff.2 hnd) (by simp) (by simp) hwσ
        (by rw [hlen]; omega)
      have hds : ∀ i, S.Same w i → i ≠ w → S.role i = .stl → i ∈ ∅ ∪ σ.sites.toFinset := by
        intro i hi hiw h
        have := ((hall i).1 ⟨hi, h⟩).resolve_left hiw
        simpa using hperm.mem_iff.2 this
      have hok4 := (hok.trans hok2).trans hok3
      by_cases hz : cf = 0
      · -- nobody is unsettled
        have hnofree : ∀ i, S.Same w i → S.role i ≠ .free := by
          intro i hi h
          obtain ⟨x, h1, h2, h3⟩ := hC.home_ok hi
          have h4 : nf S w x = 0 := Finset.sum_eq_zero_iff.1 hz x ((hset x).2 ⟨h1, h2⟩)
          unfold nf at h4
          have h5 := Finset.card_eq_zero.1 h4
          have h6 : i ∈ (∅ : Finset (Fin k)) := by rw [← h5]; simp [hi, h, h3]
          simp at h6
        rw [hz] at hA3
        obtain ⟨h1, h2⟩ := hC.end_neutral hA3 (by simpa using hwσ) (by rw [hlen]; omega) hn3
          fun i hi hiw => by
            have h := (hC.roles hi).resolve_right (hnofree i hi)
            exact ⟨h, hds i hi hiw h⟩
        exact ⟨hok4.trans h2, Or.inr (Or.inl h1)⟩
      · have hfr : ∃ i, S.Same w i ∧ S.role i = .free := by
          by_contra hno
          refine hz (Finset.sum_eq_zero fun x _ => ?_)
          unfold nf
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          exact fun i _ h => hno ⟨i, h.1, h.2.1⟩
        obtain ⟨ld, h1, h2, h3, h4⟩ := hC.end_active hid hA3 hz (by simpa using hwσ)
          (by rw [hlen]; omega) hn3 hds (fun i hi h => by
            obtain ⟨x, h5, h6, h7⟩ := hC.home_ok hi
            refine ⟨x, ?_, h7⟩
            rcases (hall x).1 ⟨h5, h6⟩ with rfl | h8
            · exact hs3 (Finset.mem_singleton_self _)
            · exact hm3 x (hperm.mem_iff.2 h8)) hfr
        refine ⟨hok4.trans h3, Or.inr (Or.inr ⟨by omega, rc2, σ, ld, hrep2, hperm.nodup_iff.2 hnd,
          hwσ, fun x => ?_, ?_, ?_, h1, h2, ?_⟩)⟩
        · rw [hall x, hperm.mem_iff]
        · rw [hrc2w, hpar, hV]
        · rw [hrc2w, hsib, hV]
        · rw [hteam, hsettled]; exact h4
    · -- at least `2N` robots
      obtain ⟨t', W', rc', -, hA', -, -, htt, hN, hok⟩ := h
      have hb' := hA'.wb
      have hd1 : W'.dep = 0 := hA'.dep.trans hC.tr.depth.root
      obtain ⟨h6, h7⟩ := hC.stop1 (m := .abort) (by decide) hA' (by omega)
        (W1 := { W' with walk := false, mode := .idle, mv := none })
        (Ctx.stop_reg hA' ⟨rfl, rfl, rfl, rfl, rfl, hb'.cmd, rfl⟩)
        (fun L hL => by rw [hC.read_abort hA' _ hL, ite_eq_left hd1]) hb'.N ⟨rfl, rfl⟩
        (by rw [hA'.rcw]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hN
      exact ⟨hok.trans h7, Or.inl h6⟩

end Ctx

end Outcome

/-! ## The rule keeps the identifier -/

section Ident

theorem id_ite {c : Prop} [Decidable c] {x y : Reg} {i : ℕ} (hx : x.id = i) (hy : y.id = i) :
    (if c then x else y).id = i := by split <;> assumption
theorem fst_ite {c : Prop} [Decidable c] {x y : Out} {i : ℕ} (hx : x.1.id = i) (hy : y.1.id = i) :
    (if c then x else y).1.id = i := by split <;> assumption

theorem setRec_id (a : Reg) (R : NodeRec) : (setRec a R).id = a.id := by unfold setRec; split <;> rfl
theorem applyCmd_id (a L : Reg) : (applyCmd a L).id = a.id := by
  unfold applyCmd; dsimp only; split <;> first | rfl | exact setRec_id _ _
theorem norm_id (a : Reg) : (SyncLinearDesign.norm a).id = a.id := by
  unfold SyncLinearDesign.norm; split <;> rfl
theorem tick_id (a : Reg) : (tick a).id = a.id := by
  unfold tick; dsimp only
  split
  · unfold newStage; split <;> rfl
  · split
    · exact norm_id _
    · rfl
theorem selfCmd_id (a : Reg) : (selfCmd a).id = a.id := by
  unfold selfCmd; dsimp only
  split
  · split
    · exact applyCmd_id _ _
    · exact applyCmd_id _ _
  · rfl
theorem settlerRest_id (a : Reg) (co : List Reg) (r : ℕ) : (settlerRest a co r).1.id = a.id := by
  unfold settlerRest; dsimp only
  split
  · split <;> rfl
  · split <;> rfl
theorem settlerOne_id (a : Reg) (co : List Reg) (r : ℕ) : (settlerOne a co r).1.id = a.id := by
  unfold settlerOne; dsimp only
  split
  · split
    · rfl
    · split
      · exact applyCmd_id _ _
      · exact (settlerRest_id _ _ _).trans (applyCmd_id _ _)
  · exact settlerRest_id _ _ _
theorem settlerTwo_id (o : Reg) (co : List Reg) (r : ℕ) : (settlerTwo o co r).1.id = o.id := by
  have key : ∀ a b : Reg, a.id = o.id → b.id = a.id → b.id = o.id := fun a b h h' => h'.trans h
  unfold settlerTwo
  extract_lets a1 a2 p
  have h1 : a1.id = o.id := by
    simp only [a1]
    split
    · rfl
    · split
      · split
        · split <;> rfl
        · exact applyCmd_id _ _
      · rfl
  have h2 : a2.id = o.id := by
    refine Eq.trans ?_ h1
    simp only [a2]
    split
    · split <;> rfl
    · rfl
  split
  · exact h2
  · split
    · split
      · dsimp only; split <;> exact h2
      · exact h2
    · exact h2
theorem settler_id (o : Reg) (co : List Reg) (r : ℕ) : (settler o co r).1.id = o.id := by
  have h : (if (o.two || o.trip != 0) = true then settlerTwo o co r else settlerOne o co r).1.id =
      o.id := by
    split
    exacts [settlerTwo_id _ _ _, settlerOne_id _ _ _]
  unfold settler
  exact fst_ite h h
theorem prober_id (o : Reg) (co : List Reg) (r : ℕ) : (prober o co r).1.id = o.id := by
  unfold prober; repeat' split
  all_goals rfl
theorem startProbe_id (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (p : ℕ) : (startProbe deg rv o p).1.id = o.id := by
  unfold startProbe; split <;> rfl
theorem follow_id (deg : ℕ) (rv : ℕ → ℕ) (o b : Reg) (co : List Reg) (r : ℕ) :
    (follow deg rv o b co r).1.id = o.id := by
  unfold follow
  extract_lets takes a
  have h : a.id = o.id := by simp only [a]; split <;> rfl
  split
  · rfl
  · split
    · exact h
    · split
      · split
        · exact (startProbe_id _ _ _ _).trans h
        · split
          · split <;> exact h
          · split <;> exact h
      · exact h
theorem freeStep_id (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) :
    (freeStep deg rv o co r).1.id = o.id := by
  unfold freeStep
  split
  · split
    · dsimp only; split <;> rfl
    · rfl
  · split
    · exact prober_id _ _ _
    · split
      · dsimp only; split <;> rfl
      · split
        · rfl
        · split
          · rfl
          · exact follow_id _ _ _ _ _ _
theorem walkT1_id (rv : ℕ → ℕ) (o : Reg) (R : NodeRec) (nf : ℕ) : (walkT1 rv o R nf).id = o.id := by
  unfold walkT1
  extract_lets a a1 q a2
  have h : a.id = o.id := by simp only [a]; split <;> rfl
  have h1 : a1.id = o.id := (selfCmd_id _).trans h
  have h2 : a2.id = o.id := by
    refine (selfCmd_id _).trans ?_
    split
    exacts [h, h]
  split
  · split
    exacts [h1, h1]
  · split
    · split
      exacts [h2, h2]
    · refine (selfCmd_id _).trans ?_
      split
      exacts [h, h]
theorem walkT2_id (o : Reg) (R : NodeRec) : (walkT2 o R).id = o.id := by
  unfold walkT2
  split
  · rfl
  · dsimp only
    exact id_ite (id_ite (selfCmd_id _) (selfCmd_id _)) rfl
theorem walker_id (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) : (walker rv o co r).1.id = o.id := by
  unfold walker
  split
  · split
    · rfl
    · dsimp only
      split
      · exact walkT1_id _ _ _ _
      · split <;> rfl
      · exact walkT2_id _ _
      · rfl
      · rfl
  · split <;> rfl

/-! The leader. -/

theorem tourStep_id {a : Reg} {R : NodeRec} {b : Reg} (h : tourStep a R = some b) : b.id = a.id := by
  unfold tourStep at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; rfl
theorem event_id (a : Reg) (e : Ev) : (event a e).id = a.id := by unfold event; split <;> rfl
theorem claimAway_id (a : Reg) (co : List Reg) (r : ℕ) : (claimAway a co r).id = a.id := by
  unfold claimAway
  exact id_ite (id_ite rfl (id_ite rfl rfl)) rfl
theorem claimBack_id (a : Reg) : (claimBack a).id = a.id := by
  unfold claimBack
  exact id_ite (event_id _ _) (id_ite (event_id _ _) (id_ite (event_id _ _) (id_ite (event_id _ _) rfl)))
theorem coverStep_id (a : Reg) (co : List Reg) (r : ℕ) : (coverStep a co r).id = a.id := by
  unfold coverStep
  split
  · split
    · dsimp only
      split
      · rfl
      · split <;> rfl
    · rfl
  · split
    · rfl
    · dsimp only
      refine id_ite ?_ ?_
      · split
        · rfl
        · exact id_ite rfl rfl
      · split
        · rename_i h1; exact (tourStep_id h1).trans (id_ite rfl rfl)
        · exact id_ite (c := _) rfl rfl
theorem expandDecide_id (deg : ℕ) (rv : ℕ → ℕ) (a : Reg) (co : List Reg) :
    (expandDecide deg rv a co).id = a.id := by
  unfold expandDecide; dsimp only
  split
  · rfl
  · split
    · rfl
    · split <;> rfl
theorem expandStep_id (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) :
    (expandStep deg rv o co r).id = o.id := by
  unfold expandStep
  split
  · rfl
  · extract_lets a
    have h : a.id = o.id := by
      simp only [a]; split
      exacts [expandDecide_id _ _ _ _, rfl]
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · dsimp only
          split
          · exact (event_id _ _).trans h
          · split
            · split
              · exact h
              · split <;> exact h
            · split
              · exact h
              · split
                · exact h
                · split <;> exact h
theorem uncoverStep_id (a : Reg) (co : List Reg) (r : ℕ) : (uncoverStep a co r).id = a.id := by
  unfold uncoverStep
  split
  · rfl
  · dsimp only
    refine id_ite rfl ?_
    split
    · rename_i h1; exact (tourStep_id h1).trans (id_ite rfl rfl)
    · exact id_ite (id_ite rfl rfl) (id_ite rfl rfl)
theorem retStep_id (a : Reg) (co : List Reg) (r : ℕ) : (retStep a co r).id = a.id := by
  unfold retStep
  split
  · exact uncoverStep_id _ _ _
  · split <;> rfl
theorem collectStep_id (a : Reg) (co : List Reg) (r : ℕ) : (collectStep a co r).id = a.id := by
  unfold collectStep
  split
  · rfl
  · dsimp only
    split
    · rename_i h1; exact (tourStep_id h1).trans rfl
    · rfl
theorem findStep_id (a : Reg) (co : List Reg) (r : ℕ) (m : Mode) : (findStep a co r m).id = a.id := by
  unfold findStep
  split
  · rfl
  · dsimp only
    split
    · rfl
    · cases h1 : tourStep _ _ with
      | none => rfl
      | some b => exact (tourStep_id h1).trans rfl
theorem linkStep_id (rv : ℕ → ℕ) (a : Reg) (co : List Reg) (r : ℕ) : (linkStep rv a co r).id = a.id := by
  unfold linkStep
  split
  · exact findStep_id _ _ _ _
  · exact findStep_id _ _ _ _
  · split <;> rfl
  · split <;> rfl
  · split
    · split
      · exact collectStep_id _ _ _
      · rfl
    · split <;> rfl
  · exact collectStep_id _ _ _
  · split
    · split <;> rfl
    · rfl
  · split <;> rfl
  · split
    · rfl
    · dsimp only
      split
      · split <;> rfl
      · split <;> rfl
  · rfl
theorem leader_id (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) (r : ℕ) :
    (leader deg rv o co r).1.id = o.id := by
  have h0 : (leadStart o).id = o.id := by
    unfold leadStart; split
    · rfl
    · split
      · split <;> rfl
      · rfl
  unfold leader
  split
  · exact prober_id _ _ _
  · split
    · split
      · exact startProbe_id _ _ _ _
      · dsimp only
        split
        · split
          · split <;> rfl
          · rfl
        · rfl
    · dsimp only
      split
      · exact (claimAway_id _ _ _).trans h0
      · split
        · split
          · exact h0
          · exact (claimBack_id _).trans h0
        · split
          · exact (coverStep_id _ _ _).trans h0
          · exact (expandStep_id _ _ _ _ _).trans h0
          · exact (retStep_id _ _ _).trans h0
          · exact (uncoverStep_id _ _ _).trans h0
          · exact (linkStep_id _ _ _ _).trans h0

/-- The rule never changes the identifier. -/
theorem core_id (deg : ℕ) (rv : ℕ → ℕ) (o : Reg) (co : List Reg) : (core deg rv o co).1.id = o.id := by
  unfold core
  split
  · exact firstStep_id _ _
  · split
    · unfold neutralStep; split
      · rfl
      · exact tick_id _
    · extract_lets r a x
      have h : a.id = o.id := by simp only [a]; split <;> rfl
      have hx : x.1.id = o.id := by
        refine Eq.trans ?_ h
        simp only [x]
        split
        · exact leader_id _ _ _ _ _
        · exact freeStep_id _ _ _ _ _
        · split
          · exact walker_id _ _ _ _
          · exact settler_id _ _ _
      split
      · exact hx
      · exact (tick_id _).trans hx

end Ident

/-! ## Components do not see each other -/

section Separate

theorem besides_congr {C C' : Fin k → Prop} {pos : Fin k → Fin n} {reg : Fin k → Reg} {i : Fin k}
    (h : ∀ j, j ≠ i → pos j = pos i → (C j ↔ C' j)) : besides C pos reg i = besides C' pos reg i := by
  classical
  unfold besides
  congr 2
  refine Finset.filter_congr fun j _ => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h j h2 h3).1 h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(h j h2 h3).2 h1, h2, h3⟩

open Classical in
/-- The list of the co-located robots of the own component: the one of the given run, if it lists
them. -/
noncomputable def ownList (S : Snap n D k) (Lr : List Reg) (x : (Fin k → Fin n) × (Fin k → Reg))
    (i : Fin k) : List Reg :=
  if (Lr : Multiset Reg) = besides (S.Same i) x.1 x.2 i then Lr
  else (besides (S.Same i) x.1 x.2 i).toList

theorem ownList_eq (S : Snap n D k) (Lr : List Reg) (x : (Fin k → Fin n) × (Fin k → Reg))
    (i : Fin k) : (ownList S Lr x i : Multiset Reg) = besides (S.Same i) x.1 x.2 i := by
  unfold ownList; split
  · assumption
  · exact Multiset.coe_toList _

/-- The run in which each robot sees only its own component of the start. -/
noncomputable def own (S : Snap n D k) (Lr : ℕ → Fin k → List Reg) :
    ℕ → (Fin k → Fin n) × (Fin k → Reg)
  | 0 => (S.pos, S.reg)
  | t + 1 =>
    let x := own S Lr t
    let y := fun i => core (S.G.degree (x.1 i)) (revN (S.G.rev (x.1 i))) (x.2 i) (ownList S (Lr t i) x i)
    (fun i => go S.G (x.1 i) (y i).2, fun i => (y i).1)

/-- **Separation.**  If every robot stays on the nodes of its component in all runs in which the
components do not see each other, then the given run is such a run. -/
theorem separate {S : Snap n D k} (hF : S.Forest) {pos : ℕ → Fin k → Fin n} {reg : ℕ → Fin k → Reg}
    (hR : CRun S.G (fun _ => True) pos reg) (h0 : pos 0 = S.pos ∧ reg 0 = S.reg) {T : ℕ}
    (hP : ∀ (p : ℕ → Fin k → Fin n) (r : ℕ → Fin k → Reg), (∀ w, CRun S.G (S.Same w) p r) →
      p 0 = S.pos → r 0 = S.reg → ∀ u ≤ T, ∀ i, ∃ h, S.Same i h ∧
        (S.role h = .stl ∨ S.role h = .neu) ∧ p u i = S.pos h) :
    ∃ (p : ℕ → Fin k → Fin n) (r : ℕ → Fin k → Reg), (∀ w, CRun S.G (S.Same w) p r) ∧
      p 0 = S.pos ∧ r 0 = S.reg ∧ ∀ u ≤ T, pos u = p u ∧ reg u = r u := by
  choose Lr h1 h2 h3 using fun t i => hR t i trivial
  let p := fun t => (own S Lr t).1
  let r := fun t => (own S Lr t).2
  have hrun : ∀ w, CRun S.G (S.Same w) p r := by
    intro w t i hi
    refine ⟨ownList S (Lr t i) (own S Lr t) i, (ownList_eq _ _ _ _).trans ?_, rfl, rfl⟩
    exact besides_congr fun j _ _ => ⟨fun h => hi.trans h, fun h => hi.symm.trans h⟩
  refine ⟨p, r, hrun, rfl, rfl, ?_⟩
  have home := hP p r hrun rfl rfl
  intro u
  induction u with
  | zero => exact fun _ => h0
  | succ u ih =>
    intro hu
    obtain ⟨h4, h5⟩ := ih (by omega)
    have hL : ∀ i, ownList S (Lr u i) (own S Lr u) i = Lr u i := by
      intro i
      unfold ownList
      refine ite_eq_left ((h1 u i).trans ?_)
      rw [h4, h5]
      refine besides_congr fun j _ hj => ⟨fun _ => ?_, fun _ => trivial⟩
      obtain ⟨a, a1, a2, a3⟩ := home u (by omega) i
      obtain ⟨b, b1, b2, b3⟩ := home u (by omega) j
      have hab : a = b := by
        by_contra hab
        exact hF.apart a b hab a2 b2 (a3.symm.trans (hj.symm.trans b3))
      subst hab
      exact a1.trans b1.symm
    constructor
    · funext i
      rw [h3 u i, h4, h5]
      change _ = go S.G ((own S Lr u).1 i) (core _ _ _ (ownList S (Lr u i) (own S Lr u) i)).2
      rw [hL i]
    · funext i
      rw [h2 u i, h4, h5]
      change _ = (core _ _ _ (ownList S (Lr u i) (own S Lr u) i)).1
      rw [hL i]

/-- A synchronous run of the rule is a run in the sense of `CRun`. -/
theorem crun_of_run (R : Run n D k) (hs : Sync R) (a : ℕ) :
    CRun R.G (fun _ => True) (fun u => R.pos (a + u)) (fun u i => view (R.lt (a + u) i)) := by
  classical
  intro t i _
  obtain ⟨hp, hl⟩ := R.hact (a + t) i (by rw [hs]; trivial)
  have h1 := core_id (R.G.degree (R.pos (a + t) i)) (revN (R.G.rev (R.pos (a + t) i)))
    (view (R.lt (a + t) i)) (views (coLights (R.pos (a + t)) (R.lt (a + t)) i))
  refine ⟨views (coLights (R.pos (a + t)) (R.lt (a + t)) i), ?_, ?_⟩
  · unfold views besides coLights
    rw [← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map, Multiset.map_map]
    have h1 : (Finset.univ.filter fun j => j ≠ i ∧ R.pos (a + t) j = R.pos (a + t) i) =
        Finset.univ.filter fun j => True ∧ j ≠ i ∧ R.pos (a + t) j = R.pos (a + t) i := by
      ext j; simp
    rw [h1]
    refine Multiset.map_congr (by congr) fun j _ => ?_
    exact unkey_key _
  · change view (R.lt (a + t + 1) i) = _ ∧ R.pos (a + t + 1) i = _
    simp only [slRule] at hp hl
    dsimp only
    generalize core (R.G.degree (R.pos (a + t) i)) (revN (R.G.rev (R.pos (a + t) i)))
      (view (R.lt (a + t) i)) (views (coLights (R.pos (a + t)) (R.lt (a + t)) i)) = x at hp hl h1 ⊢
    exact ⟨by rw [hl]; exact view_store (R.lt (a + t) i) _ (h1.trans (view_id _)), hp⟩

variable {S : Snap n D k} {N : ℕ} {pos : ℕ → Fin k → Fin n} {reg : ℕ → Fin k → Reg}

/-- The outcome for the component of the flagged root `w`. -/
theorem root_outcome (hF : S.Forest) (hregs : ∀ i, StageReg N (S.reg i))
    (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j) (hR : ∀ w, CRun S.G (S.Same w) pos reg)
    (h0 : pos 0 = S.pos) (h1 : reg 0 = S.reg) {w : Fin k} (hw : S.role w = .stl)
    (hr : (S.reg w).rec0.root = true) :
    OkI S w pos 0 (G0 N) ∧ (Frozen S N w pos reg ∨ Neutral S N w pos reg ∨
      ∃ d, Active S N w d pos reg) := by
  obtain ⟨kl, hkl⟩ := exists_kl hF
  obtain ⟨d, pa, ue, hd⟩ := exists_depth hF hw
  have hC : Ctx S N w kl d pa ue pos reg := ⟨⟨hF, hw, hkl, hd⟩, hregs, (hF.top w hw hr).1, (hF.top w hw hr).2,
    hr, hR w, fun i _ => ⟨by rw [h0], by rw [h1]⟩⟩
  obtain ⟨h2, h3⟩ := hC.outcome fun i j _ _ => hid i j
  refine ⟨h2, ?_⟩
  rcases h3 with h3 | h3 | h3
  exacts [Or.inl h3, Or.inr (Or.inl h3), Or.inr (Or.inr ⟨d, h3⟩)]

/-- A robot that is neutral at the start of the stage stays as it is. -/
theorem neutral_stays (hregs : ∀ i, StageReg N (S.reg i)) (hR : ∀ w, CRun S.G (S.Same w) pos reg)
    (h0 : pos 0 = S.pos) (h1 : reg 0 = S.reg) {i : Fin k} (hi : S.role i = .neu) (u : ℕ) :
    pos u i = S.pos i ∧ reg u i = S.reg i := by
  have hr : S.reg i = neuReg (S.reg i).id := by
    have h2 : (S.reg i).role = .neu := hi
    rcases hregs i with h | ⟨lab, r, h, -⟩ | ⟨lab, h⟩
    · exact h
    · rw [h] at h2; cases h2
    · rw [h] at h2; cases h2
  induction u with
  | zero => exact ⟨by rw [h0], by rw [h1]⟩
  | succ u ih =>
    obtain ⟨L, hL, h2, h3⟩ := hR i u i (Snap.Same.refl i)
    have h4 : ∀ b ∈ L, b.cmd ≠ .take := by
      intro b hb
      obtain ⟨j, hj, hji, -⟩ := (mem_besides hL b).1 hb
      exact absurd (same_neu hj (Or.inl hi)).symm hji
    rw [ih.2, core_neu _ _ _ L (by rw [hr]; exact restN_neuReg _) h4] at h2 h3
    exact ⟨h3.trans ih.1, h2⟩

end Separate

/-! ## The snapshot after phase U -/

section Final

/-- The first robots of the child list `τ`: the children themselves. -/
def tops {α : Type} : Kids α → List α
  | .nil => []
  | .node c _ b => c :: tops b

theorem tops_sub {α : Type} (τ : Kids α) : (tops τ).Sublist τ.sites := by
  induction τ with
  | nil => exact .refl _
  | node c a b _ ihb => exact List.Sublist.cons_cons c (ihb.trans (List.sublist_append_right _ _))

variable {S : Snap n D k} {d : Fin k → ℕ} {rc : Fin k → NodeRec}

theorem Rep2.unique (hF : S.Forest) (τ : Kids (Fin k)) : ∀ v o τ', Rep2 S d rc v o τ →
    Rep2 S d rc v o τ' → τ = τ' := by
  induction τ with
  | nil =>
    intro v o τ' h h'
    cases τ' with
    | nil => rfl
    | node c a b => obtain ⟨p, h1, -⟩ := h'; have : o = none := h; rw [this] at h1; cases h1
  | node c a b iha ihb =>
    rintro v o τ' ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ h'
    cases τ' with
    | nil => have : o = none := h'; rw [this] at h1; cases h1
    | node c' a' b' =>
      obtain ⟨p', g1, ⟨g2, g3, g4, g5⟩, g6, g7, g8⟩ := h'
      rw [h1] at g1; cases g1
      rw [h2] at g2
      have hc : c = c' := stl_inj hF h4 g4 (Option.some.inj g2)
      subst hc
      rw [iha _ _ _ h7 g7, ihb _ _ _ h8 g8]

/-- What the new tree says about a child. -/
theorem Rep2.top (τ : Kids (Fin k)) : ∀ v o, Rep2 S d rc v o τ → ∀ x ∈ tops τ,
    S.Same v x ∧ S.role x = .stl ∧ ∃ p, S.hop (S.pos v) p = some (S.pos x) ∧
      (rc x).par2 = some (revN (S.G.rev (S.pos v)) p) := by
  induction τ with
  | nil => intro v o _ x hx; cases hx
  | node c a b iha ihb =>
    rintro v o ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨h3, h4, p, h2, h6⟩
    · exact ihb v _ h8 x hx

/-- Each node of the new tree is a child of some node of it. -/
theorem Rep2.parent (τ : Kids (Fin k)) : ∀ v o, Rep2 S d rc v o τ → ∀ x ∈ τ.sites,
    x ∈ tops τ ∨ ∃ y ∈ τ.sites, ∃ a, Rep2 S d rc y (rc y).kid2 a ∧ x ∈ tops a := by
  induction τ with
  | nil => intro v o _ x hx; cases hx
  | node c a b iha ihb =>
    rintro v o ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ x hx
    simp only [Kids.sites, List.mem_cons, List.mem_append] at hx ⊢
    simp only [tops, List.mem_cons]
    rcases hx with rfl | hx | hx
    · exact Or.inl (Or.inl rfl)
    · right
      rcases iha c _ h7 x hx with h | ⟨y, hy, h⟩
      · exact ⟨c, Or.inl rfl, a, h7, h⟩
      · exact ⟨y, Or.inr (Or.inl hy), h⟩
    · rcases ihb v _ h8 x hx with h | ⟨y, hy, h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨y, Or.inr (Or.inr hy), h⟩

/-- Each node of the new tree has its own child list. -/
theorem Rep2.sub (τ : Kids (Fin k)) : ∀ v o, Rep2 S d rc v o τ → ∀ x ∈ τ.sites,
    ∃ a, Rep2 S d rc x (rc x).kid2 a ∧ a.sites.Sublist τ.sites := by
  induction τ with
  | nil => intro v o _ x hx; cases hx
  | node c a b iha ihb =>
    rintro v o ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ x hx
    simp only [Kids.sites, List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact ⟨a, h7, (List.sublist_append_left _ _).cons _⟩
    · obtain ⟨a', h, h'⟩ := iha c _ h7 x hx
      exact ⟨a', h, (h'.trans (List.sublist_append_left _ _)).cons _⟩
    · obtain ⟨a', h, h'⟩ := ihb v _ h8 x hx
      exact ⟨a', h, (h'.trans (List.sublist_append_right _ _)).cons _⟩

/-- How the component of `w` looks in the snapshot `S'` if it is frozen. -/
structure Fro (S S' : Snap n D k) (N : ℕ) (w : Fin k) : Prop where
  big : 2 * N ≤ (S.team w).card
  rob : ∀ i, S.Same w i → S'.pos i = S.pos i ∧ S'.role i = S.role i ∧ (S'.reg i).id = (S.reg i).id ∧
    (S'.reg i).lab = (S.reg i).lab
  stl : ∀ i, S.Same w i → S.role i = .stl →
    (S'.reg i).rec0.par = (S.reg i).rec0.par ∧ (S'.reg i).rec0.link = (S.reg i).rec0.link ∧
    (S'.reg i).rec0.kid = (S.reg i).rec0.kid ∧ (S'.reg i).rec0.sib = (S.reg i).rec0.sib ∧
    (S'.reg i).rec0.lsib = (S.reg i).rec0.lsib ∧ (S'.reg i).rec0.root = (S.reg i).rec0.root ∧
    (S'.reg i).rec0.door = (S.reg i).rec0.door

/-- How the component of `w` looks in the snapshot `S'` if it is active. -/
structure Act (S S' : Snap n D k) (N : ℕ) (w : Fin k) (d : Fin k → ℕ) (rc : Fin k → NodeRec)
    (τ : Kids (Fin k)) (ld : Fin k) : Prop where
  small : (S.team w).card < 2 * N
  rep : Rep2 S d rc w (rc w).kid2 τ
  nodup : τ.sites.Nodup
  notMem : w ∉ τ.sites
  all : ∀ x, (S.Same w x ∧ S.role x = .stl) ↔ x = w ∨ x ∈ τ.sites
  top : (rc w).par2 = none
  topSib : (rc w).sib2 = none
  memLd : S.Same w ld
  freeLd : S.role ld = .free
  stl : ∀ i, S.Same w i → S.role i = .stl → S'.pos i = S.pos i ∧ S'.role i = .stl ∧
    (S'.reg i).id = (S.reg i).id ∧ (S'.reg i).lab = (S.reg w).lab ∧
    (S'.reg i).rec0 = cm (rc i) (decide (i = w))
  free : ∀ i, S.Same w i → S.role i = .free → S'.pos i = S.pos w ∧
    S'.role i = (if i = ld then .lead else .free) ∧
    (S'.reg i).id = (S.reg i).id ∧ (S'.reg i).lab = (S.reg w).lab ∧ (S'.reg i).rec0 = {}
  count : (S'.reg ld).s = (S.team w).card ∧ (S'.reg ld).t = (S.settled w).card
  leadEv : (S'.reg ld).ev = .no

/-- How each robot looks in the snapshot after phase U. -/
def Fate (S S' : Snap n D k) (N : ℕ) (i : Fin k) : Prop :=
  (S'.role i = .neu ∧ S'.pos i = S.pos i ∧ (S.role i = .stl ∨ S.role i = .neu)) ∨
    ∃ w, S.Same w i ∧ S.role w = .stl ∧ (S.reg w).rec0.root = true ∧
      (Fro S S' N w ∨ ∃ d rc τ ld, Act S S' N w d rc τ ld)

section Assemble

variable {S' : Snap n D k} {N : ℕ} (hF : S.Forest) (hG : S'.G = S.G)
  (hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free) (hA : ∀ i, Fate S S' N i)

theorem hop_G (hG : S'.G = S.G) (v : Fin n) (p : ℕ) : S'.hop v p = S.hop v p := by
  obtain ⟨G', p', r'⟩ := S'
  subst hG; rfl

theorem roles_of (hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free) {w i : Fin k}
    (hw : S.role w = .stl) (hi : S.Same w i) : S.role i = .stl ∨ S.role i = .free := by
  rcases hN i with h | h | h
  · have := same_neu hi (Or.inr h); subst this; exact Or.inl hw
  · exact Or.inl h
  · exact Or.inr h

theorem Act.free_role {w ld : Fin k} {τ : Kids (Fin k)} (h : Act S S' N w d rc τ ld) {i : Fin k}
    (hi : S.Same w i) (hr : S.role i = .free) : S'.role i = .lead ∨ S'.role i = .free := by
  rw [(h.free i hi hr).2.1]; split
  exacts [Or.inl rfl, Or.inr rfl]

/-- The new parent of a node of an active component, and its child list. -/
theorem Act.parent {w ld : Fin k} {τ : Kids (Fin k)} (h : Act S S' N w d rc τ ld) {i : Fin k}
    (hi : S.Same w i) (hs : S.role i = .stl) (hiw : i ≠ w) :
    ∃ y q, S.Same w y ∧ S.role y = .stl ∧ (rc i).par2 = some q ∧ S.hop (S.pos i) q = some (S.pos y) ∧
      ∃ a, Rep2 S d rc y (rc y).kid2 a ∧ i ∈ tops a := by
  have h1 := ((h.all i).1 ⟨hi, hs⟩).resolve_left hiw
  obtain ⟨y, hy, hys, a, ha, hia⟩ : ∃ y, S.Same w y ∧ S.role y = .stl ∧
      ∃ a, Rep2 S d rc y (rc y).kid2 a ∧ i ∈ tops a := by
    rcases h.rep.parent τ w _ i h1 with h2 | ⟨y, hy, a, ha, h2⟩
    · obtain ⟨h3, h4⟩ := (h.all w).2 (Or.inl rfl)
      exact ⟨w, h3, h4, τ, h.rep, h2⟩
    · obtain ⟨h3, h4⟩ := (h.all y).2 (Or.inr hy)
      exact ⟨y, h3, h4, a, ha, h2⟩
  obtain ⟨-, -, p, h5, h6⟩ := ha.top a y _ i hia
  exact ⟨y, _, hy, hys, h6, (hop_rev h5).1, a, ha, hia⟩

section

include hN hA

theorem stl' {i : Fin k} (h : S'.role i = .stl) : S.role i = .stl ∧ S'.pos i = S.pos i := by
  rcases hA i with h1 | ⟨w, hi, hw, -, h1 | ⟨d, rc, τ, ld, h1⟩⟩
  · rw [h1.1] at h; cases h
  · obtain ⟨h2, h3, -⟩ := h1.rob i hi; rw [h3] at h; exact ⟨h, h2⟩
  · rcases roles_of hN hw hi with h2 | h2
    · exact ⟨h2, (h1.stl i hi h2).1⟩
    · rcases h1.free_role hi h2 with h3 | h3 <;> rw [h3] at h <;> cases h

include hF hG

/-- Robots that are joined after phase U were in the same component before. -/
theorem joined_same {i j : Fin k} (h : S'.Joined i j) : S.Same i j := by
  have uniq : ∀ {a b : Fin k}, S.role a = .stl → S.role b = .stl → S.pos a = S.pos b → a = b :=
    fun h1 h2 h3 => stl_inj hF h1 h2 h3
  rcases h with ⟨b, h1, h2, p, h3, h4⟩ | ⟨h1, h2, h3⟩
  · obtain ⟨i1, i2⟩ := stl' hN hA h1
    obtain ⟨j1, j2⟩ := stl' hN hA h2
    rw [hop_G hG, i2, j2] at h4
    rcases hA i with h5 | ⟨w, hi, hw, -, h5 | ⟨d, rc, τ, ld, h5⟩⟩
    · rw [h5.1] at h1; cases h1
    · refine .rel _ _ (Or.inl ⟨b, i1, j1, p, ?_, h4⟩)
      obtain ⟨g1, g2, -⟩ := h5.stl i hi i1
      cases b
      · exact g2.symm.trans h3
      · exact g1.symm.trans h3
    · have g := (h5.stl i hi i1).2.2.2.2
      cases b
      · simp [upPort, g, cm] at h3
      · have h6 : (rc i).par2 = some p := by simpa [upPort, g, cm] using h3
        by_cases h7 : i = w
        · rw [h7, h5.top] at h6; cases h6
        · obtain ⟨y, q, y1, y2, y3, y4, -⟩ := h5.parent hi i1 h7
          rw [y3] at h6; cases h6
          rw [y4] at h4
          rw [uniq j1 y2 (Option.some.inj h4).symm]
          exact hi.symm.trans y1
  · obtain ⟨j1, j2⟩ := stl' hN hA h2
    rcases hA i with h5 | ⟨w, hi, hw, -, h5 | ⟨d, rc, τ, ld, h5⟩⟩
    · rw [h5.1] at h1; rcases h1 with h1 | h1 <;> cases h1
    · obtain ⟨g1, g2, -⟩ := h5.rob i hi
      rw [g2] at h1; rw [g1, j2] at h3
      exact .rel _ _ (Or.inr ⟨h1, j1, h3⟩)
    · rcases roles_of hN hw hi with h6 | h6
      · rw [(h5.stl i hi h6).2.1] at h1; rcases h1 with h1 | h1 <;> cases h1
      · rw [(h5.free i hi h6).1, j2] at h3
        rw [uniq j1 hw h3.symm]; exact hi.symm

theorem same_sub {i j : Fin k} (h : S'.Same i j) : S.Same i j := by
  induction h with
  | rel a b h => exact joined_same hF hG hN hA h
  | refl a => exact Snap.Same.refl a
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

omit hF hN hA in
/-- A frozen component stays connected. -/
theorem fro_sup {w : Fin k} (h : Fro S S' N w) {i j : Fin k} (hj : S.Same i j) :
    S.Same w i → S'.Same i j := by
  induction hj with
  | rel a b hab =>
    intro ha
    have hb : S.Same w b := ha.trans (.rel _ _ hab)
    obtain ⟨a1, a2, -⟩ := h.rob a ha
    obtain ⟨b1, b2, -⟩ := h.rob b hb
    rcases hab with ⟨x, h1, h2, p, h3, h4⟩ | ⟨h1, h2, h3⟩
    · refine .rel _ _ (Or.inl ⟨x, a2.trans h1, b2.trans h2, p, ?_, ?_⟩)
      · obtain ⟨g1, g2, -⟩ := h.stl a ha h1
        cases x
        · exact g2.trans h3
        · exact g1.trans h3
      · rw [hop_G hG, a1, b1]; exact h4
    · exact .rel _ _ (Or.inr ⟨by rw [a2]; exact h1, b2.trans h2, by rw [a1, b1]; exact h3⟩)
  | refl a => exact fun _ => Snap.Same.refl a
  | symm a b hab ih => exact fun hb => (ih (hb.trans (Snap.Same.symm hab))).symm
  | trans a b c hab _ ih1 ih2 => exact fun ha => (ih1 ha).trans (ih2 (ha.trans hab))

omit hF hN hA in
theorem act_reach {w ld : Fin k} {τ₀ : Kids (Fin k)} (h : Act S S' N w d rc τ₀ ld) (τ : Kids (Fin k)) :
    ∀ v o, Rep2 S d rc v o τ → S.Same w v → S.role v = .stl → ∀ x ∈ τ.sites, S'.Same v x := by
  induction τ with
  | nil => intro v o _ _ _ x hx; cases hx
  | node c a b iha ihb =>
    rintro v o ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ hv hvs x hx
    have hc := hv.trans h3
    have hcv : S'.Same v c := by
      obtain ⟨g1, g2, -, -, g5⟩ := h.stl c hc h4
      obtain ⟨e1, e2, -⟩ := h.stl v hv hvs
      refine Snap.Same.symm (.rel _ _ (Or.inl ⟨true, g2, e2, revN (S.G.rev (S.pos v)) p, ?_, ?_⟩))
      · simp [upPort, g5, cm, h6]
      · rw [hop_G hG, g1, e1]; exact (hop_rev h2).1
    simp only [Kids.sites, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · exact hcv
    · exact hcv.trans (iha c _ h7 hc h4 x hx)
    · exact ihb v _ h8 hv hvs x hx

omit hF hA in
theorem act_sup {w ld : Fin k} {τ : Kids (Fin k)} (hw : S.role w = .stl)
    (h : Act S S' N w d rc τ ld) {i : Fin k} (hi : S.Same w i) : S'.Same w i := by
  rcases roles_of hN hw hi with h1 | h1
  · rcases (h.all i).1 ⟨hi, h1⟩ with rfl | h2
    · exact Snap.Same.refl _
    · exact act_reach hG h τ w _ h.rep (Snap.Same.refl w) hw i h2
  · obtain ⟨g1, g2, -⟩ := h.stl w (Snap.Same.refl w) hw
    refine Snap.Same.symm (.rel _ _ (Or.inr ⟨(h.free_role hi h1).symm, g2, ?_⟩))
    rw [(h.free i hi h1).1, g1]

theorem same_iff {i j : Fin k} (hi : S'.role i ≠ .neu) : S'.Same i j ↔ S.Same i j := by
  refine ⟨same_sub hF hG hN hA, fun hj => ?_⟩
  rcases hA i with h | ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩
  · exact absurd h.1 hi
  · exact fro_sup hG h hj hwi
  · exact (act_sup hG hN hw h hwi).symm.trans (act_sup hG hN hw h (hwi.trans hj))

theorem team_eq {i : Fin k} (hi : S'.role i ≠ .neu) : S'.team i = S.team i := by
  ext j; rw [S'.mem_team, S.mem_team, same_iff hF hG hN hA hi]

omit hF hG in
theorem role_stl_iff {i j : Fin k} (hi : S'.role i ≠ .neu) (hj : S.Same i j) :
    S'.role j = .stl ↔ S.role j = .stl := by
  refine ⟨fun h => (stl' hN hA h).1, fun h => ?_⟩
  rcases hA i with h1 | ⟨w, hwi, hw, -, h1 | ⟨d, rc, τ, ld, h1⟩⟩
  · exact absurd h1.1 hi
  · rw [(h1.rob j (hwi.trans hj)).2.1]; exact h
  · exact (h1.stl j (hwi.trans hj) h).2.1

theorem settled_eq {i : Fin k} (hi : S'.role i ≠ .neu) : S'.settled i = S.settled i := by
  ext j
  simp only [Snap.settled, Finset.mem_filter, S'.mem_team, S.mem_team, same_iff hF hG hN hA hi]
  exact and_congr_right fun h => role_stl_iff hN hA hi h

end

end Assemble

end Final

section Final2

variable {S S' : Snap n D k} {N : ℕ} (hF : S.Forest) (hG : S'.G = S.G)
  (hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free) (hA : ∀ i, Fate S S' N i)

/-- A child list of the old tree, read in the new snapshot. -/
theorem chained_fro (hG : S'.G = S.G) (l : List (Fin k × Bool)) : ∀ o,
    (∀ x ∈ l, S'.pos x.1 = S.pos x.1 ∧ upPort (S'.reg x.1) x.2 = upPort (S.reg x.1) x.2 ∧
      nextPort (S'.reg x.1) x.2 = nextPort (S.reg x.1) x.2) → S.Chained o l → S'.Chained o l := by
  induction l with
  | nil => intro o _ h; exact h
  | cons x l ih =>
    rintro o h ⟨h1, h2⟩
    obtain ⟨g1, g2, g3⟩ := h x List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [g1, g2, hG]; exact h1
    · rw [g3]; exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy)) h2

/-- The child list of the new tree. -/
theorem chained_act (hG : S'.G = S.G) {w ld : Fin k} {d : Fin k → ℕ} {rc : Fin k → NodeRec}
    {τ₀ : Kids (Fin k)} (h : Act S S' N w d rc τ₀ ld) (τ : Kids (Fin k)) : ∀ v o,
    Rep2 S d rc v o τ → S.Same w v → S'.Chained o ((tops τ).map fun x => (x, true)) := by
  induction τ with
  | nil => intro v o h _; exact h
  | node c a b iha ihb =>
    rintro v o ⟨p, h1, ⟨h2, h3, h4, h5⟩, h6, h7, h8⟩ hv
    obtain ⟨g1, -, -, -, g5⟩ := h.stl c (hv.trans h3) h4
    refine ⟨?_, ?_⟩
    · change o = Option.map (revN (S'.G.rev (S'.pos c))) (upPort (S'.reg c) true)
      have h9 : upPort (S'.reg c) true = some (revN (S.G.rev (S.pos v)) p) := by
        simp [upPort, g5, cm, h6]
      rw [h9, hG, g1, h1, Option.map_some, (hop_rev h2).2]
    · change S'.Chained (nextPort (S'.reg c) true) _
      rw [show nextPort (S'.reg c) true = (rc c).sib2 by simp [nextPort, g5, cm]]
      exact ihb v _ h8 hv

include hF hG hN hA

/-- **The pointer invariant after phase U.** -/
theorem forest' : S'.Forest := by
  have uniq : ∀ {a b : Fin k}, S.role a = .stl → S.role b = .stl → S.pos a = S.pos b → a = b :=
    fun h1 h2 h3 => stl_inj hF h1 h2 h3
  have old : ∀ i, S'.role i = .stl ∨ S'.role i = .neu →
      (S.role i = .stl ∨ S.role i = .neu) ∧ S'.pos i = S.pos i := by
    rintro i (h | h)
    · obtain ⟨h1, h2⟩ := stl' hN hA h; exact ⟨Or.inl h1, h2⟩
    · rcases hA i with h1 | ⟨w, hi, hw, -, h1 | ⟨d, rc, τ, ld, h1⟩⟩
      · exact ⟨h1.2.2, h1.2.1⟩
      · obtain ⟨h2, h3, -⟩ := h1.rob i hi; exact ⟨Or.inr (h3 ▸ h), h2⟩
      · rcases roles_of hN hw hi with h2 | h2
        · rw [(h1.stl i hi h2).2.1] at h; cases h
        · rcases h1.free_role hi h2 with h3 | h3 <;> rw [h3] at h <;> cases h
  -- a pointer after phase U, from a frozen node
  have froP : ∀ {w x j : Fin k} {b : Bool}, Fro S S' N w → S.Same w x →
      (S'.Points x b j ↔ S.Points x b j) := by
    intro w x j b h hx
    obtain ⟨x1, x2, -⟩ := h.rob x hx
    constructor
    · rintro ⟨h1, h2, p, h3, h4⟩
      obtain ⟨g1, g2, -⟩ := h.stl x hx (x2 ▸ h1)
      obtain ⟨j1, j2⟩ := stl' hN hA h2
      refine ⟨x2 ▸ h1, j1, p, ?_, ?_⟩
      · cases b
        · exact g2.symm.trans h3
        · exact g1.symm.trans h3
      · rw [hop_G hG, x1, j2] at h4; exact h4
    · intro hP
      obtain ⟨h1, h2, p, h3, h4⟩ := hP
      have hj : S.Same w j := hx.trans (.rel _ _ (Or.inl ⟨b, h1, h2, p, h3, h4⟩))
      obtain ⟨g1, g2, -⟩ := h.stl x hx h1
      obtain ⟨j1, j2, -⟩ := h.rob j hj
      refine ⟨x2.trans h1, j2.trans h2, p, ?_, ?_⟩
      · cases b
        · exact g2.trans h3
        · exact g1.trans h3
      · rw [hop_G hG, x1, j1]; exact h4
  -- the component of a labelled robot
  have fate : ∀ i, S'.role i ≠ .neu → ∃ w, S.Same w i ∧ S.role w = .stl ∧
      (S.reg w).rec0.root = true ∧ (Fro S S' N w ∨ ∃ d rc τ ld, Act S S' N w d rc τ ld) :=
    fun i hi => (hA i).resolve_left fun h => hi h.1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij hi hj h
    obtain ⟨i1, i2⟩ := old i hi
    obtain ⟨j1, j2⟩ := old j hj
    exact hF.apart i j hij i1 j1 (by rw [← i2, ← j2]; exact h)
  · intro i hi
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i (by
      rcases hi with h | h <;> rw [h] <;> decide)
    · obtain ⟨g1, g2, -⟩ := h.rob i hwi
      rw [g2] at hi
      obtain ⟨j, j1, j2⟩ := hF.home i hi
      obtain ⟨e1, e2, -⟩ := h.rob j (hwi.trans (.rel _ _ (Or.inr ⟨hi, j1, j2⟩)))
      exact ⟨j, e2.trans j1, by rw [g1, e1]; exact j2⟩
    · obtain ⟨g1, g2, -⟩ := h.stl w (Snap.Same.refl w) hw
      rcases roles_of hN hw hwi with h1 | h1
      · rw [(h.stl i hwi h1).2.1] at hi; rcases hi with hi | hi <;> cases hi
      · exact ⟨w, g2, by rw [(h.free i hwi h1).1, g1]⟩
  · intro i b hi hb
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i (by rw [hi]; decide)
    · have hs := (stl' hN hA hi).1
      obtain ⟨g1, g2, -⟩ := h.stl i hwi hs
      obtain ⟨j, hj⟩ := hF.ups i b hs (by
        cases b
        · exact fun h' => hb (g2.trans h')
        · exact fun h' => hb (g1.trans h'))
      exact ⟨j, (froP h hwi).2 hj⟩
    · have hs := (stl' hN hA hi).1
      obtain ⟨g1, g2, -, -, g⟩ := h.stl i hwi hs
      cases b
      · exact absurd (by simp [upPort, g, cm]) hb
      · have hiw : i ≠ w := by
          rintro rfl; exact hb (by simp [upPort, g, cm, h.top])
        obtain ⟨y, q, y1, y2, y3, y4, -⟩ := h.parent hwi hs hiw
        obtain ⟨e1, e2, -⟩ := h.stl y y1 y2
        exact ⟨y, g2, e2, q, by simp [upPort, g, cm, y3], by rw [hop_G hG, g1, e1]; exact y4⟩
  · intro j hj
    have hs := (stl' hN hA hj).1
    obtain ⟨w, hwj, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate j (by rw [hj]; decide)
    · obtain ⟨l, l1, l2, l3⟩ := hF.kids j hs
      have hl : ∀ x ∈ l, S.Same w x.1 ∧ S.role x.1 = .stl := fun x hx =>
        ⟨hwj.trans (Snap.Same.symm (.rel _ _ (Or.inl ⟨x.2, (l2 x).1 hx⟩))), ((l2 x).1 hx).1⟩
      refine ⟨l, l1, fun x => ⟨fun hx => (froP h (hl x hx).1).2 ((l2 x).1 hx), fun hx => ?_⟩, ?_⟩
      · refine (l2 x).2 ((froP h ?_).1 hx)
        exact hwj.trans (joined_same hF hG hN hA (Or.inl ⟨x.2, hx⟩)).symm
      · rw [(h.stl j hwj hs).2.2.1]
        refine chained_fro hG l _ (fun x hx => ?_) l3
        obtain ⟨x1, x2⟩ := hl x hx
        obtain ⟨g1, g2, -, g4, g5, -⟩ := h.stl x.1 x1 x2
        refine ⟨(h.rob _ x1).1, ?_, ?_⟩
        · cases x.2
          exacts [g2, g1]
        · cases x.2
          exacts [g5, g4]
    · obtain ⟨a, ha, hnd⟩ : ∃ a, Rep2 S d rc j (rc j).kid2 a ∧ a.sites.Nodup := by
        rcases (h.all j).1 ⟨hwj, hs⟩ with rfl | h1
        · exact ⟨τ, h.rep, h.nodup⟩
        · obtain ⟨a, h2, h3⟩ := h.rep.sub τ w _ j h1
          exact ⟨a, h2, h.nodup.sublist h3⟩
      obtain ⟨g1, -, -, -, g⟩ := h.stl j hwj hs
      refine ⟨(tops a).map fun x => (x, true), ?_, ?_, ?_⟩
      · exact (hnd.sublist (tops_sub a)).map fun x y hxy => congrArg Prod.fst hxy
      · rintro ⟨x, b⟩
        simp only [List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨y, hy, rfl, rfl⟩
          obtain ⟨h2, h3, p, h4, h5⟩ := ha.top a j _ y hy
          obtain ⟨e1, e2, -, -, e⟩ := h.stl y (hwj.trans h2) h3
          exact ⟨e2, hj, _, by simp only [upPort, e, cm]; exact h5, by
            rw [hop_G hG, e1, g1]; exact (hop_rev h4).1⟩
        · intro hP
          have hx : S.Same w x := hwj.trans (joined_same hF hG hN hA (Or.inl ⟨b, hP⟩)).symm
          obtain ⟨h1, h2, p, h3, h4⟩ := hP
          obtain ⟨x1, x2⟩ := stl' hN hA h1
          obtain ⟨-, -, -, -, e⟩ := h.stl x hx x1
          rw [hop_G hG, x2, g1] at h4
          cases b
          · simp [upPort, e, cm] at h3
          · have h6 : (rc x).par2 = some p := by simpa [upPort, e, cm] using h3
            have hxw : x ≠ w := by rintro rfl; rw [h.top] at h6; cases h6
            obtain ⟨y, q, y1, y2, y3, y4, a', ha', hxa⟩ := h.parent hx x1 hxw
            rw [y3] at h6; cases h6
            rw [y4] at h4
            obtain rfl := uniq y2 hs (Option.some.inj h4)
            exact ⟨x, by rw [ha.unique hF a _ _ a' ha']; exact hxa, rfl, rfl⟩
      · rw [show (S'.reg j).rec0.kid = (rc j).kid2 by rw [g]; rfl]
        exact chained_act hG h a j _ ha hwj
  · intro i hi
    rw [settled_eq hF hG hN hA hi]
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i hi
    · rw [← hF.tree i (by rw [← (h.rob i hwi).2.1]; exact hi)]
      congr 2
      ext x
      simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and,
        same_iff hF hG hN hA hi]
      refine and_congr_right fun hx => ?_
      rw [(h.rob x.1 (hwi.trans hx)).2.1]
      refine and_congr_right fun hs => ?_
      obtain ⟨g1, g2, -⟩ := h.stl x.1 (hwi.trans hx) hs
      cases x.2
      · simp [upPort, g2]
      · simp [upPort, g1]
    · classical
      have h1 : S'.edges i = τ.sites.toFinset.map ⟨fun x => (x, true), fun x y h => congrArg Prod.fst h⟩ := by
        ext ⟨x, b⟩
        simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and,
          same_iff hF hG hN hA hi, Finset.mem_map, List.mem_toFinset]
        constructor
        · rintro ⟨h2, h3, h4⟩
          have hx := hwi.trans h2
          have hs := (stl' hN hA h3).1
          obtain ⟨-, -, -, -, e⟩ := h.stl x hx hs
          cases b
          · exact absurd (by simp [upPort, e, cm]) h4
          · refine ⟨x, ((h.all x).1 ⟨hx, hs⟩).resolve_left ?_, rfl⟩
            rintro rfl; exact h4 (by simp [upPort, e, cm, h.top])
        · intro hyp
          obtain ⟨y, hy, hyx⟩ := hyp
          have hy1 : y = x := congrArg Prod.fst hyx
          have hy2 : true = b := congrArg Prod.snd hyx
          subst hy1 hy2
          obtain ⟨h2, h3⟩ := (h.all y).2 (Or.inr hy)
          obtain ⟨-, e2, -, -, e⟩ := h.stl y h2 h3
          obtain ⟨z, q, -, -, h5, -⟩ := h.parent h2 h3 (by rintro rfl; exact h.notMem hy)
          exact ⟨hwi.symm.trans h2, e2, by simp [upPort, e, cm, h5]⟩
      have h2 : S.settled i = insert w τ.sites.toFinset := by
        ext x
        simp only [Snap.settled, Finset.mem_filter, S.mem_team, Finset.mem_insert, List.mem_toFinset]
        rw [← h.all x]
        exact and_congr_left fun _ => ⟨fun h => hwi.trans h, fun h => hwi.symm.trans h⟩
      rw [h1, h2, Finset.card_map, Finset.card_insert_of_notMem (by simpa using h.notMem)]
  · intro i hi
    obtain ⟨w, hwi, hw, hwr, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i hi
    · obtain ⟨r, ⟨r1, r2, r3⟩, r4⟩ := hF.root i (by rw [← (h.rob i hwi).2.1]; exact hi)
      refine ⟨r, ⟨(same_iff hF hG hN hA hi).2 r1, (h.rob r (hwi.trans r1)).2.1.trans r2,
        (h.stl r (hwi.trans r1) r2).2.2.2.2.2.1.trans r3⟩, ?_⟩
      rintro y ⟨y1, y2, y3⟩
      have y4 := (same_iff hF hG hN hA hi).1 y1
      have y5 := (stl' hN hA y2).1
      exact r4 y ⟨y4, y5, (h.stl y (hwi.trans y4) y5).2.2.2.2.2.1.symm.trans y3⟩
    · obtain ⟨-, e2, -, -, e⟩ := h.stl w (Snap.Same.refl w) hw
      refine ⟨w, ⟨(same_iff hF hG hN hA hi).2 hwi.symm, e2, by simp [e, cm]⟩, ?_⟩
      rintro y ⟨y1, y2, y3⟩
      have y4 := hwi.trans ((same_iff hF hG hN hA hi).1 y1)
      have y5 := (stl' hN hA y2).1
      obtain ⟨-, -, -, -, e'⟩ := h.stl y y4 y5
      simpa [e', cm] using y3
  · intro i hi
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i hi
    · obtain ⟨-, g2, -, g4⟩ := h.rob i hwi
      obtain ⟨j, j1, j2⟩ := hF.label i (by rw [← g2]; exact hi)
      exact ⟨j, (same_iff hF hG hN hA hi).2 j1, by
        rw [(h.rob j (hwi.trans j1)).2.2.1, g4]; exact j2⟩
    · obtain ⟨j, j1, j2⟩ := hF.label w (by rw [hw]; decide)
      refine ⟨j, (same_iff hF hG hN hA hi).2 (hwi.symm.trans j1), ?_⟩
      have h1 : (S'.reg j).id = (S.reg j).id := by
        rcases roles_of hN hw j1 with h2 | h2
        exacts [(h.stl j j1 h2).2.2.1, (h.free j j1 h2).2.2.1]
      have h3 : (S'.reg i).lab = (S.reg w).lab := by
        rcases roles_of hN hw hwi with h2 | h2
        exacts [(h.stl i hwi h2).2.2.2.1, (h.free i hwi h2).2.2.2.1]
      rw [h1, h3]; exact j2
  · intro i hi hr
    have hs := (stl' hN hA hi).1
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i (by rw [hi]; decide)
    · obtain ⟨g1, g2, -, -, -, g6, -⟩ := h.stl i hwi hs
      obtain ⟨h1, h2⟩ := hF.top i hs (g6.symm.trans hr)
      exact ⟨g1.trans h1, g2.trans h2⟩
    · have e := (h.stl i hwi hs).2.2.2.2
      have hiw : i = w := by simpa [e, cm] using hr
      subst hiw
      rw [e]; exact ⟨h.top, rfl⟩

/-- **After phase U**, from the fates of the robots. -/
theorem unified_of_fate (hR : ∀ i, PhaseReg N (G0 N) (S'.reg i))
    (hd : ∀ i, S.role i = .stl → (S.reg i).rec0.door = none) : Unified S S' N := by
  have fate : ∀ i, S'.role i ≠ .neu → ∃ w, S.Same w i ∧ S.role w = .stl ∧
      (S.reg w).rec0.root = true ∧ (Fro S S' N w ∨ ∃ d rc τ ld, Act S S' N w d rc τ ld) :=
    fun i hi => (hA i).resolve_left fun h => hi h.1
  have team_w : ∀ {w i : Fin k}, S.Same w i → S.team w = S.team i := fun {w i} h => by
    ext j; rw [S.mem_team, S.mem_team]; exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have leadA : ∀ i, S'.role i = .lead → ∃ w d rc τ, S.Same w i ∧ S.role w = .stl ∧
      Act S S' N w d rc τ i := by
    intro i hi
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i (by rw [hi]; decide)
    · rw [(h.rob i hwi).2.1] at hi
      rcases hN i with h1 | h1 | h1 <;> rw [h1] at hi <;> cases hi
    · rcases roles_of hN hw hwi with h1 | h1
      · rw [(h.stl i hwi h1).2.1] at hi; cases hi
      · rw [(h.free i hwi h1).2.1] at hi
        split at hi
        · rename_i h2; subst h2; exact ⟨w, d, rc, τ, hwi, hw, h⟩
        · cases hi
  refine ⟨forest' hF hG hN hA, hR, fun i j hi => same_iff hF hG hN hA hi, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨w, d, rc, τ, -, -, h⟩ := leadA i hi
    exact h.freeLd
  · intro i hi
    obtain ⟨w, hwi, hw, hwr, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i hi
    · left
      refine ⟨by rw [team_eq hF hG hN hA hi, ← team_w hwi]; exact h.big, fun j hj hjl => ?_⟩
      have h1 := (same_iff hF hG hN hA hi).1 hj
      rw [(h.rob j (hwi.trans h1)).2.1] at hjl
      rcases hN j with h2 | h2 | h2 <;> rw [h2] at hjl <;> cases hjl
    · right
      have hld : S'.role ld = .lead := by rw [(h.free ld h.memLd h.freeLd).2.1]; simp
      have hldn : S'.role ld ≠ .neu := by rw [hld]; decide
      have hsame : ∀ {j}, S'.Same ld j → S.Same w j := fun hj =>
        h.memLd.trans ((same_iff hF hG hN hA hldn).1 hj)
      have hlab : ∀ {j}, S.Same w j → (S'.reg j).lab = (S.reg w).lab := fun {j} hj => by
        rcases roles_of hN hw hj with h2 | h2
        exacts [(h.stl j hj h2).2.2.2.1, (h.free j hj h2).2.2.2.1]
      obtain ⟨w1, w2, -, -, w5⟩ := h.stl w (Snap.Same.refl w) hw
      refine ⟨ld, (same_iff hF hG hN hA hi).2 (hwi.symm.trans h.memLd), hld, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj hjl
        have h1 := hsame hj
        rcases roles_of hN hw h1 with h2 | h2
        · rw [(h.stl j h1 h2).2.1] at hjl; cases hjl
        · rw [(h.free j h1 h2).2.1] at hjl
          by_contra h3; rw [ite_eq_right h3] at hjl; cases hjl
      · intro j hj; rw [hlab (hsame hj), hlab h.memLd]
      · intro j hj
        rcases roles_of hN hw (hsame hj) with h2 | h2
        · rw [(h.stl j (hsame hj) h2).2.2.2.2]; rfl
        · rw [(h.free j (hsame hj) h2).2.2.2.2]
      · refine ⟨w, (same_iff hF hG hN hA hldn).2 h.memLd.symm, w2, by simp [w5, cm], ?_⟩
        intro j hj hjs
        rcases roles_of hN hw (hsame hj) with h2 | h2
        · exact absurd (h.stl j (hsame hj) h2).2.1 hjs
        · rw [(h.free j (hsame hj) h2).1, w1]
      · rw [team_eq hF hG hN hA hldn, ← team_w h.memLd]; exact h.small
  · intro i hi
    obtain ⟨w, d, rc, τ, hwi, hw, h⟩ := leadA i hi
    have hin : S'.role i ≠ .neu := by rw [hi]; decide
    rw [team_eq hF hG hN hA hin, settled_eq hF hG hN hA hin]
    have h1 : S.settled w = S.settled i := by unfold Snap.settled; rw [team_w hwi]
    rw [← team_w hwi, ← h1]; exact h.count
  · intro i hi
    have hs := (stl' hN hA hi).1
    obtain ⟨w, hwi, hw, -, h | ⟨d, rc, τ, ld, h⟩⟩ := fate i (by rw [hi]; decide)
    · exact (h.stl i hwi hs).2.2.2.2.2.2.trans (hd i hs)
    · rw [(h.stl i hwi hs).2.2.2.2]; rfl

end Final2

/-! ## Phase U of the whole run -/

section Main

/-- **Phase U, robot by robot**: how each robot looks at the end of a run of the rule from a snapshot with
`StageInv`. -/
theorem phaseU_fate {S : Snap n D k} {N : ℕ} (hI : StageInv S N)
    (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j) {pos : ℕ → Fin k → Fin n}
    {reg : ℕ → Fin k → Reg} (hR : CRun S.G (fun _ => True) pos reg)
    (h0 : pos 0 = S.pos ∧ reg 0 = S.reg) :
    ∀ i, Fate S ⟨S.G, pos (G0 N), reg (G0 N)⟩ N i ∧ PhaseReg N (G0 N) (reg (G0 N) i) := by
  have hF := hI.forest
  have hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free := fun i =>
    stageReg_role (hI.regs i)
  have hroot : ∀ i, S.role i ≠ .neu → ∃ w, S.Same w i ∧ S.role w = .stl ∧
      (S.reg w).rec0.root = true := fun i hi => by
    obtain ⟨w, ⟨h1, h2, h3⟩, -⟩ := hF.root i hi; exact ⟨w, h1.symm, h2, h3⟩
  obtain ⟨p, r, hr, p0, r0, heq⟩ := separate hF hR h0 (T := G0 N) fun p r hr p0 r0 u hu i => by
    by_cases hi : S.role i = .neu
    · exact ⟨i, Snap.Same.refl i, Or.inr hi, (neutral_stays hI.regs hr p0 r0 hi u).1⟩
    · obtain ⟨w, h1, h2, h3⟩ := hroot i hi
      obtain ⟨h, h4, h5, h6⟩ := (root_outcome hF hI.regs hid hr p0 r0 h2 h3).1 u (Nat.zero_le _) hu i h1
      exact ⟨h, h1.symm.trans h4, Or.inl h5, h6⟩
  obtain ⟨e1, e2⟩ := heq _ le_rfl
  rw [e1, e2]
  have hd : ∀ i, S.role i = .stl → (S.reg i).rec0.door = none ∧ (S.reg i).rec0.minIn = none :=
    fun i hi => (stageReg_stl (hI.regs i) hi).2
  · intro i
    by_cases hi : S.role i = .neu
    · obtain ⟨h1, h2⟩ := neutral_stays hI.regs hr p0 r0 hi (G0 N)
      refine ⟨Or.inl ⟨by change (r (G0 N) i).role = _; rw [h2]; exact hi, h1, Or.inr hi⟩, ?_⟩
      rw [h2]
      have h3 : (S.reg i).role = .neu := hi
      rcases hI.regs i with h | ⟨lab, q, h, -⟩ | ⟨lab, h⟩
      · exact Or.inl h
      · rw [h] at h3; cases h3
      · rw [h] at h3; cases h3
    · obtain ⟨w, hwi, hw, hwr⟩ := hroot i hi
      rcases (root_outcome hF hI.regs hid hr p0 r0 hw hwr).2 with
        ⟨hbig, rc, hM, h⟩ | h | ⟨d, hsm, rc, τ, ld, h1, h2, h3, h4, h5, h5', h6, h7, h⟩
      · refine ⟨Or.inr ⟨w, hwi, hw, hwr, Or.inl ⟨hbig, fun j hj => ?_, fun j hj hs => ?_⟩⟩, ?_⟩
        · obtain ⟨g1, g2⟩ := h j hj
          rcases roles_of hN hw hj with hs | hs
          · rw [ite_eq_left hs] at g2
            refine ⟨g1, ?_, ?_, ?_⟩
            · change (r (G0 N) j).role = _; rw [g2, hs]; rfl
            · change (r (G0 N) j).id = _; rw [g2]; rfl
            · change (r (G0 N) j).lab = _; rw [g2]; rfl
          · rw [ite_eq_right (by rw [hs]; decide)] at g2
            refine ⟨g1, ?_, ?_, ?_⟩
            · change (r (G0 N) j).role = _; rw [g2, hs]; rfl
            · change (r (G0 N) j).id = _; rw [g2]; rfl
            · change (r (G0 N) j).lab = _; rw [g2]; rfl
        · have g2 := (h j hj).2
          rw [ite_eq_left hs] at g2
          have g3 : (r (G0 N) j).rec0 = rc j := by rw [g2]; rfl
          obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM j
          change (r (G0 N) j).rec0.par = _ ∧ (r (G0 N) j).rec0.link = _ ∧ (r (G0 N) j).rec0.kid = _ ∧
            (r (G0 N) j).rec0.sib = _ ∧ (r (G0 N) j).rec0.lsib = _ ∧ (r (G0 N) j).rec0.root = _ ∧
            (r (G0 N) j).rec0.door = _
          rw [g3]; exact ⟨m1, m4, m2, m3, m5, m8, m6⟩
        · have g2 := (h i hwi).2
          rcases roles_of hN hw hwi with hs | hs
          · rw [ite_eq_left hs] at g2
            rw [g2]
            obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM i
            exact Or.inr (Or.inl ⟨_, _, rfl, m7.trans (hd i hs).2⟩)
          · rw [ite_eq_right (by rw [hs]; decide)] at g2
            rw [g2]; exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · obtain ⟨g1, g2, g3⟩ := h i hwi
        refine ⟨Or.inl ⟨by change (r (G0 N) i).role = _; rw [g3]; rfl, g2, Or.inl g1⟩, ?_⟩
        rw [g3]; exact Or.inl rfl
      · refine ⟨Or.inr ⟨w, hwi, hw, hwr, Or.inr ⟨d, rc, τ, ld, hsm, h1, h2, h3, h4, h5, h5', h6, h7,
          fun j hj hs => ?_, fun j hj hs => ?_, ?_, ?_⟩⟩, ?_⟩
        · obtain ⟨g1, g2⟩ := (h j hj).1 hs
          refine ⟨g1, ?_, ?_, ?_, ?_⟩
          · change (r (G0 N) j).role = _; rw [g2]; rfl
          · change (r (G0 N) j).id = _; rw [g2]; rfl
          · change (r (G0 N) j).lab = _; rw [g2]; rfl
          · change (r (G0 N) j).rec0 = _; rw [g2]; rfl
        · obtain ⟨g1, g2⟩ := (h j hj).2 hs
          refine ⟨g1, ?_, ?_, ?_, ?_⟩
          · change (r (G0 N) j).role = _; rw [g2]; split <;> rfl
          · change (r (G0 N) j).id = _; rw [g2]; split <;> rfl
          · change (r (G0 N) j).lab = _; rw [g2]; split <;> rfl
          · change (r (G0 N) j).rec0 = _; rw [g2]; split <;> rfl
        · have g2 := ((h ld h6).2 h7).2
          rw [ite_eq_left rfl] at g2
          change (r (G0 N) ld).s = _ ∧ (r (G0 N) ld).t = _
          rw [g2]; exact ⟨rfl, rfl⟩
        · have g2 := ((h ld h6).2 h7).2
          rw [ite_eq_left rfl] at g2
          change (r (G0 N) ld).ev = _
          rw [g2]
          change (S.reg ld).ev = _
          rw [stageReg_free (hI.regs ld) h7]; rfl
        · rcases roles_of hN hw hwi with hs | hs
          · rw [((h i hwi).1 hs).2]
            exact Or.inr (Or.inl ⟨_, _, rfl, rfl⟩)
          · rw [((h i hwi).2 hs).2]
            split
            · exact Or.inr (Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))
            · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))

/-- **Phase U on snapshots**: a run of the rule from a snapshot with `StageInv`. -/
theorem phaseU {S : Snap n D k} {N : ℕ} (hI : StageInv S N)
    (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j) {pos : ℕ → Fin k → Fin n}
    {reg : ℕ → Fin k → Reg} (hR : CRun S.G (fun _ => True) pos reg)
    (h0 : pos 0 = S.pos ∧ reg 0 = S.reg) :
    Unified S ⟨S.G, pos (G0 N), reg (G0 N)⟩ N := by
  have hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free := fun i =>
    stageReg_role (hI.regs i)
  have key := phaseU_fate hI hid hR h0
  exact unified_of_fate hI.forest rfl hN (fun i => (key i).1) (fun i => (key i).2)
    fun i hi => (stageReg_stl (hI.regs i) hi).2.1

/-- **Obligation 2**, `UnifyOk` as it is stated: in every synchronous run phase U leads from `StageInv` at
the start of a stage to `Unified`. -/
theorem unifyOk : UnifyOk := by
  intro n D k R hs s hI
  refine phaseU hI (fun i j h => ?_) (crun_of_run R hs (start s)) ⟨rfl, rfl⟩
  have h1 : ∀ i, (view (R.lt (start s) i)).id = R.lab i := fun i => by
    rw [view_id, R.label_eq]; rfl
  exact R.hlab ((h1 i).symm.trans (Eq.trans h (h1 j)))

/-- **Phase U of the first stage**, without any hypothesis on the snapshot. -/
theorem unify_zero (R : Run n D k) (hs : Sync R) :
    Unified (snap R (start 0)) (snap R (slotT 0 0)) (2 ^ 0) :=
  unifyOk n D k R hs 0 (startOk n D k R hs)

end Main

/-! ## Without the clause on the roots phase U can fail -/

section Counter

/-- One edge. -/
def edge : PortGraph (Fin 2) 1 where
  degree _ := 1
  degree_le _ := le_rfl
  nbr v _ := 1 - v
  nbr_inj _ p q _ _ h := absurd (Subsingleton.elim p q) h
  rev _ p := p
  rev_valid _ p _ := p.2
  rev_spec v _ _ := by revert v; decide

/-- A tree with two settled robots whose root flag is at the *child*: robot `0` has the flag and a
parent pointer to robot `1`. -/
def lowRoot : Snap 2 1 2 where
  G := edge
  pos i := i
  reg i := if i = 0 then stlReg 0 0 1 0 { root := true, par := some 0 }
    else stlReg 1 0 1 0 { kid := some 0 }

theorem lowRoot_points (i : Fin 2) (b : Bool) (j : Fin 2) :
    lowRoot.Points i b j ↔ i = 0 ∧ b = true ∧ j = 1 := by
  constructor
  · rintro ⟨-, -, p, h1, h2⟩
    fin_cases i <;> cases b <;> simp [lowRoot, upPort, stlReg] at h1
    subst h1
    refine ⟨rfl, rfl, ?_⟩
    fin_cases j
    · exact absurd h2 (by decide)
    · rfl
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, 0, rfl, by decide⟩

theorem lowRoot_same (i j : Fin 2) : lowRoot.Same i j := by
  have h : lowRoot.Same 0 1 := .rel _ _ (Or.inl ⟨true, (lowRoot_points 0 true 1).2 ⟨rfl, rfl, rfl⟩⟩)
  fin_cases i <;> fin_cases j
  exacts [Snap.Same.refl _, h, h.symm, Snap.Same.refl _]

theorem lowRoot_role (i : Fin 2) : lowRoot.role i = .stl := by fin_cases i <;> rfl

/-- `lowRoot` satisfies every clause of `StageInv` but `Forest.top`. -/
theorem lowRoot_inv : lowRoot.ForestButTop ∧ (∀ i, StageReg 1 (lowRoot.reg i)) ∧
    ∀ i, lowRoot.role i = .free → 1 ≤ (lowRoot.team i).card := by
  refine ⟨⟨fun i j h _ _ => h, fun i h => ?_, fun i b _ h => ?_, fun j _ => ?_, fun i _ => ?_,
    fun i _ => ?_, fun i _ => ⟨0, lowRoot_same _ _, ?_⟩⟩, fun i => ?_, fun i h => ?_⟩
  · rw [lowRoot_role] at h; rcases h with h | h <;> cases h
  · refine ⟨1, (lowRoot_points i b 1).2 ?_⟩
    fin_cases i <;> cases b <;> simp_all [lowRoot, upPort, stlReg]
  · fin_cases j
    · exact ⟨[], List.nodup_nil, fun x => by simp [lowRoot_points], rfl⟩
    · refine ⟨[(0, true)], by simp, fun x => ?_, ?_⟩
      · rw [lowRoot_points]; obtain ⟨x, b⟩ := x; simp
      · exact ⟨by decide, rfl⟩
  · classical
    have h1 : lowRoot.edges i = {(0, true)} := by
      ext ⟨x, b⟩
      simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and, lowRoot_same, lowRoot_role]
      fin_cases x <;> cases b <;> simp [lowRoot, upPort, stlReg]
    have h2 : lowRoot.settled i = Finset.univ := by
      ext x; simp [Snap.settled, Snap.mem_team, lowRoot_same, lowRoot_role]
    rw [h1, h2]; rfl
  · refine ⟨0, ⟨lowRoot_same _ _, rfl, rfl⟩, ?_⟩
    rintro y ⟨-, -, h⟩
    fin_cases y
    · rfl
    · exact absurd h (by decide)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
  · rw [lowRoot_role] at h; cases h

theorem besides_nil {C : Fin k → Prop} {pos : Fin k → Fin n} {reg : Fin k → Reg} {i : Fin k}
    (h : ∀ j, C j → j ≠ i → pos j ≠ pos i) : besides C pos reg i = 0 := by
  classical
  refine Multiset.eq_zero_of_forall_notMem fun b hb => ?_
  obtain ⟨j, h1, h2, h3, -⟩ := (mem_besides (Multiset.coe_toList _) b).1 (Multiset.mem_toList.2 hb)
  exact h j h1 h2 h3

/-- `m` rounds of a robot that is alone on its node. -/
def alone : ℕ → Reg → Reg
  | 0, a => a
  | m + 1, a => alone m (core 1 (fun _ => 0) a []).1

/-- The robot does not move in these rounds. -/
def still : ℕ → Reg → Bool
  | 0, _ => true
  | m + 1, a => (core 1 (fun _ => 0) a []).2 == none && still m (core 1 (fun _ => 0) a []).1

theorem alone_succ (m : ℕ) : ∀ a, alone (m + 1) a = (core 1 (fun _ => 0) (alone m a) []).1 := by
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih => exact fun a => ih _

theorem still_of {m : ℕ} : ∀ {a : Reg}, still m a = true → ∀ t < m,
    (core 1 (fun _ => 0) (alone t a) []).2 = none := by
  induction m with
  | zero => intro a _ t ht; omega
  | succ m ih =>
    intro a h t ht
    simp only [still, Bool.and_eq_true, beq_iff_eq] at h
    cases t with
    | zero => exact h.1
    | succ t => exact ih h.2 t (by omega)

/-- **`StageInv` without the clause on the roots does not give `Unified`**: from `lowRoot`, whose flagged
root has a parent pointer and which satisfies the other clauses of `StageInv` (the first three conjuncts),
the rule makes robot `0` neutral and leaves robot `1` alone with its label.  What fails is the clause `same`
of `Unified`, so the failure does not come from the clause on the roots in `Unified` itself. -/
theorem unified_fails_without_rootTop : ∃ (pos : ℕ → Fin 2 → Fin 2) (reg : ℕ → Fin 2 → Reg),
    (lowRoot.ForestButTop ∧ (∀ i, StageReg 1 (lowRoot.reg i)) ∧
      ∀ i, lowRoot.role i = .free → 1 ≤ (lowRoot.team i).card) ∧
    ¬ lowRoot.RootTop ∧ pos 0 = lowRoot.pos ∧ reg 0 = lowRoot.reg ∧
    (∀ t < G0 1, ∀ i, ∃ L : List Reg, (L : Multiset Reg) = besides (fun _ => True) (pos t) (reg t) i ∧
      reg (t + 1) i =
        (core (edge.degree (pos t i)) (revN (edge.rev (pos t i))) (reg t i) L).1 ∧
      pos (t + 1) i =
        go edge (pos t i) (core (edge.degree (pos t i)) (revN (edge.rev (pos t i))) (reg t i) L).2) ∧
    ¬ ∀ i j, (⟨edge, pos (G0 1), reg (G0 1)⟩ : Snap 2 1 2).role i ≠ .neu →
      ((⟨edge, pos (G0 1), reg (G0 1)⟩ : Snap 2 1 2).Same i j ↔ lowRoot.Same i j) := by
  classical
  have hrev : ∀ v, revN (edge.rev v) = fun _ => 0 := by
    intro v; funext q; unfold revN; split
    · exact Nat.lt_one_iff.1 (edge.rev v _).2
    · rfl
  refine ⟨fun _ i => i, fun t i => alone t (lowRoot.reg i), lowRoot_inv, fun h => ?_, rfl, rfl,
    fun t ht i => ⟨[], ?_, ?_, ?_⟩, fun h => ?_⟩
  · exact absurd (h 0 rfl rfl).1 (by decide)
  · exact (besides_nil fun j _ hj h => hj h).symm
  · rw [hrev]; exact alone_succ t _
  · rw [hrev]
    have h1 : still (G0 1) (lowRoot.reg i) = true := by revert i; decide +kernel
    change i = go edge i (core 1 (fun _ => 0) (alone t (lowRoot.reg i)) []).2
    rw [still_of h1 t ht]; rfl
  · have h0 : (alone (G0 1) (lowRoot.reg 0)).role = .neu := by decide +kernel
    have h1 : (alone (G0 1) (lowRoot.reg 1)).role = .stl := by decide +kernel
    have h2 := (h 1 0 (by change (alone (G0 1) (lowRoot.reg 1)).role ≠ _; rw [h1]; decide)).2
      (lowRoot_same 1 0)
    exact absurd (same_neu h2 (Or.inr h0)) (by decide)

end Counter

end MobilityMatters.Survey.Dispersion.SyncLinearUnify
