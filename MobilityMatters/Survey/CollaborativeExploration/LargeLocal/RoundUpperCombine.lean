module

public import MobilityMatters.Survey.CollaborativeExploration.Models.LargeLocal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any

@[expose] public section

/-!
# Collaborative exploration, `large_local`: combining the DFS and the TEL programs (subtask of hub task 469)

The assembly of [Dereniowski2015Fast] Thm 3.4 (p.46) in the engine: from a program `u₁` exploring
every instance with any team within `F n` rounds (the DFS fallback) and a program `u₂` exploring every
instance with `depth · n^c' ≤ team` and `N₀ ≤ n` within `C₂ · depth + C₂` rounds (TEL), for some
`1 < c' < c`, one program and one constant `C` for the class `depth · n^c ≤ team`.  Intended
construction (a role split): at round 0 all agents are at the root and read each other's labels; the
agent of least label runs `u₁` alone, the others run `u₂`, each reading only the lights of its own
role (and the count of its own role at the node); the runs project to admitted runs of `u₁` on the
one-agent instance (team `1`, `Team.Any`) and of `u₂` on the instance without that agent (team
`k - 1`, which satisfies `n ≤ k - 1` and `depth · n^c' ≤ k - 1` when `depth · n^c ≤ k`, `k ≥ 2`, and
`n` is large); `C` covers `F n` for the finitely many small `n`.

## Source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Dereniowski2015Fast] proof of Thm 3.4, p.46: the stages run with a DFS fallback (here the fallback runs in parallel on one reserved agent) | `largeLocal_combine` | PROVED (from the hypotheses `h₁` (DFS, task 477) and `h₂` (TEL, task 478), as the stub states) |
| the role-split program | `combine` | definition |
| a run of the combined program projects to a run of the role's program | `projRun_follows`, `projRun_view`, `projRun_init`, `projRun_execOk`, `projRun_reg` | PROVED |
| the role is fixed by the labels at round 0 and read by every co-located agent | `roleOf_eq_cRole`, `cRole_eq` | PROVED |
| `depth · n^c ≤ k` gives `n ≤ k - 1` (`k ≥ 2`) and, for `n ≥ N`, `k ≥ 2` and `depth · n^c' ≤ k - 1` | `ar1`, `ar2`, `ar3`, `depth_pos` | PROVED |

## The algorithm actually formalised

`combine u₁ u₂` has `1 + d₁ + d₂` data values (`0` = undecided, the initial light; `1 … d₁` role 1;
`d₁ + 1 …` role 2), `s₁ + s₂` states, and a register (`usesReg = true`) holding the number
`regCode` of the component's register, so its register bits are exactly the component's.  In every
round an agent reads its role off its light (an undecided light, which only occurs at round 0 when
every agent is at the root and sees every other, is role 1 iff its label is the least label in
view), translates its view to the role (own light decoded, co-located lights filtered to the role
and decoded, `extra` = 1 + the number of co-located agents of the role, the rest unchanged), runs
the component's Compute and re-encodes the result.  The engine lemmas `combine`, `projRun_view`,
`projRun_follows`, `projRun_reg`, `roleOf_eq_cRole` read no Parts (they are about
`graphAgentSystem` and the FSync, fault-free runs) and serve any variant with these readings (e.g.
the sibling task 463, large_global); `projRun_init`, `projRun_execOk`, `proj_reg_mem` are stated
over `parts_large_local`.  The sub-instances (`subW`): the same graph; team `1`, labels below
`1 + (k + labelBound)` for the reserved agent (instance of `Team.Any`), team `k - 1`, `labelBound + 1`
for the others (instance of `parts_large_local`, `n ≤ k - 1`); start the root.  `C = max C₂
(sup_{m < N} F m)` with `N = max (max 2 N₀) N₁`, `N₁^(c - c') ≥ 2`.

Model notes: the engine gives no neighbour identifiers (engine finding GA-nbr-ids); the combinator
neither needs nor uses them, it only re-routes the views of the component programs.  The time is
`TeamExploresBy` (first round at which every node was visited), as in the variant.
-/
namespace MobilityMatters.Survey.CollaborativeExploration.LargeLocalRoundUpperCombine

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models

/-- The component of a role: `true` is role 1 (`u₁`), `false` role 2 (`u₂`). -/
abbrev comp (u₁ u₂ : GraphUniformProgram) (b : Bool) : GraphUniformProgram := cond b u₁ u₂

/-- The data offset of a role. -/
def dOff (u₁ : GraphUniformProgram) (b : Bool) : ℕ := cond b 1 (1 + u₁.dataStates)

/-- The state offset of a role. -/
def sOff (u₁ : GraphUniformProgram) (b : Bool) : ℕ := cond b 0 u₁.states

/-- The light of the combined program. -/
abbrev CMem (u₁ u₂ : GraphUniformProgram) (D : ℕ) : Type :=
  GraphAgentMem (1 + u₁.dataStates + u₂.dataStates) D ℕ

/-- For a data value `x` of the component `comp u₁ u₂ b` selected by the role `b`, adding the role's data offset `dOff u₁ b` stays strictly below the combined data bound `1 + u₁.dataStates + u₂.dataStates`: the offset is `1` for role `true` and `1 + u₁.dataStates` for role `false`, and `x` is below the corresponding component's `dataStates`. -/
theorem dOff_add_lt (u₁ u₂ : GraphUniformProgram) (b : Bool) (x : Fin (comp u₁ u₂ b).dataStates) :
    dOff u₁ b + x.val < 1 + u₁.dataStates + u₂.dataStates := by
  have := x.isLt
  cases b <;> simp [dOff, comp] at this ⊢ <;> omega

/-- For a state `x` of the component `comp u₁ u₂ b` selected by the role `b`, adding the role's state offset `sOff u₁ b` stays strictly below `u₁.states + u₂.states`: the offset is `0` for role `true` and `u₁.states` for role `false`, and `x` is below the corresponding component's `states`. -/
theorem sOff_add_lt (u₁ u₂ : GraphUniformProgram) (b : Bool) (x : Fin (comp u₁ u₂ b).states) :
    sOff u₁ b + x.val < u₁.states + u₂.states := by
  have := x.isLt
  cases b <;> simp [sOff, comp] at this ⊢ <;> omega

/-- Embeds a data value `x` of the component `comp u₁ u₂ b` into the combined data range `Fin (1 + u₁.dataStates + u₂.dataStates)` by shifting it by the role's offset `dOff u₁ b`; well-defined by `dOff_add_lt`. -/
def encData (u₁ u₂ : GraphUniformProgram) (b : Bool) (x : Fin (comp u₁ u₂ b).dataStates) :
    Fin (1 + u₁.dataStates + u₂.dataStates) :=
  ⟨dOff u₁ b + x.val, dOff_add_lt u₁ u₂ b x⟩

/-- Recovers a data value of the component `comp u₁ u₂ b` from a combined data value `y` by subtracting the role's offset `dOff u₁ b` and reducing modulo the component's `dataStates` (positive by its `hdata` field). It inverts `encData` on encoded values; for arbitrary `y` it gives the residue in the component range. -/
def decData (u₁ u₂ : GraphUniformProgram) (b : Bool) (y : Fin (1 + u₁.dataStates + u₂.dataStates)) :
    Fin (comp u₁ u₂ b).dataStates :=
  ⟨(y.val - dOff u₁ b) % (comp u₁ u₂ b).dataStates, Nat.mod_lt _ (comp u₁ u₂ b).hdata⟩

/-- Embeds a state `x` of the component `comp u₁ u₂ b` into the combined state range `Fin (u₁.states + u₂.states)` by shifting it by the role's offset `sOff u₁ b`; well-defined by `sOff_add_lt`. -/
def encState (u₁ u₂ : GraphUniformProgram) (b : Bool) (x : Fin (comp u₁ u₂ b).states) :
    Fin (u₁.states + u₂.states) :=
  ⟨sOff u₁ b + x.val, sOff_add_lt u₁ u₂ b x⟩

/-- Recovers a state of the component `comp u₁ u₂ b` from a combined state `y` by subtracting the role's offset `sOff u₁ b` and reducing modulo the component's `states` (positive by its `hstates` field). It inverts `encState` on encoded values; for arbitrary `y` it gives the residue in the component range. -/
def decState (u₁ u₂ : GraphUniformProgram) (b : Bool) (y : Fin (u₁.states + u₂.states)) :
    Fin (comp u₁ u₂ b).states :=
  ⟨(y.val - sOff u₁ b) % (comp u₁ u₂ b).states, Nat.mod_lt _ (comp u₁ u₂ b).hstates⟩

/-- Decoding an encoded data value recovers it: `decData` applied to `encData u₁ u₂ b x` is `x`, for every role `b` and every `x` in the component's data range. -/
theorem decData_encData (u₁ u₂ : GraphUniformProgram) (b : Bool)
    (x : Fin (comp u₁ u₂ b).dataStates) : decData u₁ u₂ b (encData u₁ u₂ b x) = x := by
  ext; simp only [decData, encData, Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt x.isLt

/-- Decoding an encoded state recovers it: `decState` applied to `encState u₁ u₂ b x` is `x`, for every role `b` and every `x` in the component's state range. -/
theorem decState_encState (u₁ u₂ : GraphUniformProgram) (b : Bool)
    (x : Fin (comp u₁ u₂ b).states) : decState u₁ u₂ b (encState u₁ u₂ b x) = x := by
  ext; simp only [decState, encState, Nat.add_sub_cancel_left]; exact Nat.mod_eq_of_lt x.isLt

/-- An encoded data value is never zero: the role offset `dOff u₁ b` is at least `1` in both cases, so the shifted value `dOff u₁ b + x.val` is positive. Thus `0`, the undecided marker, is not in the image of `encData`. -/
theorem encData_ne_zero (u₁ u₂ : GraphUniformProgram) (b : Bool)
    (x : Fin (comp u₁ u₂ b).dataStates) : (encData u₁ u₂ b x).val ≠ 0 := by
  cases b <;> simp [encData, dOff]

/-- An encoded data value lies in the first block, at most `u₁.dataStates`, exactly when the role is `true`: for role `true` it is `1 + x.val` with `x.val < u₁.dataStates`, while for role `false` it is `1 + u₁.dataStates + x.val`, strictly above `u₁.dataStates`. -/
theorem encData_le_iff (u₁ u₂ : GraphUniformProgram) (b : Bool)
    (x : Fin (comp u₁ u₂ b).dataStates) : (encData u₁ u₂ b x).val ≤ u₁.dataStates ↔ b = true := by
  have := x.isLt
  cases b <;> simp [encData, dOff, comp] at this ⊢ <;> omega

/-- The label of a light, as a number. -/
def lab {M P R : Type} (l : MobilityMatters.Graphs.AgentsRound.AgentLight M P (Option ℕ) R) : ℕ := l.label.getD 0

/-- The light of role `b` a combined light stands for: the component's initial light (with the
label) while undecided, else the decoded light. -/
def decLight (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ) (l : CMem u₁ u₂ D) :
    (comp u₁ u₂ b).Mem D :=
  if l.mem.data.val = 0 then { (comp u₁ u₂ b).initLight D with label := l.label }
  else ⟨⟨l.mem.entry, decData u₁ u₂ b l.mem.data⟩, l.label, regOf _ l.reg⟩

/-- Encodes a light `l` of the component `comp u₁ u₂ b` as a combined light (`CMem u₁ u₂ D`): the entry and label are kept unchanged, the data value is embedded with `encData`, and the register is encoded with `regCode`. -/
def encLight (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ) (l : (comp u₁ u₂ b).Mem D) :
    CMem u₁ u₂ D :=
  ⟨⟨l.mem.entry, encData u₁ u₂ b l.mem.data⟩, l.label, regCode _ l.reg⟩

/-- The state of role `b` a combined state stands for. -/
def decSt (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ) (l : CMem u₁ u₂ D)
    (s : Fin (u₁.states + u₂.states)) : Fin (comp u₁ u₂ b).states :=
  if l.mem.data.val = 0 then (comp u₁ u₂ b).init else decState u₁ u₂ b s

/-- Decoding a combined light preserves its label: in both cases of `decLight` — the undecided case (`data.val = 0`, using the component's initial light with `l.label`) and the decoded case — the resulting component light has label `l.label`. -/
theorem decLight_label (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ) (l : CMem u₁ u₂ D) :
    (decLight u₁ u₂ b D l).label = l.label := by
  unfold decLight; split_ifs <;> rfl

/-- Decoding an encoded light recovers it, up to the supplied label: for every role `b`, component light `l` and label `L`, decoding `{ encLight u₁ u₂ b D l with label := L }` gives `{ l with label := L }`. The encoded data value is nonzero, so `decLight` takes its decoding branch and `decData_encData` recovers `l.mem.data`; the entry, label and register are already those of `l` (with the label replaced by `L`). -/
theorem decLight_encLight (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ)
    (l : (comp u₁ u₂ b).Mem D) (L : Option ℕ) :
    decLight u₁ u₂ b D { encLight u₁ u₂ b D l with label := L } = { l with label := L } := by
  unfold decLight encLight
  have h0 := encData_ne_zero u₁ u₂ b l.mem.data
  simp [h0, decData_encData]

/-- Decoding the state of an encoded light recovers the state: for every role `b`, component light `l`, label `L` and component state `s`, `decSt` applied to `{ encLight u₁ u₂ b D l with label := L }` and to `encState u₁ u₂ b s` is `s`. The encoded data value is nonzero, so `decSt` takes its decoding branch and `decState_encState` recovers `s`; the light is otherwise only used to test that nonzero condition. -/
theorem decSt_encLight (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ)
    (l : (comp u₁ u₂ b).Mem D) (L : Option ℕ) (s : Fin (comp u₁ u₂ b).states) :
    decSt u₁ u₂ b D { encLight u₁ u₂ b D l with label := L } (encState u₁ u₂ b s) = s := by
  unfold decSt encLight
  have h0 := encData_ne_zero u₁ u₂ b l.mem.data
  simp [h0, decState_encState]

/-- The role a light has in a view. -/
noncomputable def roleOf (u₁ u₂ : GraphUniformProgram) {D : ℕ}
    (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) (l : CMem u₁ u₂ D) : Bool := by
  classical
  exact if l.mem.data.val = 0 then decide (∀ x ∈ v.own ::ₘ v.others, lab l ≤ lab x)
    else decide (l.mem.data.val ≤ u₁.dataStates)

/-- The view of role `b`. -/
noncomputable def transView (u₁ u₂ : GraphUniformProgram) (b : Bool) {D : ℕ}
    (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) :
    GraphUniformView ((comp u₁ u₂ b).Mem D) (Fin D) ℕ ℕ :=
  { entry := (decLight u₁ u₂ b D v.own).mem.entry
    degree := v.degree
    arrival := v.arrival
    own := decLight u₁ u₂ b D v.own
    others := (v.others.filter (fun l => roleOf u₁ u₂ v l = b)).map (decLight u₁ u₂ b D)
    board := v.board
    extra := ((v.others.filter (fun l => roleOf u₁ u₂ v l = b)).map (decLight u₁ u₂ b D)).card + 1
    node := v.node }

/-- The Compute of role `b`. -/
noncomputable def computeAt (u₁ u₂ : GraphUniformProgram) (b : Bool) (D : ℕ)
    (s : Fin (u₁.states + u₂.states)) (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) :
    Fin (u₁.states + u₂.states) × CMem u₁ u₂ D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  let out := (comp u₁ u₂ b).compute D (decSt u₁ u₂ b D v.own s) (transView u₁ u₂ b v)
  (encState u₁ u₂ b out.1, encLight u₁ u₂ b D out.2.1, out.2.2)

/-- **The role-split program.** -/
noncomputable def combine (u₁ u₂ : GraphUniformProgram) : GraphUniformProgram where
  states := u₁.states + u₂.states
  hstates := by have := u₁.hstates; omega
  dataStates := 1 + u₁.dataStates + u₂.dataStates
  hdata := by omega
  usesReg := true
  init := ⟨0, by have := u₁.hstates; omega⟩
  initLight D := ⟨⟨none, ⟨0, by omega⟩⟩, none, (0 : ℕ)⟩
  compute D s v := computeAt u₁ u₂ (roleOf u₁ u₂ v v.own) D s v
  output _ := ⟨fun _ _ => ⟨none, none, none, none⟩⟩


/-! ## Runs of the combined program -/


/-- The program a team of `k` runs. -/
noncomputable abbrev CP (u₁ u₂ : GraphUniformProgram) (k : ℕ) : GraphAgentProgram :=
  (combine u₁ u₂).runProgram k

/-- The runs of the combined program. -/
abbrev CRun (u₁ u₂ : GraphUniformProgram) (w : GraphAgentInstance) (k : ℕ) : Type :=
  MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (CP u₁ u₂ k))
    ((CP u₁ u₂ k).toAlgorithm w)

/-- The node occupied by agent `i` at round `t` in the combined run `e`: the first component of the position-and-light pair `(e.conf t i).1`, as an element of `Fin w.n`. -/
def cPos {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) : Fin w.n := (e.conf t i).1.1

/-- The light of agent `i` at round `t` in the combined run `e`: the second component of the position-and-light pair `(e.conf t i).1`, a combined light in `CMem u₁ u₂ w.D`. -/
def cLt {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) : CMem u₁ u₂ w.D :=
  (e.conf t i).1.2

/-- The state of agent `i` at round `t` in the combined run `e`: the second component `(e.conf t i).2` of its configuration, in the combined state range `Fin (u₁.states + u₂.states)`. -/
def cSt {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) :
    Fin (u₁.states + u₂.states) := (e.conf t i).2

/-- The view of agent `i` at round `t` in the combined run `e`: `collapseView` of the raw look under the run's adversary `e.adv t` and the position-and-light pairs `(e.conf t j).1` of all agents, observed by `i`. -/
noncomputable def cView {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) :
    GraphUniformView (CMem u₁ u₂ w.D) (Fin w.D) ℕ ℕ :=
  collapseView ((graphAgentSystem w (CP u₁ u₂ k)).look (e.adv t) (fun j => (e.conf t j).1) i)

/-- For a general program `p`, adversary `env` and position-and-light configuration `c`, agent `i`'s raw look reports agent `a`'s light as `some m` exactly when `a` is a different agent, `a` and `i` occupy the same position, and `a`'s light in `c` is `m`. No hypothesis on `env` or `c` is needed. -/
theorem look_others_some' {w : GraphAgentInstance} (p : GraphAgentProgram) (env : (graphAgentSystem w p).Adv)
    (c : Fin p.agents → (graphAgentSystem w p).Pos × (graphAgentSystem w p).Light)
    (i a : Fin p.agents) (m : (graphAgentSystem w p).Light) :
    ((graphAgentSystem w p).look env c i).others a = some m ↔
      a ≠ i ∧ (c a).1 = (c i).1 ∧ (c a).2 = m := by
  unfold graphAgentSystem MobilityMatters.Graphs.AgentsRound.labelledAgentSystem
  dsimp only
  split_ifs with h1 h2 <;> simp_all
  exact Option.some_inj

/-- The co-located lights, generically. -/
theorem filterMap_eq_map_filter {ι α : Type*} (s : Multiset ι) (f : ι → Option α)
    (P : ι → Prop) [DecidablePred P] (g : ι → α) (hf : ∀ a x, f a = some x ↔ P a ∧ g a = x) :
    (s.map f).filterMap id = (s.filter P).map g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons]
    by_cases hP : P a
    · have : f a = some (g a) := (hf a (g a)).2 ⟨hP, rfl⟩
      rw [this, Multiset.filterMap_cons_some id _ _ rfl, Multiset.filter_cons_of_pos _ hP,
        Multiset.map_cons, ih]
    · have : f a = none := by
        cases h : f a with
        | none => rfl
        | some x => exact absurd ((hf a x).1 h).1 hP
      rw [this, Multiset.filterMap_cons_none _ _ (rfl : id (none : Option α) = none),
        Multiset.filter_cons_of_neg _ hP, ih]

/-- The other lights in agent `i`'s view at round `t` are exactly the lights of the distinct agents co-located with `i`: the multiset obtained by filtering `Finset.univ.val` to agents `a` with `a ≠ i` and `cPos e t a = cPos e t i`, then mapping each such agent through `cLt e t`. -/
theorem cView_others {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) :
    (cView e t i).others =
      (Finset.univ.val.filter (fun a => a ≠ i ∧ cPos e t a = cPos e t i)).map (cLt e t) := by
  unfold cView collapseView
  dsimp only
  refine filterMap_eq_map_filter _ _ (fun a => a ≠ i ∧ cPos e t a = cPos e t i) (cLt e t) ?_
  intro a x
  have := look_others_some' (CP u₁ u₂ k) (e.adv t) (fun j => (e.conf t j).1) i a x
  exact this.trans (by rw [and_assoc]; rfl)

/-- The own light in agent `i`'s view at round `t` is agent `i`'s own light `cLt e t i`; this holds definitionally. -/
theorem cView_own {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents) :
    (cView e t i).own = cLt e t i := rfl

/-- **One round of an agent of the combined program.** -/
theorem c_step {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    e.conf (t + 1) i =
      (((graphAgentSystem w (CP u₁ u₂ k)).move (e.adv t) (fun j => (e.conf t j).1) i
          (computeAt u₁ u₂ (roleOf u₁ u₂ (cView e t i) (cLt e t i)) w.D (cSt e t i)
            (cView e t i)).2.2,
        ({ (computeAt u₁ u₂ (roleOf u₁ u₂ (cView e t i) (cLt e t i)) w.D (cSt e t i)
            (cView e t i)).2.1 with label := (cLt e t i).label } : CMem u₁ u₂ w.D)),
        (computeAt u₁ u₂ (roleOf u₁ u₂ (cView e t i) (cLt e t i)) w.D (cSt e t i)
            (cView e t i)).1) := by
  unfold MobilityMatters.Common.RelaxedExecution.FollowsStep at hf
  rw [hf, MobilityMatters.Common.step]
  simp only [ha, ↓reduceIte]
  rfl


/-- If the light `l`'s data value is nonzero (`h`), then `roleOf` takes its encoded branch and ignores the view `v`: it is `decide (l.mem.data.val ≤ u₁.dataStates)`, i.e. `true` exactly for lights in the first role's data block. -/
theorem roleOf_of_ne {u₁ u₂ : GraphUniformProgram} {D : ℕ} (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) (l : CMem u₁ u₂ D)
    (h : l.mem.data.val ≠ 0) : roleOf u₁ u₂ v l = decide (l.mem.data.val ≤ u₁.dataStates) := by
  unfold roleOf; simp [h]

/-- If the light `l`'s data value is zero (`h`, the undecided case), then `roleOf` takes its undecided branch and is `decide (∀ x ∈ v.own ::ₘ v.others, lab l ≤ lab x)`: `true` exactly when `l`'s label `lab l` is at most the label of every light in the view `v`'s own light together with its other lights. -/
theorem roleOf_of_eq {u₁ u₂ : GraphUniformProgram} {D : ℕ} (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) (l : CMem u₁ u₂ D)
    (h : l.mem.data.val = 0) :
    roleOf u₁ u₂ v l = decide (∀ x ∈ v.own ::ₘ v.others, lab l ≤ lab x) := by
  unfold roleOf; simp only [h, ↓reduceIte]

/-- The output light of `computeAt` for role `b`, state `s` and view `v` always has nonzero data, and its data value is at most `u₁.dataStates` exactly when `b = true`. This is because the output light is `encLight` of the component's output light, and `encData` (via `encData_ne_zero` and `encData_le_iff`) has those two properties. -/
theorem computeAt_data {u₁ u₂ : GraphUniformProgram} (b : Bool) (D : ℕ) (s : Fin (u₁.states + u₂.states))
    (v : GraphUniformView (CMem u₁ u₂ D) (Fin D) ℕ ℕ) :
    (computeAt u₁ u₂ b D s v).2.1.mem.data.val ≠ 0 ∧
      ((computeAt u₁ u₂ b D s v).2.1.mem.data.val ≤ u₁.dataStates ↔ b = true) :=
  ⟨encData_ne_zero u₁ u₂ b _, encData_le_iff u₁ u₂ b _⟩

theorem cLt_succ_data {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (t : ℕ) (i : Fin (CP u₁ u₂ k).agents)
    (hf : e.FollowsStep t i) (ha : i ∈ e.sched t) :
    (cLt e (t + 1) i).mem.data.val ≠ 0 ∧
      ((cLt e (t + 1) i).mem.data.val ≤ u₁.dataStates ↔
        roleOf u₁ u₂ (cView e t i) (cLt e t i) = true) := by
  have h := c_step e t i hf ha
  unfold cLt
  rw [h]
  exact computeAt_data _ _ _ _

/-- The role an agent takes (read at round 0). -/
noncomputable def cRole {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (a : Fin (CP u₁ u₂ k).agents) : Bool :=
  roleOf u₁ u₂ (cView e 0 a) (cLt e 0 a)

theorem mem_own_others_zero {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k)
    (h0pos : ∀ a b, cPos e 0 a = cPos e 0 b) (i : Fin (CP u₁ u₂ k).agents) (x : CMem u₁ u₂ w.D) :
    x ∈ (cView e 0 i).own ::ₘ (cView e 0 i).others ↔ ∃ b, cLt e 0 b = x := by
  rw [Multiset.mem_cons, cView_others, cView_own, Multiset.mem_map]
  constructor
  · rintro (h | ⟨b, -, hb⟩)
    · exact ⟨i, h.symm⟩
    · exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    by_cases hbi : b = i
    · subst hbi; exact Or.inl hb.symm
    · exact Or.inr ⟨b, by simp [hbi, h0pos b i], hb⟩

theorem roleOf_zero {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k)
    (h0data : ∀ a, (cLt e 0 a).mem.data.val = 0)
    (h0pos : ∀ a b, cPos e 0 a = cPos e 0 b) (i a : Fin (CP u₁ u₂ k).agents) :
    roleOf u₁ u₂ (cView e 0 i) (cLt e 0 a) = decide (∀ b, lab (cLt e 0 a) ≤ lab (cLt e 0 b)) := by
  rw [roleOf_of_eq _ _ (h0data a)]
  congr 1
  apply propext
  constructor
  · intro h b
    exact h _ ((mem_own_others_zero e h0pos i _).2 ⟨b, rfl⟩)
  · intro h x hx
    obtain ⟨b, rfl⟩ := (mem_own_others_zero e h0pos i x).1 hx
    exact h b

/-- **The role of an agent never changes, and every co-located agent reads it.** -/
theorem roleOf_eq_cRole {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k)
    (hsync : ∀ t, e.sched t = Set.univ) (hfol : ∀ t i, e.FollowsStep t i)
    (h0data : ∀ a, (cLt e 0 a).mem.data.val = 0)
    (h0pos : ∀ a b, cPos e 0 a = cPos e 0 b) :
    ∀ t (i a : Fin (CP u₁ u₂ k).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a := by
  intro t
  induction t with
  | zero =>
    intro i a
    unfold cRole
    rw [roleOf_zero e h0data h0pos i a, roleOf_zero e h0data h0pos a a]
  | succ t ih =>
    intro i a
    have hd := cLt_succ_data e t a (hfol t a) (by rw [hsync]; trivial)
    rw [roleOf_of_ne _ _ hd.1, ← ih a a]
    by_cases h : roleOf u₁ u₂ (cView e t a) (cLt e t a) = true
    · rw [h]; simpa using hd.2.2 h
    · rw [Bool.not_eq_true] at h
      rw [h]; simp only [decide_eq_false_iff_not]
      intro hle; have := hd.2.1 hle; simp_all


/-- The sub-instance of a sub-team: the same graph, the start and labels of the sub-team. -/
def subInst (w : GraphAgentInstance) (k' : ℕ) (hk' : 1 ≤ k') (st : Fin k' → Fin w.n)
    (labs : Fin k' → ℕ) (lb : ℕ) : GraphAgentInstance :=
  { w with
    team := k'
    hteam := hk'
    start := st
    labels := labs
    goodCount := k'
    hgoodCount := le_rfl
    labelBound := lb }

/-- The program of role `b` run by a sub-team of `k'`. -/
noncomputable abbrev RP (u₁ u₂ : GraphUniformProgram) (b : Bool) (k' : ℕ) : GraphAgentProgram :=
  (comp u₁ u₂ b).runProgram k'

/-- **The projected run** of the agents of role `b`, through `emb`. -/
noncomputable def projRun {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k')
    (st : Fin k' → Fin w.n) (labs : Fin k' → ℕ) (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ k).agents) :
    MobilityMatters.Common.RelaxedExecution (graphAgentSystem (subInst w k' hk' st labs lb) (RP u₁ u₂ b k'))
      ((RP u₁ u₂ b k').toAlgorithm (subInst w k' hk' st labs lb)) where
  conf t j := ((cPos e t (emb j), decLight u₁ u₂ b w.D (cLt e t (emb j))),
    decSt u₁ u₂ b w.D (cLt e t (emb j)) (cSt e t (emb j)))
  sched _ := Set.univ
  adv := e.adv

theorem map_filter_emb {ι κ : Type*} [Fintype ι] [Fintype κ] (emb : κ → ι)
    (hinj : Function.Injective emb) {P' : κ → Prop} {_ : DecidablePred P'} {P : ι → Prop}
    {_ : DecidablePred P} (h1 : ∀ j, P' j → P (emb j)) (h2 : ∀ a, P a → ∃ j, emb j = a ∧ P' j) :
    (Finset.univ.val.filter P').map emb = Finset.univ.val.filter P := by
  refine (Multiset.Nodup.ext ((Multiset.Nodup.filter _ Finset.univ.nodup).map hinj)
    (Multiset.Nodup.filter _ Finset.univ.nodup)).2 ?_
  · intro a
    simp only [Multiset.mem_map, Multiset.mem_filter, Finset.mem_val, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact h1 j hj
    · intro ha; obtain ⟨j, hj, hj'⟩ := h2 a ha; exact ⟨j, hj', hj⟩

theorem guv_ext {M P W E : Type} {v v' : GraphUniformView M P W E} (h1 : v.entry = v'.entry)
    (h2 : v.degree = v'.degree) (h3 : v.arrival = v'.arrival) (h4 : v.own = v'.own)
    (h5 : v.others = v'.others) (h6 : v.board = v'.board) (h7 : v.extra = v'.extra)
    (h8 : v.node = v'.node) : v = v' := by
  cases v; cases v'; simp_all

theorem card_filter_succ {κ : Type*} [Fintype κ] [DecidableEq κ] (Q : κ → Prop) [DecidablePred Q]
    (j : κ) (hj : Q j) :
    (Finset.univ.filter Q).card = Multiset.card (Finset.univ.val.filter (fun a => a ≠ j ∧ Q a)) + 1 := by
  have : Finset.univ.filter (fun a => a ≠ j ∧ Q a) = (Finset.univ.filter Q).erase j := by
    ext a; simp [and_comm]
  rw [← Finset.filter_val, ← Finset.card_def, this, Finset.card_erase_add_one (by simpa using hj)]

theorem RP_compute {u₁ u₂ : GraphUniformProgram} (b : Bool) (k' D : ℕ) (s : Fin (RP u₁ u₂ b k').states) (v) :
    (RP u₁ u₂ b k').compute D s v = (comp u₁ u₂ b).compute D s (collapseView v) := rfl


theorem projRun_view {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ}
    (e : CRun u₁ u₂ w k) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k')
    (st : Fin k' → Fin w.n) (labs : Fin k' → ℕ) (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ k).agents)
    (hinj : Function.Injective emb)
    (hrange : ∀ a, cRole e a = b ↔ ∃ j, emb j = a)
    (hrole : ∀ t (i a : Fin (CP u₁ u₂ k).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a)
    (t : ℕ) (j : Fin (RP u₁ u₂ b k').agents) :
    collapseView ((graphAgentSystem (subInst w k' hk' st labs lb) (RP u₁ u₂ b k')).look
        ((projRun e b k' hk' st labs lb emb).adv t)
        (fun j' => ((projRun e b k' hk' st labs lb emb).conf t j').1) j) =
      transView u₁ u₂ b (cView e t (emb j)) := by
  have hothers : (collapseView ((graphAgentSystem (subInst w k' hk' st labs lb) (RP u₁ u₂ b k')).look
        ((projRun e b k' hk' st labs lb emb).adv t)
        (fun j' => ((projRun e b k' hk' st labs lb emb).conf t j').1) j)).others =
      (Finset.univ.val.filter (fun j' => j' ≠ j ∧ cPos e t (emb j') = cPos e t (emb j))).map
        (fun j' => decLight u₁ u₂ b w.D (cLt e t (emb j'))) := by
    unfold collapseView
    dsimp only
    refine filterMap_eq_map_filter _ _ _ _ ?_
    intro a x
    have := look_others_some' (w := subInst w k' hk' st labs lb) (RP u₁ u₂ b k')
      ((projRun e b k' hk' st labs lb emb).adv t)
      (fun j' => ((projRun e b k' hk' st labs lb emb).conf t j').1) j a x
    exact this.trans (by rw [and_assoc]; rfl)
  have hothers2 : (transView u₁ u₂ b (cView e t (emb j))).others =
      (Finset.univ.val.filter (fun j' => j' ≠ j ∧ cPos e t (emb j') = cPos e t (emb j))).map
        (fun j' => decLight u₁ u₂ b w.D (cLt e t (emb j'))) := by
    unfold transView
    dsimp only
    rw [cView_others, Multiset.filter_map, Multiset.filter_filter, Multiset.map_map]
    have hE : (Finset.univ.val.filter
          (fun j' => j' ≠ j ∧ cPos e t (emb j') = cPos e t (emb j))).map emb =
        Finset.univ.val.filter (fun a =>
          ((fun l => roleOf u₁ u₂ (cView e t (emb j)) l = b) ∘ cLt e t) a ∧
            a ≠ emb j ∧ cPos e t a = cPos e t (emb j)) := by
      refine map_filter_emb emb hinj ?_ ?_
      · intro j' hj'
        refine ⟨?_, fun h => hj'.1 (hinj h), hj'.2⟩
        simp only [Function.comp, hrole]
        exact (hrange _).2 ⟨j', rfl⟩
      · rintro a ⟨hb, hai, hpos⟩
        simp only [Function.comp, hrole] at hb
        obtain ⟨j', rfl⟩ := (hrange a).1 hb
        exact ⟨j', rfl, fun h => hai (h ▸ rfl), hpos⟩
    rw [← hE, Multiset.map_map]
    rfl
  refine guv_ext rfl rfl rfl rfl (hothers.trans hothers2.symm) rfl ?_ rfl
  change _ = Multiset.card (transView u₁ u₂ b (cView e t (emb j))).others + 1
  rw [hothers2, Multiset.card_map]
  classical
  convert card_filter_succ (fun a => cPos e t (emb a) = cPos e t (emb j)) j rfl
  unfold collapseView graphAgentSystem MobilityMatters.Graphs.AgentsRound.labelledAgentSystem
  dsimp only
  congr 1


/-- **The projected run follows the program of its role.** -/
theorem projRun_follows {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ}
    (e : CRun u₁ u₂ w k) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k')
    (st : Fin k' → Fin w.n) (labs : Fin k' → ℕ) (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ k).agents)
    (hsync : ∀ t, e.sched t = Set.univ) (hfol : ∀ t i, e.FollowsStep t i)
    (hinj : Function.Injective emb)
    (hrange : ∀ a, cRole e a = b ↔ ∃ j, emb j = a)
    (hrole : ∀ t (i a : Fin (CP u₁ u₂ k).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a)
    (t : ℕ) (j : Fin (RP u₁ u₂ b k').agents) :
    (projRun e b k' hk' st labs lb emb).FollowsStep t j := by
  unfold MobilityMatters.Common.RelaxedExecution.FollowsStep
  have hstep := c_step e t (emb j) (hfol t (emb j)) (by rw [hsync]; trivial)
  have hr : roleOf u₁ u₂ (cView e t (emb j)) (cLt e t (emb j)) = b :=
    (hrole t (emb j) (emb j)).trans ((hrange (emb j)).2 ⟨j, rfl⟩)
  rw [hr] at hstep
  have hv := projRun_view e b k' hk' st labs lb emb hinj hrange hrole t j
  have hmem : j ∈ (projRun e b k' hk' st labs lb emb).sched t := Set.mem_univ _
  rw [MobilityMatters.Common.step, ite_eq_left_of_eq_true _ _ (eq_true hmem)]
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed]
  have hc : (RP u₁ u₂ b k').compute (subInst w k' hk' st labs lb).D
      ((projRun e b k' hk' st labs lb emb).conf t j).2
      ((graphAgentSystem (subInst w k' hk' st labs lb) (RP u₁ u₂ b k')).look
        ((projRun e b k' hk' st labs lb emb).adv t)
        (fun j => ((projRun e b k' hk' st labs lb emb).conf t j).1) j) =
      (comp u₁ u₂ b).compute w.D (decSt u₁ u₂ b w.D (cLt e t (emb j)) (cSt e t (emb j)))
        (transView u₁ u₂ b (cView e t (emb j))) := by
    exact congrArg ((comp u₁ u₂ b).compute w.D
      (decSt u₁ u₂ b w.D (cLt e t (emb j)) (cSt e t (emb j)))) hv
  rw [hc]
  show ((cPos e (t + 1) (emb j), decLight u₁ u₂ b w.D (cLt e (t + 1) (emb j))),
    decSt u₁ u₂ b w.D (cLt e (t + 1) (emb j)) (cSt e (t + 1) (emb j))) = _
  unfold cPos cLt cSt
  rw [hstep]
  unfold computeAt
  dsimp only
  rw [decLight_encLight, decSt_encLight]
  have hl : ((graphAgentSystem (subInst w k' hk' st labs lb) (RP u₁ u₂ b k')).look
      ((projRun e b k' hk' st labs lb emb).adv t)
      (fun j => ((projRun e b k' hk' st labs lb emb).conf t j).1) j).own.label =
      (cLt e t (emb j)).label := decLight_label _ _ _ _ _
  rw [hl]
  rfl


/-- The registers of the combined run are the projected registers. -/
theorem projRun_reg {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ}
    (e : CRun u₁ u₂ w k) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k')
    (st : Fin k' → Fin w.n) (labs : Fin k' → ℕ) (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ k).agents) (hsync : ∀ t, e.sched t = Set.univ) (hfol : ∀ t i, e.FollowsStep t i)
    (hrange : ∀ a, cRole e a = b ↔ ∃ j, emb j = a)
    (hrole : ∀ t (i a : Fin (CP u₁ u₂ k).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a)
    (t : ℕ) (j : Fin (RP u₁ u₂ b k').agents) :
    (cLt e (t + 1) (emb j)).reg =
      regCode (comp u₁ u₂ b).usesReg ((projRun e b k' hk' st labs lb emb).conf (t + 1) j).1.2.reg := by
  have hstep := c_step e t (emb j) (hfol t (emb j)) (by rw [hsync]; trivial)
  have hr : roleOf u₁ u₂ (cView e t (emb j)) (cLt e t (emb j)) = b :=
    (hrole t (emb j) (emb j)).trans ((hrange (emb j)).2 ⟨j, rfl⟩)
  rw [hr] at hstep
  show (cLt e (t + 1) (emb j)).reg =
    regCode (comp u₁ u₂ b).usesReg (decLight u₁ u₂ b w.D (cLt e (t + 1) (emb j))).reg
  unfold cLt
  rw [hstep]
  unfold computeAt
  dsimp only
  have := decLight_encLight u₁ u₂ b w.D
    ((comp u₁ u₂ b).compute w.D (decSt u₁ u₂ b w.D (cView e t (emb j)).own (cSt e t (emb j)))
      (transView u₁ u₂ b (cView e t (emb j)))).2.1 (cLt e t (emb j)).label
  rw [this]
  rfl


/-- The role of an agent is read off the labels at round 0. -/
theorem cRole_eq {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} {k : ℕ} (e : CRun u₁ u₂ w k) (h : (CP u₁ u₂ k).agents = w.team)
    (h0 : ∀ a, e.conf 0 a = ((w.start (Fin.cast h a),
      ⟨((combine u₁ u₂).initLight w.D).mem, some (w.labels (Fin.cast h a)),
        ((combine u₁ u₂).initLight w.D).reg⟩), (combine u₁ u₂).init))
    (hroot : ∀ a b, w.start a = w.start b)
    (a : Fin (CP u₁ u₂ k).agents) :
    cRole e a = decide (∀ b, w.labels (Fin.cast h a) ≤ w.labels (Fin.cast h b)) := by
  have hd : ∀ a, (cLt e 0 a).mem.data.val = 0 := fun a => by unfold cLt; rw [h0]; rfl
  have hp : ∀ a b, cPos e 0 a = cPos e 0 b := fun a b => by
    unfold cPos; rw [h0, h0]; exact hroot _ _
  have hl : ∀ a, lab (cLt e 0 a) = w.labels (Fin.cast h a) := fun a => by
    unfold lab cLt; rw [h0]; rfl
  unfold cRole
  rw [roleOf_zero e hd hp a a]
  simp only [hl]


theorem ar1 (c c' : ℝ) (hcc : c' < c) : ∃ N1 : ℕ, ∀ n : ℕ, N1 ≤ n → (2:ℝ) ≤ (n:ℝ) ^ (c - c') := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (c - c')) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop 2)
  exact ⟨N1, hN1⟩

theorem ar2 (c : ℝ) (hc : 1 < c) (n d k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : (d : ℝ) * (n : ℝ) ^ c ≤ (k : ℝ)) : n + 1 ≤ k := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) < (n : ℝ) ^ c := by
    have := Real.rpow_lt_rpow_of_exponent_lt hn' hc
    rwa [Real.rpow_one] at this
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (n : ℝ) ^ c ≤ (d : ℝ) * (n : ℝ) ^ c := by
    have : 0 ≤ (n : ℝ) ^ c := Real.rpow_nonneg (by positivity) c
    nlinarith
  have : (n : ℝ) < k := by linarith
  exact_mod_cast this

theorem ar3 (c c' : ℝ) (hc' : 1 < c') (n d k : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d)
    (h2 : (2:ℝ) ≤ (n:ℝ) ^ (c - c')) (h : (d : ℝ) * (n : ℝ) ^ c ≤ (k : ℝ)) :
    (d : ℝ) * (n : ℝ) ^ c' ≤ (k : ℝ) - 1 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have hsplit : (n : ℝ) ^ c = (n : ℝ) ^ c' * (n : ℝ) ^ (c - c') := by
    rw [← Real.rpow_add hpos]; ring_nf
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ c' := Real.one_le_rpow hn' (by linarith)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [hsplit] at h
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ (d:ℝ) * (n:ℝ) ^ c')]



/-- The labels of a sub-team. -/
def subLabels (w : GraphAgentInstance) {k' : ℕ} {K K' : ℕ} (hA : K = w.team) (h' : K' = k')
    (emb : Fin K' → Fin K) : Fin k' → ℕ :=
  fun j0 => w.labels (Fin.cast hA (emb (Fin.cast h'.symm j0)))

/-- The sub-instance of the agents `emb`. -/
abbrev subW (w : GraphAgentInstance) (k' : ℕ) (hk' : 1 ≤ k') {K K' : ℕ} (hA : K = w.team)
    (h' : K' = k') (emb : Fin K' → Fin K) (lb : ℕ) : GraphAgentInstance :=
  subInst w k' hk' (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h' emb) lb

theorem projRun_init {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} (e : CRun u₁ u₂ w w.team) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k') (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ w.team).agents)
    (hA : (CP u₁ u₂ w.team).agents = w.team) (h' : (RP u₁ u₂ b k').agents = k')
    (h0 : e.conf 0 = parts_large_local.initialConf w (CP u₁ u₂ w.team) hA)
    (hroot : ∀ a c, w.start a = w.start c) :
    (projRun e b k' hk' (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h' emb) lb emb).conf 0 =
      parts_large_local.initialConf (subW w k' hk' hA h' emb lb) (RP u₁ u₂ b k') h' := by
  funext j
  have hj := congrFun h0 (emb j)
  show ((cPos e 0 (emb j), decLight u₁ u₂ b w.D (cLt e 0 (emb j))),
    decSt u₁ u₂ b w.D (cLt e 0 (emb j)) (cSt e 0 (emb j))) = _
  unfold cPos cLt cSt
  rw [hj]
  have hc : Fin.cast h'.symm (Fin.cast h' j) = j := by ext; rfl
  refine Prod.ext (Prod.ext (hroot _ _) ?_) ?_
  · show decLight u₁ u₂ b w.D ⟨⟨none, ⟨0, by omega⟩⟩, some (w.labels (Fin.cast hA (emb j))), (0 : ℕ)⟩ =
      ⟨((comp u₁ u₂ b).initLight w.D).mem,
        some (w.labels (Fin.cast hA (emb (Fin.cast h'.symm (Fin.cast h' j))))),
        ((comp u₁ u₂ b).initLight w.D).reg⟩
    rw [hc]
    rfl
  · show decSt u₁ u₂ b w.D ⟨⟨none, ⟨0, by omega⟩⟩, some (w.labels (Fin.cast hA (emb j))), (0 : ℕ)⟩
      (combine u₁ u₂).init = (comp u₁ u₂ b).init
    rfl

theorem projRun_execOk {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} (e : CRun u₁ u₂ w w.team) (b : Bool) (k' : ℕ) (hk' : 1 ≤ k') (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ w.team).agents)
    (hA : (CP u₁ u₂ w.team).agents = w.team) (h' : (RP u₁ u₂ b k').agents = k')
    (hsync : ∀ t, e.sched t = Set.univ)
    (hex : parts_large_local.execOk axes_large_local w hA e)
    (hinj : Function.Injective emb)
    (hrange : ∀ a, cRole e a = b ↔ ∃ j, emb j = a)
    (hrole : ∀ t (i a : Fin (CP u₁ u₂ w.team).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a) :
    parts_large_local.execOk axes_large_local (subW w k' hk' hA h' emb lb) h'
      (projRun e b k' hk' (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h' emb) lb emb) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact fun t j => projRun_follows e b k' hk' _ _ lb emb hsync hex.1 hinj hrange hrole t j
  · intro hn t v
    exact hex.2.1 hn t v
  · intro hs
    exact absurd hs (by simp [parts_large_local,
      MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Start.Delay.meaning])
  · intro hb
    exact absurd hb (by simp [parts_large_local,
      MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning])


theorem run_facts {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} (e : CRun u₁ u₂ w w.team) (hA : (CP u₁ u₂ w.team).agents = w.team)
    (hT : parts_large_local.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_large_local.initialConf w (CP u₁ u₂ w.team) hA)
    (hex : parts_large_local.execOk axes_large_local w hA e)
    (hroot : ∀ a c, w.start a = w.start c) :
    (∀ t, e.sched t = Set.univ) ∧
    (∀ t (i a : Fin (CP u₁ u₂ w.team).agents),
      roleOf u₁ u₂ (cView e t i) (cLt e t a) = cRole e a) ∧
    (∀ a, cRole e a = decide (∀ c, w.labels (Fin.cast hA a) ≤ w.labels (Fin.cast hA c))) ∧
    (∀ i, (cLt e 0 i).reg = 0) := by
  have hsync : ∀ t, e.sched t = Set.univ := hT
  have h0' : ∀ a, e.conf 0 a = ((w.start (Fin.cast hA a),
      ⟨((combine u₁ u₂).initLight w.D).mem, some (w.labels (Fin.cast hA a)),
        ((combine u₁ u₂).initLight w.D).reg⟩), (combine u₁ u₂).init) := fun a => by
    rw [h0]; rfl
  have hd : ∀ a, (cLt e 0 a).mem.data.val = 0 := fun a => by unfold cLt; rw [h0']; rfl
  have hp : ∀ a c, cPos e 0 a = cPos e 0 c := fun a c => by
    unfold cPos; rw [h0', h0']; exact hroot _ _
  refine ⟨hsync, roleOf_eq_cRole e hsync hex.1 hd hp, fun a => cRole_eq e hA h0' hroot a, ?_⟩
  intro i; unfold cLt; rw [h0']; rfl

theorem coverage_false : ¬ parts_large_local.coverage := by
  intro hc
  exact absurd hc.1 (by simp [parts_large_local,
    MobilityMatters.Assemble.GraphAgents.Assumptions.Family.CollaborativeExploration.Goal.meaning])

theorem depth_pos {w : GraphAgentInstance} (hconn : w.H.Connected) (hn : 2 ≤ w.n) :
    1 ≤ MobilityMatters.Assemble.CollaborativeExploration.depth w := by
  set r := w.start ⟨0, w.hteam⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin w.n, v ≠ r := by
    by_cases h : r.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
  have hd : w.H.dist r v ≠ 0 := fun h0 => hv ((hconn.dist_eq_zero_iff).1 h0).symm
  have : w.H.dist r v ≤ MobilityMatters.Assemble.CollaborativeExploration.depth w :=
    Finset.le_sup (f := fun v => w.H.dist r v) (Finset.mem_univ v)
  omega


theorem explores_of_proj {K K' : ℕ} {n : ℕ} (pos : ℕ → Fin K → Fin n) (pos' : ℕ → Fin K' → Fin n)
    (emb : Fin K' → Fin K) (h : ∀ t j, pos' t j = pos t (emb j)) (r : ℕ)
    (hr : MobilityMatters.Specs.TeamExploresBy pos' r) : MobilityMatters.Specs.TeamExploresBy pos r := by
  intro v
  obtain ⟨t, ht, a, ha⟩ := hr v
  exact ⟨t, ht, emb a, by rw [← h]; exact ha⟩

theorem proj_reg_mem {u₁ u₂ : GraphUniformProgram} {w : GraphAgentInstance} (e : CRun u₁ u₂ w w.team) (hA : (CP u₁ u₂ w.team).agents = w.team)
    (hT : parts_large_local.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_large_local.initialConf w (CP u₁ u₂ w.team) hA)
    (hex : parts_large_local.execOk axes_large_local w hA e)
    (hroot : ∀ a c, w.start a = w.start c)
    (b : Bool) (k' : ℕ) (hk' : 1 ≤ k') (lb : ℕ)
    (emb : Fin (RP u₁ u₂ b k').agents → Fin (CP u₁ u₂ w.team).agents)
    (h' : (RP u₁ u₂ b k').agents = k') (hinj : Function.Injective emb)
    (hrange : ∀ a, cRole e a = b ↔ ∃ j, emb j = a) (t : ℕ) (j : Fin (RP u₁ u₂ b k').agents) :
    ((projRun e b k' hk' (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h' emb) lb emb).conf t j).1.2.reg ∈
      parts_large_local.usedRegs axes_large_local (subW w k' hk' hA h' emb lb) (RP u₁ u₂ b k') := by
  obtain ⟨hsync, hrole, -, -⟩ := run_facts e hA hT h0 hex hroot
  exact ⟨h', _, t, j, fun _ => rfl, projRun_init e b k' hk' lb emb hA h' h0 hroot,
    projRun_execOk e b k' hk' lb emb hA h' hsync hex hinj hrange hrole,
    fun s _ => projRun_follows e b k' hk' _ _ lb emb hsync hex.1 hinj hrange hrole s j,
    fun hc => absurd hc coverage_false, rfl⟩


/-- **The combination**: a DFS program for every team and a TEL program for large graphs with the
exponent `c' < c` give one program and one constant `C` exploring every instance of `large_local`
with `depth · n^c ≤ team` within `C · depth + C` rounds, with bounded registers. -/
theorem largeLocal_combine (c c' : ℝ) (hc' : 1 < c') (hcc : c' < c)
    (u₁ : GraphUniformProgram) (F : ℕ → ℕ)
    (h₁ : ∀ w : GraphAgentInstance,
      { parts_large_local with
          team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
        }.instanceOk axes_large_local w →
      parts_large_local.RegBoundedOn axes_large_local w (u₁.runProgram w.team) ∧
        ∀ (h : (u₁.runProgram w.team).agents = w.team)
          (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (u₁.runProgram w.team))
            ((u₁.runProgram w.team).toAlgorithm w)),
          parts_large_local.timing.predicate e.sched →
          e.conf 0 = parts_large_local.initialConf w (u₁.runProgram w.team) h →
          parts_large_local.execOk axes_large_local w h e →
          ∃ r ≤ F w.n, MobilityMatters.Specs.TeamExploresBy (agentPosition e) r)
    (u₂ : GraphUniformProgram) (C₂ N₀ : ℕ)
    (h₂ : ∀ w : GraphAgentInstance,
      parts_large_local.instanceOk axes_large_local w →
      parts_large_local.RegBoundedOn axes_large_local w (u₂.runProgram w.team) ∧
        ((MobilityMatters.Assemble.CollaborativeExploration.depth w : ℝ) * (w.n : ℝ) ^ c' ≤
            (w.team : ℝ) → N₀ ≤ w.n →
          ∀ (h : (u₂.runProgram w.team).agents = w.team)
            (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (u₂.runProgram w.team))
              ((u₂.runProgram w.team).toAlgorithm w)),
            parts_large_local.timing.predicate e.sched →
            e.conf 0 = parts_large_local.initialConf w (u₂.runProgram w.team) h →
            parts_large_local.execOk axes_large_local w h e →
            ∃ r ≤ C₂ * MobilityMatters.Assemble.CollaborativeExploration.depth w + C₂, MobilityMatters.Specs.TeamExploresBy (agentPosition e) r)) :
    ∃ u : GraphUniformProgram, ∃ C : ℕ, ∀ w : GraphAgentInstance,
      parts_large_local.instanceOk axes_large_local w →
      (MobilityMatters.Assemble.CollaborativeExploration.depth w : ℝ) * (w.n : ℝ) ^ c ≤
        (w.team : ℝ) →
      parts_large_local.RegBoundedOn axes_large_local w (u.runProgram w.team) ∧
        ∀ (h : (u.runProgram w.team).agents = w.team)
          (e : MobilityMatters.Common.RelaxedExecution (graphAgentSystem w (u.runProgram w.team))
            ((u.runProgram w.team).toAlgorithm w)),
          parts_large_local.timing.predicate e.sched →
          e.conf 0 = parts_large_local.initialConf w (u.runProgram w.team) h →
          parts_large_local.execOk axes_large_local w h e →
          ∃ r ≤ C * MobilityMatters.Assemble.CollaborativeExploration.depth w + C, MobilityMatters.Specs.TeamExploresBy (agentPosition e) r := by
  classical
  obtain ⟨N1, hN1⟩ := ar1 c c' hcc
  refine ⟨combine u₁ u₂, max C₂ ((Finset.range (max (max 2 N₀) N1)).sup F), ?_⟩
  intro w hw hcl
  set N := max (max 2 N₀) N1 with hN
  set C := max C₂ ((Finset.range N).sup F) with hC
  -- the facts of the instance
  have hinjL : Function.Injective w.labels := hw.2.1
  have hlt : ∀ i, w.labels i < w.team + w.labelBound := hw.2.2.1
  have hroot : ∀ a c, w.start a = w.start c := hw.2.2.2.2.1
  have hconn : w.H.Connected := hw.2.2.2.2.2.1
  have hn1 : 1 ≤ w.n := Fin.pos (w.start ⟨0, w.hteam⟩)
  have hA : (CP u₁ u₂ w.team).agents = w.team := Nat.max_eq_right w.hteam
  -- the agent of least label
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ
    (fun a : Fin (CP u₁ u₂ w.team).agents => w.labels (Fin.cast hA a))
    ⟨⟨0, by rw [hA]; exact w.hteam⟩, Finset.mem_univ _⟩
  have hmin : ∀ a, decide (∀ c, w.labels (Fin.cast hA a) ≤ w.labels (Fin.cast hA c)) = true ↔
      a = m := by
    intro a
    rw [decide_eq_true_iff]
    constructor
    · intro h
      have := le_antisymm (h m) (hm a (Finset.mem_univ _))
      have := hinjL this
      exact Fin.cast_injective hA this
    · rintro rfl c; exact hm c (Finset.mem_univ _)
  -- role 1: the agent `m` alone
  have h1' : (RP u₁ u₂ true 1).agents = 1 := Nat.max_self 1
  let emb1 : Fin (RP u₁ u₂ true 1).agents → Fin (CP u₁ u₂ w.team).agents := fun _ => m
  have inj1 : Function.Injective emb1 := by
    intro a b _; apply Fin.ext
    have ha := lt_of_lt_of_eq a.isLt h1'; have hb := lt_of_lt_of_eq b.isLt h1'; omega
  have hr1 : ∀ a, (a = m ↔ ∃ j, emb1 j = a) := fun a =>
    ⟨fun h => ⟨⟨0, by rw [h1']; omega⟩, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  have ok1 : { parts_large_local with
      team := MobilityMatters.Assemble.GraphAgents.Assumptions.Family.Team.Any.meaning
      }.instanceOk axes_large_local (subW w 1 le_rfl hA h1' emb1 (w.team + w.labelBound)) := by
    refine ⟨le_rfl, ?_, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, fun _ _ => rfl, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, le_rfl, hw.2.2.2.2.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.2.2.2.1, trivial⟩
    · intro a b _; apply Fin.ext; have ha := a.isLt; have hb := b.isLt
      change a.val < 1 at ha; change b.val < 1 at hb; omega
    · intro i
      have := hlt (Fin.cast hA (emb1 (Fin.cast h1'.symm i)))
      change w.labels _ < 1 + (w.team + w.labelBound)
      omega
  -- role 2: the other agents
  have role2 : 2 ≤ w.team → ∃ (hk : 1 ≤ w.team - 1)
      (h2' : (RP u₁ u₂ false (w.team - 1)).agents = w.team - 1)
      (emb2 : Fin (RP u₁ u₂ false (w.team - 1)).agents → Fin (CP u₁ u₂ w.team).agents),
      Function.Injective emb2 ∧ (∀ a, a ≠ m ↔ ∃ j, emb2 j = a) ∧
      parts_large_local.instanceOk axes_large_local
        (subW w (w.team - 1) hk hA h2' emb2 (w.labelBound + 1)) := by
    intro hk2
    have hk : 1 ≤ w.team - 1 := by omega
    have h2' : (RP u₁ u₂ false (w.team - 1)).agents = w.team - 1 := Nat.max_eq_right hk
    have hmlt : m.val < w.team := lt_of_lt_of_eq m.isLt hA
    let emb2 : Fin (RP u₁ u₂ false (w.team - 1)).agents → Fin (CP u₁ u₂ w.team).agents :=
      fun j => if j.val < m.val then ⟨j.val, by have := lt_of_lt_of_eq j.isLt h2'; omega⟩
        else ⟨j.val + 1, by have := lt_of_lt_of_eq j.isLt h2'; omega⟩
    have hemb : ∀ j, (emb2 j).val = if j.val < m.val then j.val else j.val + 1 := by
      intro j; simp only [emb2]; split_ifs <;> rfl
    have inj2 : Function.Injective emb2 := by
      intro a b hab
      have := congrArg Fin.val hab
      rw [hemb, hemb] at this
      apply Fin.ext
      split_ifs at this <;> omega
    have hr2 : ∀ a, a ≠ m ↔ ∃ j, emb2 j = a := by
      intro a
      constructor
      · intro ha
        have ha' : a.val ≠ m.val := fun h => ha (Fin.ext h)
        have hat : a.val < w.team := lt_of_lt_of_eq a.isLt hA
        by_cases hlt' : a.val < m.val
        · refine ⟨⟨a.val, by rw [h2']; omega⟩, Fin.ext ?_⟩
          rw [hemb]; simp [hlt']
        · refine ⟨⟨a.val - 1, by rw [h2']; omega⟩, Fin.ext ?_⟩
          rw [hemb]; dsimp only; split_ifs <;> omega
      · rintro ⟨j, rfl⟩ h
        have := congrArg Fin.val h
        rw [hemb] at this
        split_ifs at this <;> omega
    refine ⟨hk, h2', emb2, inj2, hr2, ?_⟩
    have hnk : w.n ≤ w.team - 1 := by
      by_cases hn2 : 2 ≤ w.n
      · have := ar2 c (by linarith) w.n _ w.team hn2 (depth_pos hconn hn2) hcl
        omega
      · omega
    refine ⟨hk, ?_, ?_, ⟨hk, le_rfl, fun _ => rfl⟩, fun _ _ => rfl, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hnk, hw.2.2.2.2.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.2.2.2.2.1, trivial⟩
    · intro a b hab
      exact Fin.cast_injective _ (inj2 (Fin.cast_injective hA (hinjL hab)))
    · intro i
      have := hlt (Fin.cast hA (emb2 (Fin.cast h2'.symm i)))
      change w.labels _ < (w.team - 1) + (w.labelBound + 1)
      omega
  have hrange1 : ∀ (e : CRun u₁ u₂ w w.team),
      (∀ a, cRole e a = decide (∀ c, w.labels (Fin.cast hA a) ≤ w.labels (Fin.cast hA c))) →
      ∀ a, cRole e a = true ↔ ∃ j, emb1 j = a := fun e hcr a => by
    rw [hcr, hmin]; exact hr1 a
  have hrange2 : ∀ (e : CRun u₁ u₂ w w.team),
      (∀ a, cRole e a = decide (∀ c, w.labels (Fin.cast hA a) ≤ w.labels (Fin.cast hA c))) →
      ∀ (emb2 : Fin (RP u₁ u₂ false (w.team - 1)).agents → Fin (CP u₁ u₂ w.team).agents),
      (∀ a, a ≠ m ↔ ∃ j, emb2 j = a) → ∀ a, cRole e a = false ↔ ∃ j, emb2 j = a := by
    intro e hcr emb2 hr a
    rw [← hr a, hcr, Ne, ← hmin a]
    simp
  obtain ⟨B1, hB1⟩ := (h₁ _ ok1).1
  refine ⟨?_, ?_⟩
  · -- the registers
    have key : ∀ (B2 : ℕ), (∀ (hk2 : 2 ≤ w.team) (e : CRun u₁ u₂ w w.team), parts_large_local.timing.predicate e.sched →
        e.conf 0 = parts_large_local.initialConf w (CP u₁ u₂ w.team) hA →
        parts_large_local.execOk axes_large_local w hA e → ∀ s i, i ≠ m →
          (CP u₁ u₂ w.team).regBits (cLt e (s + 1) i).reg ≤ B2) →
        BddAbove ((CP u₁ u₂ w.team).regBits '' parts_large_local.usedRegs axes_large_local w
          (CP u₁ u₂ w.team)) := by
      intro B2 hB2
      refine ⟨max B1 B2, ?_⟩
      rintro _ ⟨r, ⟨h, e, t, i, hT, h0, hex, -, -, rfl⟩, rfl⟩
      obtain ⟨hsync, hrole, hcr, hreg0⟩ := run_facts e h hT h0 hex hroot
      cases t with
      | zero =>
        change Nat.size (cLt e 0 i).reg ≤ _
        rw [hreg0]; simp
      | succ s =>
        by_cases hi : i = m
        · subst hi
          have hj := projRun_reg e true 1 le_rfl (fun _ => w.start ⟨0, w.hteam⟩)
            (subLabels w hA h1' emb1) (w.team + w.labelBound) emb1 hsync hex.1
            (hrange1 e hcr) hrole s ⟨0, by rw [h1']; omega⟩
          change (CP u₁ u₂ w.team).regBits (cLt e (s + 1) (emb1 ⟨0, by rw [h1']; omega⟩)).reg ≤ _
          rw [hj]
          exact le_trans (hB1 ⟨_, proj_reg_mem e hA hT h0 hex hroot true 1 le_rfl _ emb1 h1' inj1
            (hrange1 e hcr) (s + 1) _, rfl⟩) (le_max_left _ _)
        · have hk2 : 2 ≤ w.team := by
            by_contra hk
            apply hi; apply Fin.ext
            have := lt_of_lt_of_eq i.isLt hA; have := lt_of_lt_of_eq m.isLt hA; omega
          exact le_trans (hB2 hk2 e hT h0 hex s i hi) (le_max_right _ _)
    by_cases hk2 : 2 ≤ w.team
    · obtain ⟨hk, h2', emb2, inj2, hr2, ok2⟩ := role2 hk2
      obtain ⟨B2, hB2⟩ := (h₂ _ ok2).1
      refine key B2 ?_
      intro _ e hT h0 hex s i hi
      obtain ⟨hsync, hrole, hcr, -⟩ := run_facts e hA hT h0 hex hroot
      obtain ⟨j, rfl⟩ := (hr2 i).1 hi
      have hj := projRun_reg e false (w.team - 1) hk (fun _ => w.start ⟨0, w.hteam⟩)
        (subLabels w hA h2' emb2) (w.labelBound + 1) emb2 hsync hex.1
        (hrange2 e hcr emb2 hr2) hrole s j
      rw [hj]
      exact hB2 ⟨_, proj_reg_mem e hA hT h0 hex hroot false _ hk _ emb2 h2' inj2
        (hrange2 e hcr emb2 hr2) (s + 1) j, rfl⟩
    · exact key 0 (fun h => absurd h hk2)
  · -- the exploration
    intro h e hT h0 hex
    obtain ⟨hsync, hrole, hcr, -⟩ := run_facts e h hT h0 hex hroot
    by_cases hnN : w.n < N
    · obtain ⟨r, hr, hexp⟩ := (h₁ _ ok1).2 h1'
        (projRun e true 1 le_rfl (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h1' emb1)
          (w.team + w.labelBound) emb1) (fun _ => rfl)
        (projRun_init e true 1 le_rfl _ emb1 hA h1' h0 hroot)
        (projRun_execOk e true 1 le_rfl _ emb1 hA h1' hsync hex inj1 (hrange1 e hcr) hrole)
      refine ⟨r, ?_, explores_of_proj _ _ emb1 (fun _ _ => rfl) r hexp⟩
      have h1 : F w.n ≤ (Finset.range N).sup F := Finset.le_sup (Finset.mem_range.2 hnN)
      have h2 : (Finset.range N).sup F ≤ C := le_max_right _ _
      have hr' : r ≤ F w.n := hr
      calc r ≤ C := by omega
        _ ≤ C * MobilityMatters.Assemble.CollaborativeExploration.depth w + C := Nat.le_add_left _ _
    · have hnN' : N ≤ w.n := by omega
      have hn2 : 2 ≤ w.n := by omega
      have hN0 : N₀ ≤ w.n := by omega
      have hN1' : N1 ≤ w.n := by omega
      have hd := depth_pos hconn hn2
      have hk := ar2 c (by linarith) w.n _ w.team hn2 hd hcl
      obtain ⟨hk1, h2', emb2, inj2, hr2, ok2⟩ := role2 (by omega)
      have hcl2 : (MobilityMatters.Assemble.CollaborativeExploration.depth w : ℝ) * (w.n : ℝ) ^ c' ≤
          ((w.team - 1 : ℕ) : ℝ) := by
        have := ar3 c c' hc' w.n _ w.team hn1 hd (hN1 _ hN1') hcl
        rw [Nat.cast_sub (by omega)]; simpa using this
      obtain ⟨r, hr, hexp⟩ := (h₂ _ ok2).2 hcl2 hN0 h2'
        (projRun e false (w.team - 1) hk1 (fun _ => w.start ⟨0, w.hteam⟩) (subLabels w hA h2' emb2)
          (w.labelBound + 1) emb2) (fun _ => rfl)
        (projRun_init e false (w.team - 1) hk1 _ emb2 hA h2' h0 hroot)
        (projRun_execOk e false (w.team - 1) hk1 _ emb2 hA h2' hsync hex inj2
          (hrange2 e hcr emb2 hr2) hrole)
      refine ⟨r, ?_, explores_of_proj _ _ emb2 (fun _ _ => rfl) r hexp⟩
      have hr' : r ≤ C₂ * MobilityMatters.Assemble.CollaborativeExploration.depth w + C₂ := hr
      have hC2 : C₂ ≤ C := le_max_left _ _
      calc r ≤ C₂ * MobilityMatters.Assemble.CollaborativeExploration.depth w + C₂ := hr'
        _ ≤ C * MobilityMatters.Assemble.CollaborativeExploration.depth w + C :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hC2) hC2

end MobilityMatters.Survey.CollaborativeExploration.LargeLocalRoundUpperCombine
