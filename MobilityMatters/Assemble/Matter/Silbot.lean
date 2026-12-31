module

public import MobilityMatters.Assemble.Matter.Amoebot.Base
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots
public import MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine
public import MobilityMatters.Formalization.TeamFromInstance.Core
public import MobilityMatters.Survey.LeaderElectionAmoebots.Goal
public import MobilityMatters.Survey.ShapeFormationAmoebots.Goal

@[expose] public section

/-!
# Silent particles (SILBOT) on the triangular lattice

Hub task 145 (Step-1 contract of 28 Nov 2026, four parts; coordinator return rulings of
28 Nov 2026 and 29 Nov 2026). Opt-in semantics: nothing here changes `Matter/LCM.lean`, the amoebot
assembler or the `weak` scheduler; models are routed here by the coordinator's Step 2b.

## Source clauses and their Lean reading

| Source clause | Lean | Status |
|---|---|---|
| "a particle can determine ... if a node is empty or occupied by a CONTRACTED particle, or occupied by an EXPANDED particle, for each node in its 2-hop visibility range ... if an edge is occupied" (DAngelo2020Silent p. 207621-2; Navarra2023Line PDF p. 3) | `View`, `look` with `Sensing.twoHop` | defined |
| one hop only: "assuming just one hop visibility" (Navarra2025Scattering §4, PDF p. 5, Thm 4) | `Sensing.twoHop = false` hides `far`; `visibility_difference` | proved |
| exterior awareness: "CONT, EXP, IN or OUT ... an IN node is an empty node that is part of a hole; an OUT node is an exterior empty node" (DAngelo2020Silent Def. 3, p. 207629) | `cell` with `Sensing.exterior`; `empty_readings`; `exterior_changes_decision` (same run, the decision and the verdict change with IN/OUT sensing) | proved |
| expansion toward an occupied node: "Note that node u may still be occupied by another particle. If the other particle leaves node u in the future, the expanded particle will contract into node u" (DAngelo2020Silent p. 207622); "if node u is already occupied by another particle then the expanded one will reach u only if u becomes empty" (Navarra2023Line PDF p. 3; Navarra2025Scattering §2 PDF p. 2) | `moveShape`, `expand_on_free_edge`: only the edge must be free (rule 1: "if the edge (v, w) is unoccupied", DAngelo2020Silent p. 207623) | proved |
| forced contraction, no revocation: "always contracts to w ... if w is not occupied. If w is occupied, then the particle does not change state or location" (rule 2, p. 207623); "cannot revoke its expansion once committed" (p. 207622) | `contract_forced`, `contract_blocked` | proved |
| semi-occupied: "node w is semi-occupied ... a configuration is connected if the set of nodes that are either occupied or semi-occupied form a connected subgraph" (DAngelo2020Silent p. 207623) | `semiOccupied`, `support`, `support_eq_occupiedNodes`, `semiOccupied_connects` | proved |
| non-atomic, stale decisions: "there can be delays between the actions of sensing the surroundings, computing the next decision ..., executing the decision" (Navarra2023Line PDF p. 3); "if a particle expands toward an empty cell and this, in the meantime, becomes occupied, the movement is not realized" (DAngelo2020Silent p. 207621) | `State.step`: decision fixed at Look, physics read at Move; `stale_lifecycle` | proved |
| conflicts: "exactly one of the particles (arbitrarily chosen by the scheduler) succeeds" (p. 207623) | the order of Move events; `Run.valid` | proved |
| fairness: "activated within finite time and infinitely often" (p. 207621) | `Fair` | defined |
| ED-Async: "a contracted particle is activated if it is (or becomes) neighboring to at least another particle ... The duration of an activation ... remains in the decision of the adversary as well as the activation of expanded particles ... clearly more general than the synchronous case where all particles are always active" (Navarra2025Scattering §4, PDF p. 5); Lemma 2 proof (PDF p. 6): "when p is contracted, it expands leftward as soon as its (rightward) neighboring node along S is occupied" | **state-triggered** (coordinator ruling of 22 Dec 2026, which replaces the change-triggered ruling of 29 Nov 2026): `TriggerAt` (at every time at which the contracted particle has a neighbour, `triggerAt_iff`), `Owed` (pending until a Look serves it; it renews after every Look while a neighbour is present, and stays payable after the neighbour left), `EDGuard`, **the reading of the row is `EDAtOnce`** (coordinator rulings of 29 and 30 Dec 2026, D6 of audit 134): "we consider the ED-Async schedule where a contracted particle is activated as soon as it is (or becomes) neighboring to at least another particle" (§4.1, PDF p. 6). It is read on the state: only a contracted particle that has a neighbour now looks, and a batch of consecutive moves (moves that happen together) starts only when no inactive contracted particle has a neighbour. `EventDriven` ("later": the adversary chooses the delay) is kept, `eventDrivenLaterReading`, with no row bound to it; hub task 6100 proves that no program scatters every start under it (`every_program_fails`) | proved for `EDAtOnce`: `EDAtOnce.no_isolated_look`, `extRun_atOnce` (every guarded finite prefix extends to an admitted run), `every_program_admitted`, `synchronous_round_admitted`; witnesses `prompt_trace` (a run with a movement that ends scattered), `together_admitted`, `quiet_admitted`, `static_once_rejected`, `static_neighbour_rejected`, `isolated_look_rejected`, `delayed_run_rejected`; for "later": `EventDriven.stateTriggered`, `eventDriven_of_fair`, `EDGuard.isolated_never_looks`, `EventDriven.look_after_departure`, `ed_trace` (delayed activation), `static_reactivation_admitted` |
| the two readings are not comparable by inclusion: "later" owes a Look also to a particle whose neighbour left while it held a decision, "as soon as" forbids that Look | `prompt_not_later` (an admitted run of `eventDrivenReading` that is not one of `eventDrivenLaterReading`), `delayed_run_rejected` with `ed_trace` (the converse) | proved |
| leaders: Def. 1, p. 207623 (one, two or three mutually adjacent contracted particles) | `leaderGoal`, `leaderAt_iff` (= `GoalSilbotLeaders`) | proved |
| line: "contracted, connected and aligned" (Navarra2023Line Def. 2, PDF p. 4) | `lineReading`, `line_bridge` (= `ExecGoalAxisLineAt`, task 316); `line_turn_trace` (admitted run with an expansion and a contraction ending in a line), `line_flee_fails` (admitted run that never forms a line), `line_stay_solves`, `line_expand_fails` | proved |
| scattering (Navarra2025Scattering Def. 4) | `scatteringReading`, `scatter_bridge` (= the family goal) | proved |
| coating (#132 D11/D12) | `coatingReading`, `coat_bridge` (= the family goal) | proved; no objects in the physics |
| coating sensing: "particles have the so called exterior awareness ... A particle can distinguish whether a node v within its visibility range is cont, exp, in, out or obj" (Navarra2023Coating §2, PDF pp. 4-5, LIPIcs 25:4-25:5) | `coatingReading.sensing = ⟨true,true⟩`: two hops and IN/OUT, **from this coating source clause** (ruling of 29 Nov 2026: IN/OUT is opt-in, kept only where a source gives it); the leader readings without holes, the line and the scattering readings have no IN/OUT | defined |
| holes: the plain and the exterior-aware hole class | `holeClass`; `holeQuestion` (`QuestionOnT` over `holesPlain`), `holeQuestionExterior` (over `holesExterior`), `holeClaimExterior` (its negation, `holeQuestionExterior_iff`); routing stays on the survey-data decision | defined |
| ED time: rounds under event-driven activation | `EDAtOnceEpoch`, the epoch of the row (ruling of 30 Dec 2026): every inactive particle that has a neighbour or is expanded completes a Look and a Move, or is at some time of the epoch contracted, inactive and without a neighbour; every held decision is executed. `EDEpoch` (ruling of 29 Nov 2026, over `Owed`) is kept for "later"; `Readings.epoch` | proved: `EDAtOnce.exists_epoch`, `EDAtOnce.exists_rounds` (on every run of the reading every number of rounds is completed), `prompt_epoch_served` (the first round of the run of `prompt_trace` ends at 6; `Epoch` never completes after 6 on that run); under "later" `ed_epoch_served` |
| movements: Navarra2023Line Lemma 1 (PDF p. 9) and Navarra2025Scattering Thm 3 count node-to-node *movements* | `movements` ≤ `work` (`movements_le_work`); `work` counts expansions and contractions, as `Matter/LCM.lean` (§"The work of the actions": "An expansion or a contraction costs one move") and the survey measure "total expansions and contractions (work)" | partial (see below) |

## Bridge to the existing engine, and where this one diverges

The shapes are the `Matter.Amp` of `Matter/LCM.lean` (head = the occupied node, tail = the
target of the occupied edge), and `support_eq_occupiedNodes` identifies occupied plus
semi-occupied nodes with `Matter.occupiedNodes`. The goals are the existing ones:
`leaderAt_iff`, `line_bridge`, `scatter_bridge`, `coat_bridge` prove that each reading judges a
shape sequence exactly as the existing goal judges an amoebot execution with the same shapes
(`Traces`). The engine diverges from the existing one in four places only:
1. **Physics** (`Matter.moveFrom`, `Matter/LCM.lean` l.225-247): there an expansion needs an
   empty target node and contraction is a chosen action (head, tail, handover); here the target
   may be occupied (only the edge must be free) and contraction is forced (`moveShape`).
2. **View** (`Matter.lookFrom`, l.199-212): there one hop, own/other/empty; here one or two
   hops, occupied edges, optional IN/OUT (`look`).
3. **Scheduler** (`Common/Async.lean` l.30-38, 133-135, used by `Weak/Async.lean`): there the
   Move applies the stale action *in the world seen at the last Look* (`AState.seen`), so a
   particle could contract into a node occupied since its Look; here the decision is fixed at
   the Look and the physics is read at the Move (`State.step`), as the sources require.
4. **Rounds**: `Epochs` (every particle looked and then moved, p. 207622) on SILBOT events,
   instead of `MatterEpochs` on rounds of the old engine; under ED-Async `EDAtOnceEpoch`
   (`Readings.epoch`), since untriggered particles never look.

## Time under event-driven activation

`time` counts greedy rounds (`Rounds`) of `Readings.epoch`: `Epoch` for the fair readings and
`EDAtOnceEpoch` for `eventDrivenReading`. With `Epoch`, an ED run in which some contracted particle
is isolated from some time on (`quiet_admitted`, `prompt_trace`) completes only finitely many
epochs, so a success after them would not be timed. With `EDAtOnceEpoch` a round ends once every
inactive particle that has a neighbour or is expanded, and every held decision, has been served or
excused (an epoch may start inside a batch of moves, whose later moves can remove the last
neighbour); every run of the reading completes every number of rounds (`EDAtOnce.exists_rounds`). Rows the
ED model can carry: the `time finite` component of the result row
`obligation_Navarra2025Scattering_event_driven_0` (Thm 6 / Cor. 2, "no bound on rounds or
moves"), read as finitely many ED rounds. It carries no round bound or lower bound in the
source's rounds: the source defines none for ED-Async (its optimality `time` is "unknown" and
the open question asks for one), so a quantitative time row over `EDAtOnceEpoch` would be a new
reading, not the source's.

## Declared deviations
- Edges sensed are those with an endpoint within one hop (`nearEdge`, `farEdge`).
- ED neighbourhood is read on occupied (head) nodes: an expansion does not make a new
  neighbour; the contraction into a node does. A particle that completes its own movement
  next to others is triggered ("becomes neighboring"), as is every contracted particle that
  has a neighbour ("is neighboring"). Under `EDAtOnce` only inactive particles count.
- `EDAtOnce` reads consecutive Move events as simultaneous (one batch). Without this, two
  neighbours could not move in the same round, although ED-Async "is clearly more general than the
  synchronous case" (Navarra2025Scattering §4, PDF p. 5).
- IN/OUT is read on the holes of the occupied nodes: a semi-occupied node is empty (Def. 3
  classifies every visible node as CONT, EXP, IN or OUT, and holes are regions "delimited by
  particles", p. 207621, as for "simply connected", p. 207623).
- No objects/obstacles in the physics: the coating reading reads the object in the goal only
  (object sensing and blocking belong to the object-aware engine follow-up). In particular the
  `obj` reading of Navarra2023Coating §2 is absent, and holes are those of the occupied nodes
  alone: an empty node enclosed partly by the object (a hole in the source: "enclosed by
  particles and possibly by the object") reads OUT.
- Frames are fixed per particle; an expanded particle's program output has no effect.
- `work` counts expansions and contractions (library convention); the sources count movements.
  `movements ≤ work` is proved; `work ≤ 2 * movements + n` (needed to carry an O(n²) movement
  bound to `work`) is not proved here.
-/

namespace MobilityMatters.Assemble.Matter.Silbot

open MobilityMatters MobilityMatters.Matter Formalization
open Survey.LeaderElectionAmoebots
open scoped Classical
noncomputable section

abbrev Shape := Amp
variable {ι : Type} [DecidableEq ι]

def occupiedAt (c : ι → Shape) (x : Node) := ∃ i, (c i).head = x

def Uses (s : Shape) (x y : Node) : Prop :=
  (s.head = x ∧ s.tail = some y) ∨ (s.head = y ∧ s.tail = some x)

def edgeOccupied (c : ι → Shape) (x y : Node) := ∃ i, Uses (c i) x y

def semiOccupied (c : ι → Shape) (x : Node) :=
  ¬ occupiedAt c x ∧ ∃ i, (c i).tail = some x

def support (c : ι → Shape) : Set Node := {x | occupiedAt c x ∨ semiOccupied c x}

omit [DecidableEq ι] in
theorem support_eq_occupiedNodes (c : ι → Shape) : support c = occupiedNodes c := by
  ext x
  change (occupiedAt c x ∨ semiOccupied c x) ↔ ∃ i, x ∈ (c i).occupied
  constructor
  · rintro (⟨i, rfl⟩ | ⟨_, i, hi⟩)
    · exact ⟨i, Amp.mem_occupied_head _⟩
    · exact ⟨i, Amp.mem_occupied_tail _ _ hi⟩
  · rintro ⟨i, hi⟩
    by_cases hx : occupiedAt c x
    · exact Or.inl hx
    · right
      refine ⟨hx, i, ?_⟩
      have hn : x ≠ (c i).head := fun h => hx ⟨i, h.symm⟩
      cases ht : (c i).tail <;> simp_all [Amp.occupied]

def Compatible (a b : Shape) := a.head ≠ b.head ∧
  ∀ x y, Uses a x y → ¬ Uses b x y

def Valid (c : ι → Shape) := (∀ i, (c i).WellFormed) ∧
  ∀ i j, i ≠ j → Compatible (c i) (c j)

structure Sensing where
  twoHop : Bool
  exterior : Bool

inductive Cell where
  | hidden | empty | emptyIn | emptyOut | contracted | expanded
  deriving DecidableEq

structure View where
  near : ZMod 6 → Cell
  far : ZMod 6 → ZMod 6 → Cell
  nearEdge : ZMod 6 → Bool
  farEdge : ZMod 6 → ZMod 6 → Bool

def cell (s : Sensing) (c : ι → Shape) (x : Node) : Cell :=
  if ∃ i, (c i).head = x ∧ (c i).contracted then .contracted
  else if occupiedAt c x then .expanded
  else if s.exterior then
    if IsHoleNode (occupiedAt c) x then .emptyIn else .emptyOut
  else .empty

omit [DecidableEq ι] in
/-- An empty site has one plain reading and two exterior-aware readings. -/
theorem empty_readings (c : ι → Shape) (x : Node) (h : ¬ occupiedAt c x) (two : Bool) :
    cell ⟨two,false⟩ c x = .empty ∧
    cell ⟨two,true⟩ c x = (if IsHoleNode (occupiedAt c) x then .emptyIn else .emptyOut) := by
  have hn : ¬ ∃ i, (c i).head = x ∧ (c i).contracted := fun ⟨i,hi,_⟩ => h ⟨i,hi⟩
  simp [cell,h,hn]

def look (s : Sensing) (c : ι → Shape) (i : ι) (o : LocalOrientation) : View :=
  let n := (c i).neighbour o
  let f := fun d e => n d + dirVec (o.toGlobal e)
  { near := fun d => cell s c (n d)
    far := fun d e => if s.twoHop then cell s c (f d e) else .hidden
    nearEdge := fun d => decide (edgeOccupied c (c i).head (n d))
    farEdge := fun d e => s.twoHop && decide (edgeOccupied c (n d) (f d e)) }

omit [DecidableEq ι] in
theorem visibility_difference (c : ι → Shape) (i : ι) (o : LocalOrientation) (d e : ZMod 6) :
    (look ⟨false,false⟩ c i o).far d e ≠ (look ⟨true,false⟩ c i o).far d e := by
  simp [look, cell]
  split <;> simp_all
  split <;> decide

inductive Action where
  | stay | expand (d : ZMod 6)
abbrev Program := View → Action

inductive Decision where
  | stay | toward (target : Node)
  deriving DecidableEq

def resolve (s : Shape) (o : LocalOrientation) : Action → Decision
  | .stay => .stay
  | .expand d => .toward (s.neighbour o d)

def moveShape (c : ι → Shape) (i : ι) (a : Decision) : Shape :=
  match (c i).tail, a with
  | some w, _ => if occupiedAt c w then c i else ⟨w, none⟩
  | none, .stay => c i
  | none, .toward w =>
    if lattice.Adj (c i).head w ∧ ¬ edgeOccupied c (c i).head w
    then ⟨(c i).head, some w⟩ else c i

omit [DecidableEq ι] in
theorem contract_blocked (c : ι → Shape) (i : ι) (w : Node) (a : Decision)
    (ht : (c i).tail = some w) (hw : occupiedAt c w) : moveShape c i a = c i := by
  simp [moveShape, ht, hw]

omit [DecidableEq ι] in
theorem contract_forced (c : ι → Shape) (i : ι) (w : Node) (a : Decision)
    (ht : (c i).tail = some w) (hw : ¬ occupiedAt c w) : moveShape c i a = ⟨w, none⟩ := by
  simp [moveShape, ht, hw]

omit [DecidableEq ι] in
/-- No target-node emptiness premise: the edge alone must be free. -/
theorem expand_on_free_edge (c : ι → Shape) (i : ι) (w : Node)
    (ht : (c i).contracted) (ha : lattice.Adj (c i).head w)
    (hf : ¬ edgeOccupied c (c i).head w) :
    moveShape c i (.toward w) = ⟨(c i).head, some w⟩ := by
  simp [moveShape, show (c i).tail = none from ht, ha, hf]

private theorem valid_update {c : ι → Shape} (hc : Valid c) (i : ι) (s : Shape)
    (hs : s.WellFormed) (hk : ∀ j, j ≠ i → Compatible s (c j)) :
    Valid (Function.update c i s) := by
  classical
  constructor
  · intro j
    by_cases h : j = i <;> simp [Function.update, h, hs, hc.1]
  · intro j k h
    by_cases hj : j = i
    · subst j
      simpa [Function.update, h.symm] using hk k h.symm
    by_cases hh : k = i
    · subst k
      have hh := hk j hj
      simp only [Function.update_of_ne hj, Function.update_self]
      exact ⟨hh.1.symm, fun x y b a => hh.2 x y a b⟩
    simpa [Function.update, hj, hh] using hc.2 j k h

theorem valid_move {c : ι → Shape} (hc : Valid c) (i : ι) (a : Decision) :
    Valid (Function.update c i (moveShape c i a)) := by
  have same : Valid (Function.update c i (c i)) := by simpa using hc
  cases ht : (c i).tail with
  | some w =>
    by_cases hw : occupiedAt c w
    · rwa [contract_blocked c i w a ht hw]
    rw [contract_forced c i w a ht hw]
    apply valid_update hc i ⟨w, none⟩ trivial
    intro j _
    exact ⟨fun h => hw ⟨j,h.symm⟩, by simp [Uses]⟩
  | none =>
    cases a with
    | stay => simpa [moveShape, ht] using same
    | toward w =>
      by_cases he : lattice.Adj (c i).head w ∧ ¬ edgeOccupied c (c i).head w
      · rw [expand_on_free_edge c i w ht he.1 he.2]
        apply valid_update hc i ⟨(c i).head, some w⟩ he.1
        intro j hj
        refine ⟨(hc.2 i j hj.symm).1, ?_⟩
        intro x y h h'
        rcases h with ⟨rfl,hy⟩ | ⟨rfl,hx⟩
        · cases Option.some.inj hy
          exact he.2 ⟨j,h'⟩
        · cases Option.some.inj hx
          exact he.2 ⟨j,h'.elim Or.inr Or.inl⟩
      · simpa [moveShape, ht, he] using same

structure State (ι : Type) where
  shape : ι → Shape
  pending : ι → Option Decision

inductive Event (ι : Type) where
  | idle | look (i : ι) | move (i : ι)
  deriving DecidableEq

def State.step (s : State ι) (P : Program) (sig : Sensing) (o : ι → LocalOrientation) :
    Event ι → State ι
  | .idle => s
  | .look i => if s.pending i = none then
      {s with pending := Function.update s.pending i (some (resolve (s.shape i) (o i) (P (look sig s.shape i (o i)))))} else s
  | .move i => match s.pending i with
    | none => s
    | some a => ⟨Function.update s.shape i (moveShape s.shape i a),
        Function.update s.pending i none⟩

structure Run (ι : Type) where
  ev : ℕ → Event ι
  orient : ι → LocalOrientation

def Run.state (r : Run ι) (P : Program) (sig : Sensing) (init : ι → Shape) : ℕ → State ι
  | 0 => ⟨init, fun _ => none⟩
  | t+1 => (r.state P sig init t).step P sig r.orient (r.ev t)

theorem Run.valid (r : Run ι) (P : Program) (sig : Sensing) {init : ι → Shape}
    (hi : Valid init) (t : ℕ) : Valid (r.state P sig init t).shape := by
  induction t with
  | zero => exact hi
  | succ t ih =>
    simp only [Run.state]
    cases r.ev t with
    | idle => exact ih
    | look i => simp only [State.step]; split <;> exact ih
    | move i => simp only [State.step]; split <;> first | exact ih | exact valid_move ih _ _

def Fair (r : Run ι) := ∀ i t, (∃ u ≥ t, r.ev u = .look i) ∧ (∃ u ≥ t, r.ev u = .move i)

/-- A complete activation lies inside [a,b). Phase discipline excludes ignored events. -/
def Epoch (r : Run ι) (a b : ℕ) := a < b ∧
  ∀ i, ∃ l ≥ a, ∃ m > l, m < b ∧ r.ev l = .look i ∧ r.ev m = .move i

/-- Greedy round boundaries for an epoch predicate `E`: each round ends at the first time its
epoch is complete, which prevents extending a round arbitrarily. -/
inductive Rounds (E : ℕ → ℕ → Prop) : ℕ → ℕ → Prop
  | zero : Rounds E 0 0
  | next {k a b} : Rounds E k a → E a b →
      (∀ u < b, ¬ E a u) → Rounds E (k+1) b

/-- Greedy round boundaries of `Epoch`: `k` epochs end at `b`. -/
abbrev Epochs (r : Run ι) := Rounds (Epoch r)

/-- The state "a contracted particle with a neighbour" (heads on adjacent nodes). Under the
state-triggered reading this is exactly the ED trigger (`triggerAt_iff`). -/
def Triggered (c : ι → Shape) (i : ι) := (c i).contracted ∧
  ∃ j, i ≠ j ∧ lattice.Adj (c i).head (c j).head

abbrev History (ι : Type) := ℕ → State ι

def Phased (r : Run ι) (s : History ι) := ∀ t i,
  (r.ev t = .look i → (s t).pending i = none) ∧
  (r.ev t = .move i → (s t).pending i ≠ none)

/-- `j` is a **neighbour** of `i`: the two particles occupy adjacent nodes. -/
def Nbr (c : ι → Shape) (i j : ι) := i ≠ j ∧ lattice.Adj (c i).head (c j).head

/-- **The ED trigger** at time `t`: the contracted `i` has a neighbour. State-triggered
(coordinator ruling of 22 Dec 2026, replacing the change-triggered ruling of 29 Nov 2026):
"a contracted particle is activated if it is (or becomes) neighboring to at least another
particle" (Navarra2025Scattering §4, PDF p. 5). A neighbour that stays put triggers at every
time, so the schedule in which all particles with a neighbour are always active is admitted
(ED-Async "is clearly more general than the synchronous case where all particles are always
active", ibid.). -/
def TriggerAt (s : History ι) (t : ℕ) (i : ι) := ((s t).shape i).contracted ∧
  ∃ j, Nbr (s t).shape i j

/-- **A pending activation**: `i` was triggered at some `u ≤ t` and has not looked since. The
trigger stays payable until a Look serves it, even if the neighbour has left meanwhile;
after a Look a new activation is owed as soon as `i` is contracted next to a particle. -/
def Owed (r : Run ι) (s : History ι) (t : ℕ) (i : ι) :=
  ∃ u ≤ t, TriggerAt s u i ∧ ∀ v, u ≤ v → v < t → r.ev v ≠ .look i

/-- The adversary no longer activates contracted particles at will: a contracted particle
looks only to serve a pending trigger. -/
def EDGuard (r : Run ι) (s : History ι) := ∀ t i, r.ev t = .look i →
  ((s t).shape i).contracted → Owed r s t i

/-- **ED-Async, state-triggered, "later" reading** (D6 of audit 134; coordinator ruling of
22 Dec 2026): the guard; every pending trigger is served by a later Look (a contracted
particle that keeps a neighbour is activated again and again, `EventDriven.stateTriggered`);
inactive expanded particles are activated; every pending decision is executed. The delay is
the adversary's. No row is bound to it (`eventDrivenReading` uses `EDAtOnce`, coordinator rulings of 29 and
30 Dec 2026): "The duration of an activation ... remains in the
decision of the adversary" (Navarra2025Scattering §4, PDF p. 5) is read as the time between Look
and Move, not as a delay before the Look. -/
def EventDriven (r : Run ι) (s : History ι) := EDGuard r s ∧
  (∀ t i, Owed r s t i → ∃ u ≥ t, r.ev u = .look i) ∧
  (∀ t i, (s t).pending i = none → ((s t).shape i).expanded → ∃ u ≥ t, r.ev u = .look i) ∧
  (∀ t i, (s t).pending i ≠ none → ∃ u ≥ t, r.ev u = .move i)

/-- The **state-based** clause: every inactive contracted particle with a neighbour is
activated again later. It follows from `EventDriven` (`EventDriven.stateTriggered`). -/
def StateTriggered (r : Run ι) (s : History ι) := ∀ t i, (s t).pending i = none →
  Triggered (s t).shape i → ∃ u ≥ t, r.ev u = .look i

omit [DecidableEq ι] in
/-- The trigger is the state "contracted with a neighbour", at every time. -/
theorem triggerAt_iff {s : History ι} {t : ℕ} {i : ι} :
    TriggerAt s t i ↔ Triggered (s t).shape i := Iff.rfl

omit [DecidableEq ι] in
theorem TriggerAt.triggered {s : History ι} {t : ℕ} {i : ι} (h : TriggerAt s t i) :
    Triggered (s t).shape i := h

omit [DecidableEq ι] in
/-- At the start a neighbour is a trigger ("is neighboring"). -/
theorem trigger_zero {s : History ι} {i : ι} (h : Triggered (s 0).shape i) : TriggerAt s 0 i := h

omit [DecidableEq ι] in
/-- A trigger is owed at once. -/
theorem TriggerAt.owed {r : Run ι} {s : History ι} {t : ℕ} {i : ι} (h : TriggerAt s t i) :
    Owed r s t i := ⟨t, le_rfl, h, fun _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩

omit [DecidableEq ι] in
/-- **ED-Async implies the state-based clause**: a contracted particle with a neighbour is
activated again later, also when the neighbour never moves. -/
theorem EventDriven.stateTriggered {r : Run ι} {s : History ι} (h : EventDriven r s) :
    StateTriggered r s := fun t i _ ht => h.2.1 t i (triggerAt_iff.2 ht).owed

omit [DecidableEq ι] in
/-- A fair run is event-driven if contracted particles look only next to another particle. -/
theorem eventDriven_of_fair {r : Run ι} {s : History ι} (hf : Fair r)
    (hg : ∀ t i, r.ev t = .look i → ((s t).shape i).contracted → Triggered (s t).shape i) :
    EventDriven r s :=
  ⟨fun t i hl hc => (triggerAt_iff.2 (hg t i hl hc)).owed, fun t i _ => (hf i t).1,
    fun t i _ _ => (hf i t).1, fun t i _ => (hf i t).2⟩

omit [DecidableEq ι] in
/-- A particle that owes nothing at `a` owes nothing as long as it is not triggered. -/
theorem not_owed_of_isolated {r : Run ι} {s : History ι} {a t : ℕ} {i : ι}
    (ho : ¬ Owed r s a i) (hat : a ≤ t)
    (hiso : ∀ v, a ≤ v → v ≤ t → ¬ Triggered (s v).shape i) : ¬ Owed r s t i := by
  rintro ⟨u, hu, htr, hno⟩
  rcases Nat.le_total a u with h | h
  · exact hiso u h hu htr
  · exact ho ⟨u, h, htr, fun v h1 h2 => hno v h1 (Nat.lt_of_lt_of_le h2 hat)⟩

omit [DecidableEq ι] in
/-- **An isolated contracted particle that owes nothing is never activated**: if `i` owes
nothing at `a` and has no neighbour while contracted during `[a,t]`, it does not look at `t`
as a contracted particle. -/
theorem EDGuard.isolated_never_looks {r : Run ι} {s : History ι} (hg : EDGuard r s)
    {a t : ℕ} {i : ι} (ho : ¬ Owed r s a i) (hat : a ≤ t)
    (hiso : ∀ v, a ≤ v → v ≤ t → ¬ Triggered (s v).shape i)
    (hc : ((s t).shape i).contracted) : r.ev t ≠ .look i :=
  fun hl => not_owed_of_isolated ho hat hiso (hg t i hl hc)

/-- The time `t` starts a batch of moves: no Move event comes directly before it. Consecutive
Move events are read as simultaneous moves. -/
def BatchStart (r : Run ι) (t : ℕ) := t = 0 ∨ ∀ k, r.ev (t-1) ≠ .move k

/-- **ED-Async, "as soon as"** (the reading of the row, `eventDrivenReading`; Navarra2025Scattering
§4.1, PDF p. 6: "activated as soon as it is (or becomes) neighboring to at least another
particle"; coordinator ruling of 30 Dec 2026). It reads the state only:
1. a contracted particle looks only while it has a neighbour;
2. when a batch of moves starts, no inactive contracted particle has a neighbour;
3. an inactive contracted particle with a neighbour looks later, or loses its neighbours;
4. an inactive expanded particle is activated;
5. every pending decision is executed. -/
def EDAtOnce (r : Run ι) (s : History ι) :=
  (∀ t i, r.ev t = .look i → ((s t).shape i).contracted → Triggered (s t).shape i) ∧
  (∀ t j, r.ev t = .move j → BatchStart r t →
    ∀ i, (s t).pending i = none → ¬ Triggered (s t).shape i) ∧
  (∀ t i, (s t).pending i = none → Triggered (s t).shape i →
    ∃ u ≥ t, r.ev u = .look i ∨ ¬ Triggered (s u).shape i) ∧
  (∀ t i, (s t).pending i = none → ((s t).shape i).expanded → ∃ u ≥ t, r.ev u = .look i) ∧
  (∀ t i, (s t).pending i ≠ none → ∃ u ≥ t, r.ev u = .move i)

/-- **An epoch of the "as soon as" reading on `[a,b)`** (coordinator ruling of 30 Dec 2026). Every
particle that at `a` is inactive and has a neighbour while contracted, or is expanded, completes an
activation in `[a,b)` (a Look, then a Move), unless at some time of `[a,b)` it is contracted,
inactive and without a neighbour: an epoch may start inside a batch of moves, and a later move of
the batch may remove the last neighbour. A particle holding a decision at `a` executes it in
`[a,b)`. -/
def EDAtOnceEpoch (r : Run ι) (s : History ι) (a b : ℕ) := a < b ∧ ∀ i,
  ((s a).pending i = none → (Triggered (s a).shape i ∨ ((s a).shape i).expanded) →
    (∃ l ≥ a, ∃ m > l, m < b ∧ r.ev l = .look i ∧ r.ev m = .move i) ∨
    ∃ u ≥ a, u < b ∧ (s u).pending i = none ∧ ((s u).shape i).contracted ∧
      ¬ Triggered (s u).shape i) ∧
  ((s a).pending i ≠ none → ∃ m ≥ a, m < b ∧ r.ev m = .move i)

/-- **An ED epoch on `[a,b)`, "later" reading** (coordinator ruling of 29 Nov 2026). Every particle that at `a`
is owed an activation (`Owed`: a pending trigger) or is expanded with no decision held
completes an activation in `[a,b)` (a Look, then a Move); a particle holding a decision at `a`
executes it (a Move) in `[a,b)`. Contracted particles that owe nothing and hold no decision are
exempt: under `EventDriven` they may never look (`quiet_admitted`), so `Epoch`, which
requires every particle to look and move, never completes and the time would be degenerate.
An expanded particle holding a decision is served by that Move: it contracts unless blocked,
and a blocked one is expanded with no decision at the next epoch. The decision clause keeps
epochs non-trivial: when no particle is owed, expanded or holding a decision, the guard
allows no Look, so the configuration never changes again. -/
def EDEpoch (r : Run ι) (s : History ι) (a b : ℕ) := a < b ∧ ∀ i,
  ((Owed r s a i ∨ (((s a).shape i).expanded ∧ (s a).pending i = none)) →
    ∃ l ≥ a, ∃ m > l, m < b ∧ r.ev l = .look i ∧ r.ev m = .move i) ∧
  ((s a).pending i ≠ none → ∃ m ≥ a, m < b ∧ r.ev m = .move i)

def electionRun (c : ℕ → ι → Shape) : ElectionRun ι :=
  ⟨fun t i => (c t i).contracted, c⟩

omit [DecidableEq ι] in
theorem election_occupied (c : ℕ → ι → Shape) (t : ℕ) :
    (electionRun c).occupied t = support (c t) := (support_eq_occupiedNodes _).symm

structure Readings where
  sensing : Sensing
  orient : {n : ℕ} → (Fin n → LocalOrientation) → Prop
  sched : {n : ℕ} → Run (Fin n) → History (Fin n) → Prop
  shape : Set Node → Prop
  conn : (ℕ → Set Node) → ℕ → Prop
  task : (w : MatterInstance) → (ℕ → Fin w.n → Shape) → Prop
  taskAt : (w : MatterInstance) → (ℕ → Fin w.n → Shape) → ℕ → Prop
  input : MatterInstance → Prop
  /-- The epoch counted by `time`: `Epoch` for the fair readings, `EDAtOnceEpoch`
  for ED-Async (`EDEpoch` for its "later" reading). -/
  epoch : {n : ℕ} → Run (Fin n) → History (Fin n) → ℕ → ℕ → Prop

def Admissible (R : Readings) (P : Program) (w : MatterInstance) (r : Run (Fin w.n)) :=
  R.orient r.orient ∧ Phased r (r.state P R.sensing w.init) ∧
  R.sched r (r.state P R.sensing w.init)

def successAt (R : Readings) (w : MatterInstance) (c : ℕ → Fin w.n → Shape) (t : ℕ) :=
  R.taskAt w c t ∧ R.conn (fun u => support (c u)) t

def work (c : ℕ → ι → Shape) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, if c (u+1) = c u then 0 else 1

/-- **Completed movements**: steps in which some particle passes from expanded to contracted,
which finishes a node-to-node movement (Navarra2023Line Lemma 1, PDF p. 9: "any particle moves
at most n − 1 times toward E and n − 1 times toward SE"). -/
def movements (c : ℕ → ι → Shape) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, if ∃ i, (c u i).expanded ∧ (c (u+1) i).contracted then 1 else 0

omit [DecidableEq ι] in
/-- Every completed movement changes the configuration, so it is counted by `work`. -/
theorem movements_le_work (c : ℕ → ι → Shape) (t : ℕ) : movements c t ≤ work c t := by
  apply Finset.sum_le_sum
  intro u _
  by_cases h : ∃ i, (c u i).expanded ∧ (c (u+1) i).contracted
  · have hne : ¬ c (u+1) = c u := by
      intro he
      obtain ⟨i, ⟨x, hx⟩, hc⟩ := h
      rw [he] at hc
      change (c u i).tail = none at hc
      rw [hx] at hc
      cases hc
    simp [h, hne]
  · simp [h]

def UniformBound (R : Readings) (P : Program) (w : MatterInstance) (moves : Bool) (b : ℕ) :=
  (∃ r, Admissible R P w r) ∧ ∀ r, Admissible R P w r →
    let c := fun t => (r.state P R.sensing w.init t).shape
    ∃ t, successAt R w c t ∧ (if moves then work c t ≤ b else
      t = 0 ∨ ∃ k ≤ b, ∃ u ≥ t, Rounds (R.epoch r (r.state P R.sensing w.init)) k u)

def model (asm : Assumptions) (R : Readings) : Model where
  assumptions := asm
  World := MatterInstance
  Algo := Program
  goal P w := ∃ r, Admissible R P w r ∧ R.task w (fun t => (r.state P R.sensing w.init t).shape) ∧
    ∃ t, successAt R w (fun u => (r.state P R.sensing w.init u).shape) t
  Solves P w := (∃ r, Admissible R P w r) ∧ ∀ r, Admissible R P w r →
    ∃ t, successAt R w (fun u => (r.state P R.sensing w.init u).shape) t
  admits _ w := 0 < w.n ∧ R.shape w.occupied ∧ Valid w.init ∧ R.input w
  team w := w.n
  teamAt _ w := w.n
  size w := w.config.card
  edges _ := 0
  degree _ := 6
  agents _ := 0
  colours _ := 1
  bits _ _ := 0
  time P w := if h : ∃ b, UniformBound R P w false b then Nat.find h else 0
  timeBounded P w := ∃ b, UniformBound R P w false b
  moves P w := if h : ∃ b, UniformBound R P w true b then Nat.find h else 0
  movesBounded P w := ∃ b, UniformBound R P w true b

def leaderAt (c : ℕ → ι → Shape) (T : ℕ) :=
  (∀ t ≥ T, ∃ L : Finset ι, 0 < L.card ∧ L.card ≤ 3 ∧
    ∀ p, (c t p).contracted ↔ p ∈ L) ∧
  (∀ t ≥ T, LeadersAdjacent (electionRun c) t) ∧ StaysConnected (fun t => support (c t))

def leaderGoal (holes exterior : Bool) : Readings where
  sensing := ⟨true,exterior⟩
  orient := NoOrientation
  sched := fun r _ => Fair r
  shape := if holes then ConnectedShape else SimplyConnectedShape
  conn := fun S _ => StaysConnected S
  task := fun _ c => GoalSilbotLeaders (electionRun c)
  taskAt := fun _ => leaderAt
  input := fun w => InitiallyContracted w.init
  epoch := fun r _ => Epoch r

def leaderReading := leaderGoal false false
def holesPlain := leaderGoal true false
def holesExterior := leaderGoal true true

/-- **The hole class**: start configurations with a hole (an empty node enclosed by occupied
nodes), the class of the silbot-holes rows. -/
def holeClass (w : MatterInstance) : Prop := ∃ x, IsHoleNode w.occupied x

/-- **Plain hole binding**: the impossibility with holes, over the plain model (no IN/OUT). -/
def holeQuestion (asm : Assumptions) : Prop :=
  QuestionOnT (model asm holesPlain) holeClass
    Bound.finite Bound.finite Bound.finite Bound.finite

/-- **Exterior-aware hole binding** (IN/OUT, DAngelo2020Silent Def. 3, p. 207629): the same
`QuestionOnT` reading over the exterior-aware model. Which of the two the silbot-holes rows
route to stays on the survey-data decision (split vs. exterior awareness as an assumption). -/
def holeQuestionExterior (asm : Assumptions) : Prop :=
  QuestionOnT (model asm holesExterior) holeClass
    Bound.finite Bound.finite Bound.finite Bound.finite

/-- The exterior-aware upper bound on the hole class: the negation of `holeQuestionExterior`. -/
def holeClaimExterior (asm : Assumptions) : Prop :=
  ClaimTOn (model asm holesExterior) holeClass
    Bound.finite Bound.finite Bound.finite Bound.finite

theorem holeQuestionExterior_iff (asm : Assumptions) :
    holeQuestionExterior asm ↔ ¬ holeClaimExterior asm := Iff.rfl

/-- The two hole bindings differ only in the sensing: the models agree in everything else. -/
theorem holes_differ_in_sensing :
    holesPlain = { holesExterior with sensing := ⟨true,false⟩ } ∧
    holesExterior.sensing = ⟨true,true⟩ := ⟨rfl, rfl⟩

def lineAt (w : MatterInstance) (c : ℕ → Fin w.n → Shape) (T : ℕ) :=
  (∃ a, Specs.IsTranslateOf (support (c T)) (Survey.ShapeFormationAmoebots.axisLine w.n a : Set Node)) ∧
  (∀ t ≥ T, support (c t) = support (c T)) ∧ ∀ t ≥ T, InitiallyContracted (c t)

def lineReading : Readings := { leaderReading with
  orient := FullOrientation
  shape := ConnectedShape
  conn := fun S T => ConnectedAtEnds T S
  taskAt := lineAt
  task := fun w c => ∃ T, lineAt w c T }

/-- Navarra2023Line, Theorem 1: particles agree on chirality alone. -/
def chiralityLineReading : Readings := { lineReading with orient := CommonChirality }

def scatterAt (c : ℕ → ι → Shape) (T : ℕ) :=
  (∀ x ∈ support (c T), ∀ y ∈ support (c T), ¬ lattice.Adj x y) ∧
  ∀ t ≥ T, support (c t) = support (c T)

def scatteringReading : Readings := { leaderReading with
  sensing := ⟨false,false⟩
  shape := fun _ => True
  conn := fun _ _ => True
  task := fun _ c => Specs.ScattersParticles (fun t => support (c t))
  taskAt := fun _ => scatterAt }

/-- **ED-Async, "as soon as"**: the scheduler `EDAtOnce`, and time counted in its
epochs (`EDAtOnceEpoch`). Theorem 6 of the source is proved for "the ED-Async schedule where a contracted
particle is activated as soon as it is (or becomes) neighboring to at least another particle"
(Navarra2025Scattering §4.1, PDF p. 6; coordinator rulings of 29 and 30 Dec 2026). -/
def eventDrivenReading : Readings := { scatteringReading with
  sched := EDAtOnce
  epoch := fun r s => EDAtOnceEpoch r s }

/-- **ED-Async, "later"**: as `eventDrivenReading`, with the scheduler `EventDriven`, which may
serve an owed activation after the neighbour has left, and its epochs `EDEpoch`. No survey row is
bound to it: hub task 6100 proves that no program scatters every start under it. An "as soon as"
run need not be a "later" run (`prompt_not_later`). -/
def eventDrivenLaterReading : Readings := { eventDrivenReading with
  sched := EventDriven
  epoch := fun r s => EDEpoch r s }

def coatAt (w : MatterInstance) (c : ℕ → Fin w.n → Shape) (T : ℕ) :=
  ∃ ℓ, (∀ x i, 1 ≤ i → i ≤ ℓ → Specs.InLayer w.object i x → x ∈ support (c T)) ∧
    ∀ x ∈ support (c T), ∃ i, 1 ≤ i ∧ i ≤ ℓ + 1 ∧ Specs.InLayer w.object i x

/-- Coating in SILBOT ([Navarra2023Coating] §2). The sensing is two-hop **with exterior
awareness**, as the coating source assumes it: "particles have the so called exterior
awareness ... A particle can distinguish whether a node v within its visibility range is cont,
exp, in, out or obj" (Navarra2023Coating §2, PDF pp. 4-5, LIPIcs 25:4-25:5). The `obj` reading
and object-bounded holes are not modelled (declared deviations in the module doc). -/
def coatingReading : Readings := { leaderReading with
  sensing := ⟨true,true⟩
  orient := CommonChirality
  shape := ConnectedShape
  task := fun w c => Specs.Coats w.object (fun t => support (c t))
  taskAt := coatAt
  input := fun _ => True }

omit [DecidableEq ι] in
/-- Fixing a common stabilization time recovers the existing SILBOT election goal. -/
theorem leaderAt_iff (c : ℕ → ι → Shape) :
    (∃ T, leaderAt c T) ↔ GoalSilbotLeaders (electionRun c) := by
  constructor
  · rintro ⟨T, hL, hA, hC⟩
    refine ⟨⟨T,hL⟩, ⟨T, fun t ht => ⟨hA t ht, fun _ h => h, ?_⟩⟩, ?_⟩
    · intro i hi
      cases h : (c t i).tail with
      | none => exact False.elim (hi h)
      | some w => exact ⟨w,h⟩
    · intro t
      rw [election_occupied]
      exact hC t
  · rintro ⟨⟨a,ha⟩, ⟨b,hb⟩, hc⟩
    refine ⟨max a b, fun t ht => ha t (le_trans (le_max_left _ _) ht),
      fun t ht => (hb t (le_trans (le_max_right _ _) ht)).1, ?_⟩
    intro t
    simpa only [election_occupied] using hc t

def stayProgram : Program := fun _ => .stay
def expandProgram : Program := fun _ => .expand 0

theorem stay_shape (c : ι → Shape) (hc : ∀ i, (c i).contracted)
    (r : Run ι) (sig : Sensing) (t : ℕ) :
    (r.state stayProgram sig c t).shape = c ∧
    ∀ i a, (r.state stayProgram sig c t).pending i = some a → a = .stay := by
  induction t with
  | zero => exact ⟨rfl, by simp [Run.state]⟩
  | succ t ih =>
    simp only [Run.state]
    cases r.ev t with
    | idle => exact ih
    | look i =>
      simp only [State.step]
      split
      · refine ⟨ih.1, ?_⟩
        intro j a
        by_cases h : j = i
        · subst j; simp [stayProgram, resolve, eq_comm]
        · simpa [Function.update_of_ne h] using ih.2 j a
      · exact ih
    | move i =>
      simp only [State.step]
      split
      next => exact ih
      next a h =>
        have ha := ih.2 i a h
        subst a
        refine ⟨?_, ?_⟩
        · simp [ih.1, moveShape, show (c i).tail = none from hc i]
        · intro j b
          by_cases hj : j = i
          · subst j; simp
          · simpa [Function.update_of_ne hj] using ih.2 j b

/-- A fair serialized one-particle scheduler, with a complete activation every two events. -/
def alternating : Run (Fin 1) :=
  ⟨fun t => if t % 2 = 0 then .look 0 else .move 0, fun _ => ⟨0,false⟩⟩

private theorem alternating_even (k : ℕ) : alternating.ev (2*k) = .look 0 := by simp [alternating]
private theorem alternating_odd (k : ℕ) : alternating.ev (2*k+1) = .move 0 := by
  simp [alternating, Nat.add_mod]

private theorem ready (P : Program) (sig : Sensing) (c : Fin 1 → Shape) (k : ℕ) :
    (alternating.state P sig c (2*k)).pending 0 = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    simp only [Run.state, alternating_even, alternating_odd, State.step, ih, ite_true,
      Function.update_self]

theorem alternating_admitted (P : Program) (sig : Sensing) (c : Fin 1 → Shape) :
    Phased alternating (alternating.state P sig c) ∧ Fair alternating := by
  constructor
  · intro t i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    obtain ⟨k, ht | ht⟩ : ∃ k, t = 2*k ∨ t = 2*k+1 := ⟨t/2, by omega⟩
    all_goals subst t
    · simp [alternating_even, ready]
    · simp [Run.state, alternating_odd, alternating_even, State.step, ready]
  · intro i t
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact ⟨⟨2*t, by omega, alternating_even t⟩, ⟨2*t+1, by omega, alternating_odd t⟩⟩

abbrev singletonWorld : MatterInstance :=
  { (lineInstance 1) with
    n := 1
    init := fun _ => ⟨(0,0),none⟩
    sources := ∅
    colour := fun _ => false }

private theorem singleton_occupied : singletonWorld.occupied = {(0,0)} := by
  ext x
  change (∃ _ : Fin 1, x ∈ (⟨(0,0),none⟩ : Shape).occupied) ↔ x = (0,0)
  simp [Amp.occupied]

/-- Every empty node outside the one-particle start has an infinite empty ray. -/
private theorem singleton_no_hole (x : Node) : ¬ IsHoleNode singletonWorld.occupied x := by
  rw [singleton_occupied]
  rintro ⟨hx,hfin⟩
  let ray (k : ℕ) : Node :=
    if x.2 = 0 then (x.1,x.2 + k) else (x.1 + k,x.2)
  have hz : ray 0 = x := by simp [ray]
  have hout (k : ℕ) : ray k ∉ ({(0,0)} : Set Node) := by
    rcases x with ⟨a,b⟩
    simp only [Set.mem_singleton_iff, Prod.ext_iff] at hx ⊢
    by_cases h : b = 0 <;> simp_all [ray]
  have hadj (k : ℕ) : lattice.Adj (ray k) (ray (k+1)) := by
    by_cases h : x.2 = 0
    · exact ⟨1, by simp [ray,h,dirVec,Prod.mk_add_mk]⟩
    · exact ⟨0, by simp [ray,h,dirVec,Prod.mk_add_mk,add_assoc]⟩
  have reach (k : ℕ) : (lattice.induce ({(0,0)} : Set Node)ᶜ).Reachable
      ⟨x,hx⟩ ⟨ray k,hout k⟩ := by
    induction k with
    | zero =>
      have e : (⟨ray 0, hout 0⟩ : ↥({(0,0)} : Set Node)ᶜ) = ⟨x,hx⟩ := Subtype.ext hz
      rw [e]
      try exact SimpleGraph.Reachable.refl _
    | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr (hadj k)))
  have hinj : Function.Injective ray := by
    intro i j h
    by_cases hy : x.2 = 0
    · simpa [ray,hy] using congrArg Prod.snd h
    · simpa [ray,hy] using congrArg Prod.fst h
  apply (Set.infinite_range_of_injective hinj)
  apply hfin.subset
  rintro _ ⟨k,rfl⟩
  exact ⟨hx,hout k,reach k⟩

theorem singleton_admitted (asm : Assumptions) (holes exterior : Bool) (P : Program) :
    (model asm (leaderGoal holes exterior)).admits P singletonWorld := by
  have hc : ConnectedShape singletonWorld.occupied := by
    rw [singleton_occupied]
    have he : ({(0,0)} : Set Node) = lineNodes 1 := by
      ext x
      change x = (0,0) ↔ ∃ j : ℕ, j < 1 ∧ x = ((j : ℤ),0)
      simp
    rw [he]
    exact lineNodes_connected _ (by decide)
  refine ⟨by decide, ?_, ⟨fun _ => trivial, fun i j hij => False.elim (hij (Subsingleton.elim _ _))⟩,
    fun _ => rfl⟩
  cases holes
  · exact ⟨hc,singleton_no_hole⟩
  · exact hc

theorem singleton_stay_solves (asm : Assumptions) (holes exterior : Bool) :
    (model asm (leaderGoal holes exterior)).Solves stayProgram singletonWorld := by
  constructor
  · exact ⟨alternating, trivial, alternating_admitted _ _ _⟩
  · intro r _
    have hs := fun t => (stay_shape singletonWorld.init (fun _ => rfl)
      r (leaderGoal holes exterior).sensing t).1
    have hconn : ConnectedShape (support singletonWorld.init) := by
      rw [support_eq_occupiedNodes]
      have he : occupiedNodes singletonWorld.init = lineNodes 1 := by
        ext x
        change (∃ _ : Fin 1, x ∈ (⟨(0,0),none⟩ : Shape).occupied) ↔ ∃ j : ℕ, j < 1 ∧ x = ((j : ℤ),0)
        simp [Amp.occupied]
      rw [he]
      exact lineNodes_connected 1 (by decide)
    refine ⟨0, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro t _
      exact ⟨Finset.univ, by decide, by decide, fun i => by simp only [hs, Finset.mem_univ, iff_true]; rfl⟩
    · intro t _ p q hpq
      exact False.elim (hpq (Subsingleton.elim _ _))
    · intro t; simpa only [hs] using hconn
    · intro t; simpa only [hs] using hconn

/-- In the alternating run the always-expand program never keeps the particle contracted. -/
private theorem expand_not_settled (sig : Sensing) (T : ℕ)
    (allc : ∀ u ≥ T,
      ((alternating.state expandProgram sig singletonWorld.init u).shape 0).contracted) :
    False := by
  let c : Fin 1 → Shape := singletonWorld.init
  let s := alternating.state expandProgram sig c (2*T)
  let w := (s.shape 0).neighbour (alternating.orient 0) 0
  have ht : (s.shape 0).tail = none := allc (2*T) (by omega)
  have hf : ¬ edgeOccupied s.shape (s.shape 0).head w := by
    rintro ⟨i,hi⟩
    have h : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Uses, ht] at hi
  have hm := expand_on_free_edge s.shape 0 w ht (Amp.neighbour_adj _ _ _) hf
  have hend := allc (2*T+2) (by omega)
  change ((alternating.state expandProgram sig c (2*T+1+1)).shape 0).tail = none at hend
  simp only [Run.state, alternating_odd, alternating_even, State.step, ite_true,
    Function.update_self, expandProgram, resolve, ready expandProgram sig c T] at hend
  change (moveShape s.shape 0 (.toward w)).tail = none at hend
  rw [hm] at hend
  contradiction

theorem singleton_expand_fails (asm : Assumptions) (holes exterior : Bool) :
    ¬ (model asm (leaderGoal holes exterior)).Solves expandProgram singletonWorld := by
  intro hs
  obtain ⟨T,hT,_⟩ := hs.2 alternating ⟨trivial, alternating_admitted _ _ _⟩
  refine expand_not_settled (leaderGoal holes exterior).sensing T fun u hu => ?_
  obtain ⟨L,hpos,_,hm⟩ := hT.1 u hu
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hpos
  exact (hm 0).2 (Subsingleton.elim i 0 ▸ hi)

/-- An isolated contracted particle may remain idle forever under ED. -/
def quiet : Run (Fin 1) := ⟨fun _ => .idle, fun _ => ⟨0,false⟩⟩

theorem quiet_admitted (P : Program) : Admissible eventDrivenReading P singletonWorld quiet := by
  have hs (t : ℕ) : quiet.state P eventDrivenReading.sensing singletonWorld.init t =
      ⟨singletonWorld.init, fun _ => none⟩ := by
    induction t with
    | zero => rfl
    | succ _ ih => exact ih
  refine ⟨trivial, ?_, ?_, fun t j h => (nomatch h), ?_, ?_, ?_⟩
  · intro t i; simp [quiet]
  · intro t i; simp [quiet]
  · rintro t i - ⟨-, j, hij, -⟩
    exact False.elim (hij (Subsingleton.elim _ _))
  · rintro t i - ⟨w, hw⟩
    rw [hs] at hw
    cases hw
  · intro t i; simp [hs]

/-- A lone contracted particle is never triggered, so the guard rejects its Look. -/
theorem isolated_look_rejected (P : Program) :
    ¬ Admissible eventDrivenReading P singletonWorld alternating := by
  intro h
  obtain ⟨_, j, hj, _⟩ := h.2.2.1 0 0 (by rfl) (by rfl)
  exact hj (Subsingleton.elim _ _)

section Witnesses

def pair {α} (a b : α) : Bool → α
  | false => a
  | true => b

def flat (x : ℤ) : Shape := ⟨(x,0),none⟩
def eastward (x : ℤ) : Shape := ⟨(x,0),some (x+1,0)⟩
def frame : LocalOrientation := ⟨0,false⟩
def plain : Sensing := ⟨true,false⟩

/-- Seeing an already expanded eastern neighbour changes the choice to stay. -/
def chase (v : View) : Action :=
  if v.near 0 = .expanded then .stay else .expand 0

def pairState (a b : Shape) (p q : Option Decision) : State Bool :=
  ⟨pair a b, pair p q⟩

def eastDecision (x : ℤ) : Option Decision := some (.toward (x,0))

/-- The two neighbours have a complete activation each in every five-event period.
The idle first event delays both activations; one neighbour finishes before the other looks. -/
def phaseEvent : ℕ → Event Bool
  | 1 => .look false
  | 2 => .move false
  | 3 => .look true
  | 4 => .move true
  | _ => .idle

def delayRun : Run Bool := ⟨fun t => phaseEvent (t % 5), fun _ => frame⟩

def sampleEvent : ℕ → Event Bool
  | 0 => .look false
  | 1 => .look true
  | 2 => .move true
  | 3 => .move false
  | 4 => .look false
  | 5 => .move false
  | 6 => .look true
  | 7 => .move true
  | 8 => .look false
  | 9 => .move false
  | k => phaseEvent (k % 5)

def sampleState : ℕ → State Bool
  | 0 => pairState (flat 0) (flat 1) none none
  | 1 => pairState (flat 0) (flat 1) (eastDecision 1) none
  | 2 => pairState (flat 0) (flat 1) (eastDecision 1) (eastDecision 2)
  | 3 => pairState (flat 0) (eastward 1) (eastDecision 1) none
  | 4 => pairState (eastward 0) (eastward 1) none none
  | 5 => pairState (eastward 0) (eastward 1) (some .stay) none
  | 6 => pairState (eastward 0) (eastward 1) none none
  | 7 => pairState (eastward 0) (eastward 1) none (eastDecision 2)
  | 8 => pairState (eastward 0) (flat 2) none none
  | 9 => pairState (eastward 0) (flat 2) (eastDecision 1) none
  | _ => pairState (flat 1) (flat 2) none none

omit [DecidableEq ι] in
private theorem state_eq {s t : State ι} (h : ∀ i, s.shape i = t.shape i)
    (p : ∀ i, s.pending i = t.pending i) : s = t := by
  cases s; cases t; congr <;> funext i <;> first | exact h i | exact p i

private theorem adj_east (x : ℤ) : lattice.Adj (x,0) (x+1,0) := ⟨0,rfl⟩

private theorem sample_step (t : ℕ) (ht : t < 10) :
    (sampleState t).step chase plain (fun _ => frame) (sampleEvent t) = sampleState (t+1) := by
  have h01 : lattice.Adj (0,0) (1,0) := adj_east 0
  have h12 : lattice.Adj (1,0) (2,0) := adj_east 1
  interval_cases t <;> apply state_eq <;> intro i <;> cases i <;>
    norm_num [sampleState, sampleEvent, State.step, pairState, pair, eastDecision,
      chase, look, cell, occupiedAt, plain, moveShape, resolve, frame, edgeOccupied,
      Uses, Amp.contracted, Amp.neighbour, LocalOrientation.toGlobal, dirVec, flat, eastward,
      Bool.exists_bool, Function.update, Prod.mk_add_mk, h01, h12]

def staleRun : Run Bool := ⟨sampleEvent,fun _ => frame⟩

private theorem sample_reached (t : ℕ) (ht : t ≤ 10) :
    staleRun.state chase plain (pair (flat 0) (flat 1)) t = sampleState t := by
  induction t with
  | zero => apply state_eq <;> intro i <;> cases i <;> rfl
  | succ t ih =>
    simp only [Run.state, ih (by omega)]
    exact sample_step t (by omega)

/-- The observer retains its Look-time decision after its neighbour expands. A fresh
Look would stay. It expands toward the occupied neighbour, waits on that edge, then
contracts after the neighbour leaves. All shapes come from the same run. -/
theorem stale_lifecycle :
    let s := staleRun.state chase plain (pair (flat 0) (flat 1))
    (s 3).pending false = eastDecision 1 ∧
    chase (look plain (s 3).shape false frame) = .stay ∧
    (s 4).shape false = eastward 0 ∧ (s 6).shape false = eastward 0 ∧
    semiOccupied (s 8).shape (1,0) ∧ (s 10).shape false = flat 1 := by
  dsimp only
  rw [sample_reached 3 (by decide), sample_reached 4 (by decide), sample_reached 6 (by decide),
    sample_reached 8 (by decide), sample_reached 10 (by decide)]
  norm_num [sampleState, pairState, pair, chase, look, cell, plain, occupiedAt, semiOccupied,
    Amp.contracted, Amp.neighbour, frame, LocalOrientation.toGlobal, dirVec, flat, eastward,
    Bool.exists_bool, Prod.mk_add_mk]

theorem semiOccupied_connects :
    let c := (staleRun.state chase plain (pair (flat 0) (flat 1)) 8).shape
    ConnectedShape (support c) ∧ ¬ ConnectedShape (occupiedAt c) := by
  dsimp only
  rw [sample_reached 8 (by decide)]
  let c := (sampleState 8).shape
  have hset : support c = lineNodes 3 := by
    ext x
    rw [support_eq_occupiedNodes]
    change (∃ i, x ∈ (c i).occupied) ↔ ∃ j : ℕ, j < 3 ∧ x = ((j : ℤ),0)
    simp only [Bool.exists_bool, c, sampleState, pairState, pair, eastward, flat,
      Amp.occupied, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | rfl)
      · exact ⟨0, by decide, rfl⟩
      · exact ⟨1, by decide, rfl⟩
      · exact ⟨2, by decide, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      interval_cases j <;> decide
  constructor
  · rw [show support (sampleState 8).shape = lineNodes 3 from hset]
    exact lineNodes_connected _ (by decide)
  · intro hc
    change ConnectedShape (occupiedAt c) at hc
    have emptyGraph : induced (occupiedAt c) = ⊥ := by
      ext x y
      change lattice.Adj x.val y.val ↔ False
      obtain ⟨i,hi⟩ := x.property
      obtain ⟨j,hj⟩ := y.property
      rw [← hi, ← hj]
      cases i <;> cases j <;> change (∃ d : ZMod 6, _ = _ + dirVec d) ↔ False <;> decide
    have h := hc.preconnected (⟨(c false).head, false,rfl⟩ : {v // occupiedAt c v})
      (⟨(c true).head, true,rfl⟩ : {v // occupiedAt c v})
    rw [emptyGraph, SimpleGraph.reachable_bot] at h
    have hn := congrArg Subtype.val h
    exact (by decide : (0 : ℤ) ≠ 2) (congrArg Prod.fst hn)


def delayState (k : ℕ) : State Bool :=
  pairState (flat 0) (flat 1) (if k = 2 then some .stay else none)
    (if k = 4 then some .stay else none)

private theorem delayStep (k : ℕ) (hk : k < 5) :
    (delayState k).step stayProgram plain delayRun.orient (phaseEvent k) = delayState ((k+1)%5) := by
  interval_cases k <;> apply state_eq <;> intro i <;> cases i <;>
    norm_num [delayState, pairState, pair, phaseEvent, State.step, stayProgram, resolve,
      moveShape, Function.update, flat]

private theorem delay_states (t : ℕ) :
    delayRun.state stayProgram plain (pair (flat 0) (flat 1)) t = delayState (t % 5) := by
  induction t with
  | zero => apply state_eq <;> intro i <;> cases i <;> rfl
  | succ t ih =>
    simp only [Run.state, ih]
    rw [show (t+1)%5 = (t%5+1)%5 by omega]
    exact delayStep _ (Nat.mod_lt _ (by decide))

private theorem neighbours_triggered (k : ℕ) (i : Bool) : Triggered (delayState k).shape i := by
  cases i
  · exact ⟨rfl,true,by decide,adj_east 0⟩
  · exact ⟨rfl,false,by decide,(adj_east 0).symm⟩

theorem delay_phased : Phased delayRun (delayRun.state stayProgram plain (pair (flat 0) (flat 1))) := by
  intro t i
  rw [delay_states]
  change (phaseEvent (t%5) = .look i → _) ∧ (phaseEvent (t%5) = .move i → _)
  generalize hk : t%5 = k
  have h : k < 5 := hk ▸ Nat.mod_lt _ (by decide)
  interval_cases k <;> cases i <;> decide

/-- **The static re-activation run, admitted**: two neighbours that never move, each activated
once in every period of five events. Each keeps a neighbour, so an activation is owed again
after every Look, and the second Look of the western particle (step 6) is admitted. (The
change-triggered reading of 29 Nov 2026 rejected this run.) -/
theorem static_reactivation_admitted :
    let s := delayRun.state stayProgram plain (pair (flat 0) (flat 1))
    Phased delayRun s ∧ Fair delayRun ∧ (∀ t i, Triggered (s t).shape i) ∧
    delayRun.ev 1 = .look false ∧ delayRun.ev 6 = .look false ∧ EventDriven delayRun s := by
  dsimp only
  have hf : Fair delayRun := by
    intro i t
    cases i
    · refine ⟨⟨5*t+1, by omega, ?_⟩, ⟨5*t+2, by omega, ?_⟩⟩ <;>
        norm_num [delayRun, Nat.add_mod, phaseEvent]
    · refine ⟨⟨5*t+3, by omega, ?_⟩, ⟨5*t+4, by omega, ?_⟩⟩ <;>
        norm_num [delayRun, Nat.add_mod, phaseEvent]
  have trig (t : ℕ) (i : Bool) :
      Triggered (delayRun.state stayProgram plain (pair (flat 0) (flat 1)) t).shape i := by
    rw [delay_states]; exact neighbours_triggered _ _
  exact ⟨delay_phased, hf, trig, rfl, rfl, eventDriven_of_fair hf fun t i _ _ => trig t i⟩

/-- Across programs and configurations the same event preserves agreement on which
particles have a pending decision. Only its value depends on the observation. -/
private theorem phase_agreement (s v : State ι) (P Q : Program) (sig : Sensing)
    (o : ι → LocalOrientation) (e : Event ι)
    (h : ∀ i, (s.pending i = none ↔ v.pending i = none)) (j : ι) :
    ((s.step P sig o e).pending j = none ↔ (v.step Q sig o e).pending j = none) := by
  cases e with
  | idle => exact h j
  | look i =>
    by_cases hi : s.pending i = none
    · have hv := (h i).mp hi
      by_cases hj : j = i <;> simp [State.step,hi,hv,Function.update,hj,h]
    · have hv := mt (h i).mpr hi
      simpa [State.step,hi,hv] using h j
  | move i =>
    have he := h i
    cases hs : s.pending i <;> cases hv : v.pending i <;> simp [hs,hv] at he
    all_goals by_cases hj : j = i <;> simp [State.step, hs, hv, Function.update, hj, h]

private theorem suffix_event (k : ℕ) : staleRun.ev (10+k) = phaseEvent (k%5) := by
  rw [Nat.add_comm]
  change phaseEvent ((k+10)%5) = phaseEvent (k%5)
  congr 1
  omega

theorem stale_run_admitted :
    let s := staleRun.state chase plain (pair (flat 0) (flat 1))
    Phased staleRun s ∧ Fair staleRun := by
  let s := staleRun.state chase plain (pair (flat 0) (flat 1))
  have align (k : ℕ) : ∀ i, (s (10+k)).pending i = none ↔
      (delayState (k%5)).pending i = none := by
    induction k with
    | zero =>
      intro i
      change ((staleRun.state chase plain (pair (flat 0) (flat 1)) 10).pending i = none ↔ _)
      rw [sample_reached 10 (by decide)]
      cases i <;> rfl
    | succ k ih =>
      intro i
      rw [show (k+1)%5 = (k%5+1)%5 by omega, ← delayStep (k%5) (Nat.mod_lt _ (by decide))]
      change (((s (10+k)).step chase plain delayRun.orient (staleRun.ev (10+k))).pending i = none ↔ _)
      rw [suffix_event]
      exact phase_agreement _ _ _ _ _ _ _ ih _
  constructor
  · intro t i
    by_cases ht : t < 10
    · rw [sample_reached t (by omega)]
      interval_cases t <;> cases i <;> decide
    · obtain ⟨k,rfl⟩ : ∃ k, t = 10+k := ⟨t-10, by omega⟩
      have hd := delay_phased k i
      rw [delay_states] at hd
      change (staleRun.ev (10+k) = .look i → (s (10+k)).pending i = none) ∧
        (staleRun.ev (10+k) = .move i → (s (10+k)).pending i ≠ none)
      simpa only [suffix_event, align k i, ne_eq] using (show
        (phaseEvent (k%5) = .look i → (delayState (k%5)).pending i = none) ∧
        (phaseEvent (k%5) = .move i → (delayState (k%5)).pending i ≠ none) from hd)
  · intro i t
    cases i
    · refine ⟨⟨10+(5*t+1), by omega, ?_⟩, ⟨10+(5*t+2), by omega, ?_⟩⟩ <;>
        norm_num [suffix_event, Nat.add_mod, phaseEvent]
    · refine ⟨⟨10+(5*t+3), by omega, ?_⟩, ⟨10+(5*t+4), by omega, ?_⟩⟩ <;>
        norm_num [suffix_event, Nat.add_mod, phaseEvent]

end Witnesses

/-! ## Bridges to the existing goals

The existing goal meanings read an amoebot execution only through the shapes of its
particles. `Traces e c` says that `c` is that shape sequence; the bridges prove that the
SILBOT readings judge `c` exactly as the existing meanings judge `e`. -/

section Bridges

/-- `c` is the shape sequence of the amoebot execution `e`. -/
def Traces {S : Type*} {alg : Common.Algorithm (amoebaSystem ι) S}
    (e : Common.Execution (amoebaSystem ι) alg) (c : ℕ → ι → Shape) : Prop :=
  ∀ t i, (e.conf t i).1.1 = c t i

omit [DecidableEq ι] in
theorem occupied_traces {S : Type*} {alg : Common.Algorithm (amoebaSystem ι) S}
    {e : Common.Execution (amoebaSystem ι) alg} {c : ℕ → ι → Shape} (h : Traces e c)
    (t : ℕ) : occupiedNodes (fun i => (e.conf t i).1.1) = support (c t) := by
  rw [support_eq_occupiedNodes]
  exact congrArg occupiedNodes (funext (h t))

/-- **Line**: the SILBOT line reading is the goal of `silbot-line` (`ExecGoalAxisLineAt`,
task 316, `Goal/ShapeFormationAmoebots/SilbotLine.lean`), read on the same shapes. -/
theorem line_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Common.Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Shape) (h : Traces e c) :
    (∀ T, MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning.taskAt
        p w e T ↔ lineReading.taskAt w c T) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning.task
        p w e ↔ lineReading.task w c) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.ShapeFormationAmoebots.SilbotLine.meaning.input
        w ↔ lineReading.input w) := by
  have h' : ∀ t i, (e.conf t i).1.1 = c t i := h
  have key : ∀ T, Survey.ShapeFormationAmoebots.ExecGoalAxisLineAt e w.n T ↔ lineAt w c T := by
    intro T
    simp only [Survey.ShapeFormationAmoebots.ExecGoalAxisLineAt,
      Survey.ShapeFormationAmoebots.occupiedSet, lineAt, InitiallyContracted, h',
      ← support_eq_occupiedNodes]
  exact ⟨key, exists_congr key, Iff.rfl⟩

/-- **Scattering**: the SILBOT scattering reading (and the event-driven one, which differs
only in its scheduler) is the family goal of `scattering-amoebots`, read on the same shapes. -/
theorem scatter_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Common.Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Shape) (h : Traces e c) :
    (∀ T, MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning.taskAt
        p w e T ↔ scatteringReading.taskAt w c T) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning.task
        p w e ↔ scatteringReading.task w c) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning.input
        w ↔ scatteringReading.input w) := by
  refine ⟨fun T => ?_, ?_, Iff.rfl⟩
  · simp only [MobilityMatters.Assemble.Matter.Assumptions.Goal.ScatteringAmoebots.meaning,
      scatteringReading, scatterAt, occupied_traces h]
  · show Specs.ScattersParticles (fun t => occupiedNodes (fun i => (e.conf t i).1.1)) ↔
      Specs.ScattersParticles (fun t => support (c t))
    simp only [occupied_traces h]

/-- **Coating**: the SILBOT coating reading is the family goal of `coating-amoebots`
(`Specs.Coats`), read on the same shapes. -/
theorem coat_bridge {k q : ℕ} (p : MatterProgram k q) (w : MatterInstance)
    (e : Common.Execution (amoebaSystem (Fin w.n)) (p.toAlgorithm w.n))
    (c : ℕ → Fin w.n → Shape) (h : Traces e c) :
    (∀ T, MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning.taskAt
        p w e T ↔ coatingReading.taskAt w c T) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning.task
        p w e ↔ coatingReading.task w c) ∧
    (MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning.input
        w ↔ coatingReading.input w) := by
  refine ⟨fun T => ?_, ?_, Iff.rfl⟩
  · simp only [MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning,
      coatingReading, coatAt, occupied_traces h]
  · simp only [MobilityMatters.Assemble.Matter.Assumptions.Goal.CoatingAmoebots.meaning,
      coatingReading, occupied_traces h]

/-- Each task holds exactly when its `taskAt` holds at some step (the same witness). -/
theorem task_iff_exists_taskAt (w : MatterInstance) (c : ℕ → Fin w.n → Shape) :
    (lineReading.task w c ↔ ∃ T, lineReading.taskAt w c T) ∧
    (scatteringReading.task w c ↔ ∃ T, scatteringReading.taskAt w c T) ∧
    (coatingReading.task w c ↔ ∃ T, coatingReading.taskAt w c T) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

end Bridges

/-! ## Admitted traces and rejections for the line, coating and scattering readings -/

section ReadingWitnesses

theorem Run.state_succ (r : Run ι) (P : Program) (sig : Sensing) (init : ι → Shape) (t : ℕ) :
    r.state P sig init (t+1) = (r.state P sig init t).step P sig r.orient (r.ev t) := rfl

/-- Under the stay program every run keeps a contracted start. -/
theorem stay_run (w : MatterInstance) (hc : ∀ i, (w.init i).contracted) (r : Run (Fin w.n))
    (sig : Sensing) : (fun u => (r.state stayProgram sig w.init u).shape) = fun _ => w.init :=
  funext fun t => (stay_shape w.init hc r sig t).1

private theorem adj_iff (x y : Node) : lattice.Adj x y ↔ ∃ d : ZMod 6, y = x + dirVec d :=
  Iff.rfl

/-- Two programs that decide alike on every view give the same run. -/
theorem state_congr (r : Run ι) (sig : Sensing) (init : ι → Shape) {P Q : Program}
    (h : ∀ (c : ι → Shape) i o, P (look sig c i o) = Q (look sig c i o)) (t : ℕ) :
    r.state P sig init t = r.state Q sig init t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Run.state_succ, Run.state_succ, ih]
    cases r.ev t with
    | idle => rfl
    | look i => simp only [State.step, h]
    | move i => rfl

/-- A program that stays on every view of a contracted start runs as the stay program. -/
theorem stay_congr (r : Run ι) (sig : Sensing) (init : ι → Shape) (hc : ∀ i, (init i).contracted)
    {P : Program} (h : ∀ i o, P (look sig init i o) = .stay) (t : ℕ) :
    r.state P sig init t = r.state stayProgram sig init t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Run.state_succ, Run.state_succ, ih]
    have hs := (stay_shape init hc r sig t).1
    cases r.ev t with
    | idle => rfl
    | look i => simp only [State.step, hs, h, stayProgram]
    | move i => rfl

/-- Programs with the same runs solve the same instances. -/
theorem solves_congr (asm : Assumptions) (R : Readings) (w : MatterInstance) {P Q : Program}
    (h : ∀ r : Run (Fin w.n), r.state P R.sensing w.init = r.state Q R.sensing w.init) :
    (model asm R).Solves P w ↔ (model asm R).Solves Q w := by
  have e : ∀ r : Run (Fin w.n), Admissible R P w r ↔ Admissible R Q w r := fun r => by
    unfold Admissible; rw [h r]
  constructor
  · rintro ⟨⟨r, hr⟩, hs⟩
    refine ⟨⟨r, (e r).1 hr⟩, fun r' hr' => ?_⟩
    have := hs r' ((e r').2 hr')
    rwa [h r'] at this
  · rintro ⟨⟨r, hr⟩, hs⟩
    refine ⟨⟨r, (e r).2 hr⟩, fun r' hr' => ?_⟩
    have := hs r' ((e r').1 hr')
    rwa [← h r'] at this

private theorem same_phase (r : Run ι) (P Q : Program) (sig : Sensing) (a b : ι → Shape)
    (t : ℕ) : ∀ i, ((r.state P sig a t).pending i = none ↔ (r.state Q sig b t).pending i = none) := by
  induction t with
  | zero => intro i; exact Iff.rfl
  | succ t ih =>
    intro i
    rw [Run.state_succ, Run.state_succ]
    exact phase_agreement _ _ _ _ _ _ _ ih i

/-- Phase discipline depends only on the events, not on the program or the start. -/
theorem phased_transfer {r : Run ι} {P Q : Program} {sig : Sensing} {a b : ι → Shape}
    (h : Phased r (r.state P sig a)) : Phased r (r.state Q sig b) := fun t i =>
  ⟨fun hl => (same_phase r P Q sig a b t i).1 ((h t i).1 hl),
    fun hm hn => (h t i).2 hm ((same_phase r P Q sig a b t i).2 hn)⟩

private theorem singleton_support :
    support (fun _ : Fin 1 => (⟨(0,0), none⟩ : Shape)) = {(0,0)} := by
  ext x
  rw [support_eq_occupiedNodes]
  change (∃ _ : Fin 1, x ∈ (⟨(0,0),none⟩ : Shape).occupied) ↔ x = (0,0)
  simp [Amp.occupied]

private theorem singleton_connected : ConnectedShape ({(0,0)} : Set Node) := by
  have he : ({(0,0)} : Set Node) = lineNodes 1 := by
    ext x
    change x = (0,0) ↔ ∃ j : ℕ, j < 1 ∧ x = ((j : ℤ),0)
    simp
  rw [he]
  exact lineNodes_connected _ (by decide)

private theorem singleton_support_connected :
    ConnectedShape (support (fun _ : Fin 1 => (⟨(0,0), none⟩ : Shape))) := by
  rw [singleton_support]; exact singleton_connected

private theorem axisLine_one (a : Fin 3) :
    (Survey.ShapeFormationAmoebots.axisLine 1 a : Set Node) = {(0,0)} := by
  ext x
  simp only [Survey.ShapeFormationAmoebots.axisLine, Finset.coe_image, Finset.coe_range,
    Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain rfl : k = 0 := by omega
    simp
  · rintro rfl
    exact ⟨0, by omega, by simp⟩

/-- **Line, admitted**: the one-particle instance is admitted, the alternating run is admitted,
and the stay program solves it (a contracted line of one node, kept). -/
theorem line_stay_solves (asm : Assumptions) :
    (model asm lineReading).admits stayProgram singletonWorld ∧
    Admissible lineReading stayProgram singletonWorld alternating ∧
    (model asm lineReading).Solves stayProgram singletonWorld := by
  have hadm : Admissible lineReading stayProgram singletonWorld alternating :=
    ⟨fun _ _ => rfl, alternating_admitted _ _ _⟩
  refine ⟨⟨by decide, ?_, ⟨fun _ => trivial,
      fun i j hij => False.elim (hij (Subsingleton.elim _ _))⟩, fun _ => rfl⟩, hadm,
    ⟨alternating, hadm⟩, fun r _ => ?_⟩
  · rw [singleton_occupied]; exact singleton_connected
  · rw [stay_run singletonWorld (fun _ => rfl)]
    refine ⟨0, ⟨⟨0, (0,0), ?_⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩,
      singleton_support_connected, singleton_support_connected⟩
    change support (fun _ : Fin 1 => (⟨(0,0),none⟩ : Shape)) =
      (fun x => x + ((0 : ℤ), (0 : ℤ))) '' (Survey.ShapeFormationAmoebots.axisLine 1 0 : Set Node)
    rw [singleton_support, axisLine_one]
    simp

/-- **Line, rejected**: the always-expand program does not solve the one-particle instance:
the line reading asks every particle to stay contracted. -/
theorem line_expand_fails (asm : Assumptions) :
    ¬ (model asm lineReading).Solves expandProgram singletonWorld := by
  intro hs
  obtain ⟨T, hT, _⟩ := hs.2 alternating ⟨fun _ _ => rfl, alternating_admitted _ _ _⟩
  exact expand_not_settled lineReading.sensing T fun u hu => hT.2.2 u hu 0

/-- A one-particle instance at `(0,0)` around the one-node object `{o}`. -/
abbrev coatWorld (o : Node) : MatterInstance := { singletonWorld with object := {o} }

private theorem dist_one {x y : Node} (h : lattice.Adj x y) : lattice.dist x y = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

/-- **Coating, admitted**: next to the object node `(1,0)`, the stay program coats (layer 1
filled up to `ℓ = 0`, the particle in layer 1) on every admitted run, and the alternating run
with common chirality is admitted. -/
theorem coat_stay_solves (asm : Assumptions) :
    (model asm coatingReading).admits stayProgram (coatWorld (1,0)) ∧
    Admissible coatingReading stayProgram (coatWorld (1,0)) alternating ∧
    (model asm coatingReading).Solves stayProgram (coatWorld (1,0)) := by
  have hadm : Admissible coatingReading stayProgram (coatWorld (1,0)) alternating :=
    ⟨fun _ => rfl, alternating_admitted _ _ _⟩
  have d : lattice.dist ((1,0) : Node) (0,0) = 1 := dist_one ⟨3, by decide⟩
  refine ⟨⟨by decide, ?_, ⟨fun _ => trivial,
      fun i j hij => False.elim (hij (Subsingleton.elim _ _))⟩, trivial⟩, hadm,
    ⟨alternating, hadm⟩, fun r _ => ?_⟩
  · change ConnectedShape singletonWorld.occupied
    rw [singleton_occupied]; exact singleton_connected
  · rw [stay_run (coatWorld (1,0)) (fun _ => rfl)]
    refine ⟨0, ⟨0, fun x i h1 h2 _ => absurd (h1.trans h2) (by omega), fun x hx => ?_⟩,
      fun _ => singleton_support_connected⟩
    have hx' : x ∈ support (fun _ : Fin 1 => (⟨(0,0),none⟩ : Shape)) := hx
    rw [singleton_support, Set.mem_singleton_iff] at hx'
    subst hx'
    refine ⟨1, le_rfl, le_rfl, ⟨(1,0), Set.mem_singleton _, d⟩, fun o ho => ?_⟩
    obtain rfl : o = (1,0) := ho
    exact d.ge

/-- **Coating, rejected**: two nodes away from the object node `(2,0)`, the stay program
does not coat: layer 1 would have to contain the particle (`ℓ = 0`) or be filled (`ℓ ≥ 1`). -/
theorem coat_far_rejected (asm : Assumptions) :
    ¬ (model asm coatingReading).Solves stayProgram (coatWorld (2,0)) := by
  rintro ⟨⟨r, hr⟩, hs⟩
  obtain ⟨T, hT, _⟩ := hs r hr
  rw [stay_run (coatWorld (2,0)) (fun _ => rfl)] at hT
  obtain ⟨ℓ, h1, h2⟩ := hT
  have hmem : ∀ x, x ∈ support (fun _ : Fin 1 => (⟨(0,0),none⟩ : Shape)) ↔ x = (0,0) :=
    fun x => by rw [singleton_support, Set.mem_singleton_iff]
  have d21 : lattice.dist ((2,0) : Node) (1,0) = 1 := dist_one ⟨3, by decide⟩
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · obtain ⟨i, hi1, hi2, ⟨o, ho, hd⟩, _⟩ := h2 (0,0) ((hmem _).2 rfl)
    obtain rfl : o = (2,0) := ho
    obtain rfl : i = 1 := by omega
    have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hd
    rw [adj_iff] at hadj
    revert hadj
    decide
  · have h := h1 (1,0) 1 le_rfl hℓ ⟨⟨(2,0), Set.mem_singleton _, d21⟩, fun o ho => by
      obtain rfl : o = (2,0) := ho
      exact d21.ge⟩
    exact absurd ((hmem _).1 h) (by decide)

/-! ### Two particles: scattering and event-driven activation -/

/-- Two-particle configurations, indexed by `Fin 2` as the instances are. -/
def duo {α : Type} (a b : α) : Fin 2 → α := fun i => if i = 0 then a else b

@[simp] theorem duo_zero {α : Type} (a b : α) : duo a b 0 = a := ite_eq_left rfl
@[simp] theorem duo_one {α : Type} (a b : α) : duo a b 1 = b := ite_eq_right (by decide)

def duoState (a b : Shape) (p q : Option Decision) : State (Fin 2) := ⟨duo a b, duo p q⟩

/-- Two contracted neighbours at `(0,0)` and `(1,0)`. -/
abbrev pairWorld : MatterInstance :=
  { (lineInstance 2) with
    n := 2
    init := duo (flat 0) (flat 1)
    sources := ∅
    colour := fun _ => false }

/-- Expand eastward when the western node is not empty; otherwise stay. One-hop. -/
def flee : Program := fun v => if v.near 3 = .empty then .stay else .expand 0

def roundEvent : ℕ → Event (Fin 2)
  | 0 => .look 0
  | 1 => .move 0
  | 2 => .look 1
  | 3 => .move 1
  | _ => .idle

/-- The eastern particle expands away and contracts, then the western one looks (after its
neighbour has left) and stays; afterwards both are activated in turn. -/
def fleeEvent : ℕ → Event (Fin 2)
  | 0 => .look 1
  | 1 => .move 1
  | 2 => .look 1
  | 3 => .move 1
  | 4 => .look 0
  | 5 => .move 0
  | k+6 => roundEvent (k % 4)

/-- The fair run of the scattering witness. -/
def fleeRun : Run (Fin 2) := ⟨fleeEvent, fun _ => frame⟩

/-- The event-driven run of the "later" reading: the same six events, then nothing (no trigger is pending). -/
def edRun : Run (Fin 2) := ⟨fun t => if t < 6 then fleeEvent t else .idle, fun _ => frame⟩

theorem edRun_early (t : ℕ) (h : t < 6) : edRun.ev t = fleeEvent t := by
  show (if t < 6 then fleeEvent t else .idle) = _
  rw [ite_eq_left h]

theorem edRun_late (t : ℕ) (h : ¬ t < 6) : edRun.ev t = .idle := by
  show (if t < 6 then fleeEvent t else .idle) = _
  rw [ite_eq_right h]

/-- Nobody is ever activated. -/
def quietPair : Run (Fin 2) := ⟨fun _ => .idle, fun _ => frame⟩

def fleeState : ℕ → State (Fin 2)
  | 0 => duoState (flat 0) (flat 1) none none
  | 1 => duoState (flat 0) (flat 1) none (eastDecision 2)
  | 2 => duoState (flat 0) (eastward 1) none none
  | 3 => duoState (flat 0) (eastward 1) none (eastDecision 2)
  | 4 => duoState (flat 0) (flat 2) none none
  | 5 => duoState (flat 0) (flat 2) (some .stay) none
  | 6 => duoState (flat 0) (flat 2) none none
  | _ => duoState (flat 0) (flat 2) none none

def roundState : ℕ → State (Fin 2)
  | 0 => duoState (flat 0) (flat 2) none none
  | 1 => duoState (flat 0) (flat 2) (some .stay) none
  | 2 => duoState (flat 0) (flat 2) none none
  | 3 => duoState (flat 0) (flat 2) none (some .stay)
  | _ => duoState (flat 0) (flat 2) none none

private theorem state_eq2 {s t : State (Fin 2)} (h0 : s.shape 0 = t.shape 0)
    (h1 : s.shape 1 = t.shape 1) (p0 : s.pending 0 = t.pending 0)
    (p1 : s.pending 1 = t.pending 1) : s = t := by
  apply state_eq <;> intro i <;> rcases i with ⟨_ | _ | k, hk⟩
  exacts [h0, h1, absurd hk (by omega), p0, p1, absurd hk (by omega)]

private theorem frame_toGlobal (d : ZMod 6) : frame.toGlobal d = d := by
  simp [frame, LocalOrientation.toGlobal]

private theorem dir0 : dirVec 0 = (1,0) := rfl
private theorem dir3 : dirVec 3 = (-1,0) := rfl
private theorem fin01 : (0 : Fin 2) ≠ 1 := by decide
private theorem fin10 : (1 : Fin 2) ≠ 0 := by decide

private theorem flee_step (sig : Sensing) (hx : sig.exterior = false) (t : ℕ) (ht : t < 6) :
    (fleeState t).step flee sig (fun _ => frame) (fleeEvent t) = fleeState (t+1) := by
  have h12 : lattice.Adj (1,0) (2,0) := adj_east 1
  interval_cases t <;> apply state_eq2 <;>
    norm_num [fleeState, fleeEvent, duoState, State.step, flee, look, cell, occupiedAt,
      moveShape, resolve, edgeOccupied, Uses, Amp.contracted, Amp.neighbour, frame_toGlobal,
      dir0, dir3, flat, eastward, eastDecision, Fin.exists_fin_two, Function.update_apply,
      Prod.mk_add_mk, hx, h12, fin01, fin10]

private theorem round_step (sig : Sensing) (hx : sig.exterior = false) (j : ℕ) (hj : j < 4) :
    (roundState j).step flee sig (fun _ => frame) (roundEvent j) = roundState ((j+1) % 4) := by
  interval_cases j <;> apply state_eq2 <;>
    norm_num [roundState, roundEvent, duoState, State.step, flee, look, cell, occupiedAt,
      moveShape, resolve, edgeOccupied, Uses, Amp.contracted, Amp.neighbour, frame_toGlobal,
      dir0, dir3, flat, Fin.exists_fin_two, Function.update_apply, Prod.mk_add_mk, hx,
      fin01, fin10]

private theorem flee_prefix (r : Run (Fin 2)) (ho : r.orient = fun _ => frame)
    (he : ∀ t < 6, r.ev t = fleeEvent t) (sig : Sensing) (hx : sig.exterior = false) (t : ℕ)
    (ht : t ≤ 6) : r.state flee sig pairWorld.init t = fleeState t := by
  induction t with
  | zero => apply state_eq2 <;> rfl
  | succ t ih =>
    rw [Run.state_succ, ih (by omega), he t (by omega), ho]
    exact flee_step sig hx t (by omega)

private theorem flee_suffix (sig : Sensing) (hx : sig.exterior = false) (k : ℕ) :
    fleeRun.state flee sig pairWorld.init (k+6) = roundState (k % 4) := by
  induction k with
  | zero =>
    show fleeRun.state flee sig pairWorld.init 6 = roundState 0
    rw [flee_prefix fleeRun rfl (fun _ _ => rfl) sig hx 6 le_rfl]
    rfl
  | succ k ih =>
    show fleeRun.state flee sig pairWorld.init (k + 6 + 1) = _
    rw [Run.state_succ, ih, show (k+1) % 4 = (k % 4 + 1) % 4 by omega]
    exact round_step sig hx _ (Nat.mod_lt _ (by decide))

private theorem ed_late (sig : Sensing) (hx : sig.exterior = false) (k : ℕ) :
    edRun.state flee sig pairWorld.init (k+6) = fleeState 6 := by
  induction k with
  | zero => exact flee_prefix edRun rfl (fun t ht => edRun_early t ht) sig hx 6 le_rfl
  | succ k ih =>
    show edRun.state flee sig pairWorld.init (k + 6 + 1) = _
    rw [Run.state_succ, ih, edRun_late (k+6) (by omega)]
    rfl

private theorem roundState_shape (j : ℕ) : (roundState j).shape = duo (flat 0) (flat 2) := by
  rcases j with _ | _ | _ | _ | j <;> rfl

private theorem flee_late_shape (sig : Sensing) (hx : sig.exterior = false) (t : ℕ)
    (ht : 4 ≤ t) : (fleeRun.state flee sig pairWorld.init t).shape = duo (flat 0) (flat 2) := by
  by_cases h6 : t ≤ 6
  · rw [flee_prefix fleeRun rfl (fun _ _ => rfl) sig hx t h6]
    interval_cases t <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
    rw [flee_suffix sig hx k, roundState_shape]

private theorem ed_late_shape (sig : Sensing) (hx : sig.exterior = false) (t : ℕ)
    (ht : 4 ≤ t) : (edRun.state flee sig pairWorld.init t).shape = duo (flat 0) (flat 2) := by
  by_cases h6 : t ≤ 6
  · rw [flee_prefix edRun rfl (fun t ht => edRun_early t ht) sig hx t h6]
    interval_cases t <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
    rw [ed_late sig hx k]
    rfl

private theorem duo_flat_support (x y : ℤ) :
    support (duo (flat x) (flat y)) = {(x,0), (y,0)} := by
  ext z
  constructor
  · rintro (⟨i, hi⟩ | ⟨_, i, hi⟩)
    · rcases i with ⟨_ | _ | k, hk⟩
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
      · exact absurd hk (by omega)
    · rcases i with ⟨_ | _ | k, hk⟩
      · cases hi
      · cases hi
      · exact absurd hk (by omega)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩

/-- The final configuration `(0,0)`, `(2,0)` is scattered and stays. -/
private theorem scatter_of_shape {c : ℕ → Fin 2 → Shape} (T : ℕ)
    (h : ∀ t ≥ T, c t = duo (flat 0) (flat 2)) : scatterAt c T := by
  refine ⟨?_, fun t ht => by rw [h t ht, h T le_rfl]⟩
  rw [h T le_rfl, duo_flat_support]
  rintro x (rfl | rfl) y (rfl | rfl) <;> rw [adj_iff] <;> decide

private theorem far_quiet (i : Fin 2) :
    ¬ (Triggered (duo (flat 0) (flat 2)) i ∨ (duo (flat 0) (flat 2) i).expanded) := by
  rintro (⟨-, j, hij, hadj⟩ | ⟨w, hw⟩)
  · rw [adj_iff] at hadj
    revert hadj hij
    revert j
    fin_cases i <;> decide
  · rcases i with ⟨_ | _ | k, hk⟩
    · cases hw
    · cases hw
    · exact absurd hk (by omega)

private theorem pair_triggered (sig : Sensing) (r : Run (Fin 2)) (i : Fin 2) :
    Triggered (r.state flee sig pairWorld.init 0).shape i := by
  fin_cases i
  · exact ⟨rfl, 1, by decide, adj_east 0⟩
  · exact ⟨rfl, 0, by decide, (adj_east 0).symm⟩

private theorem pair_valid : Valid pairWorld.init := by
  have hc : ∀ a b : Shape, a.tail = none → a.head ≠ b.head → Compatible a b :=
    fun a b ha hh => ⟨hh, fun x y h _ => by
      rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [ha] at h <;> cases h⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact trivial
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hc _ _ rfl (by decide)
    · exact hc _ _ rfl (by decide)
    · exact (hij rfl).elim

/-- **Scattering, admitted** (one hop, fair): the eastern neighbour flees and the western one
then stays, on an admitted fair run; from step 6 on the particles occupy `(0,0)` and `(2,0)`,
which are not adjacent, and stay there. -/
private theorem flee_phased (sig : Sensing) (hx : sig.exterior = false) :
    Phased fleeRun (fleeRun.state flee sig pairWorld.init) := by
  intro t i
  by_cases h6 : t < 6
  · rw [flee_prefix fleeRun rfl (fun _ _ => rfl) _ hx t h6.le]
    interval_cases t <;> fin_cases i <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
    rw [flee_suffix _ hx k]
    change (roundEvent (k % 4) = .look i → _) ∧ (roundEvent (k % 4) = .move i → _)
    have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize k % 4 = j at hk ⊢
    interval_cases j <;> fin_cases i <;> decide

theorem flee_fair : Fair fleeRun := by
  intro i t
  have ev : ∀ j, j < 4 → fleeRun.ev (4*t + j + 6) = roundEvent j := fun j hj => by
    show roundEvent ((4*t + j) % 4) = roundEvent j
    rw [show (4*t + j) % 4 = j by omega]
  fin_cases i
  · exact ⟨⟨4*t + 0 + 6, by omega, (ev 0 (by omega)).trans rfl⟩,
      ⟨4*t + 1 + 6, by omega, (ev 1 (by omega)).trans rfl⟩⟩
  · exact ⟨⟨4*t + 2 + 6, by omega, (ev 2 (by omega)).trans rfl⟩,
      ⟨4*t + 3 + 6, by omega, (ev 3 (by omega)).trans rfl⟩⟩

theorem scatter_trace (asm : Assumptions) :
    let s := fleeRun.state flee scatteringReading.sensing pairWorld.init
    (model asm scatteringReading).admits flee pairWorld ∧
    Admissible scatteringReading flee pairWorld fleeRun ∧
    successAt scatteringReading pairWorld (fun u => (s u).shape) 6 := by
  dsimp only
  have hx : scatteringReading.sensing.exterior = false := rfl
  refine ⟨⟨by decide, trivial, pair_valid, fun i => ?_⟩, ⟨trivial, flee_phased _ hx, flee_fair⟩,
    scatter_of_shape 6 (fun t ht => flee_late_shape _ hx t (by omega)), trivial⟩
  fin_cases i <;> rfl

/-- In the event-driven run nobody is triggered from step 4 on (nobody has a neighbour), and
the eastern particle not from step 2 on (it is expanded until its movement ends). -/
private theorem ed_trigger_lt (u : ℕ) (i : Fin 2)
    (h : TriggerAt (edRun.state flee eventDrivenLaterReading.sensing pairWorld.init) u i) :
    u < 4 ∧ (i = 1 → u < 2) := by
  have hx : eventDrivenLaterReading.sensing.exterior = false := rfl
  have hp := flee_prefix edRun rfl (fun t ht => edRun_early t ht) _ hx
  have h4 : u < 4 := by
    by_contra h4
    have ht := h.triggered
    rw [ed_late_shape _ hx u (by omega)] at ht
    exact far_quiet i (Or.inl ht)
  refine ⟨h4, ?_⟩
  rintro rfl
  by_contra h2
  have hu : u = 2 ∨ u = 3 := by omega
  have hc := h.1
  rw [hp u (by omega)] at hc
  rcases hu with rfl | rfl <;> cases hc

/-- **"Later" reading, admitted with a delayed activation**: the western particle is
triggered from step 0 on ("is neighboring"); its neighbour leaves (step 4), and only then is
it activated, serving the still pending trigger; the run ends scattered. The "as soon as" reading
rejects the same run (the eastern particle moves while the western one is inactive next to it). -/
theorem ed_trace :
    let s := edRun.state flee eventDrivenLaterReading.sensing pairWorld.init
    Admissible eventDrivenLaterReading flee pairWorld edRun ∧
    successAt eventDrivenLaterReading pairWorld (fun u => (s u).shape) 6 ∧
    TriggerAt s 0 0 ∧ ¬ Triggered (s 4).shape 0 ∧
    (∀ t < 4, edRun.ev t ≠ .look 0) ∧ edRun.ev 4 = .look 0 ∧ ¬ EDAtOnce edRun s := by
  dsimp only
  have hx : eventDrivenLaterReading.sensing.exterior = false := rfl
  have hp := flee_prefix edRun rfl (fun t ht => edRun_early t ht) _ hx
  have trig := pair_triggered eventDrivenLaterReading.sensing edRun
  have owed0 : ∀ t ≤ 4, Owed edRun (edRun.state flee eventDrivenLaterReading.sensing pairWorld.init)
      t 0 := fun t ht =>
    ⟨0, Nat.zero_le _, trigger_zero (trig 0),
      fun v _ hv => by interval_cases t <;> interval_cases v <;> decide⟩
  refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_⟩, ⟨scatter_of_shape 6 (fun t ht => ed_late_shape _ hx t
    (by omega)), trivial⟩, trigger_zero (trig 0), ?_, fun t ht => by interval_cases t <;> decide,
    rfl, ?_⟩
  · -- Phased
    intro t i
    by_cases h6 : t < 6
    · rw [hp t h6.le]
      interval_cases t <;> fin_cases i <;> decide
    · rw [edRun_late t h6]
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · -- the guard: contracted particles look only to serve a pending trigger
    intro t i hl hc
    by_cases h6 : t < 6
    · rw [hp t h6.le] at hc
      interval_cases t <;> fin_cases i <;>
        first
        | exact absurd hl (by decide)
        | (revert hc; simp [fleeState, duoState, eastward, flat, Amp.contracted]; done)
        | exact owed0 _ (by omega)
        | exact ⟨0, le_rfl, trigger_zero (trig 1), fun v _ hv => absurd hv (by omega)⟩
    · rw [edRun_late t h6] at hl
      cases hl
  · -- every pending trigger is served by a later Look
    rintro t i ⟨u, -, htr, hno⟩
    obtain ⟨h4, h1⟩ := ed_trigger_lt u i htr
    fin_cases i
    · by_cases ht : t ≤ 4
      · exact ⟨4, ht, rfl⟩
      · exact (hno 4 (by omega) (by omega) rfl).elim
    · have h2 := h1 rfl
      by_cases ht : t ≤ 2
      · exact ⟨2, ht, rfl⟩
      · exact (hno 2 (by omega) (by omega) rfl).elim
  · -- every inactive expanded particle is activated
    intro t i hpend hexp
    fin_cases i
    · by_cases ht : t ≤ 4
      · exact ⟨4, ht, rfl⟩
      · rw [ed_late_shape _ hx t (by omega)] at hexp
        exact (far_quiet 0 (Or.inr hexp)).elim
    · by_cases ht : t ≤ 2
      · exact ⟨2, ht, rfl⟩
      · by_cases h3 : t = 3
        · subst h3
          rw [hp 3 (by omega)] at hpend
          exact absurd hpend (by decide)
        · rw [ed_late_shape _ hx t (by omega)] at hexp
          exact (far_quiet 1 (Or.inr hexp)).elim
  · -- every pending decision is executed
    intro t i hpend
    by_cases h6 : t ≤ 6
    · rw [hp t h6] at hpend
      interval_cases t <;> fin_cases i <;>
        first
        | exact (hpend rfl).elim
        | exact ⟨_, le_rfl, rfl⟩
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
      rw [ed_late _ hx k] at hpend
      fin_cases i <;> exact (hpend rfl).elim
  · rw [ed_late_shape _ hx 4 le_rfl]
    exact fun h => far_quiet 0 (Or.inl h)
  · intro h
    refine h.2.1 1 1 rfl (Or.inr fun k h => (nomatch h)) 0 (by rw [hp 1 (by omega)]; rfl) ?_
    rw [hp 1 (by omega)]
    exact ⟨rfl, 1, by decide, adj_east 0⟩

/-- The delayed run `edRun` is not a run of the row's reading. -/
theorem delayed_run_rejected : ¬ Admissible eventDrivenReading flee pairWorld edRun :=
  fun h => ed_trace.2.2.2.2.2.2 h.2.2

/-- Each of two neighbours is activated once, then never again. -/
def onceRun : Run (Fin 2) := ⟨fun t => if t < 4 then roundEvent t else .idle, fun _ => frame⟩

def onceState (k : ℕ) : State (Fin 2) :=
  duoState (flat 0) (flat 1) (if k = 1 then some .stay else none)
    (if k = 3 then some .stay else none)

private theorem once_states (sig : Sensing) (t : ℕ) :
    onceRun.state stayProgram sig pairWorld.init t = onceState (min t 4) := by
  induction t with
  | zero => apply state_eq2 <;> rfl
  | succ t ih =>
    rw [Run.state_succ, ih]
    by_cases ht : t < 4
    · rw [show onceRun.ev t = roundEvent t from ite_eq_left ht, Nat.min_eq_left ht.le,
        Nat.min_eq_left (by omega : t + 1 ≤ 4)]
      interval_cases t <;> apply state_eq2 <;>
        norm_num [onceState, duoState, roundEvent, State.step, stayProgram, resolve, moveShape,
          Function.update_apply, flat, fin01, fin10]
    · rw [show onceRun.ev t = .idle from ite_eq_right ht, Nat.min_eq_right (by omega : 4 ≤ t),
        Nat.min_eq_right (by omega : 4 ≤ t + 1)]
      rfl

/-- Under the stay program both particles of `pairWorld` keep their neighbour forever. -/
private theorem pair_stay_triggered (r : Run (Fin 2)) (sig : Sensing) (t : ℕ) (i : Fin 2) :
    Triggered (r.state stayProgram sig pairWorld.init t).shape i := by
  rw [(stay_shape pairWorld.init (fun i => by fin_cases i <;> rfl) r sig t).1]
  fin_cases i
  · exact ⟨rfl, 1, by decide, adj_east 0⟩
  · exact ⟨rfl, 0, by decide, (adj_east 0).symm⟩

/-- **Event-driven, rejected (static neighbours served once only)**: two contracted neighbours
that never move are activated once each and never again. Each keeps its neighbour, so an
activation is owed again after its Look and is never served: the run is phased, but neither
`StateTriggered` nor `EventDriven`. (The change-triggered reading of 29 Nov 2026 admitted
this run.) -/
theorem static_once_rejected :
    let s := onceRun.state stayProgram eventDrivenReading.sensing pairWorld.init
    Phased onceRun s ∧ (∀ t i, Triggered (s t).shape i) ∧ onceRun.ev 0 = .look 0 ∧
    (∀ t, 1 ≤ t → onceRun.ev t ≠ .look 0) ∧ ¬ StateTriggered onceRun s ∧
    ¬ EventDriven onceRun s ∧
    ¬ Admissible eventDrivenReading stayProgram pairWorld onceRun := by
  dsimp only
  have hst := once_states eventDrivenReading.sensing
  have trig := pair_stay_triggered onceRun eventDrivenReading.sensing
  have late : ∀ t, 4 ≤ t → onceRun.ev t = .idle := fun t ht => ite_eq_right (by omega)
  have hns : ¬ StateTriggered onceRun
      (onceRun.state stayProgram eventDrivenReading.sensing pairWorld.init) := by
    intro h
    obtain ⟨u, hu, hl⟩ := h 4 0 (by rw [hst]; rfl) (trig 4 0)
    rw [late u hu] at hl
    cases hl
  refine ⟨?_, trig, rfl, ?_, hns, fun h => hns h.stateTriggered,
    fun h => ?_⟩
  · -- Phased
    intro t i
    by_cases h4 : t < 4
    · rw [hst, Nat.min_eq_left h4.le]
      interval_cases t <;> fin_cases i <;> decide
    · rw [late t (by omega)]
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · intro t ht
    by_cases h4 : t < 4
    · interval_cases t <;> decide
    · rw [late t (by omega)]
      exact fun h => (nomatch h)
  · obtain ⟨u, hu, hl | hl⟩ := h.2.2.2.2.1 4 0 (by rw [hst]; rfl) (trig 4 0)
    · rw [late u hu] at hl
      cases hl
    · exact hl (trig u 0)

def togetherEvent : ℕ → Event (Fin 2)
  | 0 => .move 0
  | 1 => .look 0
  | 2 => .move 1
  | _ => .look 1

/-- Two neighbours that are always active: both look, then each in turn moves and looks
again at once. -/
def togetherRun : Run (Fin 2) :=
  ⟨fun t => match t with
    | 0 => .look 0
    | 1 => .look 1
    | k+2 => togetherEvent (k % 4), fun _ => frame⟩

def togetherState (j : ℕ) : State (Fin 2) :=
  duoState (flat 0) (flat 1) (if j = 1 then none else some .stay)
    (if j = 3 then none else some .stay)

private theorem together_states (sig : Sensing) (k : ℕ) :
    togetherRun.state stayProgram sig pairWorld.init (k+2) = togetherState (k % 4) := by
  induction k with
  | zero =>
    apply state_eq2 <;>
      simp [Run.state, togetherRun, togetherState, duoState, State.step, stayProgram, resolve]
  | succ k ih =>
    show togetherRun.state stayProgram sig pairWorld.init (k + 2 + 1) = _
    rw [Run.state_succ, ih, show (k+1) % 4 = (k % 4 + 1) % 4 by omega,
      show togetherRun.ev (k+2) = togetherEvent (k % 4) from rfl]
    have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize k % 4 = j at hk ⊢
    interval_cases j <;> apply state_eq2 <;>
      norm_num [togetherState, togetherEvent, duoState, State.step, stayProgram, resolve,
        moveShape, Function.update_apply, flat, fin01, fin10]

/-- **The "as soon as" reading is satisfiable** under the state trigger: two static
neighbours that are always active form a phased run of `EDAtOnce` (no particle moves while
another one is inactive). -/
theorem at_once_admitted :
    let s := togetherRun.state stayProgram eventDrivenReading.sensing pairWorld.init
    Phased togetherRun s ∧ (∀ t i, Triggered (s t).shape i) ∧ EDAtOnce togetherRun s := by
  dsimp only
  have hst := together_states eventDrivenReading.sensing
  have trig := pair_stay_triggered togetherRun eventDrivenReading.sensing
  have hf : Fair togetherRun := by
    intro i t
    have ev : ∀ j, j < 4 → togetherRun.ev (4*t + j + 2) = togetherEvent j := fun j hj => by
      show togetherEvent ((4*t + j) % 4) = togetherEvent j
      rw [show (4*t + j) % 4 = j by omega]
    fin_cases i
    · exact ⟨⟨4*t + 1 + 2, by omega, (ev 1 (by omega)).trans rfl⟩,
        ⟨4*t + 0 + 2, by omega, (ev 0 (by omega)).trans rfl⟩⟩
    · exact ⟨⟨4*t + 3 + 2, by omega, (ev 3 (by omega)).trans rfl⟩,
        ⟨4*t + 2 + 2, by omega, (ev 2 (by omega)).trans rfl⟩⟩
  refine ⟨?_, trig, fun t i _ _ => trig t i, ?_,
    fun t i _ _ => (hf i t).1.imp fun u hu => ⟨hu.1, Or.inl hu.2⟩,
    fun t i _ _ => (hf i t).1, fun t i _ => (hf i t).2⟩
  · intro t i
    rcases t with _ | _ | k
    · exact ⟨fun _ => rfl, fun h => (nomatch h)⟩
    · refine ⟨fun h => ?_, fun h => (nomatch h)⟩
      cases h
      rfl
    · rw [hst k]
      change (togetherEvent (k % 4) = .look i → _) ∧ (togetherEvent (k % 4) = .move i → _)
      have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize k % 4 = j at hk ⊢
      interval_cases j <;> fin_cases i <;> decide
  · intro t j hm _ i hp _
    rcases t with _ | _ | k
    · cases hm
    · cases hm
    · rw [hst k] at hp
      change togetherEvent (k % 4) = .move j at hm
      have hk : k % 4 < 4 := Nat.mod_lt _ (by decide)
      generalize k % 4 = l at hk hp hm
      interval_cases l
      · fin_cases i <;> cases hp
      · cases hm
      · fin_cases i <;> cases hp
      · cases hm

/-- **Event-driven, admitted (always active)**: the run `togetherRun` of `at_once_admitted` is
admitted by the row's reading. -/
theorem together_admitted : Admissible eventDrivenReading stayProgram pairWorld togetherRun :=
  ⟨trivial, at_once_admitted.1, at_once_admitted.2.2⟩

/-- **ED time is not degenerate under the "later" reading** (sanity check of `EDEpoch`,
coordinator rulings of 29 Nov and 22 Dec 2026). On the admitted ED run `edRun` (`ed_trace`: the eastern neighbour flees, the
western one is activated after that), `[0,6)` is an ED epoch and the first round ends at 6;
afterwards both particles are isolated and nothing is owed, expanded or held, so every step
is an ED epoch. `Epoch`, which asks every particle to look and move, never completes after 6
on the same run. -/
theorem ed_epoch_served :
    let s := edRun.state flee eventDrivenLaterReading.sensing pairWorld.init
    Admissible eventDrivenLaterReading flee pairWorld edRun ∧
    Rounds (EDEpoch edRun s) 1 6 ∧ (∀ a ≥ 6, EDEpoch edRun s a (a+1)) ∧
    ∀ b, ¬ Epoch edRun 6 b := by
  dsimp only
  have hx : eventDrivenLaterReading.sensing.exterior = false := rfl
  have owed0 : Owed edRun (edRun.state flee eventDrivenLaterReading.sensing pairWorld.init) 0 0 :=
    TriggerAt.owed (trigger_zero (pair_triggered eventDrivenLaterReading.sensing edRun 0))
  refine ⟨ed_trace.1, Rounds.next Rounds.zero ⟨by norm_num, fun i => ⟨fun _ => ?_,
    fun h => absurd rfl h⟩⟩ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨4, by norm_num, 5, by norm_num, by norm_num, rfl, rfl⟩
    · exact ⟨0, le_rfl, 1, by norm_num, by norm_num, rfl, rfl⟩
  · rintro u hu ⟨-, h⟩
    obtain ⟨l, -, m, hlm, hmu, -, hm⟩ := (h 0).1 (Or.inl owed0)
    have hm5 : m < 5 := by omega
    clear hlm hmu
    revert hm
    interval_cases m <;> decide
  · intro a ha
    refine ⟨by omega, fun i => ⟨?_, fun h => ?_⟩⟩
    · rintro (⟨u, -, htr, hno⟩ | ⟨hexp, -⟩)
      · obtain ⟨h4, h1⟩ := ed_trigger_lt u i htr
        fin_cases i
        · exact (hno 4 (by omega) (by omega) rfl).elim
        · have h2 := h1 rfl
          exact (hno 2 (by omega) (by omega) rfl).elim
      · rw [ed_late_shape _ hx a (by omega)] at hexp
        exact (far_quiet i (Or.inr hexp)).elim
    · obtain ⟨k, rfl⟩ : ∃ k, a = k + 6 := ⟨a - 6, by omega⟩
      rw [ed_late _ hx k] at h
      fin_cases i <;> exact (h rfl).elim
  · rintro b ⟨-, h⟩
    obtain ⟨l, hl, -, -, -, hlook, -⟩ := h 0
    rw [edRun_late l (by omega)] at hlook
    cases hlook

/-! ### The "as soon as" run that scatters

`promptRun` is the `EDAtOnce` counterpart of `edRun`: both particles look at once, the eastern one
flees, and the western one keeps the decision of its first Look until its neighbour has left. It
is isolated then, and is not activated again. -/

def promptEvent : ℕ → Event (Fin 2)
  | 0 => .look 0
  | 1 => .look 1
  | 2 => .move 1
  | 3 => .look 1
  | 4 => .move 1
  | 5 => .move 0
  | _ => .idle

/-- An "as soon as" run of the fleeing program on two neighbours. -/
def promptRun : Run (Fin 2) := ⟨promptEvent, fun _ => frame⟩

def promptState : ℕ → State (Fin 2)
  | 0 => duoState (flat 0) (flat 1) none none
  | 1 => duoState (flat 0) (flat 1) (some .stay) none
  | 2 => duoState (flat 0) (flat 1) (some .stay) (eastDecision 2)
  | 3 => duoState (flat 0) (eastward 1) (some .stay) none
  | 4 => duoState (flat 0) (eastward 1) (some .stay) (eastDecision 2)
  | 5 => duoState (flat 0) (flat 2) (some .stay) none
  | _ => duoState (flat 0) (flat 2) none none

private theorem prompt_step (sig : Sensing) (hx : sig.exterior = false) (t : ℕ) (ht : t < 6) :
    (promptState t).step flee sig (fun _ => frame) (promptEvent t) = promptState (t+1) := by
  have h12 : lattice.Adj (1,0) (2,0) := adj_east 1
  interval_cases t <;> apply state_eq2 <;>
    norm_num [promptState, promptEvent, duoState, State.step, flee, look, cell, occupiedAt,
      moveShape, resolve, edgeOccupied, Uses, Amp.contracted, Amp.neighbour, frame_toGlobal,
      dir0, dir3, flat, eastward, eastDecision, Fin.exists_fin_two, Function.update_apply,
      Prod.mk_add_mk, hx, h12, fin01, fin10]

private theorem prompt_late (t : ℕ) (ht : 6 ≤ t) :
    promptRun.ev t = .idle ∧ promptState t = duoState (flat 0) (flat 2) none none := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
  exact ⟨rfl, rfl⟩

private theorem prompt_states (sig : Sensing) (hx : sig.exterior = false) (t : ℕ) :
    promptRun.state flee sig pairWorld.init t = promptState t := by
  induction t with
  | zero => apply state_eq2 <;> rfl
  | succ t ih =>
    rw [Run.state_succ, ih]
    by_cases ht : t < 6
    · exact prompt_step sig hx t ht
    · rw [(prompt_late t (by omega)).1, (prompt_late t (by omega)).2,
        (prompt_late (t+1) (by omega)).2]
      rfl

private theorem prompt_late_shape (t : ℕ) (ht : 5 ≤ t) :
    (promptState t).shape = duo (flat 0) (flat 2) := by
  by_cases h6 : t < 6
  · interval_cases t; rfl
  · rw [(prompt_late t (by omega)).2]
    rfl

/-- **Event-driven, admitted with a movement** ("as soon as", `EDAtOnce`): two contracted
neighbours look at once, the eastern one flees, and the run ends scattered. -/
theorem prompt_trace :
    let s := promptRun.state flee eventDrivenReading.sensing pairWorld.init
    Admissible eventDrivenReading flee pairWorld promptRun ∧
    successAt eventDrivenReading pairWorld (fun u => (s u).shape) 5 ∧
    (s 0).shape 1 = flat 1 ∧ (s 3).shape 1 = eastward 1 ∧ (s 5).shape 1 = flat 2 := by
  dsimp only
  have hp := prompt_states eventDrivenReading.sensing rfl
  refine ⟨⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨scatter_of_shape 5 (fun t ht => (congrArg State.shape (hp t)).trans
      (prompt_late_shape t ht)), trivial⟩,
    rfl, by rw [hp]; rfl, by rw [hp]; rfl⟩
  · -- Phased
    intro t i
    by_cases h6 : t < 6
    · rw [hp]
      interval_cases t <;> fin_cases i <;> decide
    · rw [(prompt_late t (by omega)).1]
      exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  · -- contracted particles look only next to a neighbour
    intro t i hl hc
    by_cases h6 : t < 6
    · rw [hp] at hc ⊢
      interval_cases t <;> fin_cases i <;>
        first
        | exact absurd hl (by decide)
        | (cases hc; done)
        | exact ⟨rfl, 1, by decide, adj_east 0⟩
        | exact ⟨rfl, 0, by decide, (adj_east 0).symm⟩
    · rw [(prompt_late t (by omega)).1] at hl
      cases hl
  · -- a batch of moves starts only when no inactive particle has a neighbour
    intro t j hm hb i hn
    by_cases h6 : t < 6
    · rw [hp] at hn
      exfalso
      interval_cases t <;>
        first
        | (cases hm; done)
        | (fin_cases i <;> cases hn; done)
        | exact (hb.resolve_left (by decide)) 1 rfl
    · rw [(prompt_late t (by omega)).1] at hm
      cases hm
  · -- from step 5 on nobody has a neighbour
    intro t i _ _
    refine ⟨t + 6, by omega, Or.inr ?_⟩
    rw [hp, prompt_late_shape _ (by omega)]
    exact fun h => far_quiet i (Or.inl h)
  · -- every inactive expanded particle is activated
    intro t i hn hexp
    rw [hp] at hn hexp
    by_cases h5 : 5 ≤ t
    · rw [prompt_late_shape t h5] at hexp
      exact (far_quiet i (Or.inr hexp)).elim
    · obtain ⟨w, hw⟩ := hexp
      interval_cases t <;> fin_cases i <;>
        first
        | (cases hw; done)
        | (cases hn; done)
        | exact ⟨3, by omega, rfl⟩
  · -- every pending decision is executed
    intro t i hpend
    rw [hp] at hpend
    by_cases h6 : t < 6
    · interval_cases t <;> fin_cases i <;>
        first
        | exact (hpend rfl).elim
        | exact ⟨_, le_rfl, rfl⟩
        | exact ⟨5, by omega, rfl⟩
    · rw [(prompt_late t (by omega)).2] at hpend
      fin_cases i <;> exact (hpend rfl).elim

/-- **An "as soon as" run need not be a "later" run**: in `promptRun` the neighbour of the western
particle leaves while that particle holds its decision. The "later" reading still owes it a Look
(`EventDriven.look_after_departure`), which the "as soon as" reading forbids, since the particle is
isolated. -/
theorem prompt_not_later :
    Admissible eventDrivenReading flee pairWorld promptRun ∧
    ¬ Admissible eventDrivenLaterReading flee pairWorld promptRun := by
  refine ⟨prompt_trace.1, fun h => ?_⟩
  have hp := prompt_states eventDrivenLaterReading.sensing rfl
  obtain ⟨u, hu, hl⟩ := h.2.2.2.1 6 0 ⟨1, by omega, by
    unfold TriggerAt
    rw [hp]
    exact ⟨rfl, 1, by decide, adj_east 0⟩, fun v h1 h2 => by interval_cases v <;> decide⟩
  rw [(prompt_late u hu).1] at hl
  cases hl

/-- **ED time on the scattering run** (sanity check of `EDAtOnceEpoch` on the admitted run
`promptRun`): the first round is `[0,6)`; afterwards both particles are isolated and inactive, so
every step is an epoch. `Epoch`, which asks every particle to look and move, never completes after
6 on the same run. -/
theorem prompt_epoch_served :
    let s := promptRun.state flee eventDrivenReading.sensing pairWorld.init
    Admissible eventDrivenReading flee pairWorld promptRun ∧
    Rounds (EDAtOnceEpoch promptRun s) 1 6 ∧ (∀ a ≥ 6, EDAtOnceEpoch promptRun s a (a+1)) ∧
    ∀ b, ¬ Epoch promptRun 6 b := by
  dsimp only
  have hp := prompt_states eventDrivenReading.sensing rfl
  refine ⟨prompt_trace.1, Rounds.next Rounds.zero ⟨by norm_num, fun i => ⟨fun _ _ => Or.inl ?_,
    fun h => absurd rfl h⟩⟩ ?_, ?_, ?_⟩
  · fin_cases i
    · exact ⟨0, le_rfl, 5, by norm_num, by norm_num, rfl, rfl⟩
    · exact ⟨1, by norm_num, 2, by norm_num, by norm_num, rfl, rfl⟩
  · rintro u hu ⟨-, h⟩
    rcases (h 0).1 rfl (Or.inl (pair_triggered _ promptRun 0)) with
      ⟨l, -, m, hlm, hmu, -, hm⟩ | ⟨v, -, hvu, hn, -, hnt⟩
    · have hm5 : m < 5 := by omega
      clear hlm hmu
      revert hm
      interval_cases m <;> decide
    · have hv6 : v < 6 := by omega
      rw [hp] at hn hnt
      clear hvu
      interval_cases v <;>
        first
        | (cases hn; done)
        | exact hnt ⟨rfl, 1, by decide, adj_east 0⟩
  · intro a ha
    refine ⟨by omega, fun i => ⟨fun _ h => ?_, fun h => ?_⟩⟩
    · rw [hp, prompt_late_shape a (by omega)] at h
      exact (far_quiet i h).elim
    · rw [hp, (prompt_late a ha).2] at h
      fin_cases i <;> exact (h rfl).elim
  · rintro b ⟨-, h⟩
    obtain ⟨l, hl, -, -, -, hlook, -⟩ := h 0
    rw [(prompt_late l hl).1] at hlook
    cases hlook

/-! ### What the two readings do after a departure -/

omit [DecidableEq ι] in
/-- A trigger that is not served by a Look at the same step stays owed at the next step, also
if the particle was holding a decision and its last neighbour leaves at this step. -/
theorem TriggerAt.owed_succ {r : Run ι} {s : History ι} {t : ℕ} {i : ι} (h : TriggerAt s t i)
    (hl : r.ev t ≠ .look i) : Owed r s (t+1) i :=
  ⟨t, Nat.le_succ t, h, fun v h1 h2 => by
    obtain rfl : v = t := by omega
    exact hl⟩

omit [DecidableEq ι] in
/-- **"Later": every departure forces a further Look of the particle left behind**: if `j` moves
while the contracted `i` has a neighbour, `i` looks again later, even if it has become isolated. -/
theorem EventDriven.look_after_departure {r : Run ι} {s : History ι} (h : EventDriven r s)
    {t : ℕ} {i j : ι} (ht : TriggerAt s t i) (hm : r.ev t = .move j) :
    ∃ u > t, r.ev u = .look i :=
  h.2.1 (t+1) i (ht.owed_succ (by rw [hm]; exact fun h => (nomatch h)))

omit [DecidableEq ι] in
/-- **"As soon as": no isolated Look**: a contracted particle without a neighbour never looks. -/
theorem EDAtOnce.no_isolated_look {r : Run ι} {s : History ι} (h : EDAtOnce r s) {t : ℕ} {i : ι}
    (hc : ((s t).shape i).contracted) (hiso : ∀ j, ¬ Nbr (s t).shape i j) : r.ev t ≠ .look i :=
  fun hl => (h.1 t i hl hc).2.elim hiso

/-! ### Every guarded prefix extends to an "as soon as" run

After a finite prefix the continuation works in blocks of `n + 1` events: in the first `n` slots
the particles look in turn, each only if it is inactive and either expanded or next to another
particle; in the last slot one particle, chosen in cyclic order, executes its decision. -/

/-- An inactive particle that does not look stays inactive and keeps its shape. -/
theorem State.step_inactive {s : State ι} {i : ι} (h : s.pending i = none) (P : Program)
    (sig : Sensing) (o : ι → LocalOrientation) {e : Event ι} (he : e ≠ .look i) :
    (s.step P sig o e).pending i = none ∧ (s.step P sig o e).shape i = s.shape i := by
  cases e with
  | idle => exact ⟨h, rfl⟩
  | look j =>
    have hj : i ≠ j := fun hj => he (by rw [hj])
    simp only [State.step]
    split
    · exact ⟨by simp [Function.update_of_ne hj, h], rfl⟩
    · exact ⟨h, rfl⟩
  | move j =>
    by_cases hj : i = j
    · subst hj
      simp [State.step, h]
    · simp only [State.step]
      split
      · exact ⟨h, rfl⟩
      · simp [Function.update_of_ne hj, h]

/-- A held decision is kept until the particle moves. -/
theorem State.step_held {s : State ι} {i : ι} (h : s.pending i ≠ none) (P : Program)
    (sig : Sensing) (o : ι → LocalOrientation) {e : Event ι} (he : e ≠ .move i) :
    (s.step P sig o e).pending i ≠ none := by
  cases e with
  | idle => exact h
  | look j =>
    by_cases hj : i = j
    · subst hj
      simp [State.step, h]
    · simp only [State.step]
      split
      · simpa [Function.update_of_ne hj] using h
      · exact h
  | move j =>
    have hj : i ≠ j := fun hj => he (by rw [hj])
    simp only [State.step]
    split
    · exact h
    · simpa [Function.update_of_ne hj] using h

/-- After its Look a particle holds a decision. -/
theorem State.step_look (s : State ι) (i : ι) (P : Program) (sig : Sensing)
    (o : ι → LocalOrientation) : (s.step P sig o (.look i)).pending i ≠ none := by
  simp only [State.step]
  split
  · simp
  · assumption

/-- Only a Move event changes a shape. -/
theorem State.step_shape (s : State ι) (P : Program) (sig : Sensing) (o : ι → LocalOrientation)
    {e : Event ι} (he : ∀ j, e ≠ .move j) : (s.step P sig o e).shape = s.shape := by
  cases e with
  | idle => rfl
  | look j => simp only [State.step]; split <;> rfl
  | move j => exact (he j rfl).elim

section Between

variable {r : Run ι} {P : Program} {sig : Sensing} {init : ι → Shape} {a b : ℕ} {i : ι}

/-- Without a Look an inactive particle stays inactive and keeps its shape. -/
theorem Run.inactive_between (hab : a ≤ b) (h : (r.state P sig init a).pending i = none)
    (hl : ∀ u, a ≤ u → u < b → r.ev u ≠ .look i) :
    (r.state P sig init b).pending i = none ∧
      (r.state P sig init b).shape i = (r.state P sig init a).shape i := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ b hab ih =>
    obtain ⟨h1, h2⟩ := ih fun u h1 h2 => hl u h1 (by omega)
    have h3 := State.step_inactive h1 P sig r.orient (hl b hab (by omega))
    exact ⟨h3.1, h3.2.trans h2⟩

/-- Without a Move a held decision is kept. -/
theorem Run.held_between (hab : a ≤ b) (h : (r.state P sig init a).pending i ≠ none)
    (hm : ∀ u, a ≤ u → u < b → r.ev u ≠ .move i) : (r.state P sig init b).pending i ≠ none := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    exact State.step_held (ih fun u h1 h2 => hm u h1 (by omega)) P sig r.orient
      (hm b hab (by omega))

/-- Without a Move the shapes are kept. -/
theorem Run.shape_between (hab : a ≤ b) (hm : ∀ u, a ≤ u → u < b → ∀ j, r.ev u ≠ .move j) :
    (r.state P sig init b).shape = (r.state P sig init a).shape := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    exact (State.step_shape _ P sig r.orient (hm b hab (by omega))).trans
      (ih fun u h1 h2 => hm u h1 (by omega))

end Between

section Extension

variable {n : ℕ}

/-- The event of slot `k` of the continuation in the state `x`. -/
def slotEvent (hn : 0 < n) (k : ℕ) (x : State (Fin n)) : Event (Fin n) :=
  if h : k % (n+1) < n then
    if x.pending ⟨k % (n+1), h⟩ = none ∧
        (Triggered x.shape ⟨k % (n+1), h⟩ ∨ (x.shape ⟨k % (n+1), h⟩).expanded)
    then .look ⟨k % (n+1), h⟩ else .idle
  else if x.pending ⟨k / (n+1) % n, Nat.mod_lt _ hn⟩ = none then .idle
    else .move ⟨k / (n+1) % n, Nat.mod_lt _ hn⟩

private theorem slot_look {hn : 0 < n} {k : ℕ} {x : State (Fin n)} {i : Fin n}
    (h : slotEvent hn k x = .look i) :
    x.pending i = none ∧ (Triggered x.shape i ∨ (x.shape i).expanded) := by
  unfold slotEvent at h
  split at h
  · split at h
    · rename_i h2
      cases h
      exact h2
    · cases h
  · split at h <;> cases h

private theorem slot_move {hn : 0 < n} {k : ℕ} {x : State (Fin n)} {i : Fin n}
    (h : slotEvent hn k x = .move i) : x.pending i ≠ none ∧ n ≤ k % (n+1) := by
  unfold slotEvent at h
  split at h
  · split at h <;> cases h
  · split at h
    · cases h
    · rename_i h1 h2
      cases h
      exact ⟨h2, Nat.not_lt.mp h1⟩

private theorem slot_look_eq (hn : 0 < n) {k : ℕ} {x : State (Fin n)} {i : Fin n}
    (hk : k % (n+1) = i.val) (hp : x.pending i = none)
    (hx : Triggered x.shape i ∨ (x.shape i).expanded) : slotEvent hn k x = .look i := by
  have h : k % (n+1) < n := hk ▸ i.isLt
  have hi : (⟨k % (n+1), h⟩ : Fin n) = i := Fin.ext hk
  unfold slotEvent
  split
  · rw [hi]
    split
    · rfl
    · rename_i h2
      exact (h2 ⟨hp, hx⟩).elim
  · exact absurd h (by assumption)

private theorem slot_move_eq (hn : 0 < n) {k : ℕ} {x : State (Fin n)} {i : Fin n}
    (hk : k % (n+1) = n) (hi : k / (n+1) % n = i.val) (hp : x.pending i ≠ none) :
    slotEvent hn k x = .move i := by
  have hi' : (⟨k / (n+1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hi
  unfold slotEvent
  split
  · omega
  · rw [hi']
    split
    · rename_i h2
      exact (hp h2).elim
    · rfl

/-- The states of the run that follows `pre` before `L` and the slots afterwards. -/
def extHist (hn : 0 < n) (P : Program) (sig : Sensing) (o : Fin n → LocalOrientation)
    (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ) : ℕ → State (Fin n)
  | 0 => ⟨init, fun _ => none⟩
  | t+1 => (extHist hn P sig o init pre L t).step P sig o
      (if t < L then pre t else slotEvent hn (t-L) (extHist hn P sig o init pre L t))

/-- The run that follows `pre` before `L` and the slots afterwards. -/
def extRun (hn : 0 < n) (P : Program) (sig : Sensing) (o : Fin n → LocalOrientation)
    (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ) : Run (Fin n) :=
  ⟨fun t => if t < L then pre t else slotEvent hn (t-L) (extHist hn P sig o init pre L t), o⟩

variable (hn : 0 < n) (P : Program) (sig : Sensing) (o : Fin n → LocalOrientation)
  (init : Fin n → Shape) (pre : ℕ → Event (Fin n)) (L : ℕ)

theorem extRun_state (t : ℕ) : (extRun hn P sig o init pre L).state P sig init t =
    extHist hn P sig o init pre L t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Run.state_succ, ih]; rfl

theorem extRun_early {t : ℕ} (h : t < L) : (extRun hn P sig o init pre L).ev t = pre t :=
  ite_eq_left h

theorem extRun_late {t : ℕ} (h : L ≤ t) : (extRun hn P sig o init pre L).ev t =
    slotEvent hn (t-L) ((extRun hn P sig o init pre L).state P sig init t) := by
  rw [extRun_state]
  exact ite_eq_right (Nat.not_lt.mpr h)

/-- **Every guarded finite prefix extends to a run of the "as soon as" reading**, for every
program, start and frames: before `L` the prefix respects the phases, contracted particles look
only next to a neighbour, and a batch of moves starts only when no inactive contracted particle has
a neighbour. -/
theorem extRun_atOnce
    (hpre : ∀ t < L,
      (∀ i, pre t = .look i →
        ((extRun hn P sig o init pre L).state P sig init t).pending i = none ∧
        ((((extRun hn P sig o init pre L).state P sig init t).shape i).contracted →
          Triggered ((extRun hn P sig o init pre L).state P sig init t).shape i)) ∧
      (∀ j, pre t = .move j →
        ((extRun hn P sig o init pre L).state P sig init t).pending j ≠ none ∧
        (BatchStart (extRun hn P sig o init pre L) t → ∀ i,
          ((extRun hn P sig o init pre L).state P sig init t).pending i = none →
          ¬ Triggered ((extRun hn P sig o init pre L).state P sig init t).shape i))) :
    Phased (extRun hn P sig o init pre L) ((extRun hn P sig o init pre L).state P sig init) ∧
    EDAtOnce (extRun hn P sig o init pre L)
      ((extRun hn P sig o init pre L).state P sig init) := by
  have early := fun t (h : t < L) => extRun_early hn P sig o init pre L h
  have late := fun t (h : L ≤ t) => extRun_late hn P sig o init pre L h
  generalize extRun hn P sig o init pre L = r at hpre early late ⊢
  -- the Look slot of `i` after `t`
  have lookSlot : ∀ t (i : Fin n), ∃ u ≥ t, L ≤ u ∧ (u - L) % (n+1) = i.val := fun t i => by
    refine ⟨L + ((n+1) * t + i.val), ?_, by omega, ?_⟩
    · have : t ≤ (n+1) * t := Nat.le_mul_of_pos_left t (Nat.succ_pos n)
      omega
    · rw [Nat.add_sub_cancel_left, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
  -- the Move slot of `i` after `t`
  have moveSlot : ∀ t (i : Fin n), ∃ u ≥ t, L ≤ u ∧ (u - L) % (n+1) = n ∧
      (u - L) / (n+1) % n = i.val := fun t i => by
    refine ⟨L + ((n+1) * (n * t + i.val) + n), ?_, by omega, ?_, ?_⟩
    · have h1 : t ≤ n * t := Nat.le_mul_of_pos_left t hn
      have h2 : n * t + i.val ≤ (n+1) * (n * t + i.val) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      omega
    · rw [Nat.add_sub_cancel_left, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_self n)
    · rw [Nat.add_sub_cancel_left, Nat.mul_add_div (Nat.succ_pos n),
        Nat.div_eq_of_lt (Nat.lt_succ_self n), Nat.add_zero, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt i.isLt
  refine ⟨fun t i => ⟨fun hl => ?_, fun hm => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : t < L
    · exact ((hpre t h).1 i ((early t h).symm.trans hl)).1
    · rw [late t (by omega)] at hl
      exact (slot_look hl).1
  · by_cases h : t < L
    · exact ((hpre t h).2 i ((early t h).symm.trans hm)).1
    · rw [late t (by omega)] at hm
      exact (slot_move hm).1
  · intro t i hl hc
    by_cases h : t < L
    · exact ((hpre t h).1 i ((early t h).symm.trans hl)).2 hc
    · rw [late t (by omega)] at hl
      rcases (slot_look hl).2 with h2 | ⟨w, hw⟩
      · exact h2
      · rw [show ((r.state P sig init t).shape i).tail = none from hc] at hw
        cases hw
  · intro t j hm hb i hi ht
    by_cases h : t < L
    · exact ((hpre t h).2 j ((early t h).symm.trans hm)).2 hb i hi ht
    · rw [late t (by omega)] at hm
      have hslot : (t - L) % (n+1) = n := by
        have := (slot_move hm).2
        have := Nat.mod_lt (t - L) (show 0 < n+1 by omega)
        omega
      have hle : n ≤ t - L := hslot ▸ Nat.mod_le _ _
      -- the slots of the block before `t` are Look slots
      have hmod : ∀ d < n, (t - n + d - L) % (n+1) = d := fun d hd => by
        have h1 := Nat.div_add_mod (t - L) (n+1)
        rw [hslot] at h1
        have h2 : t - n + d - L = (n+1) * ((t - L) / (n+1)) + d := by omega
        rw [h2, Nat.mul_add_mod]
        exact Nat.mod_eq_of_lt (by omega)
      have nomove : ∀ u, t - n ≤ u → u < t → ∀ k, r.ev u ≠ .move k := fun u h1 h2 k hk => by
        rw [late u (by omega)] at hk
        have h3 := (slot_move hk).2
        have h4 := hmod (u - (t - n)) (by omega)
        rw [show t - n + (u - (t - n)) - L = u - L by omega] at h4
        omega
      have hiu := i.isLt
      have hshape := Run.shape_between (P := P) (sig := sig) (init := init)
        (show t - n + i.val ≤ t by omega) fun u h1 h2 => nomove u (by omega) h2
      rw [hshape] at ht
      have held : (r.state P sig init (t - n + i.val + 1)).pending i ≠ none := by
        by_cases hq : (r.state P sig init (t - n + i.val)).pending i = none
        · have hev : r.ev (t - n + i.val) = .look i := by
            rw [late _ (by omega)]
            exact slot_look_eq hn (hmod i.val hiu) hq (Or.inl ht)
          rw [Run.state_succ, hev]
          exact State.step_look _ _ _ _ _
        · exact State.step_held hq P sig r.orient (nomove _ (by omega) (by omega) i)
      exact Run.held_between (show t - n + i.val + 1 ≤ t by omega) held
        (fun u h1 h2 => nomove u (by omega) h2 i) hi
  · intro t i hi ht
    obtain ⟨u, hu, hL, hs⟩ := lookSlot t i
    by_cases hl : ∃ v, t ≤ v ∧ v < u ∧ r.ev v = .look i
    · obtain ⟨v, h1, -, h3⟩ := hl
      exact ⟨v, h1, Or.inl h3⟩
    · have hq := Run.inactive_between hu hi fun v h1 h2 h3 => hl ⟨v, h1, h2, h3⟩
      by_cases htu : Triggered (r.state P sig init u).shape i
      · exact ⟨u, hu, Or.inl ((late u hL).trans (slot_look_eq hn hs hq.1 (Or.inl htu)))⟩
      · exact ⟨u, hu, Or.inr htu⟩
  · intro t i hi hx
    obtain ⟨u, hu, hL, hs⟩ := lookSlot t i
    by_cases hl : ∃ v, t ≤ v ∧ v < u ∧ r.ev v = .look i
    · obtain ⟨v, h1, -, h3⟩ := hl
      exact ⟨v, h1, h3⟩
    · have hq := Run.inactive_between hu hi fun v h1 h2 h3 => hl ⟨v, h1, h2, h3⟩
      exact ⟨u, hu, (late u hL).trans (slot_look_eq hn hs hq.1 (Or.inr (by rwa [hq.2])))⟩
  · intro t i hi
    obtain ⟨u, hu, hL, hs, hs'⟩ := moveSlot t i
    by_cases hl : ∃ v, t ≤ v ∧ v < u ∧ r.ev v = .move i
    · obtain ⟨v, h1, -, h3⟩ := hl
      exact ⟨v, h1, h3⟩
    · have hq := Run.held_between hu hi fun v h1 h2 h3 => hl ⟨v, h1, h2, h3⟩
      exact ⟨u, hu, (late u hL).trans (slot_move_eq hn hs hs' hq)⟩

end Extension

/-- **The row's reading is never empty**: every program has an admitted run from every start with
at least one particle, in particular from every start the model admits. -/
theorem every_program_admitted (P : Program) (w : MatterInstance) (hn : 0 < w.n) :
    ∃ r, Admissible eventDrivenReading P w r :=
  ⟨extRun hn P eventDrivenReading.sensing (fun _ => frame) w.init (fun _ => .idle) 0, trivial,
    extRun_atOnce hn P _ _ w.init _ 0 fun t ht => absurd ht (Nat.not_lt_zero t)⟩

/-- **A synchronous round is admitted**: on two neighbours every program, also the one that stays,
has an admitted run that starts with both Looks followed by both Moves. The two Moves form one
batch. The source calls ED-Async "clearly more general than the synchronous case where all
particles are always active" (Navarra2025Scattering §4, PDF p. 5). -/
theorem synchronous_round_admitted (P : Program) :
    ∃ r : Run (Fin 2), Admissible eventDrivenReading P pairWorld r ∧
      r.ev 0 = .look 0 ∧ r.ev 1 = .look 1 ∧ r.ev 2 = .move 0 ∧ r.ev 3 = .move 1 := by
  let pre : ℕ → Event (Fin 2) := fun t =>
    match t with
    | 0 => .look 0
    | 1 => .look 1
    | 2 => .move 0
    | _ => .move 1
  have key := extRun_atOnce (n := 2) (by decide) P eventDrivenReading.sensing (fun _ => frame)
    pairWorld.init pre 4
  have early := fun t (h : t < 4) => extRun_early (n := 2) (by decide) P
    eventDrivenReading.sensing (fun _ => frame) pairWorld.init pre 4 h
  refine ⟨extRun (n := 2) (by decide) P eventDrivenReading.sensing (fun _ => frame)
    pairWorld.init pre 4, ⟨trivial, key ?_⟩, early 0 (by decide), early 1 (by decide),
    early 2 (by decide), early 3 (by decide)⟩
  clear key
  generalize extRun (n := 2) (by decide) P eventDrivenReading.sensing (fun _ => frame)
    pairWorld.init pre 4 = r at early ⊢
  have e0 : r.ev 0 = .look 0 := early 0 (by decide)
  have e1 : r.ev 1 = .look 1 := early 1 (by decide)
  have e2 : r.ev 2 = .move 0 := early 2 (by decide)
  have trig : ∀ i : Fin 2, Triggered pairWorld.init i := fun i => by
    fin_cases i
    · exact ⟨rfl, 1, by decide, adj_east 0⟩
    · exact ⟨rfl, 0, by decide, (adj_east 0).symm⟩
  have s1 : (r.state P eventDrivenReading.sensing pairWorld.init 1).shape = pairWorld.init :=
    State.step_shape _ P _ r.orient (by rw [e0]; exact fun j h => (nomatch h))
  have p10 : (r.state P eventDrivenReading.sensing pairWorld.init 1).pending 0 ≠ none := by
    rw [Run.state_succ, e0]; exact State.step_look _ _ _ _ _
  have p11 : (r.state P eventDrivenReading.sensing pairWorld.init 1).pending 1 = none :=
    (State.step_inactive rfl P _ r.orient (by rw [e0]; decide)).1
  have p20 : (r.state P eventDrivenReading.sensing pairWorld.init 2).pending 0 ≠ none :=
    State.step_held p10 P _ r.orient (by rw [e1]; decide)
  have p21 : (r.state P eventDrivenReading.sensing pairWorld.init 2).pending 1 ≠ none := by
    rw [Run.state_succ, e1]; exact State.step_look _ _ _ _ _
  have p31 : (r.state P eventDrivenReading.sensing pairWorld.init 3).pending 1 ≠ none :=
    State.step_held p21 P _ r.orient (by rw [e2]; decide)
  intro t ht
  interval_cases t
  · refine ⟨fun i _ => ⟨rfl, fun _ => trig i⟩, fun j h => (nomatch h)⟩
  · refine ⟨fun i h => ?_, fun j h => (nomatch h)⟩
    cases h
    exact ⟨p11, fun _ => by rw [s1]; exact trig 1⟩
  · refine ⟨fun i h => (nomatch h), fun j h => ?_⟩
    cases h
    refine ⟨p20, fun _ i hi => ?_⟩
    fin_cases i
    · exact (p20 hi).elim
    · exact (p21 hi).elim
  · refine ⟨fun i h => (nomatch h), fun j h => ?_⟩
    cases h
    exact ⟨p31, fun hb => ((hb.resolve_left (by decide)) 0 e2).elim⟩

/-! ### Time never stops under "as soon as" -/

section Time

variable {n : ℕ} {r : Run (Fin n)} {P : Program} {sig : Sensing} {init : Fin n → Shape}

/-- On every run of the "as soon as" reading an epoch starts at every time and is completed. -/
theorem EDAtOnce.exists_epoch (h : EDAtOnce r (r.state P sig init)) (a : ℕ) :
    ∃ b, EDAtOnceEpoch r (r.state P sig init) a b := by
  have key : ∀ i : Fin n, ∃ b, ∀ c ≥ b,
      ((r.state P sig init a).pending i = none →
        (Triggered (r.state P sig init a).shape i ∨ ((r.state P sig init a).shape i).expanded) →
        (∃ l ≥ a, ∃ m > l, m < c ∧ r.ev l = .look i ∧ r.ev m = .move i) ∨
        ∃ u ≥ a, u < c ∧ (r.state P sig init u).pending i = none ∧
          ((r.state P sig init u).shape i).contracted ∧
          ¬ Triggered (r.state P sig init u).shape i) ∧
      ((r.state P sig init a).pending i ≠ none → ∃ m ≥ a, m < c ∧ r.ev m = .move i) := by
    intro i
    by_cases hp : (r.state P sig init a).pending i = none
    · by_cases hl : ∃ l ≥ a, r.ev l = .look i
      · obtain ⟨l, hla, hl⟩ := hl
        obtain ⟨m, hm, he⟩ := h.2.2.2.2 (l+1) i (by
          rw [Run.state_succ, hl]; exact State.step_look _ _ _ _ _)
        exact ⟨m+1, fun c hc => ⟨fun _ _ => Or.inl ⟨l, hla, m, by omega, by omega, hl, he⟩,
          fun h' => absurd hp h'⟩⟩
      · by_cases ht : Triggered (r.state P sig init a).shape i
        · obtain ⟨u, hu, hv | hv⟩ := h.2.2.1 a i hp ht
          · exact (hl ⟨u, hu, hv⟩).elim
          · have hq := Run.inactive_between hu hp fun v h1 _ h3 => hl ⟨v, h1, h3⟩
            exact ⟨u+1, fun c hc => ⟨fun _ _ => Or.inr ⟨u, hu, by omega, hq.1,
              by rw [hq.2]; exact ht.1, hv⟩, fun h' => absurd hp h'⟩⟩
        · refine ⟨0, fun c _ => ⟨fun _ h' => ?_, fun h' => absurd hp h'⟩⟩
          exact (hl (h.2.2.2.1 a i hp (h'.resolve_left ht))).elim
    · obtain ⟨m, hm, he⟩ := h.2.2.2.2 a i hp
      exact ⟨m+1, fun c hc => ⟨fun h' => absurd h' hp, fun _ => ⟨m, hm, by omega, he⟩⟩⟩
  choose f hf using key
  exact ⟨max (a+1) (Finset.univ.sup f), lt_of_lt_of_le (Nat.lt_succ_self a) (le_max_left _ _),
    fun i => hf i _ (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))⟩

/-- **ED time is not degenerate**: every run of the "as soon as" reading completes every number `k`
of rounds, the last one at a time `b ≥ k`, so a success on it is always followed by the end of a
round. -/
theorem EDAtOnce.exists_rounds (h : EDAtOnce r (r.state P sig init)) (k : ℕ) :
    ∃ b ≥ k, Rounds (EDAtOnceEpoch r (r.state P sig init)) k b := by
  induction k with
  | zero => exact ⟨0, le_rfl, Rounds.zero⟩
  | succ k ih =>
    obtain ⟨a, hka, ha⟩ := ih
    exact ⟨Nat.find (h.exists_epoch a),
      lt_of_le_of_lt hka (Nat.find_spec (h.exists_epoch a)).1, Rounds.next ha (Nat.find_spec (h.exists_epoch a))
      fun u hu => Nat.find_min (h.exists_epoch a) hu⟩

end Time

/-- **Event-driven, rejected (no activation at all)**: two contracted neighbours that are
never activated violate ED-Async: each has a neighbour from the start on ("is neighboring") and
keeps it, but never looks. -/
theorem static_neighbour_rejected (P : Program) :
    ¬ Admissible eventDrivenReading P pairWorld quietPair := by
  intro h
  have hs : ∀ t, quietPair.state P eventDrivenReading.sensing pairWorld.init t =
      ⟨pairWorld.init, fun _ => none⟩ := fun t => by
    induction t with
    | zero => rfl
    | succ _ ih => exact ih
  have ht : Triggered pairWorld.init 0 := ⟨rfl, 1, by decide, adj_east 0⟩
  obtain ⟨u, _, hu | hu⟩ := h.2.2.2.2.1 0 0 rfl ht
  · cases hu
  · rw [hs] at hu
    exact hu ht

/-- **Scattering and event-driven, rejected program**: staying put never scatters two
neighbours, under either scheduler. -/
theorem scatter_stay_rejected (asm : Assumptions) :
    ¬ (model asm scatteringReading).Solves stayProgram pairWorld ∧
    ¬ (model asm eventDrivenReading).Solves stayProgram pairWorld := by
  have hc : ∀ i, (pairWorld.init i).contracted := fun i => by
    fin_cases i <;> rfl
  have key : ∀ T, ¬ scatterAt (fun _ : ℕ => pairWorld.init) T := by
    rintro T ⟨h, _⟩
    exact h (0,0) (Or.inl ⟨0, rfl⟩) (1,0) (Or.inl ⟨1, rfl⟩) (adj_east 0)
  constructor
  · rintro ⟨⟨r, hr⟩, hs⟩
    obtain ⟨T, hT, _⟩ := hs r hr
    rw [stay_run pairWorld hc] at hT
    exact key T hT
  · rintro ⟨⟨r, hr⟩, hs⟩
    obtain ⟨T, hT, _⟩ := hs r hr
    rw [stay_run pairWorld hc] at hT
    exact key T hT

/-! ### The line reading with a movement -/

/-- **A turning move** (one hop, full orientation): a particle whose western node holds a
contracted particle expands toward local direction 2 (north-west); otherwise it stays. -/
def turn : Program := fun v => if v.near 3 = .contracted then .expand 2 else .stay

/-- The eastern particle at `(1,0)`, expanded toward `(0,1)`. -/
def bent : Shape := ⟨(1,0), some (0,1)⟩
/-- The eastern particle after its movement, contracted at `(0,1)`. -/
def top : Shape := ⟨(0,1), none⟩

def turnState : ℕ → State (Fin 2)
  | 0 => duoState (flat 0) (flat 1) none none
  | 1 => duoState (flat 0) (flat 1) none (some (.toward (0,1)))
  | 2 => duoState (flat 0) bent none none
  | 3 => duoState (flat 0) bent none (some (.toward (0,1)))
  | 4 => duoState (flat 0) top none none
  | 5 => duoState (flat 0) top (some .stay) none
  | _ => duoState (flat 0) top none none

def turnRound : ℕ → State (Fin 2)
  | 0 => duoState (flat 0) top none none
  | 1 => duoState (flat 0) top (some .stay) none
  | 2 => duoState (flat 0) top none none
  | 3 => duoState (flat 0) top none (some .stay)
  | _ => duoState (flat 0) top none none

private theorem dir2 : dirVec 2 = (-1,1) := rfl

private theorem turn_step (sig : Sensing) (hx : sig.exterior = false) (t : ℕ) (ht : t < 6) :
    (turnState t).step turn sig (fun _ => frame) (fleeEvent t) = turnState (t+1) := by
  have h10 : lattice.Adj (1,0) (0,1) := ⟨2, rfl⟩
  interval_cases t <;> apply state_eq2 <;>
    norm_num [turnState, fleeEvent, duoState, State.step, turn, look, cell, occupiedAt,
      moveShape, resolve, edgeOccupied, Uses, Amp.contracted, Amp.neighbour, frame_toGlobal,
      dir0, dir2, dir3, flat, bent, top, Fin.exists_fin_two, Function.update_apply,
      Prod.mk_add_mk, hx, h10, fin01, fin10]

private theorem turn_round (sig : Sensing) (hx : sig.exterior = false) (j : ℕ) (hj : j < 4) :
    (turnRound j).step turn sig (fun _ => frame) (roundEvent j) = turnRound ((j+1) % 4) := by
  interval_cases j <;> apply state_eq2 <;>
    norm_num [turnRound, roundEvent, duoState, State.step, turn, look, cell, occupiedAt,
      moveShape, resolve, edgeOccupied, Uses, Amp.contracted, Amp.neighbour, frame_toGlobal,
      dir0, dir2, dir3, flat, top, Fin.exists_fin_two, Function.update_apply, Prod.mk_add_mk, hx,
      fin01, fin10]

private theorem turn_prefix (sig : Sensing) (hx : sig.exterior = false) (t : ℕ) (ht : t ≤ 6) :
    fleeRun.state turn sig pairWorld.init t = turnState t := by
  induction t with
  | zero => apply state_eq2 <;> rfl
  | succ t ih =>
    rw [Run.state_succ, ih (by omega)]
    exact turn_step sig hx t (by omega)

private theorem turn_suffix (sig : Sensing) (hx : sig.exterior = false) (k : ℕ) :
    fleeRun.state turn sig pairWorld.init (k+6) = turnRound (k % 4) := by
  induction k with
  | zero =>
    show fleeRun.state turn sig pairWorld.init 6 = turnRound 0
    rw [turn_prefix sig hx 6 le_rfl]
    rfl
  | succ k ih =>
    show fleeRun.state turn sig pairWorld.init (k + 6 + 1) = _
    rw [Run.state_succ, ih, show (k+1) % 4 = (k % 4 + 1) % 4 by omega]
    exact turn_round sig hx _ (Nat.mod_lt _ (by decide))

private theorem turnRound_shape (j : ℕ) : (turnRound j).shape = duo (flat 0) top := by
  rcases j with _ | _ | _ | _ | j <;> rfl

private theorem turn_late_shape (sig : Sensing) (hx : sig.exterior = false) (t : ℕ)
    (ht : 4 ≤ t) : (fleeRun.state turn sig pairWorld.init t).shape = duo (flat 0) top := by
  by_cases h6 : t ≤ 6
  · rw [turn_prefix sig hx t h6]
    interval_cases t <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 6 := ⟨t - 6, by omega⟩
    rw [turn_suffix sig hx k, turnRound_shape]

private theorem pair_connected {x y : Node} (h : lattice.Adj x y) :
    ConnectedShape ({x, y} : Set Node) := by
  have hx : x ∈ ({x, y} : Set Node) := Or.inl rfl
  have hy : y ∈ ({x, y} : Set Node) := Or.inr rfl
  have reach : ∀ z : ({x, y} : Set Node), (induced ({x, y} : Set Node)).Reachable ⟨x, hx⟩ z := by
    rintro ⟨z, hz⟩
    rcases hz with rfl | hz
    · exact SimpleGraph.Reachable.refl _
    · rw [Set.mem_singleton_iff] at hz
      subst hz
      exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.mpr h)
  exact SimpleGraph.Connected.mk (preconnected := fun a b => (reach a).symm.trans (reach b))
    (nonempty := ⟨⟨x, hx⟩⟩)

private theorem duo_support {a b : Shape} (ha : a.tail = none) (hb : b.tail = none) :
    support (duo a b) = {a.head, b.head} := by
  ext z
  constructor
  · rintro (⟨i, hi⟩ | ⟨_, i, hi⟩)
    · rcases i with ⟨_ | _ | k, hk⟩
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
      · exact absurd hk (by omega)
    · rcases i with ⟨_ | _ | k, hk⟩
      · change a.tail = some z at hi
        rw [ha] at hi
        cases hi
      · change b.tail = some z at hi
        rw [hb] at hi
        cases hi
      · exact absurd hk (by omega)
  · rintro (rfl | rfl)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩

private theorem axisLine_two_one :
    (Survey.ShapeFormationAmoebots.axisLine 2 1 : Set Node) = {(0,0), (0,1)} := by
  ext x
  simp only [Survey.ShapeFormationAmoebots.axisLine, Finset.coe_image, Finset.coe_range,
    Set.mem_image, Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    interval_cases k <;> simp [Survey.ShapeFormationAmoebots.axisVec]
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, by simp [Survey.ShapeFormationAmoebots.axisVec]⟩
    · exact ⟨1, by omega, by simp [Survey.ShapeFormationAmoebots.axisVec]⟩

/-- `(0,0)` and `(2,0)` are not a translate of a two-node axis line (their difference is not
a unit vector). -/
private theorem not_axis_pair (a : Fin 3) (v : Node) :
    ({(0,0), (2,0)} : Set Node) ≠
      (· + v) '' (Survey.ShapeFormationAmoebots.axisLine 2 a : Set Node) := by
  intro h
  have key : ∀ x ∈ ({(0,0), (2,0)} : Set Node), ∃ k : ℕ, k < 2 ∧
      x.1 = (k : ℤ) * (Survey.ShapeFormationAmoebots.axisVec a).1 + v.1 := by
    intro x hx
    rw [h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [Survey.ShapeFormationAmoebots.axisLine, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨k, hk, rfl⟩ := hy
    exact ⟨k, hk, rfl⟩
  have hb := (show ∀ a : Fin 3, -1 ≤ (Survey.ShapeFormationAmoebots.axisVec a).1 ∧
      (Survey.ShapeFormationAmoebots.axisVec a).1 ≤ 1 by decide) a
  obtain ⟨k, hk, e0⟩ := key (0,0) (Or.inl rfl)
  obtain ⟨l, hl, e2⟩ := key (2,0) (Or.inr rfl)
  change (0:ℤ) = _ at e0
  change (2:ℤ) = _ at e2
  interval_cases k <;> interval_cases l <;> omega

/-- **Line, admitted with a movement**: from the line `(0,0)`, `(1,0)` the eastern particle
expands toward `(0,1)` (event 1: expanded at step 2) and contracts there (event 3); the fair run
with full orientation is admitted under the line reading, and from step 4 on the particles
form the contracted line `(0,0)`, `(0,1)` along axis 1, which they keep. -/
theorem line_turn_trace (asm : Assumptions) :
    let s := fleeRun.state turn lineReading.sensing pairWorld.init
    (model asm lineReading).admits turn pairWorld ∧
    Admissible lineReading turn pairWorld fleeRun ∧
    (s 0).shape 1 = flat 1 ∧ (s 2).shape 1 = bent ∧ ((s 2).shape 1).expanded ∧
    (s 4).shape 1 = top ∧ successAt lineReading pairWorld (fun u => (s u).shape) 4 := by
  dsimp only
  have hx : lineReading.sensing.exterior = false := rfl
  have late := turn_late_shape lineReading.sensing hx
  have s0 : support pairWorld.init = {((0 : ℤ), (0 : ℤ)), (1, 0)} := duo_flat_support 0 1
  have stop : support (duo (flat 0) top) = {((0 : ℤ), (0 : ℤ)), (0, 1)} := duo_support rfl rfl
  have c0 : ConnectedShape (support pairWorld.init) := by
    rw [s0]; exact pair_connected (adj_east 0)
  have ctop : ConnectedShape (support (duo (flat 0) top)) := by
    rw [stop]; exact pair_connected ⟨1, rfl⟩
  refine ⟨⟨by decide, ?_, pair_valid, fun i => ?_⟩,
    ⟨fun _ _ => rfl, phased_transfer (flee_phased _ hx), flee_fair⟩, rfl,
    by rw [turn_prefix _ hx 2 (by omega)]; rfl, ?_, by rw [late 4 le_rfl]; rfl, ?_, ?_⟩
  · change ConnectedShape (occupiedNodes pairWorld.init)
    rw [← support_eq_occupiedNodes]; exact c0
  · fin_cases i <;> rfl
  · rw [turn_prefix _ hx 2 (by omega)]; exact ⟨(0,1), rfl⟩
  · refine ⟨⟨1, (0,0), ?_⟩, fun t ht => ?_, fun t ht i => ?_⟩
    · show support (fleeRun.state turn lineReading.sensing pairWorld.init 4).shape =
        (· + ((0 : ℤ), (0 : ℤ))) '' (Survey.ShapeFormationAmoebots.axisLine 2 1 : Set Node)
      rw [late 4 le_rfl, stop, axisLine_two_one]
      simp
    · show support (fleeRun.state turn lineReading.sensing pairWorld.init t).shape =
        support (fleeRun.state turn lineReading.sensing pairWorld.init 4).shape
      rw [late t ht, late 4 le_rfl]
    · show ((fleeRun.state turn lineReading.sensing pairWorld.init t).shape i).tail = none
      rw [late t ht]
      fin_cases i <;> rfl
  · exact ⟨c0, by
      show ConnectedShape (support (fleeRun.state turn lineReading.sensing pairWorld.init 4).shape)
      rw [late 4 le_rfl]; exact ctop⟩

/-- **Line, rejected run**: the fleeing program on the same line start and the same fair run
(admitted under the line reading, with one real movement) never reaches a line: from step 4
on the particles hold `(0,0)` and `(2,0)`, which is no translate of a two-node axis line; so
the program does not solve the instance. -/
theorem line_flee_fails (asm : Assumptions) :
    Admissible lineReading flee pairWorld fleeRun ∧
    (¬ ∃ T, successAt lineReading pairWorld
      (fun u => (fleeRun.state flee lineReading.sensing pairWorld.init u).shape) T) ∧
    ¬ (model asm lineReading).Solves flee pairWorld := by
  have hx : lineReading.sensing.exterior = false := rfl
  have hadm : Admissible lineReading flee pairWorld fleeRun :=
    ⟨fun _ _ => rfl, flee_phased _ hx, flee_fair⟩
  have never : ¬ ∃ T, successAt lineReading pairWorld
      (fun u => (fleeRun.state flee lineReading.sensing pairWorld.init u).shape) T := by
    rintro ⟨T, ⟨⟨a, v, hv⟩, hst, _⟩, _⟩
    have h1 := hst (T+4) (by omega)
    dsimp only at hv h1
    rw [flee_late_shape _ hx (T+4) (by omega), duo_flat_support] at h1
    rw [← h1] at hv
    exact not_axis_pair a v hv
  exact ⟨hadm, never, fun hs => never (hs.2 fleeRun hadm)⟩

/-! ### Exterior awareness (IN/OUT) changes a decision -/

/-- **An exterior-aware program**: stay when the node in local direction 0 is an exterior
(OUT) empty node, otherwise expand toward it. -/
def outStay : Program := fun v => if v.near 0 = .emptyOut then .stay else .expand 0

omit [DecidableEq ι] in
private theorem plain_ne_out (b : Bool) (c : ι → Shape) (x : Node) :
    cell ⟨b,false⟩ c x ≠ .emptyOut := by
  unfold cell
  split_ifs <;> simp_all

omit [DecidableEq ι] in
/-- Without IN/OUT sensing no node reads OUT, so `outStay` always expands. -/
theorem outStay_plain (b : Bool) (c : ι → Shape) (i : ι) (o : LocalOrientation) :
    outStay (look ⟨b,false⟩ c i o) = .expand 0 := by
  show (if cell ⟨b,false⟩ c ((c i).neighbour o 0) = .emptyOut then Action.stay else .expand 0) =
    .expand 0
  exact ite_eq_right (plain_ne_out b c _)

/-- With IN/OUT sensing the lone particle reads every neighbouring node as OUT, so `outStay`
stays. -/
private theorem singleton_out (i : Fin 1) (o : LocalOrientation) :
    outStay (look ⟨true,true⟩ singletonWorld.init i o) = .stay := by
  have hocc : (occupiedAt singletonWorld.init : Set Node) = singletonWorld.occupied := by
    rw [singleton_occupied]
    ext x
    change (∃ _ : Fin 1, ((0,0) : Node) = x) ↔ x = (0,0)
    constructor
    · rintro ⟨_, h⟩; exact h.symm
    · intro h; exact ⟨0, h.symm⟩
  have hne : ¬ occupiedAt singletonWorld.init ((singletonWorld.init i).neighbour o 0) := by
    rintro ⟨j, hj⟩
    have he : (singletonWorld.init i).head = (singletonWorld.init i).neighbour o 0 := hj
    exact (Amp.neighbour_adj (singletonWorld.init i) o 0).ne he
  have hcell := (empty_readings singletonWorld.init _ hne true).2
  have hhole : ¬ IsHoleNode (occupiedAt singletonWorld.init)
      ((singletonWorld.init i).neighbour o 0) := by
    rw [hocc]; exact singleton_no_hole _
  show (if cell ⟨true,true⟩ singletonWorld.init ((singletonWorld.init i).neighbour o 0) =
    .emptyOut then Action.stay else .expand 0) = .stay
  rw [hcell, ite_eq_right hhole, ite_eq_left rfl]

/-- **Exterior awareness changes the decision** (DAngelo2020Silent Def. 3, p. 207629): on the
one-particle instance and the same admitted run, with IN/OUT sensing the particle reads its
neighbouring node as OUT and decides to stay at its first Look, and `outStay` solves the
exterior-aware hole variant; with plain sensing the same node reads empty, the particle
decides to expand toward `(1,0)`, and `outStay` fails the plain hole variant. -/
theorem exterior_changes_decision (asm : Assumptions) :
    Admissible holesExterior outStay singletonWorld alternating ∧
    (alternating.state outStay holesExterior.sensing singletonWorld.init 1).pending 0 =
      some .stay ∧
    (alternating.state outStay holesPlain.sensing singletonWorld.init 1).pending 0 =
      some (.toward (1,0)) ∧
    (model asm holesExterior).Solves outStay singletonWorld ∧
    ¬ (model asm holesPlain).Solves outStay singletonWorld := by
  have hext : ∀ r : Run (Fin 1), r.state outStay holesExterior.sensing singletonWorld.init =
      r.state stayProgram holesExterior.sensing singletonWorld.init :=
    fun r => funext (stay_congr r _ singletonWorld.init (fun _ => rfl) singleton_out)
  have hpl : ∀ r : Run (Fin 1), r.state outStay holesPlain.sensing singletonWorld.init =
      r.state expandProgram holesPlain.sensing singletonWorld.init :=
    fun r => funext (state_congr r _ _ (Q := expandProgram) (fun c i o => outStay_plain true c i o))
  refine ⟨⟨trivial, alternating_admitted _ _ _⟩, ?_, ?_,
    (solves_congr asm holesExterior singletonWorld hext).2 (singleton_stay_solves asm true true),
    fun hs => singleton_expand_fails asm true false
      ((solves_congr asm holesPlain singletonWorld hpl).1 hs)⟩
  · rw [hext]; rfl
  · rw [hpl]; rfl

end ReadingWitnesses

end
end MobilityMatters.Assemble.Matter.Silbot
