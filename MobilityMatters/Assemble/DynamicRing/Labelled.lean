module

public import MobilityMatters.Assemble.DynamicRing

@[expose] public section

/-!
# Labelled dynamic rings: optional size bound, edge crossing, invisible terminated agents

Hub task #384 (audit #218, finding F2; Step-1 contract approved 2 Dec 2026).

The engine of `Assemble/DynamicRing.lean` gives every agent the known bound `N` and hides labels
and edge crossings. Stopped agents remain visible, and the old initializer can use the agent index.  This file adds a
**generalised reading** of the same synchronous 1-interval-connected ring
(the same `World`, `Deletion`, `snapshot`, `agentRequest`, `desiredPort` and `move`):

* `Reading.labelled`: agents carry injective labels `label i < 2 ^ bits` (a one-based name
  `label i + 1 ∈ [1, 2^bits]`; the label width `bits` is a field of the world, separate from the
  team size). [Mandal2023Live] §II p. 3 gives each robot its own equal-length `k`-bit string,
  including leading zeros. Its width is observable from that string: §IV p. 5 uses bit `i mod k`;
  storing `(name, bits)` retains exactly this information. An anonymous robot receives `none`;
* `Reading.boundKnown`: the view carries `some N` (`N = n + 3 + boundSlack`) or `none`;
* `Reading.ports`: the legacy exclusive ports (occupancy and arbitration) or the unrestricted
  node-based ports of [Mandal2023Live] §II and [Das2022Landmark] §2 (every active agent that
  requests a present edge traverses it);
* `Reading.crossing`: two agents whose traversals exchange the endpoints of one edge in a round
  receive each other's name and payload before their next decision ([Mandal2023Live] fn. 2 p. 5);
* `Reading.invisibleStopped`: stopped agents vanish from node counts, names and payloads from
  the first Look after the stop ([Das2022Landmark] §2);
* `Reading.nodeMessages`: agents at a node exchange protocol payloads at Look.

The legacy adapter `legacyModel State` equals `assemble State` (`legacyModel_eq`, in
`Assemble/DynamicRing/LabelledLegacy.lean` so `Claims/DynamicExploration/Ring.lean` can import
this file without a cycle through `Assemble/DynamicRing/Ring.lean`). It embeds
the old indexed initializer and reproduces every old run in both directions (`lrun_legacy_A`,
`lrun_legacy_B`), including its coverage, stopping and timing conventions.

Selecting the same movement switches in `lmodel Reading.legacy State Msg` gives a different
framework model (`lmodel_legacy_ne_assemble`, also in `LabelledLegacy.lean`). It uses `LWorld`, a common anonymous initial
state, and the explicit decision goal and time: coverage must hold when a stop is decided.
The old goal tests coverage when the stop is recorded in the successor. The generic model's
framework `knownBound` field is zero; the old model's field is at least three. Both observations
still contain the same size bound on lifted worlds (`lobservation_legacy`).

The source propositions of the new readings (R2, R3, the second clause of R4 and
[Mandal2023Live] Thm III.2) are stated here as `Prop`s (`statement_*`), for the generator patch
of coordinator step 2b; none of them is proved here.
-/

namespace MobilityMatters.Assemble.DynamicRing.Labelled

open MobilityMatters.Assemble.DynamicGraph
open MobilityMatters.Formalization
open MobilityMatters.Assemble.DynamicRing

inductive PortMode where
  | exclusive
  | unrestricted
  deriving DecidableEq

/-- The switches of a reading of the dynamic ring. -/
structure Reading where
  labelled : Bool
  boundKnown : Bool
  ports : PortMode
  crossing : Bool
  invisibleStopped : Bool
  nodeMessages : Bool

namespace Reading

/-- The movement and observation switches of the old engine. -/
def legacy : Reading := ⟨false, true, .exclusive, false, false, false⟩

/-- [Mandal2023Live] §II p. 3: k-bit identifiers, no bound, node-based ports, edge-crossing
detection with exchange, communication at a node, stopped robots stay at their node. -/
def mandal : Reading := ⟨true, false, .unrestricted, true, false, true⟩

/-- [Das2022Landmark] §2 pp. 4–5: k-bit identifiers, no bound, node-based ports, communication
at a node only, terminated agents invisible. -/
def das : Reading := ⟨true, false, .unrestricted, false, true, true⟩

/-- [DiLuna2020Dynamic] §2.1 with the bound removed: anonymous, legacy port feedback, no
messages. -/
def diLunaUnknown : Reading := ⟨false, false, .exclusive, false, false, false⟩

end Reading

/-- A world of a reading: the old world, a label width and labels.  In a labelled reading the
labels of the agents (indices below `team`) are injective and below `2 ^ bits`. -/
structure LWorld (r : Reading) where
  base : World
  bits : ℕ
  label : ℕ → ℕ
  label_lt : r.labelled = true → ∀ i < base.team, label i < 2 ^ bits
  label_inj : r.labelled = true → ∀ i < base.team, ∀ j < base.team, label i = label j → i = j

variable {r : Reading}

/-- Common chirality: all agents share one orientation (either global direction). -/
def CommonChirality (w : LWorld r) : Prop :=
  ∀ i < w.base.team, ∀ j < w.base.team, w.base.reversed i = w.base.reversed j

/-- The one-based name `label + 1 ∈ [1, 2^bits]` of a labelled agent; anonymous agents have none. -/
def agentName {k : ℕ} (w : LWorld r) (i : Fin k) : Option ℕ :=
  if r.labelled then some (w.label i.val + 1) else none

/-- What an agent sees.  The counts and port fields are those of the old `View`; `bound` is the
optional size bound; `present` holds the names and payloads of the other visible agents at the
node (with node messages), `crossed` those of the agents it crossed in the previous round. -/
structure LView (Msg : Type) where
  nearby : ℕ
  lastBlocked : Bool
  bound : Option ℕ
  atNode : ℕ
  onPort0 : ℕ
  onPort1 : ℕ
  ownPort : Option Bool
  lastFailed : Bool
  name : Option ℕ
  labelBits : Option ℕ
  present : Multiset (Option ℕ × Msg)
  crossed : Multiset (Option ℕ × Msg)

/-- The old view, with `upperBound` restored from `some N`. -/
def LView.toLegacy {Msg : Type} (v : LView Msg) : View :=
  ⟨v.nearby, v.lastBlocked, v.bound.getD 0, v.atNode, v.onPort0, v.onPort1, v.ownPort,
    v.lastFailed⟩

/-- The robot's own fixed-width ID, represented by its one-based name and the length of the bit
string. An anonymous robot receives no ID. -/
abbrev InitialLabel := Option (ℕ × ℕ)

def initialLabel {k : ℕ} (w : LWorld r) (i : Fin k) : InitialLabel :=
  (agentName w i).map fun name => (name, w.bits)

/-- Common protocol fields. The initializer type distinguishes source protocols from executions
with legacy state assignments or fixed random tapes. -/
structure Protocol (State Msg : Type) (Initializer : ℕ → Type) where
  k : ℕ
  initial : Initializer k
  payload : State → Msg
  program : LView Msg → State → State × Action

variable {State Msg : Type}

/-- A deterministic source protocol starts each robot using only its own observable ID. -/
abbrev LAlgorithm (State Msg : Type) := Protocol State Msg (fun _ => InitialLabel → State)

/-- Input to the execution engine. The index routes private tapes and old initial states.
Each source protocol has a uniform initializer (`LAlgorithm` or `RProtocol`). -/
abbrev ExecutionAlgorithm (State Msg : Type) :=
  Protocol State Msg (fun k => Fin k → InitialLabel → State)

/-- Running a deterministic protocol ignores the engine's routing index. -/
abbrev LAlgorithm.forExecution (a : LAlgorithm State Msg) : ExecutionAlgorithm State Msg :=
  ⟨a.k, fun _ => a.initial, a.payload, a.program⟩

structure LConfig (a : ExecutionAlgorithm State Msg) (w : LWorld r) where
  pos : Fin a.k → Fin (w.base.n + 3)
  state : Fin a.k → State
  stopped : Fin a.k → Bool
  lastBlocked : Fin a.k → Bool
  port : Fin a.k → Option Bool
  lastFailed : Fin a.k → Bool
  /-- Names and payloads received by edge crossing in the last round. -/
  crossed : Fin a.k → Multiset (Option ℕ × Msg)

/-- An agent is seen by others unless it is stopped and the reading hides stopped agents. -/
def visible {a : ExecutionAlgorithm State Msg} {w : LWorld r} (c : LConfig a w) (j : Fin a.k) : Bool :=
  !r.invisibleStopped || !c.stopped j

def lobservation (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) (i : Fin a.k) :
    LView Msg :=
  let others := Finset.univ.filter fun j : Fin a.k => j ≠ i ∧ c.pos j = c.pos i ∧ visible c j = true
  { nearby := (Finset.univ.filter fun j : Fin a.k =>
      c.pos j = c.pos i ∧ (j = i ∨ visible c j = true)).card
    lastBlocked := c.lastBlocked i
    bound := if r.boundKnown then some (w.base.n + 3 + w.base.boundSlack) else none
    atNode := (others.filter fun j => c.port j = none).card
    onPort0 := (others.filter fun j => localPort w.base i (c.port j) = some false).card
    onPort1 := (others.filter fun j => localPort w.base i (c.port j) = some true).card
    ownPort := localPort w.base i (c.port i)
    lastFailed := c.lastFailed i
    name := agentName w i
    labelBits := if r.labelled then some w.bits else none
    present := if r.nodeMessages then
        others.val.map (fun j => (agentName w j, a.payload (c.state j))) else 0
    crossed := c.crossed i }

def lproposed (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) (i : Fin a.k) :
    State × Action :=
  if c.stopped i then (c.state i, .stay)
  else a.program (lobservation a w c i) (c.state i)

/-- Eligibility for an exclusive port, as in the old engine. -/
def leligible (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w)
    (v : Fin (w.base.n + 3)) (p : Bool) (i : Fin a.k) : Prop :=
  c.pos i = v ∧ desiredPort w.base i (lproposed a w c i).2 = some p ∧
    ∀ j, j ≠ i → c.pos j = v → c.port j ≠ some p

structure LArbitration (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) where
  select : Fin (w.base.n + 3) → Bool → Option (Fin a.k)
  eligible_of_select : ∀ v p i, select v p = some i → leligible a w c v p i
  select_of_nonempty : ∀ v p, (∃ i, leligible a w c v p i) → ∃ i, select v p = some i

noncomputable def lwinner (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w)
    (v : Fin (w.base.n + 3)) (p : Bool) : Option (Fin a.k) := by
  classical
  let candidates := Finset.univ.filter (leligible a w c v p)
  exact if h : candidates.Nonempty then some (candidates.min' h) else none

/-- The fixed-priority arbiter: one legal arbitration in every configuration. -/
noncomputable def lpriority (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) :
    LArbitration a w c where
  select := lwinner a w c
  eligible_of_select := by
    classical
    intro v p i h
    unfold lwinner at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h
      subst i
      exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).2
    · simp at h
  select_of_nonempty := by
    classical
    intro v p h
    have hn : (Finset.univ.filter (leligible a w c v p)).Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    unfold lwinner
    simp only [hn, ↓reduceDIte]
    exact ⟨_, rfl⟩

def lgranted (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) (arb : LArbitration a w c)
    (i : Fin a.k) : Prop :=
  ∃ p, desiredPort w.base i (lproposed a w c i).2 = some p ∧ arb.select (c.pos i) p = some i

/-- Whether the agent may attempt its edge this round: by arbitration with exclusive ports,
whenever it requests a port with unrestricted ports. -/
noncomputable def laccess (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w)
    (arb : LArbitration a w c) (i : Fin a.k) : Bool := by
  classical
  exact match r.ports with
    | .exclusive => decide (lgranted a w c arb i)
    | .unrestricted => (desiredPort w.base i (lproposed a w c i).2).isSome

/-- The node after the round's move. -/
noncomputable def lnext (a : ExecutionAlgorithm State Msg) (w : LWorld r) (d : Deletion w.base)
    (c : LConfig a w) (arb : LArbitration a w c) (i : Fin a.k) : Fin (w.base.n + 3) :=
  if laccess a w c arb i then
    move (snapshot w.base d) (c.pos i) (agentRequest w.base i (c.pos i) (lproposed a w c i).2)
  else c.pos i

/-- One synchronous round.  Crossing partners are the agents whose actual traversals exchange
the endpoints of one edge; with distinct origins this needs both to move. -/
noncomputable def lstep (a : ExecutionAlgorithm State Msg) (w : LWorld r) (d : Deletion w.base)
    (c : LConfig a w) (arb : LArbitration a w c) : LConfig a w := by
  classical
  exact {
    pos := lnext a w d c arb
    state := fun i => (lproposed a w c i).1
    stopped := fun i => c.stopped i || decide ((lproposed a w c i).2 = .terminate)
    lastBlocked := fun i => laccess a w c arb i && decide (lnext a w d c arb i = c.pos i)
    port := fun i => match r.ports with
      | .exclusive =>
        (match desiredPort w.base i (lproposed a w c i).2 with
          | none => c.port i
          | some p => if laccess a w c arb i && decide (lnext a w d c arb i = c.pos i)
              then some p else none)
      | .unrestricted => none
    lastFailed := fun i =>
      (desiredPort w.base i (lproposed a w c i).2).isSome && !laccess a w c arb i
    crossed := fun i => if r.crossing then
        (Finset.univ.filter fun j : Fin a.k => c.pos j ≠ c.pos i ∧
            lnext a w d c arb j = c.pos i ∧ lnext a w d c arb i = c.pos j).val.map
          (fun j => (agentName w j, a.payload (lproposed a w c j).1))
      else 0 }

def linit (a : ExecutionAlgorithm State Msg) (w : LWorld r) (h : w.base.team = a.k) : LConfig a w where
  pos i := w.base.start (Fin.cast h.symm i)
  state i := a.initial i (initialLabel w i)
  stopped := fun _ => false
  lastBlocked := fun _ => false
  port := fun _ => none
  lastFailed := fun _ => false
  crossed := fun _ => 0

/-- In a labelled world the initial state uses precisely the robot's own name and width. -/
theorem linit_labelled (a : LAlgorithm State Msg) (w : LWorld r) (hr : r.labelled = true)
    (h : w.base.team = a.k) (i : Fin a.k) :
    (linit a.forExecution w h).state i = a.initial (some (w.label i.val + 1, w.bits)) := by
  simp [linit, LAlgorithm.forExecution, initialLabel, agentName, hr]

/-- Every anonymous robot starts in the same state, for all labels, widths and agent indices. -/
theorem linit_anonymous (a : LAlgorithm State Msg) (w : LWorld r) (hr : r.labelled = false)
    (h : w.base.team = a.k) (i : Fin a.k) :
    (linit a.forExecution w h).state i = a.initial none := by
  simp [linit, LAlgorithm.forExecution, initialLabel, agentName, hr]

abbrev LArbitrationSchedule (a : ExecutionAlgorithm State Msg) (w : LWorld r) :=
  (t : ℕ) → (c : LConfig a w) → LArbitration a w c

noncomputable def lrun (a : ExecutionAlgorithm State Msg) (w : LWorld r) (h : w.base.team = a.k)
    (schedule : ℕ → Deletion w.base) (arbs : LArbitrationSchedule a w) : ℕ → LConfig a w
  | 0 => linit a w h
  | t + 1 => lstep a w (schedule t) (lrun a w h schedule arbs t)
      (arbs t (lrun a w h schedule arbs t))

/-! ## Goals and times -/

section Goals
variable (a : ExecutionAlgorithm State Msg) (w : LWorld r) (h : w.base.team = a.k)
  (schedule : ℕ → Deletion w.base) (arbs : LArbitrationSchedule a w)

/-- Every node is visited by configuration `T` (inclusive). -/
def Covered (T : ℕ) : Prop :=
  ∀ v, ∃ t ≤ T, ∃ i, (lrun a w h schedule arbs t).pos i = v

/-- The old engine's `CoveredBy`, read on the general run. -/
def LCoveredBy (T : ℕ) : Prop :=
  (∀ v, ∃ t ≤ T, ∃ i, (lrun a w h schedule arbs t).pos i = v) ∧
  (∀ i, ∃ t ≤ T, (lrun a w h schedule arbs t).stopped i = true) ∧
  (∀ t i, (lrun a w h schedule arbs t).stopped i = true →
    ∀ v, ∃ s ≤ t, ∃ j, (lrun a w h schedule arbs s).pos j = v)

/-- The old engine's `DecidedBy`, read on the general run. -/
def LDecidedBy (T : ℕ) : Prop :=
  (∀ v, ∃ t ≤ T, ∃ i, (lrun a w h schedule arbs t).pos i = v) ∧
  (∀ i, ∃ t ≤ T + 1, (lrun a w h schedule arbs t).stopped i = true) ∧
  (∀ t i, (lrun a w h schedule arbs t).stopped i = true →
    ∀ v, ∃ s ≤ t, ∃ j, (lrun a w h schedule arbs s).pos j = v)

/-- **The explicit goal of the F2 rows**, in the decision convention: every node is visited by
configuration `T`; every agent has decided to terminate by configuration `T` (its stop is
recorded in the next configuration); and each termination decision, taken at a configuration
`t`, is preceded by coverage of the ring by configuration `t` (the current configuration
included). -/
def ExplicitBy (T : ℕ) : Prop :=
  Covered a w h schedule arbs T ∧
  (∀ i, ∃ t ≤ T, (lrun a w h schedule arbs (t + 1)).stopped i = true) ∧
  (∀ t i, (lrun a w h schedule arbs t).stopped i = false →
    (lrun a w h schedule arbs (t + 1)).stopped i = true → Covered a w h schedule arbs t)

/-- **The partial goal of [DiLuna2020Dynamic] Thm 2** (p. 6): the ring is eventually explored
and at least one agent enters its (absorbing, `lstopped_persists`) stopped state. -/
def PartialGoal : Prop :=
  (∀ v, ∃ t i, (lrun a w h schedule arbs t).pos i = v) ∧
  ∃ t i, (lrun a w h schedule arbs t).stopped i = true

end Goals

section Uniform
variable (a : ExecutionAlgorithm State Msg) (w : LWorld r)

def LSolves : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule : ℕ → Deletion w.base, ∀ arbs : LArbitrationSchedule a w,
    ∃ T, LCoveredBy a w h schedule arbs T

def LUniformBound (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule : ℕ → Deletion w.base, ∀ arbs : LArbitrationSchedule a w,
    LCoveredBy a w h schedule arbs T

def LUniformDecision (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule : ℕ → Deletion w.base, ∀ arbs : LArbitrationSchedule a w,
    LDecidedBy a w h schedule arbs T

noncomputable def ldecisionTime : ℕ := by
  classical
  exact if h : ∃ T, LUniformDecision a w T then Nat.find h else 0

/-- The explicit goal in every execution: every deletion schedule and arbitration schedule. -/
def LSolvesExplicit : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule : ℕ → Deletion w.base, ∀ arbs : LArbitrationSchedule a w,
    ∃ T, ExplicitBy a w h schedule arbs T

/-- A uniform bound `T` on the explicit goal: completed rounds through coverage and the last
termination decision. -/
def UniformExplicit (T : ℕ) : Prop :=
  ∀ h : w.base.team = a.k, ∀ schedule : ℕ → Deletion w.base, ∀ arbs : LArbitrationSchedule a w,
    ExplicitBy a w h schedule arbs T

noncomputable def explicitTime : ℕ := by
  classical
  exact if h : ∃ T, UniformExplicit a w T then Nat.find h else 0

theorem explicitTime_le (T : ℕ) (hT : UniformExplicit a w T) : explicitTime a w ≤ T := by
  classical
  have hex : ∃ t, UniformExplicit a w t := ⟨T, hT⟩
  simp only [explicitTime, hex, ↓reduceDIte]
  exact Nat.find_min' hex hT

theorem explicitTime_spec (hT : ∃ T, UniformExplicit a w T) :
    UniformExplicit a w (explicitTime a w) := by
  classical
  simp only [explicitTime, hT, ↓reduceDIte]
  exact Nat.find_spec hT

end Uniform

/-- **The model of a new reading.**  `knownBound` keeps the framework default (it is never
read by an F2 row); the label space is `2 ^ bits` in a labelled reading. -/
noncomputable def lmodel (r : Reading) (State Msg : Type) : Model where
  assumptions := [("direction", "undirected"), ("dynamics", "1-interval"), ("timing", "sync"), ("topology", "ring")]
  World := LWorld r
  Algo := LAlgorithm State Msg
  goal := fun a w => LSolvesExplicit a.forExecution w
  Solves := fun a w => LSolvesExplicit a.forExecution w
  team := fun w => w.base.team
  size := fun w => w.base.n + 3
  edges := fun w => w.base.n + 3
  degree := fun _ => 2
  agents := fun a => a.k
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun a w => explicitTime a.forExecution w
  timeBounded := fun a w => ∃ T, UniformExplicit a.forExecution w T
  admits := fun a w => w.base.team = a.k
  labelSpace := fun w => if r.labelled then 2 ^ w.bits else 0

/-! ## Basic facts of the engine -/

theorem lstopped_persists (a : ExecutionAlgorithm State Msg) (w : LWorld r) (d : Deletion w.base)
    (c : LConfig a w) (arb : LArbitration a w c) (i : Fin a.k) (hs : c.stopped i = true) :
    (lstep a w d c arb).stopped i = true ∧ (lstep a w d c arb).pos i = c.pos i := by
  classical
  have hp : lproposed a w c i = (c.state i, .stay) := by simp [lproposed, hs]
  refine ⟨by simp [lstep, hs], ?_⟩
  change lnext a w d c arb i = c.pos i
  unfold lnext
  split
  · rw [hp]
    simp only [agentRequest]
    split <;> simp [request, move]
  · rfl

/-- **Unknown readings give no bound.** -/
theorem lobservation_bound_unknown (hr : r.boundKnown = false) (a : ExecutionAlgorithm State Msg)
    (w : LWorld r) (c : LConfig a w) (i : Fin a.k) : (lobservation a w c i).bound = none := by
  simp [lobservation, hr]

theorem lobservation_bound_known (hr : r.boundKnown = true) (a : ExecutionAlgorithm State Msg)
    (w : LWorld r) (c : LConfig a w) (i : Fin a.k) :
    (lobservation a w c i).bound = some (w.base.n + 3 + w.base.boundSlack) := by
  simp [lobservation, hr]

/-- A crossing partner's name and payload are delivered when crossing is on. -/
theorem crossed_mem (hr : r.crossing = true) (a : ExecutionAlgorithm State Msg) (w : LWorld r)
    (d : Deletion w.base) (c : LConfig a w) (arb : LArbitration a w c) (i j : Fin a.k)
    (hne : c.pos j ≠ c.pos i) (hj : lnext a w d c arb j = c.pos i)
    (hi : lnext a w d c arb i = c.pos j) :
    (agentName w j, a.payload (lproposed a w c j).1) ∈ (lstep a w d c arb).crossed i := by
  classical
  simp only [lstep, hr, ↓reduceIte]
  exact Multiset.mem_map.mpr ⟨j, by simp [hne, hj, hi], rfl⟩

/-- No crossing information when the flag is off. -/
theorem crossed_off (hr : r.crossing = false) (a : ExecutionAlgorithm State Msg) (w : LWorld r)
    (d : Deletion w.base) (c : LConfig a w) (arb : LArbitration a w c) (i : Fin a.k) :
    (lstep a w d c arb).crossed i = 0 := by
  classical
  simp [lstep, hr]

/-- An agent that did not leave its node (a blocked attempt, a deleted edge) crossed nobody. -/
theorem crossed_of_stay (a : ExecutionAlgorithm State Msg) (w : LWorld r)
    (d : Deletion w.base) (c : LConfig a w) (arb : LArbitration a w c) (i : Fin a.k)
    (hi : lnext a w d c arb i = c.pos i) : (lstep a w d c arb).crossed i = 0 := by
  classical
  simp only [lstep]
  split
  · rw [Multiset.map_eq_zero]
    simp only [Finset.filter_val, Multiset.filter_eq_nil, Finset.mem_val, Finset.mem_univ,
      true_implies]
    intro j ⟨hne, _, hij⟩
    exact hne (hij.symm.trans hi)
  · rfl

/-- A stopped co-located agent is hidden when the reading hides stopped agents. -/
theorem present_hidden (hr : r.invisibleStopped = true) (a : ExecutionAlgorithm State Msg)
    (w : LWorld r) (c : LConfig a w) (i j : Fin a.k) (hs : c.stopped j = true)
    (x : Option ℕ × Msg) (hx : x ∈ (lobservation a w c i).present) :
    ∃ j', j' ≠ j ∧ x = (agentName w j', a.payload (c.state j')) := by
  classical
  simp only [lobservation] at hx
  split at hx
  · obtain ⟨j', hj', rfl⟩ := Multiset.mem_map.mp hx
    refine ⟨j', ?_, rfl⟩
    rintro rfl
    simp [visible, hr, hs] at hj'
  · simp at hx

/-- A stopped co-located agent is shown, with node messages, when stopped agents are visible. -/
theorem present_shown (hr : r.invisibleStopped = false) (hm : r.nodeMessages = true)
    (a : ExecutionAlgorithm State Msg) (w : LWorld r) (c : LConfig a w) (i j : Fin a.k)
    (hne : j ≠ i) (hpos : c.pos j = c.pos i) :
    (agentName w j, a.payload (c.state j)) ∈ (lobservation a w c i).present := by
  classical
  simp only [lobservation, hm, ↓reduceIte]
  exact Multiset.mem_map.mpr ⟨j, by simp [hne, hpos, visible, hr], rfl⟩

/-! ## Execution agreement with the old engine -/

section Legacy
variable {State : Type}

/-- The old algorithm read in the general engine: no messages, the old view. -/
@[reducible] def liftA (a : Algorithm State) : ExecutionAlgorithm State Unit where
  k := a.k
  initial := fun i _ => a.initial i
  payload := fun _ => ()
  program := fun v s => a.program v.toLegacy s

/-- The old world in the legacy reading (anonymous: no labels). -/
@[reducible] def liftW (w : World) : LWorld Reading.legacy where
  base := w
  bits := 0
  label := fun _ => 0
  label_lt := fun h => absurd h (by decide)
  label_inj := fun h => absurd h (by decide)

def proj {a : Algorithm State} {w : World} (c : LConfig (liftA a) (liftW w)) : Config a w :=
  ⟨c.pos, c.state, c.stopped, c.lastBlocked, c.port, c.lastFailed⟩

def embed {a : Algorithm State} {w : World} (c : Config a w) : LConfig (liftA a) (liftW w) :=
  ⟨c.pos, c.state, c.stopped, c.lastBlocked, c.port, c.lastFailed, fun _ => 0⟩

theorem proj_embed {a : Algorithm State} {w : World} (c : Config a w) : proj (embed c) = c := rfl

/-- **Observations agree.** -/
theorem lobservation_legacy (a : Algorithm State) (w : World) (c : LConfig (liftA a) (liftW w))
    (i : Fin a.k) : (lobservation (liftA a) (liftW w) c i).toLegacy = observation a w (proj c) i := by
  simp [lobservation, LView.toLegacy, observation, proj, visible, Reading.legacy, liftW, liftA]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> congr

theorem lproposed_legacy (a : Algorithm State) (w : World) (c : LConfig (liftA a) (liftW w))
    (i : Fin a.k) : lproposed (liftA a) (liftW w) c i = proposed a w (proj c) i := by
  unfold lproposed proposed
  rw [← lobservation_legacy]
  rfl

/-- **Legal arbitration choices agree.** -/
theorem leligible_legacy (a : Algorithm State) (w : World) (c : LConfig (liftA a) (liftW w))
    (v : Fin (w.n + 3)) (p : Bool) (i : Fin a.k) :
    leligible (liftA a) (liftW w) c v p i ↔ eligible a w (proj c) v p i := by
  unfold leligible eligible
  rw [lproposed_legacy]
  exact Iff.rfl

def toLegacyArb {a : Algorithm State} {w : World} {c : LConfig (liftA a) (liftW w)}
    (arb : LArbitration (liftA a) (liftW w) c) : Arbitration a w (proj c) where
  select := arb.select
  eligible_of_select v p i h := (leligible_legacy a w c v p i).1 (arb.eligible_of_select v p i h)
  select_of_nonempty v p h := arb.select_of_nonempty v p
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, (leligible_legacy a w c v p i).2 hi⟩)

def ofLegacyArb {a : Algorithm State} {w : World} {c : LConfig (liftA a) (liftW w)}
    (arb : Arbitration a w (proj c)) : LArbitration (liftA a) (liftW w) c where
  select := arb.select
  eligible_of_select v p i h := (leligible_legacy a w c v p i).2 (arb.eligible_of_select v p i h)
  select_of_nonempty v p h := arb.select_of_nonempty v p
    (by obtain ⟨i, hi⟩ := h; exact ⟨i, (leligible_legacy a w c v p i).1 hi⟩)

theorem lgranted_legacy (a : Algorithm State) (w : World) (c : LConfig (liftA a) (liftW w))
    (arb : LArbitration (liftA a) (liftW w) c) (i : Fin a.k) :
    lgranted (liftA a) (liftW w) c arb i ↔ granted a w (proj c) (toLegacyArb arb) i := by
  unfold lgranted granted
  rw [lproposed_legacy]
  exact Iff.rfl

open Classical in
theorem laccess_legacy (a : Algorithm State) (w : World) (c : LConfig (liftA a) (liftW w))
    (arb : LArbitration (liftA a) (liftW w) c) (i : Fin a.k) :
    laccess (liftA a) (liftW w) c arb i = decide (granted a w (proj c) (toLegacyArb arb) i) := by
  classical
  unfold laccess
  exact decide_eq_decide.mpr (lgranted_legacy a w c arb i)

/-- **Each projected successor agrees**: the general round on the lifted configuration is the old
round, with no crossing data. -/
theorem lstep_legacy (a : Algorithm State) (w : World) (d : Deletion w)
    (c : LConfig (liftA a) (liftW w)) (arb : LArbitration (liftA a) (liftW w) c) :
    lstep (liftA a) (liftW w) d c arb = embed (step a w d (proj c) (toLegacyArb arb)) := by
  classical
  have hp : ∀ i : Fin (liftA a).k, lproposed (liftA a) (liftW w) c i = proposed a w (proj c) i :=
    lproposed_legacy a w c
  have hacc : ∀ i : Fin (liftA a).k, laccess (liftA a) (liftW w) c arb i =
      decide (granted a w (proj c) (toLegacyArb arb) i) := laccess_legacy a w c arb
  have hnext : ∀ i, lnext (liftA a) (liftW w) d c arb i =
      (step a w d (proj c) (toLegacyArb arb)).pos i := by
    intro i
    simp only [lnext, hacc, hp, step]
    rfl
  unfold lstep embed
  congr 1 <;> funext i
  all_goals first
    | exact hnext i
    | (simp only [hp, step]; done)
    | (simp only [hacc, hnext, hp, step]; done)
    | (rw [hp i]; simp only [hacc, hnext, step]; done)
    | (rw [hp i]; simp only [hacc, hnext, step, Bool.and_eq_true]; done)
    | (simp only [hacc, hnext, hp, step]; rfl)

/-- **Initial configurations agree.** -/
theorem linit_legacy (a : Algorithm State) (w : World) (h : w.team = a.k) :
    linit (liftA a) (liftW w) h = embed (initialConfig a w h) := rfl

/-- A legacy arbitration schedule read from a general one. -/
def arbsOf {a : Algorithm State} {w : World} (larbs : LArbitrationSchedule (liftA a) (liftW w)) :
    ArbitrationSchedule a w :=
  fun t c => toLegacyArb (larbs t (embed c))

/-- A general arbitration schedule read from a legacy one. -/
def larbsOf {a : Algorithm State} {w : World} (arbs : ArbitrationSchedule a w) :
    LArbitrationSchedule (liftA a) (liftW w) :=
  fun t c => ofLegacyArb (arbs t (proj c))

/-- **Runs agree** (general arbitration schedules). -/
theorem lrun_legacy_A (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (larbs : LArbitrationSchedule (liftA a) (liftW w)) (t : ℕ) :
    lrun (liftA a) (liftW w) h schedule larbs t = embed (run a w h schedule (arbsOf larbs) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [lrun, run]
    rw [ih, lstep_legacy]
    rfl

/-- **Runs agree** (legacy arbitration schedules). -/
theorem lrun_legacy_B (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (t : ℕ) :
    lrun (liftA a) (liftW w) h schedule (larbsOf arbs) t = embed (run a w h schedule arbs t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [lrun, run]
    rw [ih, lstep_legacy]
    rfl

theorem lcoveredBy_A (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (larbs : LArbitrationSchedule (liftA a) (liftW w)) (T : ℕ) :
    LCoveredBy (liftA a) (liftW w) h schedule larbs T ↔ CoveredBy a w h schedule (arbsOf larbs) T := by
  simp only [LCoveredBy, CoveredBy, lrun_legacy_A, embed]

theorem lcoveredBy_B (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (T : ℕ) :
    LCoveredBy (liftA a) (liftW w) h schedule (larbsOf arbs) T ↔ CoveredBy a w h schedule arbs T := by
  simp only [LCoveredBy, CoveredBy, lrun_legacy_B, embed]

theorem ldecidedBy_A (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (larbs : LArbitrationSchedule (liftA a) (liftW w)) (T : ℕ) :
    LDecidedBy (liftA a) (liftW w) h schedule larbs T ↔ DecidedBy a w h schedule (arbsOf larbs) T := by
  simp only [LDecidedBy, DecidedBy, lrun_legacy_A, embed]

theorem ldecidedBy_B (a : Algorithm State) (w : World) (h : w.team = a.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule a w) (T : ℕ) :
    LDecidedBy (liftA a) (liftW w) h schedule (larbsOf arbs) T ↔ DecidedBy a w h schedule arbs T := by
  simp only [LDecidedBy, DecidedBy, lrun_legacy_B, embed]

theorem lsolves_legacy (a : Algorithm State) (w : World) :
    LSolves (liftA a) (liftW w) ↔ Solves a w :=
  ⟨fun hL h s arbs => by
      obtain ⟨T, hT⟩ := hL h s (larbsOf arbs)
      exact ⟨T, (lcoveredBy_B a w h s arbs T).1 hT⟩,
    fun hS h s larbs => by
      obtain ⟨T, hT⟩ := hS h s (arbsOf larbs)
      exact ⟨T, (lcoveredBy_A a w h s larbs T).2 hT⟩⟩

theorem luniformBound_legacy (a : Algorithm State) (w : World) (T : ℕ) :
    LUniformBound (liftA a) (liftW w) T ↔ UniformBound a w T :=
  ⟨fun hL h s arbs => (lcoveredBy_B a w h s arbs T).1 (hL h s (larbsOf arbs)),
    fun hU h s larbs => (lcoveredBy_A a w h s larbs T).2 (hU h s (arbsOf larbs))⟩

theorem luniformDecision_legacy (a : Algorithm State) (w : World) (T : ℕ) :
    LUniformDecision (liftA a) (liftW w) T ↔ UniformDecision a w T :=
  ⟨fun hL h s arbs => (ldecidedBy_B a w h s arbs T).1 (hL h s (larbsOf arbs)),
    fun hU h s larbs => (ldecidedBy_A a w h s larbs T).2 (hU h s (arbsOf larbs))⟩

/-- **Decision times agree.** -/
theorem ldecisionTime_legacy (a : Algorithm State) (w : World) :
    ldecisionTime (liftA a) (liftW w) = decisionTime a w := by
  have hfun : LUniformDecision (liftA a) (liftW w) = UniformDecision a w :=
    funext fun T => propext (luniformDecision_legacy a w T)
  unfold ldecisionTime decisionTime
  rw [hfun]

variable (State) in
def legacyGoal : Algorithm State → World → Prop := fun a w => LSolves (liftA a) (liftW w)

variable (State) in
noncomputable def legacyTime : Algorithm State → World → ℕ :=
  fun a w => ldecisionTime (liftA a) (liftW w)

variable (State) in
def legacyBounded : Algorithm State → World → Prop :=
  fun a w => ∃ T, LUniformBound (liftA a) (liftW w) T

variable (State) in
/-- **The legacy specialization**: the old world and algorithm types, goal, time and bound read
through the general engine (known bound, anonymous agents, exclusive ports, no crossing, stopped
agents visible), and the existing assumptions and fields. -/
noncomputable def legacyModel : Model where
  assumptions := [("direction", "undirected"), ("dynamics", "1-interval"), ("timing", "sync"), ("topology", "ring")]
  World := World
  Algo := Algorithm State
  goal := legacyGoal State
  Solves := legacyGoal State
  team := World.team
  size := fun w => w.n + 3
  edges := fun w => w.n + 3
  degree := fun _ => 2
  agents := Algorithm.k
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := legacyTime State
  timeBounded := legacyBounded State
  admits := fun a w => w.team = a.k
  knownBound := fun w => w.n + 3 + w.boundSlack

variable (State) in
theorem legacyGoal_eq : legacyGoal State = fun a w => Solves a w :=
  funext fun a => funext fun w => propext (lsolves_legacy a w)

variable (State) in
theorem legacyTime_eq : legacyTime State = fun a w => decisionTime a w :=
  funext fun a => funext fun w => ldecisionTime_legacy a w

variable (State) in
theorem legacyBounded_eq : legacyBounded State = fun a w => ∃ T, UniformBound a w T :=
  funext fun a => funext fun w => propext
    ⟨fun ⟨T, hT⟩ => ⟨T, (luniformBound_legacy a w T).1 hT⟩,
      fun ⟨T, hT⟩ => ⟨T, (luniformBound_legacy a w T).2 hT⟩⟩

end Legacy

/-! ## Randomized protocols (for [Mandal2023Live] Thm III.2) -/

/-- A randomized protocol: each agent's initial state is computed from its observable ID and its own random tape
(read only by that agent; it may keep the tape in its state and read it one bit per round), the
rest is a deterministic protocol. -/
abbrev RProtocol (State Msg : Type) :=
  Protocol State Msg (fun _ => InitialLabel → (ℕ → Bool) → State)

/-- The deterministic protocol run under one choice of the tapes. -/
def RProtocol.realise (p : RProtocol State Msg) (tapes : Fin p.k → ℕ → Bool) :
    ExecutionAlgorithm State Msg :=
  ⟨p.k, fun i label => p.initial label (tapes i), p.payload, p.program⟩

/-- Deterministic protocols are the randomized protocols that ignore their tapes. -/
def LAlgorithm.toRandomized (a : LAlgorithm State Msg) : RProtocol State Msg :=
  ⟨a.k, fun label _ => a.initial label, a.payload, a.program⟩

theorem realise_toRandomized (a : LAlgorithm State Msg) (tapes : Fin a.k → ℕ → Bool) :
    a.toRandomized.realise tapes = a.forExecution := rfl

/-! ## Source propositions for coordinator step 2b (stated, not proved) -/

/-- `ceil(log₂ m)`: the least `e` with `m ≤ 2 ^ e`. -/
abbrev clog2 (m : ℕ) : ℕ := Nat.clog 2 m

/-- **R2** ([Mandal2023Live] §II p. 3, §IV p. 5, Thm IV.8 p. 9): one deterministic protocol for
three robots with k-bit identifiers, no size bound, adversarial private orientations, node-based
ports and edge-crossing exchange explores every admitted ring (co-located starts included) with
explicit termination within `7m + m·2^k` rounds. -/
def statement_Mandal2023Live_ring_1 : Prop :=
  ∃ (State Msg : Type) (a : LAlgorithm State Msg), a.k = 3 ∧
    ∀ w : LWorld Reading.mandal, w.base.team = a.k →
      UniformExplicit a.forExecution w (7 * (w.base.n + 3) + (w.base.n + 3) * 2 ^ w.bits)

/-- **R3** ([Das2022Landmark] §2 pp. 4–5, Thm 5 pp. 21–22 and the extensions after it): one
deterministic protocol for three agents with k-bit identifiers (`k > 1`), no size bound,
adversarial private orientations, node-based ports, communication at a node only and terminated
agents invisible explores every admitted ring (distinct, two or three co-located starts) with
explicit termination within `k² · 2^(k + ⌈log₂ m⌉ + 4) + 23m` rounds. -/
def statement_Das2022Landmark_ring_2 : Prop :=
  ∃ (State Msg : Type) (a : LAlgorithm State Msg), a.k = 3 ∧
    ∀ w : LWorld Reading.das, w.base.team = a.k → 1 < w.bits →
      UniformExplicit a.forExecution w
        (w.bits ^ 2 * 2 ^ (w.bits + clog2 (w.base.n + 3) + 4) + 23 * (w.base.n + 3))

/-- **R4, second clause** ([DiLuna2020Dynamic] Thm 2 pp. 6–7): for each positive team size, no
anonymous deterministic protocol meets the partial goal (exploration and one agent stopped) on
every ring of unknown size without landmark, even with common chirality: it fails on some
admitted world and some schedule. -/
def statement_DiLuna2020Dynamic_thm2 : Prop :=
  ∀ (State Msg : Type) (a : LAlgorithm State Msg), 0 < a.k →
    ∃ w : LWorld Reading.diLunaUnknown, w.base.team = a.k ∧ CommonChirality w ∧
      ∃ (h : w.base.team = a.k) (schedule : ℕ → Deletion w.base)
        (arbs : LArbitrationSchedule a.forExecution w), ¬ PartialGoal a.forExecution w h schedule arbs

/-- **[Mandal2023Live] Thm III.2** (p. 4): for every label width `k ≥ 1`, no protocol for two
labelled robots, randomized or not, explores with explicit termination every ring of unknown
size with common chirality, node-based ports and edge-crossing exchange, for all random choices
and adversaries: some world, tapes and schedules defeat it. -/
def statement_Mandal2023Live_thm_III_2 : Prop :=
  ∀ (State Msg : Type) (p : RProtocol State Msg), p.k = 2 → ∀ k, 1 ≤ k →
    ∃ w : LWorld Reading.mandal, w.bits = k ∧ w.base.team = p.k ∧ CommonChirality w ∧
      ∃ (tapes : Fin p.k → ℕ → Bool) (h : w.base.team = p.k)
        (schedule : ℕ → Deletion w.base) (arbs : LArbitrationSchedule (p.realise tapes) w),
        ¬ ∃ T, ExplicitBy (p.realise tapes) w h schedule arbs T

/-! ## Sanity checks -/

/-- A triangle with three agents, label width 2, labels `0, 1, 2` and the given starts. -/
def triWorld (r : Reading) (start : Fin 3 → Fin 3) (reversed : ℕ → Bool) : LWorld r where
  base := { n := 0, team := 3, start := start, reversed := reversed }
  bits := 2
  label := fun i => i
  label_lt := fun _ i hi => by simp only at hi ⊢; omega
  label_inj := fun _ _ _ _ _ h => h

theorem triWorld_admitted (r : Reading) (start : Fin 3 → Fin 3) (reversed : ℕ → Bool)
    (a : LAlgorithm State Msg) (ha : a.k = 3) :
    (lmodel r State Msg).admits a (triWorld r start reversed) := by
  change 3 = a.k
  exact ha.symm

theorem mandal_worlds_nonempty : Nonempty (LWorld Reading.mandal) :=
  ⟨triWorld _ (fun _ => 0) (fun _ => false)⟩

theorem das_worlds_nonempty : Nonempty (LWorld Reading.das) :=
  ⟨triWorld _ id (fun _ => false)⟩

/-- Two agents on adjacent nodes of a triangle, opposite orientations, both take port 0. -/
def swapWorld (r : Reading) : LWorld r where
  base := { n := 0, team := 2, start := fun i => ⟨i.val, by omega⟩,
            reversed := fun i => decide (i = 1) }
  bits := 1
  label := fun i => i
  label_lt := fun _ i hi => by simp only at hi ⊢; omega
  label_inj := fun _ _ _ _ _ h => h

abbrev swapAlg : ExecutionAlgorithm Unit Unit :=
  LAlgorithm.forExecution ⟨2, fun _ => (), fun _ => (), fun _ _ => ((), .port0)⟩

theorem swapH : (swapWorld Reading.mandal).base.team = swapAlg.k := rfl

/-- The initial configuration of the swap test. -/
noncomputable abbrev swapC : LConfig swapAlg (swapWorld Reading.mandal) :=
  linit swapAlg (swapWorld Reading.mandal) swapH

theorem swap_proposed (i : Fin 2) :
    lproposed swapAlg (swapWorld Reading.mandal) swapC i = ((), .port0) := by
  simp [lproposed, swapC, linit]

theorem swap_access (arb : LArbitration swapAlg (swapWorld Reading.mandal) swapC) (i : Fin 2) :
    laccess swapAlg (swapWorld Reading.mandal) swapC arb i = true := by
  unfold laccess
  rw [swap_proposed]
  fin_cases i <;> rfl

theorem swap_adj01 : (SimpleGraph.cycleGraph 3).Adj (0 : Fin 3) 1 := by
  decide

theorem swap_next (arb : LArbitration swapAlg (swapWorld Reading.mandal) swapC) :
    lnext swapAlg (swapWorld Reading.mandal) none swapC arb 0 = 1 ∧
    lnext swapAlg (swapWorld Reading.mandal) none swapC arb 1 = 0 := by
  unfold lnext
  rw [swap_access, swap_access, swap_proposed, swap_proposed]
  simp only [↓reduceIte]
  constructor
  · show move (SimpleGraph.cycleGraph 3) 0 (request 0 .port0) = 1
    simp only [request, move]
    split
    · rfl
    · next h => exact absurd swap_adj01 h
  · show move (SimpleGraph.cycleGraph 3) 1 (request 1 .port1) = 0
    simp only [request, move]
    split
    · rfl
    · next h => exact absurd swap_adj01.symm h

/-- **The swap test**: on a present edge both agents receive the partner's crossing message. -/
theorem swap_crossed (arb : LArbitration swapAlg (swapWorld Reading.mandal) swapC) :
    (agentName (swapWorld Reading.mandal) (1 : Fin 2), ()) ∈
      (lstep swapAlg (swapWorld Reading.mandal) none swapC arb).crossed 0 ∧
    (agentName (swapWorld Reading.mandal) (0 : Fin 2), ()) ∈
      (lstep swapAlg (swapWorld Reading.mandal) none swapC arb).crossed 1 := by
  obtain ⟨h0, h1⟩ := swap_next arb
  constructor
  · exact crossed_mem rfl _ _ _ _ _ 0 1 (by decide) (by rw [h1]; rfl) (by rw [h0]; rfl)
  · exact crossed_mem rfl _ _ _ _ _ 1 0 (by decide) (by rw [h0]; rfl) (by rw [h1]; rfl)

/-- With the edge between them deleted, neither moves and no crossing message arrives. -/
theorem swap_deleted (arb : LArbitration swapAlg (swapWorld Reading.mandal) swapC)
    (i : Fin 2) :
    (lstep swapAlg (swapWorld Reading.mandal) (some (0, 1)) swapC arb).crossed i = 0 := by
  apply crossed_of_stay
  unfold lnext
  rw [swap_access, swap_proposed]
  simp only [↓reduceIte]
  fin_cases i
  · show move (deleteEdge (SimpleGraph.cycleGraph 3) 0 1) 0 (request 0 .port0) = 0
    simp only [request, move]
    split
    · next h => exact absurd h (by simp [deleteEdge])
    · rfl
  · show move (deleteEdge (SimpleGraph.cycleGraph 3) 0 1) 1 (request 1 .port1) = 1
    simp only [request, move]
    split
    · next h => exact absurd h (by simp [deleteEdge])
    · rfl

/-- With crossing off (the Das reading) nothing is delivered, even on a present edge. -/
theorem das_no_crossing {a : ExecutionAlgorithm State Msg} {w : LWorld Reading.das} (d : Deletion w.base)
    (c : LConfig a w) (arb : LArbitration a w c) (i : Fin a.k) :
    (lstep a w d c arb).crossed i = 0 :=
  crossed_off rfl a w d c arb i

#print axioms linit_labelled
#print axioms linit_anonymous
#print axioms lrun_legacy_A
#print axioms lrun_legacy_B
#print axioms lstep_legacy
#print axioms ldecisionTime_legacy
#print axioms lstopped_persists
#print axioms crossed_mem
#print axioms crossed_of_stay
#print axioms present_hidden
#print axioms present_shown
#print axioms swap_crossed
#print axioms swap_deleted
#print axioms das_no_crossing
#print axioms swap_next
#print axioms realise_toRandomized

end MobilityMatters.Assemble.DynamicRing.Labelled
