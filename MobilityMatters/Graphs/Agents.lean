module

public import MobilityMatters.Basic

@[expose] public section

/-!
# Mobile agents on graphs: the agents

Axes `count`, `ids`, `algorithm`, `faults`, `communication`, `node-memory`,
`node-ids` and `initial`.

Agents are `Fin k`; nodes are `V`, with `n = Fintype.card V`.
-/

namespace MobilityMatters.Graphs

open AtlasAxis

variable {V : Type*} {k : ℕ}

/-! ## Number of agents -/

-- atlas: mobile-agents-on-graphs/count/any
/-- **Any number of agents**: `k ≥ 1`, possibly `k > n`. -/
def AnyCount (k _n : ℕ) : Prop := 1 ≤ k

-- atlas: mobile-agents-on-graphs/count/k-le-n
/-- **`k ≤ n`**. -/
def AtMostNodes (k n : ℕ) : Prop := 1 ≤ k ∧ k ≤ n

theorem AtMostNodes.anyCount {k n : ℕ} (h : AtMostNodes k n) : AnyCount k n := h.1

/-! ## Identifiers

Identifiers are a *capability*: an algorithm written for anonymous agents ignores
labels, so it runs unchanged on labelled agents. We therefore read each value as a
class of algorithms and show that the classes grow along the axis. -/

/-- A labelling of the `k` agents by labels in `L`. -/
abbrev Labelling (k : ℕ) (L : Type*) := Fin k → L

-- atlas: mobile-agents-on-graphs/ids/anonymous
/-- **Anonymous**: the label function is constant. -/
def Anonymous {L : Type*} (id : Labelling k L) : Prop := ∀ a b, id a = id b

-- atlas: mobile-agents-on-graphs/ids/homonymous
/-- **Homonymous** with label set `L`: labels need not be distinct. The atlas's
condition `1 ≤ |{id(a)}| ≤ k` holds for every labelling of `k ≥ 1` agents, so the
assumption is only the existence of a label (and, for the measure, `|L|`). -/
def Homonymous {L : Type*} (_ : Labelling k L) : Prop := True

-- atlas: mobile-agents-on-graphs/ids/unique
/-- **Distinct identifiers** (eponymous): the label function is injective. -/
def UniqueIds {L : Type*} (id : Labelling k L) : Prop := Function.Injective id

/-- With a single label, a labelling is anonymous; and an injective labelling of two or
more agents is never anonymous. So "anonymous" and "unique" are not comparable as
properties of labellings: the atlas order is an order on what algorithms may use. -/
theorem not_anonymous_of_unique {L : Type*} (id : Labelling k L) (hk : 2 ≤ k)
    (h : UniqueIds id) : ¬ Anonymous id := by
  intro ha
  have := h (ha ⟨0, by omega⟩ ⟨1, by omega⟩)
  simp [Fin.ext_iff] at this

/-- The `ids` axis. -/
inductive Ids | anonymous | homonymous | unique
  deriving DecidableEq

instance : AtlasAxis Ids where
  level | .anonymous => 0 | .homonymous => 1 | .unique => 2
  none := .anonymous
  level_eq_zero_iff a := by cases a <;> simp

/-- The labellings an algorithm must cope with under each value. Anonymous agents
are handled by algorithms that do not read labels (see `Ids.Solvable`). -/
def Ids.admits {L : Type*} : Ids → Labelling k L → Prop
  | .anonymous, _ => True
  | .homonymous, _ => True
  | .unique, id => UniqueIds id

/-- A problem is solvable under an `ids` value if some program assignment
`alg : L → P` (label-blind when anonymous) solves it for every admissible labelling.
`Solves` is any correctness predicate on the programs the `k` agents run. -/
def Ids.Solvable {L P : Type*} (Solves : (Fin k → P) → Prop) (v : Ids) : Prop :=
  ∃ alg : L → P, (v = .anonymous → ∀ l l', alg l = alg l') ∧
    ∀ id : Labelling k L, v.admits id → Solves (alg ∘ id)

/-- Solvability transfers to stronger identifier assumptions. -/
theorem Ids.solvable_mono {L P : Type*} (Solves : (Fin k → P) → Prop) {v w : Ids}
    (hvw : AtlasAxis.AssumesLess v w) (h : Ids.Solvable (L := L) Solves v) :
    Ids.Solvable (L := L) Solves w := by
  obtain ⟨alg, hblind, hsol⟩ := h
  refine ⟨alg, fun hw l l' => ?_, fun id hid => hsol id ?_⟩
  · subst hw
    rcases hvw with rfl | hlt
    · exact hblind rfl l l'
    · cases v <;> simp [AtlasAxis.level] at hlt
  · rcases hvw with rfl | hlt
    · exact hid
    · cases v <;> cases w <;> simp_all [Ids.admits, AtlasAxis.level]

/-! ## Randomness -/

-- atlas: mobile-agents-on-graphs/algorithm/deterministic
/-- **Deterministic**: next state and move are a function of the state and the
observation. -/
def DeterministicStep (S O M : Type*) := S → O → S × M

-- atlas: mobile-agents-on-graphs/algorithm/randomized
/-- **Randomized**: the step may also read a fresh private fair coin. -/
def RandomizedStep (S O M : Type*) := S → O → Bool → S × M

/-- A deterministic step is a randomized step that ignores its coin. -/
def DeterministicStep.toRandomized {S O M : Type*} (f : DeterministicStep S O M) :
    RandomizedStep S O M := fun s o _ => f s o

/-! ## Faults

Faults are read on executions. An execution records, at every round, each agent's
position and the identifier it reports; `Follows t a` says that agent `a`'s step
at round `t` is the one its algorithm prescribes. -/

/-- What can be observed of an execution. -/
structure Execution (k : ℕ) (V L : Type*) where
  pos : ℕ → Fin k → V
  reported : ℕ → Fin k → L

variable {L : Type*}

-- atlas: mobile-agents-on-graphs/faults/none
/-- **No faults**: every agent follows the algorithm forever. -/
def NoFaults (Follows : ℕ → Fin k → Prop) : Prop := ∀ t a, Follows t a

/-- The faulty agents form a set of at most `f` agents; every other agent follows the
algorithm forever. -/
def AtMostFaulty (f : ℕ) (Follows : ℕ → Fin k → Prop) (F : Finset (Fin k)) : Prop :=
  F.card ≤ f ∧ ∀ a ∉ F, ∀ t, Follows t a

-- atlas: mobile-agents-on-graphs/faults/crash
/-- **Crash faults**: up to `f` agents follow the algorithm until an adversarial time
and then never act again (they stay at their node). -/
def CrashFaults (f : ℕ) (Follows : ℕ → Fin k → Prop) (E : Execution k V L) : Prop :=
  ∃ F, AtMostFaulty f Follows F ∧ ∀ a ∈ F, ∃ tc, (∀ t < tc, Follows t a) ∧
    ∀ t ≥ tc, E.pos t a = E.pos tc a

-- atlas: mobile-agents-on-graphs/faults/weak-byzantine
/-- **Weak Byzantine**: up to `f` agents behave arbitrarily but always report their
true identifier. -/
def WeakByzantine (f : ℕ) (id : Labelling k L) (Follows : ℕ → Fin k → Prop)
    (E : Execution k V L) : Prop :=
  ∃ F, AtMostFaulty f Follows F ∧ ∀ t a, E.reported t a = id a

-- atlas: mobile-agents-on-graphs/faults/strong-byzantine
/-- **Strong Byzantine**: up to `f` agents behave arbitrarily and may forge
identifiers; correct agents report their own. -/
def StrongByzantine (f : ℕ) (id : Labelling k L) (Follows : ℕ → Fin k → Prop)
    (E : Execution k V L) : Prop :=
  ∃ F, AtMostFaulty f Follows F ∧ ∀ t, ∀ a ∉ F, E.reported t a = id a

/-- A following agent reports its true identifier. This links the algorithm to the
reported labels; it is the only property of `Follows` the fault hierarchy needs. -/
def ReportsTruly (id : Labelling k L) (Follows : ℕ → Fin k → Prop) (E : Execution k V L) :
    Prop := ∀ t a, Follows t a → E.reported t a = id a

theorem NoFaults.crash {f : ℕ} {Follows : ℕ → Fin k → Prop} {E : Execution k V L}
    (h : NoFaults Follows) : CrashFaults f Follows E :=
  ⟨∅, ⟨by simp, fun a _ t => h t a⟩, by simp⟩

/-- A crash-faulty execution is weakly Byzantine, provided crashed agents still
report their true identifier when met (they carry their memory). -/
theorem CrashFaults.weakByzantine {f : ℕ} {id : Labelling k L} {Follows : ℕ → Fin k → Prop}
    {E : Execution k V L} (h : CrashFaults f Follows E) (hrep : ∀ t a, E.reported t a = id a) :
    WeakByzantine f id Follows E := by
  obtain ⟨F, hF, -⟩ := h
  exact ⟨F, hF, hrep⟩

theorem WeakByzantine.strongByzantine {f : ℕ} {id : Labelling k L}
    {Follows : ℕ → Fin k → Prop} {E : Execution k V L} (h : WeakByzantine f id Follows E) :
    StrongByzantine f id Follows E := by
  obtain ⟨F, hF, hrep⟩ := h
  exact ⟨F, hF, fun t a _ => hrep t a⟩

/-! ## Communication

What an agent at node `v` can read in a round, given the positions `pos` of the
agents and the graph distance `dist`. -/

-- atlas: mobile-agents-on-graphs/communication/none
/-- **None**: an agent observes only the number of agents at its node. -/
def silentView [DecidableEq V] (pos : Fin k → V) (v : V) : ℕ :=
  (Finset.univ.filter fun a => pos a = v).card

-- atlas: mobile-agents-on-graphs/communication/h-hop
/-- **`h`-hop**: an agent at `v` reads the memory of every agent at distance at most
`h` (in the current snapshot). -/
def hopReadable (dist : V → V → ℕ) (h : ℕ) (pos : Fin k → V) (v : V) : Set (Fin k) :=
  {a | dist v (pos a) ≤ h}

-- atlas: mobile-agents-on-graphs/communication/local
/-- **Local** (face-to-face): agents at the same node read each other's memory; this is
the case `h = 0`. -/
def localReadable (pos : Fin k → V) (v : V) : Set (Fin k) := {a | pos a = v}

-- atlas: mobile-agents-on-graphs/communication/global
/-- **Global**: every agent reads every other agent's memory, wherever it is. -/
def globalReadable : Set (Fin k) := Set.univ

theorem localReadable_eq_hop_zero (G : SimpleGraph V) (hG : G.Connected) (pos : Fin k → V)
    (v : V) : localReadable pos v = hopReadable G.dist 0 pos v := by
  ext a
  simp only [localReadable, hopReadable, Set.mem_ofPred_eq, Nat.le_zero]
  rw [hG.dist_eq_zero_iff]
  exact eq_comm

theorem hopReadable_mono (dist : V → V → ℕ) {h h' : ℕ} (hh : h ≤ h') (pos : Fin k → V)
    (v : V) : hopReadable dist h pos v ⊆ hopReadable dist h' pos v :=
  fun _ ha => le_trans ha hh

/-- With `h` at least the diameter, `h`-hop communication is global. -/
theorem hopReadable_eq_global (dist : V → V → ℕ) {h : ℕ} (hD : ∀ u w, dist u w ≤ h)
    (pos : Fin k → V) (v : V) : hopReadable dist h pos v = globalReadable :=
  Set.eq_univ_of_forall fun a => hD v (pos a)

/-- Silent agents learn no more than local ones: the count at `v` is the number of
agents a local agent can read. -/
theorem silentView_eq_card_local [DecidableEq V] (pos : Fin k → V) (v : V) :
    silentView pos v = (localReadable pos v).ncard := by
  rw [silentView, ← Set.ncard_coe_finset]
  congr 1
  ext a
  simp [localReadable]

/-! ## Node memory and node identifiers -/

-- atlas: mobile-agents-on-graphs/node-memory/none
/-- **No whiteboards**: node storage is the trivial type. -/
abbrev NoWhiteboard := Unit

-- atlas: mobile-agents-on-graphs/node-memory/whiteboard
/-- **Whiteboards**: every node stores a word from a bounded alphabet `W`, read and
written by the agents at the node (one at a time). -/
abbrev Whiteboards (V W : Type*) := V → W

-- atlas: mobile-agents-on-graphs/node-ids/anonymous
/-- **Anonymous nodes** with port numbers: an agent at `v` sees `deg v` and the local
port numbering, assigned independently at each endpoint. A port numbering is a
bijection between the neighbours of `v` and `{1, …, deg v}` (here `Fin (deg v)`). -/
structure PortNumbering (G : SimpleGraph V) [G.LocallyFinite] where
  port : ∀ v, G.neighborSet v ≃ Fin (G.degree v)

-- atlas: mobile-agents-on-graphs/node-ids/labelled
/-- **Labelled nodes**: an injective node labelling readable at the node. -/
def LabelledNodes {I : Type*} (lab : V → I) : Prop := Function.Injective lab

/-! ## Initial configuration -/

/-- The set of initially occupied nodes. -/
def occupied (pos₀ : Fin k → V) : Set V := Set.range pos₀

-- atlas: mobile-agents-on-graphs/initial/arbitrary
/-- **Arbitrary**: agents start anywhere (`ℓ ≤ k` occupied nodes). -/
def ArbitraryStart (_ : Fin k → V) : Prop := True

-- result: rooted
-- result: co-located agents
-- atlas: mobile-agents-on-graphs/initial/rooted
/-- **Rooted**: all agents start at the same node (`ℓ = 1`). -/
def Rooted (pos₀ : Fin k → V) : Prop := ∀ a b, pos₀ a = pos₀ b

-- atlas: mobile-agents-on-graphs/initial/dispersed
/-- **Dispersed**: each occupied node holds exactly one agent (`ℓ = k`). -/
def Dispersed (pos₀ : Fin k → V) : Prop := Function.Injective pos₀

theorem rooted_iff_occupied_subsingleton (pos₀ : Fin k → V) :
    Rooted pos₀ ↔ (occupied pos₀).Subsingleton := by
  constructor
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact h a b
  · intro h a b; exact h ⟨a, rfl⟩ ⟨b, rfl⟩

/-- Rooted and dispersed are alternatives: with two or more agents they exclude each
other, as their equal level in the atlas says. -/
theorem not_rooted_and_dispersed (pos₀ : Fin k → V) (hk : 2 ≤ k) :
    ¬ (Rooted pos₀ ∧ Dispersed pos₀) := by
  rintro ⟨hr, hd⟩
  have := hd (hr ⟨0, by omega⟩ ⟨1, by omega⟩)
  simp [Fin.ext_iff] at this

end MobilityMatters.Graphs
