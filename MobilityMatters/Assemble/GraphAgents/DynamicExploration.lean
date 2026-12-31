module

public import MobilityMatters.Assemble.GraphAgents.Dynamic
public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach
public import MobilityMatters.Survey.Exploration.Goal
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Data.ENat.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Single-agent exploration of dynamic labelled graphs (hub task 397)

Engine follow-up of audit #234 (engine findings GA-static-dynamics and GA-nbr-ids) for the rows of
`exploration` / `dynamic-labelled`, source [Sudo2026Tight] arXiv v2
(`papers/Sudo2026Tight.arxiv-v2.pdf`), Section 1.2 p. 3 (model), Note 1 and Theorems 1-5 pp. 4-5.

* **Instance** (`DXInstance`): an underlying graph `G = (V, E)`, a port-labelled graph with
  injective node identifiers (the `base`, a `GraphAgentInstance`: its port graph, its simple graph
  `H`, its labels `nodeLabel`), an edge schedule `E(t) ⊆ E` (`E`, `E_le`), a window `T ∈ ℕ≥1 ∪ {∞}`
  (`T : ℕ∞`) and the agent's start node.  The fields `team`, `labels`, `weights`, … of the base are
  not read.  `WindowConnected T E` is the source's `T`-interval connectivity, "(V, ⋂_{i∈[t..t+T−1]}
  E(i)) is connected for all t", and for `T = ∞` "(V, ⋂_{t∈ℕ} E(t)) connected" (p. 3);
  `windowConnected_coe_iff` identifies the finite case with the library's
  `Graphs.IntervalConnected`.  Admitted instances (`InstanceOk`): `1 ≤ T`, `T`-interval connected,
  and `m ≥ n` (Note 1, p. 4: "We assume m ≥ n").
* **View** (`view`): KT0 is "(id(ν(t)), P(ν(t), t), p_in(t))" (p. 3): the identifier of the node,
  the set of its available ports (ports whose edge is present in round `t`) and the entry port; no
  degree and no reverse port.  KT1 (`kt1 = true`) adds "V_obs(t) … and λ_ν(t)(v)", the identifiers
  of the neighbours across present edges with their ports (`nbrs`).  Ports are `0`-based here
  (`1..δ(v)` in the source).
* **Rounds** (`stepCfg`, `run`): synchronous; in round `t` the agent sees the view of `E(t)`, then
  stays, stops for good, or moves through a port; a port that is not available in round `t` is not
  crossed (the agent stays).  Staying consumes a round (the source omits it, footnote 1 p. 3).  The
  schedule is part of the instance: for a deterministic agent this is the adaptive adversary of the
  source (the adversary may fix the schedule after reading the algorithm).
* **Goal and time** (`Explores`, `haltTime`): the agent stops at some round `T` and every node was
  visited by then (`Problems.CoversBy`); this implies the family's `GoalStop`
  (`explores_goalStop`).  The time is the round of the stop, which bounds the cover time from above.
  The memory is not modelled (`bits = 0`): the source's agent has unbounded memory, here a natural
  number that can code any finite data.
* **Measures**: `size = n`, `edges = m = |E|` (`Nat.card` of the edge set), `degree` the largest
  number of ports; the window `T` is read through `WindowQuantities` (`windowQuantities`).
* **Shapes for the rows**: `ExploresWithinWindow` (Thms 1-2: some agent explores every admitted
  instance whose window is at least `τ(n, m)`, within the time bound) and
  `NeedsOmegaTimeEachSizeEdges` (Thms 4-5: per `n` large and per `m ∈ [n..C(n,2)]` there is an
  admitted instance with `n` nodes and `m` edges, `∞`-interval connected, on which the agent needs
  the time).  `NeedsOmegaTimeEachOn` (`Formalization/TeamFromInstance/OmegaEach.lean`) is a bound on
  every instance of a class, which Thms 4-5 do not claim, so the per-`(n, m)` existential shape is
  used instead.

| Source | Lean name | Status |
|---|---|---|
| v2 Sect. 1.2 p. 3, T-interval connectivity | `WindowConnected`, `windowConnected_coe_iff` | DEFINED, PROVED |
| v2 Sect. 1.2 p. 3, KT0 / KT1 views | `view`, `DXView` | DEFINED |
| v2 Note 1 p. 4, `m ≥ n` | `DXInstance.InstanceOk` | DEFINED |
| exploration with stop (`Survey/Exploration/Goal.lean`) | `Explores`, `explores_goalStop` | DEFINED, PROVED |
| the models | `model false` (KT0), `model true` (KT1) | DEFINED |
| sanity: an agent explores every admitted instance with `T = ∞` | `exists_explorer_infty` | PROVED |
| sanity: the always-stay agent fails on the triangle (`n = m = 3`) | `stay_not_solves_triangle` | PROVED |
| a static schedule is read by the static composed reading | `ofStatic_reading`, `staticReading_iff`, `ofStatic_ok`, `avail_of_static` | PROVED |
| Thms 1-2 shape | `ExploresWithinWindow` | DEFINED (rows not proved here) |
| Thms 4-5 shape | `NeedsOmegaTimeEachSizeEdges` | DEFINED (rows not proved here) |
-/

namespace MobilityMatters.Assemble.GraphAgents.DynamicExploration

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

noncomputable section

/-! ## Windows -/

/-- **`T`-interval connectivity** ([Sudo2026Tight] v2, p. 3): for every round `t`, the edges
present in all the rounds `t, …, t + T − 1` form a connected graph; for `T = ∞` the edges present
in all the rounds from `t` on. -/
def WindowConnected {V : Type*} (T : ℕ∞) (E : ℕ → SimpleGraph V) : Prop :=
  ∀ t : ℕ, (⨅ i : {i : ℕ // (i : ℕ∞) < T}, E (t + i.1)).Connected

/-- For a finite window this is the library's `Graphs.IntervalConnected`. -/
theorem windowConnected_coe_iff {V : Type*} (T : ℕ) (E : ℕ → SimpleGraph V) :
    WindowConnected (T : ℕ∞) E ↔ Graphs.IntervalConnected T E := by
  let e : Fin T ≃ {i : ℕ // (i : ℕ∞) < T} :=
    { toFun := fun i => ⟨i.val, by exact_mod_cast i.isLt⟩
      invFun := fun j => ⟨j.val, by exact_mod_cast j.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : ∀ t, (⨅ i : {i : ℕ // (i : ℕ∞) < T}, E (t + i.1)) = ⨅ i : Fin T, E (t + i) := by
    intro t
    exact (Equiv.iInf_comp (g := fun j : {i : ℕ // (i : ℕ∞) < T} => E (t + j.1)) e).symm
  unfold WindowConnected Graphs.IntervalConnected
  simp only [h]

/-- With `T = ∞`, the common graph of the rounds is below every round's graph. -/
theorem windowConnected_top_le {V : Type*} (E : ℕ → SimpleGraph V) (r : ℕ) :
    (⨅ i : {i : ℕ // (i : ℕ∞) < ⊤}, E (0 + i.1)) ≤ E r := by
  have := iInf_le (fun i : {i : ℕ // (i : ℕ∞) < ⊤} => E (0 + i.1)) ⟨r, ENat.natCast_lt_top r⟩
  simpa using this

/-! ## Instances -/

/-- **An instance**: the underlying port-labelled graph with node identifiers (`base`), the edge
schedule `E(t) ⊆ E`, the window `T` and the start node. -/
structure DXInstance where
  /-- the underlying graph: ports, simple graph `H`, node identifiers `nodeLabel` -/
  base : GraphAgentInstance
  /-- the edges present in round `t` -/
  E : ℕ → SimpleGraph (Fin base.n)
  /-- only edges of the underlying graph appear -/
  E_le : ∀ t, E t ≤ base.H
  /-- the window size (`⊤` for `∞`) -/
  T : ℕ∞
  /-- the start node of the agent -/
  start : Fin base.n

namespace DXInstance

variable (w : DXInstance)

/-- the number of nodes `n` -/
def n : ℕ := w.base.n

/-- the number of edges `m` of the underlying graph -/
def m : ℕ := Nat.card w.base.H.edgeSet

/-- the identifier of a node -/
def ident (v : Fin w.base.n) : ℕ := w.base.nodeLabel v

theorem ident_inj {u v : Fin w.base.n} (h : w.ident u = w.ident v) : u = v :=
  w.base.nodeLabel.injective h

/-- **Admitted instances**: a window `T ≥ 1`, `T`-interval connectivity and `m ≥ n` (Note 1). -/
def InstanceOk : Prop := 1 ≤ w.T ∧ WindowConnected w.T w.E ∧ w.n ≤ w.m

open Classical in
/-- **The available ports** `P(v, t)` of `v` in round `t`: its ports whose edge is present. -/
def avail (t : ℕ) (v : Fin w.base.n) : Finset (Fin w.base.D) :=
  Finset.univ.filter (fun q => q.val < w.base.G.degree v ∧ (w.E t).Adj v (w.base.G.nbr v q))

theorem mem_avail {t : ℕ} {v : Fin w.base.n} {q : Fin w.base.D} :
    q ∈ w.avail t v ↔ q.val < w.base.G.degree v ∧ (w.E t).Adj v (w.base.G.nbr v q) := by
  unfold avail
  simp

end DXInstance

/-! ## Views, agents, rounds -/

/-- **The view** of the agent in a round. -/
structure DXView where
  /-- the identifier of the current node -/
  ident : ℕ
  /-- the available ports -/
  ports : Finset ℕ
  /-- the entry port (`none` before the first move) -/
  entry : Option ℕ
  /-- KT1 only: the pairs (port, identifier of the neighbour) across present edges -/
  nbrs : Finset (ℕ × ℕ)

/-- **The actions**: stay, move through a port, stop for good. -/
inductive DXAct where
  | stay
  | move (p : ℕ)
  | stop

/-- An agent with memory of type `S`. -/
structure DXAgent (S : Type) where
  /-- the initial memory -/
  init : S
  /-- one round: from the memory and the view, the new memory and the action -/
  step : S → DXView → S × DXAct

/-- **The algorithms**: deterministic agents whose memory is a natural number (any finite data
under a coding). -/
abbrev DXProgram := DXAgent ℕ

/-- The view of the node `v` in round `t`; `kt1` adds the identifiers of the neighbours. -/
def view (kt1 : Bool) (w : DXInstance) (t : ℕ) (v : Fin w.base.n) (entry : Option ℕ) : DXView where
  ident := w.ident v
  ports := (w.avail t v).image Fin.val
  entry := entry
  nbrs := if kt1 then (w.avail t v).image (fun q => (q.val, w.ident (w.base.G.nbr v q))) else ∅

theorem mem_view_ports {kt1 : Bool} {w : DXInstance} {t : ℕ} {v : Fin w.base.n} {e : Option ℕ}
    {p : ℕ} : p ∈ (view kt1 w t v e).ports ↔ ∃ q ∈ w.avail t v, q.val = p := by
  simp [view]

/-- A configuration: node, memory, entry port, stopped. -/
structure Cfg (n : ℕ) (S : Type) where
  pos : Fin n
  mem : S
  entry : Option ℕ
  halted : Bool

/-- The effect of an action in round `t`: a move crosses an available port, otherwise the agent
stays. -/
def act (w : DXInstance) (t : ℕ) {S : Type} (c : Cfg w.base.n S) (m : S) :
    DXAct → Cfg w.base.n S
  | .stay => { c with mem := m }
  | .stop => { c with mem := m, halted := true }
  | .move p =>
    if h : p < w.base.D then
      if (⟨p, h⟩ : Fin w.base.D) ∈ w.avail t c.pos then
        { pos := w.base.G.nbr c.pos ⟨p, h⟩, mem := m,
          entry := some (w.base.G.rev c.pos ⟨p, h⟩).val, halted := false }
      else { c with mem := m }
    else { c with mem := m }

/-- One round. -/
def stepCfg (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) (t : ℕ)
    (c : Cfg w.base.n S) : Cfg w.base.n S :=
  if c.halted then c else
    act w t c (a.step c.mem (view kt1 w t c.pos c.entry)).1
      (a.step c.mem (view kt1 w t c.pos c.entry)).2

/-- The run. -/
def run (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) : ℕ → Cfg w.base.n S
  | 0 => ⟨w.start, a.init, none, false⟩
  | t + 1 => stepCfg kt1 a w t (run kt1 a w t)

/-- The walk of the agent. -/
def walk (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) : ℕ → Fin w.base.n :=
  fun t => (run kt1 a w t).pos

/-- **Exploration with stop**: the agent stops, and every node was visited by then. -/
def Explores (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) : Prop :=
  ∃ T, (run kt1 a w T).halted = true ∧ Problems.CoversBy (walk kt1 a w) T

open Classical in
/-- **The time**: the round at which the agent stops (`0`, junk, if it never stops). -/
def haltTime (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) : ℕ :=
  if h : ∃ T, (run kt1 a w T).halted = true then Nat.find h else 0

theorem run_succ (kt1 : Bool) {S : Type} (a : DXAgent S) (w : DXInstance) (t : ℕ) :
    run kt1 a w (t + 1) = stepCfg kt1 a w t (run kt1 a w t) := rfl

theorem run_halted {kt1 : Bool} {S : Type} {a : DXAgent S} {w : DXInstance} {t : ℕ}
    (h : (run kt1 a w t).halted = true) (s : ℕ) : run kt1 a w (t + s) = run kt1 a w t := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [← Nat.add_assoc, run_succ, ih]
    simp [stepCfg, h]

/-- Exploration with stop is the family's `GoalStop` of the walk. -/
theorem explores_goalStop {kt1 : Bool} {S : Type} {a : DXAgent S} {w : DXInstance}
    (h : Explores kt1 a w) : Survey.Exploration.GoalStop (walk kt1 a w) := by
  obtain ⟨T, hT, hc⟩ := h
  refine ⟨T, hc, fun t ht => ?_⟩
  have := run_halted hT (t - T)
  rw [Nat.add_sub_cancel' ht] at this
  simp [walk, this]

/-! ## The models -/

/-- **The model** of single-agent exploration with stop on `T`-interval-connected labelled graphs,
KT0 (`kt1 = false`) or KT1 (`kt1 = true`). -/
def model (kt1 : Bool) : Model where
  assumptions := [("dynamics", "T-interval-connected"), ("view", if kt1 then "KT1" else "KT0"),
    ("node-ids", "labelled"), ("termination", "stop")]
  World := DXInstance
  Algo := DXProgram
  goal := fun a w => Explores kt1 a w
  Solves := fun a w => Explores kt1 a w
  team := fun _ => 1
  size := fun w => w.n
  edges := fun w => w.m
  degree := fun w => Finset.univ.sup w.base.G.degree
  agents := fun _ => 1
  colours := fun _ => 0
  bits := fun _ _ => 0
  time := fun a w => haltTime kt1 a w
  admits := fun _ w => w.InstanceOk
  timeBounded := fun a w => ∃ T, (run kt1 a w T).halted = true

/-- The window measure of a model. -/
structure WindowQuantities (M : Model) where
  /-- the window `T` of the instance -/
  window : M.World → ℕ∞

/-- The window of the instance. -/
def windowQuantities (kt1 : Bool) : WindowQuantities (model kt1) := ⟨fun w => w.T⟩

/-- `ξ(n, m) = ln n / (1 + ln m − ln n)` ([Sudo2026Tight] v2, p. 4). -/
def xi (n m : ℕ) : ℝ := Real.log n / (1 + Real.log m - Real.log n)

/-- **The upper shape of Thms 1-2**: a window function `τ = O(g)` on `3 ≤ n ≤ m ≤ C(n, 2)` and one
agent that explores, within time `O(f)`, every admitted instance whose window is at least
`τ(n, m)`. -/
def ExploresWithinWindow (M : Model) (Q : WindowQuantities M) (g f : ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ τ : ℕ → ℕ → ℕ,
    (∀ n m : ℕ, 3 ≤ n → n ≤ m → m ≤ n.choose 2 → (τ n m : ℝ) ≤ C * g n m + C) ∧
    ∃ A : M.Algo, ∀ w : M.World, M.admits A w →
      ((τ (M.size w) (M.edges w) : ℕ) : ℕ∞) ≤ Q.window w →
        M.Solves A w ∧ M.timeBounded A w ∧ (M.time A w : ℝ) ≤ C * f (M.size w) (M.edges w) + C

/-- **The lower shape of Thms 4-5**, per size and per number of edges: one constant `c > 0` and a
threshold `n₀`; for every algorithm, every `n ≥ n₀` and every `m ∈ [n..C(n,2)]`, some admitted
instance of the class `P` with `n` nodes and `m` edges on which the algorithm, if it solves it within
a uniform time, takes time at least `f / c`. -/
def NeedsOmegaTimeEachSizeEdges (M : Model) (f : M.World → ℕ) (P : M.World → Prop) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∃ n₀ : ℕ, ∀ (alg : M.Algo) (n m : ℕ), n₀ ≤ n → n ≤ m → m ≤ n.choose 2 →
    ∃ w : M.World, M.admits alg w ∧ P w ∧ M.size w = n ∧ M.edges w = m ∧
      (M.Solves alg w → M.timeBounded alg w → f w ≤ c * M.time alg w + c)

/-! ## Coding a memory into a natural number -/

/-- The agent with its memory coded in a natural number. -/
def DXAgent.encode {S : Type} [Encodable S] (a : DXAgent S) : DXProgram where
  init := Encodable.encode a.init
  step m v := match Encodable.decode (α := S) m with
    | some s => (Encodable.encode (a.step s v).1, (a.step s v).2)
    | none => (m, .stop)

/-- Map the memory of a configuration. -/
def Cfg.mapMem {n : ℕ} {S S' : Type} (f : S → S') (c : Cfg n S) : Cfg n S' :=
  ⟨c.pos, f c.mem, c.entry, c.halted⟩

theorem act_mapMem (w : DXInstance) (t : ℕ) {S S' : Type} (f : S → S') (c : Cfg w.base.n S)
    (m : S) (x : DXAct) : act w t (c.mapMem f) (f m) x = (act w t c m x).mapMem f := by
  cases x with
  | stay => rfl
  | stop => rfl
  | move p =>
    by_cases h : p < w.base.D
    · by_cases h' : (⟨p, h⟩ : Fin w.base.D) ∈ w.avail t c.pos
      · simp [act, h, h', Cfg.mapMem]
      · simp [act, h, h', Cfg.mapMem]
    · simp [act, h, Cfg.mapMem]

theorem run_encode (kt1 : Bool) {S : Type} [Encodable S] (a : DXAgent S) (w : DXInstance)
    (t : ℕ) : run kt1 a.encode w t = (run kt1 a w t).mapMem Encodable.encode := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, run_succ, ih]
    rcases run kt1 a w t with ⟨pos, mem, entry, halted⟩
    cases halted
    · simp only [stepCfg, Cfg.mapMem, Bool.false_eq_true, ↓reduceIte]
      rw [show a.encode.step (Encodable.encode mem) (view kt1 w t pos entry) =
          (Encodable.encode (a.step mem (view kt1 w t pos entry)).1,
            (a.step mem (view kt1 w t pos entry)).2) by
        simp [DXAgent.encode, Encodable.encodek]]
      exact act_mapMem w t Encodable.encode ⟨pos, mem, entry, false⟩ _ _
    · simp [stepCfg, Cfg.mapMem]

theorem explores_encode (kt1 : Bool) {S : Type} [Encodable S] (a : DXAgent S) (w : DXInstance) :
    Explores kt1 a.encode w ↔ Explores kt1 a w := by
  unfold Explores walk
  simp only [run_encode, Cfg.mapMem]

/-! ## An explorer for `T = ∞`

The agent keeps the identifiers it has visited, the **candidate** ports (ports of visited nodes
available at every visit so far) and the **known** crossings `((x, p), y)`.  It walks along known
candidate crossings to the nearest visited node with an uncrossed candidate port and crosses it; it
stops when there is none.  With `T = ∞` the edges of the common connected graph `S` are candidates
for ever, so when the agent stops, the nodes reachable by known candidate crossings are closed under
`S` and are all the nodes. -/

/-- The knowledge of the explorer. -/
structure Know where
  vis : Finset ℕ
  cand : Finset (ℕ × ℕ)
  known : Finset ((ℕ × ℕ) × ℕ)
  pend : Option (ℕ × ℕ)

/-- The knowledge as a tuple. -/
def Know.equiv : Know ≃ Finset ℕ × Finset (ℕ × ℕ) × Finset ((ℕ × ℕ) × ℕ) × Option (ℕ × ℕ) where
  toFun k := (k.vis, k.cand, k.known, k.pend)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Encodable Know := Encodable.ofEquiv _ Know.equiv

/-- A known candidate crossing from `x` to `y`. -/
def KAdj (cand : Finset (ℕ × ℕ)) (known : Finset ((ℕ × ℕ) × ℕ)) (x y : ℕ) : Prop :=
  ∃ p, (x, p) ∈ cand ∧ ((x, p), y) ∈ known

/-- A node with an uncrossed candidate port. -/
def KTarget (cand : Finset (ℕ × ℕ)) (known : Finset ((ℕ × ℕ) × ℕ)) (x : ℕ) : Prop :=
  ∃ p, (x, p) ∈ cand ∧ ∀ y, ((x, p), y) ∉ known

/-- A target at `d` known candidate crossings from `x`. -/
def KReach (cand : Finset (ℕ × ℕ)) (known : Finset ((ℕ × ℕ) × ℕ)) : ℕ → ℕ → Prop
  | 0, x => KTarget cand known x
  | d + 1, x => ∃ y, KAdj cand known x y ∧ KReach cand known d y

open Classical in
/-- The distance to the nearest target (`0` if none). -/
def kdist (k : Know) (x : ℕ) : ℕ :=
  if h : ∃ d, KReach k.cand k.known d x then Nat.find h else 0

theorem kdist_spec {k : Know} {x : ℕ} (h : ∃ d, KReach k.cand k.known d x) :
    KReach k.cand k.known (kdist k x) x := by
  classical
  unfold kdist
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec h

theorem kdist_le {k : Know} {x d : ℕ} (h : KReach k.cand k.known d x) : kdist k x ≤ d := by
  classical
  unfold kdist
  rw [dite_eq_left_of_eq_true (eq_true ⟨d, h⟩)]
  exact Nat.find_min' _ h

theorem kport_exists {cand : Finset (ℕ × ℕ)} {known : Finset ((ℕ × ℕ) × ℕ)} {d x : ℕ}
    (h : KReach cand known d x) :
    ∃ p, (x, p) ∈ cand ∧ (d = 0 → ∀ y, ((x, p), y) ∉ known) ∧
      (∀ d', d = d' + 1 → ∃ y, ((x, p), y) ∈ known ∧ KReach cand known d' y) := by
  cases d with
  | zero =>
    obtain ⟨p, hp, hn⟩ := h
    exact ⟨p, hp, fun _ => hn, fun d' h' => absurd h' (by omega)⟩
  | succ d =>
    obtain ⟨y, ⟨p, hp, hk⟩, hr⟩ := h
    exact ⟨p, hp, fun h' => absurd h' (by omega), fun d' h' => ⟨y, hk, by
      rwa [show d' = d by omega]⟩⟩

open Classical in
/-- The port the explorer takes at `x`, or `none` (stop). -/
def plan (k : Know) (x : ℕ) : Option ℕ :=
  if h : ∃ d, KReach k.cand k.known d x then
    some (Classical.choose (kport_exists (kdist_spec h)))
  else none

theorem plan_some {k : Know} {x p : ℕ} (h : plan k x = some p) :
    (x, p) ∈ k.cand ∧ (kdist k x = 0 → ∀ y, ((x, p), y) ∉ k.known) ∧
      (∀ d', kdist k x = d' + 1 → ∃ y, ((x, p), y) ∈ k.known ∧ KReach k.cand k.known d' y) := by
  unfold plan at h
  split_ifs at h with hr
  cases h
  exact Classical.choose_spec (kport_exists (kdist_spec hr))

theorem plan_none {k : Know} {x : ℕ} (h : plan k x = none) :
    ¬ ∃ d, KReach k.cand k.known d x := by
  unfold plan at h
  split_ifs at h with hr
  exact hr

/-- The update of the knowledge by the view of the round. -/
def upd (k : Know) (v : DXView) : Know where
  vis := insert v.ident k.vis
  cand := if v.ident ∈ k.vis then k.cand.filter (fun e => e.1 ≠ v.ident ∨ e.2 ∈ v.ports)
    else k.cand ∪ v.ports.image (fun p => (v.ident, p))
  known := match k.pend with
    | some e => insert (e, v.ident) k.known
    | none => k.known
  pend := none

theorem mem_upd_cand {k : Know} {v : DXView} {x p : ℕ} :
    (x, p) ∈ (upd k v).cand ↔
      (v.ident ∈ k.vis ∧ (x, p) ∈ k.cand ∧ (x ≠ v.ident ∨ p ∈ v.ports)) ∨
      (v.ident ∉ k.vis ∧ ((x, p) ∈ k.cand ∨ (x = v.ident ∧ p ∈ v.ports))) := by
  unfold upd
  dsimp only
  split_ifs with h
  · simp [h, Finset.mem_filter]
  · simp only [Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (h1 | ⟨a, ha, rfl, rfl⟩)
      · exact Or.inr ⟨h, Or.inl h1⟩
      · exact Or.inr ⟨h, Or.inr ⟨rfl, ha⟩⟩
    · rintro (⟨h1, -⟩ | ⟨-, h1 | ⟨rfl, h2⟩⟩)
      · exact absurd h1 h
      · exact Or.inl h1
      · exact Or.inr ⟨p, h2, rfl, rfl⟩

/-- One round of the explorer. -/
def explorerStep (k : Know) (v : DXView) : Know × DXAct :=
  match plan (upd k v) v.ident with
  | some p => ({ upd k v with pend := some (v.ident, p) }, .move p)
  | none => (upd k v, .stop)

/-- The explorer, with its knowledge as memory. -/
def explorerK : DXAgent Know := ⟨⟨∅, ∅, ∅, none⟩, explorerStep⟩

/-- **The explorer** as an algorithm of the models. -/
def explorer : DXProgram := explorerK.encode

section Explorer

variable (kt1 : Bool) (w : DXInstance)

theorem step_none {t : ℕ} {c : Cfg w.base.n Know} (hc : c.halted = false)
    (hp : plan (upd c.mem (view kt1 w t c.pos c.entry)) (w.ident c.pos) = none) :
    (stepCfg kt1 explorerK w t c).halted = true := by
  unfold stepCfg
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have : explorerK.step c.mem (view kt1 w t c.pos c.entry) =
      (upd c.mem (view kt1 w t c.pos c.entry), .stop) := by
    show explorerStep _ _ = _
    unfold explorerStep
    rw [show (view kt1 w t c.pos c.entry).ident = w.ident c.pos from rfl, hp]
  rw [this]
  rfl

theorem step_some {t : ℕ} {c : Cfg w.base.n Know} (hc : c.halted = false) {q : Fin w.base.D}
    (hp : plan (upd c.mem (view kt1 w t c.pos c.entry)) (w.ident c.pos) = some q.val)
    (hq : q ∈ w.avail t c.pos) :
    stepCfg kt1 explorerK w t c =
      ⟨w.base.G.nbr c.pos q,
        { upd c.mem (view kt1 w t c.pos c.entry) with pend := some (w.ident c.pos, q.val) },
        some (w.base.G.rev c.pos q).val, false⟩ := by
  unfold stepCfg
  simp only [hc, Bool.false_eq_true, ↓reduceIte]
  have : explorerK.step c.mem (view kt1 w t c.pos c.entry) =
      ({ upd c.mem (view kt1 w t c.pos c.entry) with pend := some (w.ident c.pos, q.val) },
        .move q.val) := by
    show explorerStep _ _ = _
    unfold explorerStep
    rw [show (view kt1 w t c.pos c.entry).ident = w.ident c.pos from rfl, hp]
  rw [this]
  simp [act, hq]

/-- The invariant of the explorer's knowledge after the update of round `t`. -/
structure Good (S : SimpleGraph (Fin w.base.n)) (pw : ℕ → Fin w.base.n) (t : ℕ) (k : Know) :
    Prop where
  vis_walk : ∀ x ∈ k.vis, ∃ s ≤ t, w.ident (pw s) = x
  cur_vis : w.ident (pw t) ∈ k.vis
  known_spec : ∀ x p y, ((x, p), y) ∈ k.known → ∃ v : Fin w.base.n, ∃ q : Fin w.base.D,
    w.ident v = x ∧ q.val = p ∧ y = w.ident (w.base.G.nbr v q) ∧ y ∈ k.vis
  cand_vis : ∀ x p, (x, p) ∈ k.cand → x ∈ k.vis
  cand_cur : ∀ p, (w.ident (pw t), p) ∈ k.cand → ∃ q ∈ w.avail t (pw t), q.val = p
  cand_S : ∀ v : Fin w.base.n, w.ident v ∈ k.vis → ∀ q : Fin w.base.D,
    q.val < w.base.G.degree v → S.Adj v (w.base.G.nbr v q) → (w.ident v, q.val) ∈ k.cand
  pend : k.pend = none

variable {w}

/-- All the possible known crossings. -/
def K0 (w : DXInstance) : Finset ((ℕ × ℕ) × ℕ) :=
  (Finset.univ : Finset (Fin w.base.n × Fin w.base.D)).image
    (fun vq => ((w.ident vq.1, vq.2.val), w.ident (w.base.G.nbr vq.1 vq.2)))

theorem Good.known_sub {S : SimpleGraph (Fin w.base.n)} {pw : ℕ → Fin w.base.n} {t : ℕ}
    {k : Know} (g : Good w S pw t k) : k.known ⊆ K0 w := by
  rintro ⟨⟨x, p⟩, y⟩ he
  obtain ⟨v, q, rfl, rfl, rfl, -⟩ := g.known_spec x p y he
  exact Finset.mem_image.2 ⟨(v, q), Finset.mem_univ _, rfl⟩

theorem Good.vis_card {S : SimpleGraph (Fin w.base.n)} {pw : ℕ → Fin w.base.n} {t : ℕ}
    {k : Know} (g : Good w S pw t k) : k.vis.card ≤ w.base.n := by
  have hsub : k.vis ⊆ (Finset.univ : Finset (Fin w.base.n)).image w.ident := by
    intro x hx
    obtain ⟨s, -, hs⟩ := g.vis_walk x hx
    exact Finset.mem_image.2 ⟨pw s, Finset.mem_univ _, hs⟩
  calc k.vis.card ≤ ((Finset.univ : Finset (Fin w.base.n)).image w.ident).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin w.base.n)).card := Finset.card_image_le
    _ = w.base.n := by simp

theorem good_zero {S : SimpleGraph (Fin w.base.n)} (hS : S ≤ w.E 0) (pw : ℕ → Fin w.base.n)
    (h0 : pw 0 = w.start) (e : Option ℕ) :
    Good w S pw 0 (upd ⟨∅, ∅, ∅, none⟩ (view kt1 w 0 w.start e)) := by
  have hvis : (upd ⟨∅, ∅, ∅, none⟩ (view kt1 w 0 w.start e)).vis = {w.ident w.start} := rfl
  have hknown : (upd ⟨∅, ∅, ∅, none⟩ (view kt1 w 0 w.start e)).known = ∅ := rfl
  have hcand : ∀ x p, (x, p) ∈ (upd ⟨∅, ∅, ∅, none⟩ (view kt1 w 0 w.start e)).cand ↔
      x = w.ident w.start ∧ p ∈ (view kt1 w 0 w.start e).ports := by
    intro x p
    rw [mem_upd_cand]
    simp only [Finset.notMem_empty, false_and, false_or, not_false_eq_true, true_and]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x hx
    rw [hvis, Finset.mem_singleton] at hx
    exact ⟨0, le_rfl, by rw [h0, hx]⟩
  · rw [hvis, h0]; exact Finset.mem_singleton_self _
  · intro x p y h
    rw [hknown] at h
    simp at h
  · intro x p h
    rw [hcand] at h
    rw [hvis, h.1]; exact Finset.mem_singleton_self _
  · intro p h
    rw [h0, hcand] at h
    rw [h0]
    exact mem_view_ports.1 h.2
  · intro v hv q hq hadj
    rw [hvis, Finset.mem_singleton] at hv
    have hv' := w.ident_inj hv
    subst hv'
    rw [hcand]
    exact ⟨rfl, mem_view_ports.2 ⟨q, w.mem_avail.2 ⟨hq, hS hadj⟩, rfl⟩⟩

theorem good_step {S : SimpleGraph (Fin w.base.n)} {pw : ℕ → Fin w.base.n} {t : ℕ} {k : Know}
    (g : Good w S pw t k) {q : Fin w.base.D}
    (hwalk : pw (t + 1) = w.base.G.nbr (pw t) q) (hS : S ≤ w.E (t + 1)) (e : Option ℕ) :
    Good w S pw (t + 1)
      (upd { k with pend := some (w.ident (pw t), q.val) } (view kt1 w (t + 1) (pw (t + 1)) e)) := by
  set k1 := upd { k with pend := some (w.ident (pw t), q.val) } (view kt1 w (t + 1) (pw (t + 1)) e)
    with hk1
  have hvis : k1.vis = insert (w.ident (pw (t + 1))) k.vis := rfl
  have hknown : k1.known = insert ((w.ident (pw t), q.val), w.ident (pw (t + 1))) k.known := rfl
  have hcand : ∀ x p, (x, p) ∈ k1.cand ↔
      (w.ident (pw (t + 1)) ∈ k.vis ∧ (x, p) ∈ k.cand ∧
          (x ≠ w.ident (pw (t + 1)) ∨ p ∈ (view kt1 w (t + 1) (pw (t + 1)) e).ports)) ∨
      (w.ident (pw (t + 1)) ∉ k.vis ∧ ((x, p) ∈ k.cand ∨
          (x = w.ident (pw (t + 1)) ∧ p ∈ (view kt1 w (t + 1) (pw (t + 1)) e).ports))) := by
    intro x p
    rw [hk1, mem_upd_cand]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro x hx
    rw [hvis, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨t + 1, le_rfl, rfl⟩
    · obtain ⟨s, hs, h⟩ := g.vis_walk x hx
      exact ⟨s, by omega, h⟩
  · rw [hvis]; exact Finset.mem_insert_self _ _
  · intro x p y h
    rw [hknown, Finset.mem_insert] at h
    rcases h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨pw t, q, rfl, rfl, by rw [hwalk], by rw [hvis]; exact Finset.mem_insert_self _ _⟩
    · obtain ⟨v, q', h1, h2, h3, h4⟩ := g.known_spec x p y h
      exact ⟨v, q', h1, h2, h3, by rw [hvis]; exact Finset.mem_insert_of_mem h4⟩
  · intro x p h
    rw [hcand] at h
    rw [hvis]
    rcases h with ⟨-, h, -⟩ | ⟨-, h | ⟨rfl, -⟩⟩
    · exact Finset.mem_insert_of_mem (g.cand_vis x p h)
    · exact Finset.mem_insert_of_mem (g.cand_vis x p h)
    · exact Finset.mem_insert_self _ _
  · intro p h
    rw [hcand] at h
    rcases h with ⟨-, -, h | h⟩ | ⟨hn, h | ⟨-, h⟩⟩
    · exact absurd rfl h
    · exact mem_view_ports.1 h
    · exact absurd (g.cand_vis _ p h) hn
    · exact mem_view_ports.1 h
  · intro v hv q' hq' hadj
    have hports : w.ident v = w.ident (pw (t + 1)) →
        q'.val ∈ (view kt1 w (t + 1) (pw (t + 1)) e).ports := by
      intro hid
      have := w.ident_inj hid
      subst this
      exact mem_view_ports.2 ⟨q', w.mem_avail.2 ⟨hq', hS hadj⟩, rfl⟩
    rw [hvis, Finset.mem_insert] at hv
    rw [hcand]
    by_cases hu : w.ident (pw (t + 1)) ∈ k.vis
    · left
      have hvk : w.ident v ∈ k.vis := by
        rcases hv with hv | hv
        · rw [hv]; exact hu
        · exact hv
      refine ⟨hu, g.cand_S v hvk q' hq' hadj, ?_⟩
      by_cases hid : w.ident v = w.ident (pw (t + 1))
      · exact Or.inr (hports hid)
      · exact Or.inl hid
    · right
      refine ⟨hu, ?_⟩
      rcases hv with hv | hv
      · exact Or.inr ⟨hv, hports hv⟩
      · exact Or.inl (g.cand_S v hv q' hq' hadj)

/-- The lexicographic order on four counters. -/
def Lex4 : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

theorem lex4_wf : WellFounded Lex4 :=
  (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))).wf

/-- The progress measure of the explorer. -/
def mu (w : DXInstance) (k : Know) (x : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (w.base.n - k.vis.card, (K0 w).card - k.known.card, k.cand.card, kdist k x)

theorem lex_step {S : SimpleGraph (Fin w.base.n)} {pw : ℕ → Fin w.base.n} {t : ℕ} {k : Know}
    (g : Good w S pw t k) {q : Fin w.base.D} (hp : plan k (w.ident (pw t)) = some q.val)
    (hwalk : pw (t + 1) = w.base.G.nbr (pw t) q) (hS : S ≤ w.E (t + 1)) (e : Option ℕ) :
    Lex4 (mu w (upd { k with pend := some (w.ident (pw t), q.val) }
        (view kt1 w (t + 1) (pw (t + 1)) e)) (w.ident (pw (t + 1))))
      (mu w k (w.ident (pw t))) := by
  have g1 := good_step kt1 g hwalk hS e
  set k1 := upd { k with pend := some (w.ident (pw t), q.val) } (view kt1 w (t + 1) (pw (t + 1)) e)
    with hk1
  have hvis : k1.vis = insert (w.ident (pw (t + 1))) k.vis := rfl
  have hknown : k1.known = insert ((w.ident (pw t), q.val), w.ident (pw (t + 1))) k.known := rfl
  obtain ⟨-, h0, hsucc⟩ := plan_some hp
  have hK1 := Finset.card_le_card g1.known_sub
  have hV1 := g1.vis_card
  unfold mu
  cases hd : kdist k (w.ident (pw t)) with
  | zero =>
    have hnot := h0 hd
    have hlt : k.known.card < k1.known.card := by
      rw [hknown]; exact Finset.card_lt_card (Finset.ssubset_insert (hnot _))
    by_cases hv : w.ident (pw (t + 1)) ∈ k.vis
    · have hvis' : k1.vis = k.vis := by rw [hvis]; exact Finset.insert_eq_of_mem hv
      rw [hvis']
      exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
    · have : k.vis.card < k1.vis.card := by
        rw [hvis]; exact Finset.card_lt_card (Finset.ssubset_insert hv)
      exact Prod.Lex.left _ _ (by omega)
  | succ d =>
    obtain ⟨y, hy, hry⟩ := hsucc d hd
    obtain ⟨v0, q0, h1, h2, h3, h4⟩ := g.known_spec _ _ _ hy
    have hv0 : v0 = pw t := w.ident_inj h1
    have hq0 : q0 = q := Fin.ext h2
    subst hv0 hq0
    have hy' : y = w.ident (pw (t + 1)) := by rw [h3, hwalk]
    subst hy'
    have hvis' : k1.vis = k.vis := by rw [hvis]; exact Finset.insert_eq_of_mem h4
    have hknown' : k1.known = k.known := by rw [hknown]; exact Finset.insert_eq_of_mem hy
    have hsub : k1.cand ⊆ k.cand := by
      rintro ⟨x, p⟩ h
      rw [hk1, mem_upd_cand] at h
      rcases h with ⟨-, h, -⟩ | ⟨hn, -⟩
      · exact h
      · exact absurd h4 hn
    rw [hvis', hknown']
    by_cases hc : k1.cand.card < k.cand.card
    · exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.left _ _ hc))
    · have hceq : k1.cand = k.cand := Finset.eq_of_subset_of_card_le hsub (not_lt.1 hc)
      have hle : kdist k1 (w.ident (pw (t + 1))) ≤ d := by
        apply kdist_le
        rw [hceq, hknown']
        exact hry
      rw [hceq]
      exact Prod.Lex.right _ (Prod.Lex.right _ (Prod.Lex.right _ (by omega)))

/-- When the explorer stops with a good knowledge, every node has been visited. -/
theorem cover_of_stuck {S : SimpleGraph (Fin w.base.n)} {pw : ℕ → Fin w.base.n} {t : ℕ}
    {k : Know} (g : Good w S pw t k) (hS : S.Connected) (hSH : S ≤ w.base.H)
    (hno : ¬ ∃ d, KReach k.cand k.known d (w.ident (pw t))) :
    ∀ v, ∃ s ≤ t, pw s = v := by
  let r : Fin w.base.n → Fin w.base.n → Prop := fun a b =>
    KAdj k.cand k.known (w.ident a) (w.ident b)
  have hvisR : ∀ v, Relation.ReflTransGen r (pw t) v → w.ident v ∈ k.vis := by
    intro v h
    induction h with
    | refl => exact g.cur_vis
    | tail _ hab _ =>
      obtain ⟨p, -, hk⟩ := hab
      exact (g.known_spec _ _ _ hk).choose_spec.choose_spec.2.2.2
  have hreach : ∀ v, Relation.ReflTransGen r (pw t) v →
      ∀ d, KReach k.cand k.known d (w.ident v) → ∃ d', KReach k.cand k.known d' (w.ident (pw t)) := by
    intro v h
    induction h with
    | refl => exact fun d hd => ⟨d, hd⟩
    | tail _ hab ih => exact fun d hd => ih (d + 1) ⟨_, hab, hd⟩
  have hclosed : ∀ a b, Relation.ReflTransGen r (pw t) a → S.Adj a b →
      Relation.ReflTransGen r (pw t) b := by
    intro a b ha hab
    obtain ⟨q, hq, hqb⟩ := (w.base.compat a b).1 (hSH hab)
    have hadj : S.Adj a (w.base.G.nbr a q) := by rw [hqb]; exact hab
    have hc := g.cand_S a (hvisR a ha) q hq hadj
    have hex : ∃ y, ((w.ident a, q.val), y) ∈ k.known := by
      by_contra hne
      push Not at hne
      exact hno (hreach a ha 0 ⟨q.val, hc, hne⟩)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨v0, q0, h1, h2, h3, -⟩ := g.known_spec _ _ _ hy
    have hv0 : v0 = a := w.ident_inj h1
    have hq0 : q0 = q := Fin.ext h2
    subst hv0 hq0
    refine ha.tail ⟨q0.val, hc, ?_⟩
    rw [← hqb, ← h3]
    exact hy
  intro v
  have hRv : Relation.ReflTransGen r (pw t) v := by
    have hr := (SimpleGraph.reachable_iff_reflTransGen (pw t) v).1 (hS.preconnected (pw t) v)
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hab ih => exact hclosed _ _ ih hab
  obtain ⟨s, hs, hid⟩ := g.vis_walk _ (hvisR v hRv)
  exact ⟨s, hs, w.ident_inj hid⟩

/-- **The explorer explores every admitted instance with `T = ∞`** (with its knowledge as memory). -/
theorem explorerK_explores (hok : w.InstanceOk) (hT : w.T = ⊤) : Explores kt1 explorerK w := by
  have hW : WindowConnected ⊤ w.E := hT ▸ hok.2.1
  set S := ⨅ i : {i : ℕ // (i : ℕ∞) < ⊤}, w.E (0 + i.1) with hSdef
  have hSconn : S.Connected := hW 0
  have hSE : ∀ t, S ≤ w.E t := fun t => windowConnected_top_le w.E t
  have hSH : S ≤ w.base.H := le_trans (hSE 0) (w.E_le 0)
  let pw : ℕ → Fin w.base.n := walk kt1 explorerK w
  let K : ℕ → Know := fun t => upd (run kt1 explorerK w t).mem
    (view kt1 w t (run kt1 explorerK w t).pos (run kt1 explorerK w t).entry)
  have hprev : ∀ t, (run kt1 explorerK w (t + 1)).halted = false →
      (run kt1 explorerK w t).halted = false := by
    intro t h1
    by_contra h
    simp only [Bool.not_eq_false] at h
    rw [run_succ] at h1
    simp [stepCfg, h] at h1
  -- the transition of a round that does not stop
  have htrans : ∀ t, Good w S pw t (K t) → (run kt1 explorerK w (t + 1)).halted = false →
      ∃ q : Fin w.base.D, plan (K t) (w.ident (pw t)) = some q.val ∧
        pw (t + 1) = w.base.G.nbr (pw t) q ∧
        (run kt1 explorerK w (t + 1)).mem = { K t with pend := some (w.ident (pw t), q.val) } := by
    intro t g h1
    have hc := hprev t h1
    cases hp : plan (K t) (w.ident (pw t)) with
    | none =>
      have := step_none kt1 w hc hp
      rw [← run_succ, h1] at this
      exact absurd this (by decide)
    | some p =>
      obtain ⟨hcand, -, -⟩ := plan_some hp
      obtain ⟨q, hq, rfl⟩ := g.cand_cur p hcand
      have h := step_some kt1 w hc hp hq
      refine ⟨q, rfl, ?_, ?_⟩
      · show (run kt1 explorerK w (t + 1)).pos = _
        rw [run_succ, h]
        rfl
      · rw [run_succ, h]
        rfl
  have hgood : ∀ t, (run kt1 explorerK w t).halted = false → Good w S pw t (K t) := by
    intro t
    induction t with
    | zero => intro _; exact good_zero kt1 (hSE 0) pw rfl none
    | succ t ih =>
      intro h1
      obtain ⟨q, -, hwalk, hmem⟩ := htrans t (ih (hprev t h1)) h1
      have := good_step kt1 (ih (hprev t h1)) hwalk (hSE (t + 1))
        (run kt1 explorerK w (t + 1)).entry
      show Good w S pw (t + 1) (upd (run kt1 explorerK w (t + 1)).mem _)
      rw [hmem]
      exact this
  -- the explorer stops
  have hstop : ∃ t, (run kt1 explorerK w t).halted = true := by
    by_contra hne
    push Not at hne
    have hne' : ∀ t, (run kt1 explorerK w t).halted = false := by
      intro t; simpa using hne t
    obtain ⟨x, ⟨t, rfl⟩, hmin⟩ := lex4_wf.has_min (Set.range fun t => mu w (K t) (w.ident (pw t)))
      ⟨_, 0, rfl⟩
    apply hmin _ ⟨t + 1, rfl⟩
    have g := hgood t (hne' t)
    obtain ⟨q, hp, hwalk, hmem⟩ := htrans t g (hne' (t + 1))
    have := lex_step kt1 g hp hwalk (hSE (t + 1)) (run kt1 explorerK w (t + 1)).entry
    show Lex4 (mu w (upd (run kt1 explorerK w (t + 1)).mem _) _) _
    rw [hmem]
    exact this
  -- the first stop
  classical
  have h0 : (run kt1 explorerK w 0).halted = false := rfl
  have hpos : 0 < Nat.find hstop := by
    rcases Nat.eq_zero_or_pos (Nat.find hstop) with h | h
    · have := Nat.find_spec hstop
      rw [h, h0] at this
      exact absurd this (by decide)
    · exact h
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hstop = t + 1 := ⟨Nat.find hstop - 1, by omega⟩
  have hT1 : (run kt1 explorerK w (t + 1)).halted = true := ht ▸ Nat.find_spec hstop
  have hTt : (run kt1 explorerK w t).halted = false := by
    have := Nat.find_min hstop (show t < Nat.find hstop by omega)
    simpa using this
  have g := hgood t hTt
  have hplan : plan (K t) (w.ident (pw t)) = none := by
    cases hp : plan (K t) (w.ident (pw t)) with
    | none => rfl
    | some p =>
      exfalso
      obtain ⟨hcand, -, -⟩ := plan_some hp
      obtain ⟨q, hq, rfl⟩ := g.cand_cur p hcand
      have h := step_some kt1 w hTt hp hq
      rw [← run_succ] at h
      rw [h] at hT1
      exact Bool.false_ne_true hT1
  have hcov := cover_of_stuck g hSconn hSH (plan_none hplan)
  exact ⟨t + 1, hT1, fun v => by
    obtain ⟨s, hs, h⟩ := hcov v
    exact ⟨s, by omega, h⟩⟩

end Explorer

/-- **Sanity fact 1**: some agent explores every admitted instance with `T = ∞`, in both views. -/
theorem exists_explorer_infty (kt1 : Bool) :
    ∃ A : (model kt1).Algo, ∀ w : (model kt1).World, (model kt1).admits A w → w.T = ⊤ →
      (model kt1).Solves A w :=
  ⟨explorer, fun w hok hT => (explores_encode kt1 explorerK w).2 (explorerK_explores kt1 hok hT)⟩

/-! ## The triangle and the always-stay agent -/

/-- The triangle `K_3 = C_3` with the ring ports, one agent at node `0`. -/
def triangleBase : GraphAgentInstance where
  n := 3
  D := 2
  G := ComposeFacts.ring3PortGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- The static triangle, every edge present in every round, `T = ∞`. -/
def triangle : DXInstance where
  base := triangleBase
  E := fun _ => ⊤
  E_le := fun _ => le_rfl
  T := ⊤
  start := ⟨0, by show 0 < 3; omega⟩

theorem triangle_n : triangle.n = 3 := rfl

theorem triangle_m : triangle.m = 3 := by
  show Nat.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  rfl

theorem triangle_ok : triangle.InstanceOk := by
  refine ⟨le_top, fun t => ?_, by rw [triangle_n, triangle_m]⟩
  have : Nonempty {i : ℕ // (i : ℕ∞) < ⊤} := ⟨⟨0, ENat.natCast_lt_top 0⟩⟩
  show (⨅ i : {i : ℕ // (i : ℕ∞) < ⊤}, (⊤ : SimpleGraph (Fin 3))).Connected
  rw [iInf_const]
  exact SimpleGraph.connected_top

/-- The agent that always stays. -/
def stayProgram : DXProgram := ⟨0, fun m _ => (m, .stay)⟩

theorem stay_run (kt1 : Bool) (w : DXInstance) (t : ℕ) :
    run kt1 stayProgram w t = ⟨w.start, 0, none, false⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih]
    rfl

/-- **Sanity fact 2**: the always-stay agent never visits node `1` of the triangle and never
stops, so it does not explore the triangle (`n = m = 3`), an admitted instance. -/
theorem stay_not_solves_triangle (kt1 : Bool) :
    (model kt1).admits stayProgram triangle ∧ (model kt1).size triangle = 3 ∧
      (model kt1).edges triangle = 3 ∧ ¬ (model kt1).Solves stayProgram triangle ∧
      ∀ t, walk kt1 stayProgram triangle t ≠ (1 : Fin 3) := by
  refine ⟨triangle_ok, triangle_n, triangle_m, ?_, ?_⟩
  · rintro ⟨T, hT, -⟩
    rw [stay_run] at hT
    exact absurd hT (by decide)
  · intro t
    show (run kt1 stayProgram triangle t).pos ≠ (1 : Fin 3)
    rw [stay_run]
    exact fun h => absurd (congrArg Fin.val h) (by decide)

/-! ## Static schedules -/

/-- The instance with the static schedule `E(t) = E`. -/
def DXInstance.ofStatic (base : GraphAgentInstance) (T : ℕ∞) (start : Fin base.n) : DXInstance where
  base := base
  E := fun _ => base.H
  E_le := fun _ => le_rfl
  T := T
  start := start

/-- **A static schedule is read by the static composed reading** (`Compose.dynamicsReading .static`,
`Assumptions/Model/Dynamics/Static.lean`). -/
theorem ofStatic_reading (base : GraphAgentInstance) (T : ℕ∞) (start : Fin base.n) :
    Compose.dynamicsReading .static base (DXInstance.ofStatic base T start).E :=
  ⟨fun _ => le_rfl, fun _ => rfl⟩

/-- Conversely, the schedules that the static composed reading admits are the static ones. -/
theorem staticReading_iff (w : DXInstance) :
    Compose.dynamicsReading .static w.base w.E ↔ w.E = fun _ => w.base.H := by
  constructor
  · rintro ⟨-, h⟩
    funext t
    exact h t
  · intro h
    refine ⟨fun t => ?_, fun t => ?_⟩ <;> rw [h]

/-- A static schedule on a connected graph with `m ≥ n` is admitted for every window `T ≥ 1`. -/
theorem ofStatic_ok (base : GraphAgentInstance) (T : ℕ∞) (start : Fin base.n)
    (hH : base.H.Connected) (hT : 1 ≤ T) (hm : base.n ≤ Nat.card base.H.edgeSet) :
    (DXInstance.ofStatic base T start).InstanceOk := by
  refine ⟨hT, fun t => ?_, hm⟩
  have : Nonempty {i : ℕ // (i : ℕ∞) < T} :=
    ⟨⟨0, by exact_mod_cast lt_of_lt_of_le zero_lt_one hT⟩⟩
  show (⨅ i : {i : ℕ // (i : ℕ∞) < T}, base.H).Connected
  rw [iInf_const]
  exact hH

/-- With a static schedule every port is available in every round, as in the static composed
reading, where every port is always usable. -/
theorem avail_of_static (w : DXInstance) (hs : w.E = fun _ => w.base.H) (t : ℕ)
    (v : Fin w.base.n) (q : Fin w.base.D) : q ∈ w.avail t v ↔ q.val < w.base.G.degree v := by
  rw [DXInstance.mem_avail, hs]
  constructor
  · exact fun h => h.1
  · intro hq
    exact ⟨hq, (w.base.compat v _).2 ⟨q, hq, rfl⟩⟩

end

end MobilityMatters.Assemble.GraphAgents.DynamicExploration
