module

public import MobilityMatters.Assemble.DecidingAgents
public import MobilityMatters.Assemble.DecidingAgentsVerify
public import Mathlib.Computability.TuringMachine.Computable

@[expose] public section

/-!
# The whiteboard model of the family `deciding-agents` (variant `single-whiteboards`)

Hub task 345 (Step-1 contract approved by the coordinator, 6 Dec 2026).  A new assembler for
the value `whiteboard` of the axis `node-memory`, which `Assemble/DecidingAgents.lean` does not
assemble (its agents have unlimited memory and no node storage).  The port graphs
(`PGraph`, `PGraph.Valid`, `PGraph.Connected`, `PGraph.Adj`) and the axis types `Direction`,
`Dynamics`, `Team`, `Timing` are reused from `Assemble/DecidingAgents.lean`, and
`PGraph.Simple` from `Assemble/DecidingAgentsVerify.lean`; neither file is changed.

Source: [Izumi2022Deciding] (Izumi, Kakizawa, Kawabata, Kitamura, Masuzawa, "Deciding Graph
Property by Single Mobile Agent: One-Bit Memory Suffices", arXiv 2209.01906v1; printed pages).
(The brief named [Fraigniaud2017Decidability]; the whiteboard rows are [Izumi2022Deciding]'s,
an erratum accepted by the coordinator.)

## What is assembled

* **Graphs** (§2.1, p.4): simple, undirected, connected, port-numbered, anonymous nodes
  (`WInstanceOk`: `Valid ∧ Connected ∧ Simple`; engine finding D1 sits in `admits`).
* **Problems** (§2.3, p.5): a task is a set of graphs; it does not depend on the start node
  (`WProblem`: a property of port graphs invariant under port-preserving isomorphisms,
  `PGraph.Iso`).  An instance (`WInstance`) is a problem, a graph and a start node: the agent
  must be right from **every** start node.
* **Programs** (§2.2, p.4-5): in each step the agent reads its memory, the storage `b(v)` of its
  node, the degree and the entry port, then writes its memory and `b(v)` and either moves
  through a port or terminates with an output (`WProgram.step`, `Act`).  The storage of every
  node has `h` bits (`WProgram.h`, fixed by the program, so every program has `O(1)` storage)
  and is initially `0`; a written value is kept modulo `2 ^ h`.
* **Polynomial local computation** (p.5; finding F1 of the contract): the step function must be
  computed by a Turing machine in time polynomial in the length of its input (`PolyLocal`,
  through Mathlib's `Turing.TM2ComputableInPolyTime`, with the encodings `encIn`, `encOut`).
  Without it the result row is false: an `O(n)`-memory agent with an arbitrary step function
  decides `{G : n ∈ K}` for a non-computable `K`, which no 1-bit agent does.
  Finding F3: Mathlib measures the time in the length of the encoded input (memory, storage,
  degree and entry port, the last two in unary), the paper in `n`.  The input length is at most
  polynomial in `n`, so the engine's bound is at most the paper's; the converse needs inputs of
  length at least `n^ε` (the paper allows time `poly(n)` on short inputs).
  Finding F5 (coordinator, acceptance of 8 Dec 2026): the step machine's workspace is not charged
  to `bits` (Mathlib has no space-bounded TM2), whereas the paper's machine works on a tape of
  length `g(n)`; a polynomial-time step may use polynomial scratch space while the memory is
  `O(n)` or one bit.  This widens both sides of the result row (W-res, STATED ONLY) beyond
  `PAGT(Θ(n), Θ(1))`; the row must carry this note, and Thm 1 does not transfer as is.
* **Sanity** (PROVED): `sanity_solves`, `sanity_not_solves` (on the one-node graph; the negative
  case fails by non-termination), `out_mono`, `halted_frozen`, `board_lt`, `constComputable`,
  `polyLocal_const`, `assembleW_assumptions`.  No paper theorem is proved.
* **Run** (`wrun`): one agent, synchronous steps; a port that is not a port of the node means
  stay (entry port `none`); a halted agent is frozen and its output (the output register of its
  final node) is kept (`out_mono`, `halted_frozen`).
* **Solves** (`WSolves`): the instance is well formed, the program is `PolyLocal`, and the agent
  terminates with the output `[G ∈ T]`.
* **Measures**: `bits` is `Nat.size` of the largest memory value of the run (`0` bits: the
  memory is always `0`; at most `1` bit: the memory stays in `{0, 1}`; `0` when unbounded);
  `time` is the first round with an output (`0` when none, then `timeBounded` fails); `size`
  is `n`; `team` and `teamAt` are `1`; `edges`, `degree`, `diameter` as in
  `Assemble/DecidingAgents.lean`; `agents` and `colours` are `0`.
-/

namespace MobilityMatters.Assemble.DecidingAgentsWhiteboard

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents

/-! ## The axes -/

/-- The axis `node-memory` of this assembler: a whiteboard at every node. -/
inductive WNodeMemory where
  | whiteboard
  deriving DecidableEq, Repr

/-- The **axes** of the variant `single-whiteboards`. -/
structure WAxes where
  direction : Direction := .undirected
  dynamics : Dynamics := .static
  nodeMemory : WNodeMemory := .whiteboard
  team : Team := .single
  timing : Timing := .sync

/-- The goal: deciding. -/
inductive WGoal where
  | decide
  deriving DecidableEq, Repr

/-- The **assumptions** of the variant, as the survey writes them. -/
def wAxesToAssumptions (_ax : WAxes) : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("node-memory", "whiteboard"),
    ("team", "single"), ("timing", "sync")]

/-! ## Graphs and problems -/

/-- A **port-preserving isomorphism** of port graphs (the graph part of `Config.Iso`). -/
structure PGraph.Iso (g g' : PGraph) where
  e : Fin g.n ≃ Fin g'.n
  deg : ∀ v, g'.deg (e v) = g.deg v
  nbr : ∀ v p, p < g.deg v → g'.nbr (e v) p = e (g.nbr v p)
  back : ∀ v p, p < g.deg v → g'.back (e v) p = g.back v p

/-- Isomorphic graphs have the same number of nodes. -/
theorem PGraph.Iso.n_eq {g g' : PGraph} (h : PGraph.Iso g g') : g.n = g'.n := by
  simpa using Fintype.card_congr h.e

/-- A **problem** ([Izumi2022Deciding], §2.3): a set of graphs closed under port-preserving
isomorphisms. -/
def WProblem : Type :=
  { P : PGraph → Prop // ∀ g g', Nonempty (PGraph.Iso g g') → (P g ↔ P g') }

/-- **Parity** ([Izumi2022Deciding], Thm 2): the number of nodes is odd. -/
def parity : WProblem :=
  ⟨fun g => g.n % 2 = 1, fun g g' ⟨h⟩ => by
    show g.n % 2 = 1 ↔ g'.n % 2 = 1
    rw [h.n_eq]⟩

/-- An **instance**: the problem, the graph and the start node. -/
structure WInstance where
  prob : WProblem
  g : PGraph
  start : Fin g.n

/-- A **well-formed** instance (§2.1): valid ports, connected and simple. -/
def WInstanceOk (w : WInstance) : Prop :=
  w.g.Valid ∧ w.g.Connected ∧ w.g.Simple

/-! ## Programs -/

/-- The action of a step: move through a port, or terminate with an output. -/
inductive Act where
  | move (p : ℕ)
  | halt (b : Bool)
  deriving DecidableEq, Repr

/-- A **program**: `h` bits of storage at every node, the initial memory, and the step
`(memory, storage, degree, entry port) ↦ (memory', storage', action)`. -/
structure WProgram where
  h : ℕ
  init : ℕ
  step : ℕ → ℕ → ℕ → Option ℕ → ℕ × ℕ × Act

/-- An **algorithm**: a program for every problem. -/
abbrev WAlgo : Type := WProblem → WProgram

/-! ## Encodings and polynomial local computation -/

/-- The tape alphabet of the local computation. -/
inductive WSym where
  | zero
  | one
  | sep
  deriving DecidableEq, Repr

instance : Fintype WSym :=
  ⟨{.zero, .one, .sep}, fun x => by cases x <;> simp⟩

/-- A natural number in binary (least significant bit first). -/
def binNat (m : ℕ) : List WSym :=
  (Nat.bits m).map fun b => if b then .one else .zero

/-- A number in unary. -/
def unary (p : ℕ) : List WSym := List.replicate p .one

/-- The encoded input of a step: memory and storage in binary, degree and entry port in unary
(`none` is empty, `some p` is `p + 1` ones). -/
def encIn : ℕ × ℕ × ℕ × Option ℕ → List WSym
  | (m, b, d, e) =>
    binNat m ++ .sep :: binNat b ++ .sep :: unary d ++ .sep ::
      (match e with
        | none => []
        | some p => unary (p + 1))

/-- The encoded action. -/
def encAct : Act → List WSym
  | .move p => unary p
  | .halt b => [.zero, if b then .one else .zero]

/-- The encoded output of a step. -/
def encOut : ℕ × ℕ × Act → List WSym
  | (m, b, a) => binNat m ++ .sep :: binNat b ++ .sep :: encAct a

/-- The step of the program as a function of one argument. -/
def WProgram.stepFun (a : WProgram) : ℕ × ℕ × ℕ × Option ℕ → ℕ × ℕ × Act :=
  fun x => a.step x.1 x.2.1 x.2.2.1 x.2.2.2

/-- **Polynomial local computation** (p.5): a Turing machine computes the step in time
polynomial in the length of the encoded input. -/
def PolyLocal (a : WProgram) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime encIn encOut a.stepFun)

/-! ### A machine for a constant step -/

section ConstMachine

open Turing

/-- The configurations of the one-stack machines below. -/
abbrev CCfg : Type := TM2.Cfg (fun _ : Unit => WSym) Unit Bool

/-- Push a list, its head on top. -/
def pushAll : List WSym → TM2.Stmt (fun _ : Unit => WSym) Unit Bool →
    TM2.Stmt (fun _ : Unit => WSym) Unit Bool
  | [], q => q
  | c :: cs, q => pushAll cs (TM2.Stmt.push () (fun _ => c) q)

/-- Updating the only stack of a one-stack machine (index `Unit`) replaces the whole family by the constant family with the new value; used to simplify `TM2.stepAux` on `constTM`. -/
theorem update_unit [DecidableEq Unit] {β : Unit → Type} (S : ∀ u, β u) (x : β ()) :
    Function.update S () x = fun _ => x := by
  funext u; cases u; simp

/-- Running `pushAll cs q` is the same as running `q` once the symbols `cs` are on top of the stack (head of `cs` on top); proved by induction on `cs` using `update_unit`. -/
theorem stepAux_pushAll [DecidableEq Unit] (cs : List WSym) (q : TM2.Stmt (fun _ : Unit => WSym) Unit Bool)
    (v : Bool) (S : ∀ _ : Unit, List WSym) :
    TM2.stepAux (pushAll cs q) v S = TM2.stepAux q v (fun _ => cs ++ S ()) := by
  induction cs generalizing q S with
  | nil => rfl
  | cons c cs ih =>
    simp only [pushAll, ih, TM2.stepAux, update_unit]
    rfl

/-- A machine that erases its input and writes `out`: one step per erased symbol. -/
def constTM (out : List WSym) : FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := WSym
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := TM2.Stmt.pop () (fun _ o => o.isSome)
    (TM2.Stmt.branch id (TM2.Stmt.goto fun _ => ()) (pushAll out TM2.Stmt.halt))

/-- Correctness of `constTM out`: from the start configuration with input `L`, after `L.length + 1` steps (one per erased symbol, one to write the output) the machine halts with the stack holding exactly `out`. -/
theorem constTM_iter (out L : List WSym) (v : Bool) :
    (flip bind (TM2.step (constTM out).m))^[L.length + 1]
        (some (⟨some (), v, fun _ => L⟩ : CCfg)) =
      some (⟨none, false, fun _ => out⟩ : CCfg) := by
  induction L generalizing v with
  | nil =>
    show TM2.step (constTM out).m ⟨some (), v, fun _ => []⟩ = _
    simp only [TM2.step, constTM, TM2.stepAux, List.head?_nil, Option.isSome_none, id,
      Bool.cond_false, List.tail_nil]
    refine (congrArg some (stepAux_pushAll out TM2.Stmt.halt false _)).trans ?_
    simp only [TM2.stepAux]
    exact congrArg (fun S => some (⟨none, false, S⟩ : CCfg)) (funext fun _ => List.append_nil out)
  | cons x L ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : flip bind (TM2.step (constTM out).m) (some (⟨some (), v, fun _ => x :: L⟩ : CCfg))
        = some (⟨some (), true, fun _ => L⟩ : CCfg) := by
      show TM2.step (constTM out).m ⟨some (), v, fun _ => x :: L⟩ = _
      simp only [TM2.step, constTM, TM2.stepAux, List.head?_cons, Option.isSome_some, id,
        Bool.cond_true, List.tail_cons]
      exact congrArg (fun S => some (⟨some (), true, S⟩ : CCfg)) (update_unit _ _)
    rw [h1]
    exact ih true

/-- **A constant map is computable in polynomial time** (time `n + 1`). -/
noncomputable def constComputable {α β : Type} (ea : α → List WSym) (eb : β → List WSym)
    (c : β) : Turing.TM2ComputableInPolyTime ea eb (fun _ => c) where
  tm := constTM ((eb c).map (Equiv.refl WSym).invFun)
  inputAlphabet := Equiv.refl WSym
  outputAlphabet := Equiv.refl WSym
  time := Polynomial.X + 1
  outputsFun a :=
    { steps := ((ea a).map (Equiv.refl WSym).invFun).length + 1
      evals_in_steps :=
        constTM_iter ((eb c).map (Equiv.refl WSym).invFun) ((ea a).map (Equiv.refl WSym).invFun)
          false
      steps_le_m := by simp }

end ConstMachine

/-- A program whose step is constant is `PolyLocal`. -/
theorem polyLocal_const (h init : ℕ) (r : ℕ × ℕ × Act) :
    PolyLocal ⟨h, init, fun _ _ _ _ => r⟩ :=
  ⟨constComputable encIn encOut r⟩

/-! ## Runs -/

/-- The state of the agent and the storage of the nodes. -/
structure WState (n : ℕ) where
  mem : ℕ
  node : Fin n
  entry : Option ℕ
  board : Fin n → ℕ
  out : Option Bool

/-- The state after the action `a`, with the new memory `m` and storage `bd`. -/
def actState (g : PGraph) (s : WState g.n) (m : ℕ) (bd : Fin g.n → ℕ) : Act → WState g.n
  | .move p =>
    if p < g.deg s.node then ⟨m, g.nbr s.node p, some (g.back s.node p), bd, none⟩
    else ⟨m, s.node, none, bd, none⟩
  | .halt b => ⟨m, s.node, s.entry, bd, some b⟩

/-- **One step** of the agent; a halted agent is frozen. -/
def wstep (P : WProgram) (g : PGraph) (s : WState g.n) : WState g.n :=
  match s.out with
  | some _ => s
  | none =>
    let r := P.step s.mem (s.board s.node) (g.deg s.node) s.entry
    actState g s r.1 (Function.update s.board s.node (r.2.1 % 2 ^ P.h)) r.2.2

/-- The **run** of the program on the graph from the start node: storage all `0`. -/
def wrun (P : WProgram) (g : PGraph) (start : Fin g.n) : ℕ → WState g.n
  | 0 => ⟨P.init, start, none, fun _ => 0, none⟩
  | t + 1 => wstep P g (wrun P g start t)

/-- The run of the algorithm on the instance. -/
def runOf (alg : WAlgo) (w : WInstance) : ℕ → WState w.g.n :=
  wrun (alg w.prob) w.g w.start

/-- **The agent decides the instance**: it terminates with the output `[G ∈ T]`. -/
def Decides (alg : WAlgo) (w : WInstance) : Prop :=
  ∃ t b, (runOf alg w t).out = some b ∧ (b = true ↔ w.prob.1 w.g)

/-- **The algorithm solves the instance**: well formed, polynomial local computation, and the
agent decides. -/
def WSolves (alg : WAlgo) (w : WInstance) : Prop :=
  WInstanceOk w ∧ PolyLocal (alg w.prob) ∧ Decides alg w

/-- The agent has terminated by round `t`. -/
def Halted (alg : WAlgo) (w : WInstance) (t : ℕ) : Prop := (runOf alg w t).out ≠ none

/-- The time: the first round with an output, `0` when there is none. -/
noncomputable def wTime (alg : WAlgo) (w : WInstance) : ℕ := by
  classical
  exact if h : ∃ t, Halted alg w t then Nat.find h else 0

/-- The memory: `Nat.size` of the largest memory value of the run, `0` when unbounded. -/
noncomputable def wBits (alg : WAlgo) (w : WInstance) : ℕ := by
  classical
  exact if h : ∃ B, ∀ t, (runOf alg w t).mem ≤ B then Nat.size (Nat.find h) else 0

/-- The **assembled model** of the variant. -/
noncomputable def assembleW (ax : WAxes) (_goal : WGoal) : Model where
  assumptions := wAxesToAssumptions ax
  World := WInstance
  Algo := WAlgo
  goal alg w := WSolves alg w
  Solves alg w := WSolves alg w
  team _ := 1
  size w := w.g.n
  edges w := (∑ v, w.g.deg v) / 2
  degree w := Finset.univ.sup w.g.deg
  diameter w := graphDiameter (SimpleGraph.fromRel w.g.Adj)
  agents _ := 0
  colours _ := 0
  bits alg w := wBits alg w
  time alg w := wTime alg w
  admits _ w := WInstanceOk w
  timeBounded alg w := ∃ t, Halted alg w t
  teamAt _ _ := 1

/-- The assembled model carries the assumptions of the variant. -/
theorem assembleW_assumptions (ax : WAxes) (g : WGoal) :
    (assembleW ax g).assumptions = wAxesToAssumptions ax := rfl

/-! ## Basic facts -/

/-- A halted agent is frozen. -/
theorem wstep_of_out (P : WProgram) (g : PGraph) (s : WState g.n) (b : Bool)
    (h : s.out = some b) : wstep P g s = s := by
  unfold wstep; rw [h]

/-- **A halted agent is frozen** in every later round. -/
theorem halted_frozen (P : WProgram) (g : PGraph) (start : Fin g.n) (t : ℕ) (b : Bool)
    (h : (wrun P g start t).out = some b) : ∀ d, wrun P g start (t + d) = wrun P g start t
  | 0 => rfl
  | d + 1 => by
    show wstep P g (wrun P g start (t + d)) = _
    rw [halted_frozen P g start t b h d]
    exact wstep_of_out P g _ b h

/-- **A decision is kept.** -/
theorem out_mono (P : WProgram) (g : PGraph) (start : Fin g.n) (t t' : ℕ) (b : Bool)
    (h : (wrun P g start t).out = some b) (ht : t ≤ t') : (wrun P g start t').out = some b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [halted_frozen P g start t b h d]; exact h

/-- Applying an action never changes the storage beyond the supplied new storage `bd`: the board of `actState g s m bd a` is `bd`, whether the agent moves (even through an invalid port) or halts. -/
theorem actState_board (g : PGraph) (s : WState g.n) (m : ℕ) (bd : Fin g.n → ℕ) (a : Act) :
    (actState g s m bd a).board = bd := by
  cases a with
  | move p => by_cases h : p < g.deg s.node <;> simp [actState, h]
  | halt b => rfl

/-- **The storage of a node holds `h` bits**: every value is below `2 ^ h`. -/
theorem board_lt (P : WProgram) (g : PGraph) (start : Fin g.n) :
    ∀ t v, (wrun P g start t).board v < 2 ^ P.h
  | 0, _ => Nat.two_pow_pos _
  | t + 1, v => by
    show (wstep P g (wrun P g start t)).board v < _
    unfold wstep
    split
    · exact board_lt P g start t v
    · rw [actState_board, Function.update_apply]
      split
      · exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact board_lt P g start t v

/-! ## Sanity: the model is not vacuous and not trivial -/

/-- The graph with one node and no edge. -/
def oneNode : PGraph := ⟨1, fun _ => 0, fun v _ => v, fun _ _ => 0⟩

/-- Its node. -/
def oneStart : Fin oneNode.n := ⟨0, Nat.one_pos⟩

/-- The one-node graph with start node `oneStart` is a well-formed instance (valid ports, connected, simple) for every problem; used by the sanity theorems. -/
theorem oneNode_ok (prob : WProblem) : WInstanceOk ⟨prob, oneNode, oneStart⟩ := by
  refine ⟨fun v p hp => absurd hp (Nat.not_lt_zero p), ⟨Nat.one_pos, fun v w => ?_⟩,
    fun v p hp => absurd hp (Nat.not_lt_zero p)⟩
  have : v = w := Subsingleton.elim (α := Fin 1) v w
  rw [this]

/-- **Some algorithm solves an admitted instance**: on the one-node graph the agent that
terminates at once with `true` decides parity. -/
theorem sanity_solves :
    ∃ (alg : (assembleW {} .decide).Algo) (w : (assembleW {} .decide).World),
      (assembleW {} .decide).admits alg w ∧ (assembleW {} .decide).Solves alg w := by
  refine ⟨fun _ => ⟨0, 0, fun _ _ _ _ => (0, 0, .halt true)⟩, ⟨parity, oneNode, oneStart⟩,
    oneNode_ok _, oneNode_ok _, polyLocal_const 0 0 _, 1, true, rfl, ?_⟩
  show true = true ↔ 1 % 2 = 1
  simp

/-- **Some algorithm fails on an admitted instance**: the agent that never terminates. -/
theorem sanity_not_solves :
    ∃ (alg : (assembleW {} .decide).Algo) (w : (assembleW {} .decide).World),
      (assembleW {} .decide).admits alg w ∧ ¬ (assembleW {} .decide).Solves alg w := by
  refine ⟨fun _ => ⟨0, 0, fun _ _ _ _ => (0, 0, .move 0)⟩, ⟨parity, oneNode, oneStart⟩,
    oneNode_ok _, ?_⟩
  rintro ⟨-, -, t, b, ht, -⟩
  have hnone : ∀ t, (wrun ⟨0, 0, fun _ _ _ _ => (0, 0, .move 0)⟩ oneNode oneStart t).out = none := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show (wstep _ oneNode _).out = none
      unfold wstep
      rw [ih]
      simp [actState, oneNode]
  have h2 : (runOf (fun _ => ⟨0, 0, fun _ _ _ _ => (0, 0, .move 0)⟩)
      ⟨parity, oneNode, oneStart⟩ t).out = none := hnone t
  rw [h2] at ht
  exact absurd ht (by simp)

end MobilityMatters.Assemble.DecidingAgentsWhiteboard
