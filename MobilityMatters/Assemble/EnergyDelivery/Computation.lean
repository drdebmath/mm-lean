module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.ProdSigma
public import MobilityMatters.Assemble.EnergyDelivery
public import MobilityMatters.Formalization.Complexity
public import MobilityMatters.Survey.EnergyDelivery.Models.General
public import MobilityMatters.Survey.EnergyDelivery.Models.Uniform
public import MobilityMatters.Survey.EnergyDelivery.Models.PlanarUniform
public import MobilityMatters.Survey.EnergyDelivery.Models.Path
public import MobilityMatters.Survey.EnergyDelivery.Models.PathUniform

@[expose] public section

/-!
# Energy delivery: encoded instances, decision problems and polynomial-time planners

Hub task #50 (contract v2, approved by the coordinator's ruling of 8 Dec 2026). The model of the
family `energy-delivery` (`Assemble/EnergyDelivery.lean`, unchanged) has real-valued instances and
an arbitrary planner function, so it cannot state "NP-hard" or "a polynomial-time planner". This
leaf adds, on top of the complexity framework `Formalization/Complexity.lean` (#1178):

* **Encoded instances** `EDInst N`: the graph as a list of weighted edges, the agents' start
  nodes and budgets, the source and the target, with numbers in `N`; `EIntInstance` (`N = ℕ`)
  for the hardness rows and `EQInstance` (`N = ℕ × ℕ`, the pair `(p, q)` read as `p / q`) for
  the planner rows (coordinator ruling (c): rational weights and budgets for the upper bounds).
  `EDInst.toInst` reads one as an `EInstance`: the graph `fromEdgeSet` of the listed pairs (loops
  dropped), the weight of an edge the value of its first listed copy (`0` off the edges).
* **Encodings** (`encWith`): a header `[n, k, src, tgt, |edges|]`, then the edges, the start
  nodes and the budgets. `encUnary` writes every number as one list entry, so its size
  (`sz`, unary) is the unary size of the instance: hardness under it is **strong** hardness.
  `encBinary` writes every weight and budget as its binary digits preceded by their count, so
  its size is polynomial in the bit length: hardness under it is (weak) NP-hardness. `encQ`
  writes both halves of a rational in binary. All three are injective (`encUnary_injective`,
  `encBinary_injective`, `encQ_injective`), so no encoding slip makes a statement vacuous.
* **Decision problems** `deliveryU`, `deliveryB`: is there a schedule feasible within the
  budgets (`Feasible _ 1`)?
* **Planners** (`PlannerOn`, `PolyPlannerOn`): a function from encoded instances to an optional
  raw schedule (`RSchedule`, node and agent indices as numbers, inner positions rational), with
  the semantics of `ESolves` on the class `C`: `none` only when no schedule is feasible within
  the budgets, and every returned schedule reads (`toScheduleQ`) as a schedule feasible within
  `γ` times the budgets. `PolyPlannerOn` adds that the planner is a `PolyTimeFun` from `encQ` to
  `encOpt encRSchedule`.
* **The rows' instance classes** (`classGeneralHard`, `classUniformHard`,
  `classPlanarUniformHard`, `classPathHard`, `classGeneralQ`, `classPathUniformQ`), each over
  the axes `axes_<variant>` of the variant's generated model, with a witness instance in each
  (`classGeneralHard_nonempty`, ...).

The statements of the 7 survey entries are emitted by `scripts/formalize.py` into the claims
files of the variants; they take no `Model` (no `_at_model` binding exists), so they are STATED
ONLY.

## Limits

* The cost model is the `Code` step count of #1178; its polynomial equivalence with Turing
  machine time is NOT FORMALISED.
* Planners take rationally encoded instances only (real data cannot be input).
* Mathlib has no NP-hard problem (no Cook–Levin), so no hardness row can be proved yet;
  the source problems (3-PARTITION, planar 3SAT, weighted 4-PARTITION) are deferred
  (ruling (e)).

## Table: source → Lean name → status

| item | Lean name | status |
|---|---|---|
| encoded instances and their reading | `EDInst`, `EDInst.toInst`, `toInstance`, `toInstanceQ` | DEFINED |
| unary, binary and rational encodings | `encUnary`, `encBinary`, `encQ` | DEFINED |
| the encodings are injective | `encUnary_injective`, `encBinary_injective`, `encQ_injective` | PROVED |
| delivery as a decision problem | `deliveryU`, `deliveryB` | DEFINED |
| (polynomial-time) planner within factor `γ` on a class | `PlannerOn`, `PolyPlannerOn` | DEFINED |
| every row's class has an instance | `classGeneralHard_nonempty`, `classUniformHard_nonempty`, `classPlanarUniformHard_nonempty`, `classPathHard_nonempty`, `classGeneralQ_nonempty`, `classPathUniformQ_nonempty` | PROVED |
| no planner below factor 1 on paths with equal budgets | `not_plannerOn_pathUniform` | PROVED |
| the axes give the survey's assumptions | `axes_general_assumptions`, ..., `axes_path_uniform_assumptions` | PROVED |
-/

namespace MobilityMatters.Assemble.EnergyDelivery.Computation

open MobilityMatters.Assemble.EnergyDelivery
open MobilityMatters.Formalization.Complexity
open MobilityMatters.Survey.EnergyDelivery.Models

/-! ## The axes of the variants give the survey's assumptions -/

/-- The axes of `general` give the assumptions `assumptions_general` of its claims file. -/
theorem axes_general_assumptions :
    axesToAssumptions axes_general = [("direction", "undirected"), ("dynamics", "static")] :=
  rfl

/-- The axes of `uniform` give the assumptions `assumptions_uniform` of its claims file. -/
theorem axes_uniform_assumptions :
    axesToAssumptions axes_uniform =
      [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static")] :=
  rfl

/-- The axes of `planar_uniform` give the assumptions `assumptions_planar_uniform`. -/
theorem axes_planar_uniform_assumptions :
    axesToAssumptions axes_planar_uniform =
      [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
        ("graph", "planar")] :=
  rfl

/-- The axes of `path` give the assumptions `assumptions_path`. -/
theorem axes_path_assumptions :
    axesToAssumptions axes_path =
      [("direction", "undirected"), ("dynamics", "static"), ("graph", "path")] :=
  rfl

/-- The axes of `path_uniform` give the assumptions `assumptions_path_uniform`. -/
theorem axes_path_uniform_assumptions :
    axesToAssumptions axes_path_uniform =
      [("budgets", "uniform"), ("direction", "undirected"), ("dynamics", "static"),
        ("graph", "path")] :=
  rfl

/-! ## Encoded instances -/

/-- An **encoded instance** with numbers in `N`: `n` nodes, the weighted edges as a list, `k`
agents with their start nodes and budgets, the source and the target. -/
structure EDInst (N : Type) where
  n : ℕ
  edges : List (Fin n × Fin n × N)
  k : ℕ
  start : Fin k → Fin n
  budget : Fin k → N
  src : Fin n
  tgt : Fin n

/-- Instances with natural weights and budgets (the hardness rows). -/
abbrev EIntInstance := EDInst ℕ

/-- Instances with rational weights and budgets, `(p, q)` read as `p / q` (the planner rows). -/
abbrev EQInstance := EDInst (ℕ × ℕ)

/-- The edges of an encoded instance, as unordered pairs. -/
def EDInst.edgeSet {N : Type} (w : EDInst N) : Set (Sym2 (Fin w.n)) :=
  {e | ∃ t ∈ w.edges, s(t.1, t.2.1) = e}

/-- The **instance** an encoded instance stands for, given the value of a number: the graph of
the listed pairs (loops dropped), the weight of an edge the value of its first listed copy
(`0` off the edges), the budgets their values. -/
noncomputable def EDInst.toInst {N : Type} (val : N → ℝ) (w : EDInst N) : EInstance where
  n := w.n
  G := SimpleGraph.fromEdgeSet w.edgeSet
  wt e := ((w.edges.find? fun t => decide (s(t.1, t.2.1) = e)).map fun t => val t.2.2).getD 0
  k := w.k
  start := w.start
  budget i := val (w.budget i)
  src := w.src
  tgt := w.tgt

/-- The value of a natural number. -/
noncomputable def natVal (m : ℕ) : ℝ := m

/-- The value of a rational `(p, q)`: `p / q`. -/
noncomputable def ratVal (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) / (p.2 : ℝ)

/-- The instance of an encoded instance with natural numbers. -/
noncomputable def toInstance (w : EIntInstance) : EInstance := w.toInst natVal

/-- The instance of an encoded instance with rational numbers. -/
noncomputable def toInstanceQ (w : EQInstance) : EInstance := w.toInst ratVal

/-- **Unweighted**: every listed edge has weight `1`. -/
def Unweighted (w : EIntInstance) : Prop := ∀ t ∈ w.edges, t.2.2 = 1

/-- **Equal budgets**. -/
def EqualBudgets {N : Type} (w : EDInst N) : Prop := ∀ i j, w.budget i = w.budget j

/-! ## Encodings -/

/-- A **self-delimiting** code: a code word followed by anything determines the word and the
rest. -/
def PrefixInj {α : Type*} (e : α → List ℕ) : Prop :=
  ∀ a b (r r' : List ℕ), e a ++ r = e b ++ r' → a = b ∧ r = r'

/-- A number as one entry (charged in unary by `sz`). -/
def unaryNum (m : ℕ) : List ℕ := [m]

/-- A number as its binary digits, preceded by their count (size linear in the bit length). -/
def binNum (m : ℕ) : List ℕ := (Nat.digits 2 m).length :: Nat.digits 2 m

/-- A rational `(p, q)` as `p` and `q` in binary. -/
def ratNum (p : ℕ × ℕ) : List ℕ := binNum p.1 ++ binNum p.2

/-- The encoding of an instance, given the code of a number: the header
`[n, k, src, tgt, |edges|]`, each edge as `u, v` and the code of its weight, the start nodes,
and the codes of the budgets. -/
def encWith {N : Type} (num : N → List ℕ) (w : EDInst N) : List ℕ :=
  [w.n, w.k, (w.src : ℕ), (w.tgt : ℕ), w.edges.length] ++
    (w.edges.flatMap fun t => (t.1 : ℕ) :: (t.2.1 : ℕ) :: num t.2.2) ++
    (List.ofFn fun i => (w.start i : ℕ)) ++
    (List.ofFn w.budget).flatMap num

/-- The **unary** encoding (sizes in unary: strong hardness). -/
def encUnary : EIntInstance → List ℕ := encWith unaryNum

/-- The **binary** encoding (weights and budgets in binary: weak hardness). -/
def encBinary : EIntInstance → List ℕ := encWith binNum

/-- The encoding of a rational instance (numerators and denominators in binary). -/
def encQ : EQInstance → List ℕ := encWith ratNum

theorem prefixInj_unary : PrefixInj unaryNum := by
  intro a b r r' h
  simpa [unaryNum] using h

theorem prefixInj_bin : PrefixInj binNum := by
  intro a b r r' h
  simp only [binNum, List.cons_append, List.cons.injEq] at h
  obtain ⟨hl, h⟩ := h
  obtain ⟨hd, hr⟩ := List.append_inj h hl
  refine ⟨?_, hr⟩
  rw [← Nat.ofDigits_digits 2 a, ← Nat.ofDigits_digits 2 b, hd]

theorem PrefixInj.pair {α β : Type*} {e : α → List ℕ} {f : β → List ℕ} (he : PrefixInj e)
    (hf : PrefixInj f) : PrefixInj (fun p : α × β => e p.1 ++ f p.2) := by
  intro a b r r' h
  simp only [List.append_assoc] at h
  obtain ⟨h1, h⟩ := he _ _ _ _ h
  obtain ⟨h2, h⟩ := hf _ _ _ _ h
  exact ⟨Prod.ext h1 h2, h⟩

theorem prefixInj_rat : PrefixInj ratNum := prefixInj_bin.pair prefixInj_bin

theorem PrefixInj.flatMap {α : Type*} {e : α → List ℕ} (he : PrefixInj e) :
    ∀ (l l' : List α) (r r' : List ℕ), l.length = l'.length →
      l.flatMap e ++ r = l'.flatMap e ++ r' → l = l' ∧ r = r'
  | [], [], r, r', _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: l, b :: l', r, r', hl, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := he a b _ _ h
    obtain ⟨rfl, rfl⟩ := PrefixInj.flatMap he l l' r r' (by simpa using hl) h2
    exact ⟨rfl, rfl⟩

theorem prefixInj_edge {n : ℕ} {N : Type} {num : N → List ℕ} (h : PrefixInj num) :
    PrefixInj (fun t : Fin n × Fin n × N => (t.1 : ℕ) :: (t.2.1 : ℕ) :: num t.2.2) := by
  rintro ⟨u, v, c⟩ ⟨u', v', c'⟩ r r' he
  simp only [List.cons_append, List.cons.injEq] at he
  obtain ⟨hu, hv, he⟩ := he
  obtain ⟨rfl, rfl⟩ := h _ _ _ _ he
  obtain rfl := Fin.ext hu
  obtain rfl := Fin.ext hv
  exact ⟨rfl, rfl⟩

/-- An encoding built from a self-delimiting number code is injective. -/
theorem encWith_injective {N : Type} {num : N → List ℕ} (h : PrefixInj num) :
    Function.Injective (encWith num) := by
  rintro ⟨n, E, k, s, b, x, y⟩ ⟨n', E', k', s', b', x', y'⟩ he
  simp only [encWith, List.append_assoc, List.cons_append, List.nil_append,
    List.cons.injEq] at he
  obtain ⟨rfl, rfl, hx, hy, hl, he1⟩ := he
  obtain ⟨rfl, he2⟩ := (prefixInj_edge h).flatMap E E' _ _ hl he1
  obtain ⟨hs, he3⟩ := List.append_inj he2 (by simp)
  obtain ⟨hb, -⟩ := h.flatMap (List.ofFn b) (List.ofFn b') [] [] (by simp) (by simpa using he3)
  obtain rfl := List.ofFn_injective hb
  obtain rfl : s = s' := funext fun i => Fin.ext (by simpa using congrFun (List.ofFn_injective hs) i)
  obtain rfl := Fin.ext hx
  obtain rfl := Fin.ext hy
  rfl

theorem encUnary_injective : Function.Injective encUnary := encWith_injective prefixInj_unary

theorem encBinary_injective : Function.Injective encBinary := encWith_injective prefixInj_bin

theorem encQ_injective : Function.Injective encQ := encWith_injective prefixInj_rat

/-! ## Delivery as a decision problem -/

/-- **Delivery, unary encoding**: is there a schedule feasible within the budgets? -/
noncomputable def deliveryU : DecisionProblem where
  Inst := EIntInstance
  enc := encUnary
  Yes w := ∃ S, Feasible (toInstance w) 1 S

/-- **Delivery, binary encoding** (the same question). -/
noncomputable def deliveryB : DecisionProblem where
  Inst := EIntInstance
  enc := encBinary
  Yes w := ∃ S, Feasible (toInstance w) 1 S

/-! ## Planners -/

/-- A **raw point**: a node, or the point at the rational distance `t` from `u` inside the
edge `u – v` (indices as numbers). -/
inductive RPt where
  | node (v : ℕ)
  | inner (u v : ℕ) (t : ℕ × ℕ)

/-- A **raw leg**: the agent's index, the pick-up and the drop point. -/
structure RLeg where
  agent : ℕ
  pick : RPt
  drop : RPt

/-- A **raw schedule**, the output of a planner. -/
abbrev RSchedule := List RLeg

/-- The point of the graph a raw point names (`none` if an index is out of range). -/
noncomputable def RPt.toPt (n : ℕ) : RPt → Option (Pt n)
  | .node v => if h : v < n then some (.node ⟨v, h⟩) else none
  | .inner u v t =>
      if h : u < n ∧ v < n then some (.inner ⟨u, h.1⟩ ⟨v, h.2⟩ (ratVal t)) else none

/-- The leg a raw leg names. -/
noncomputable def RLeg.toLeg (n k : ℕ) (l : RLeg) : Option (Leg n k) :=
  if h : l.agent < k then
    (l.pick.toPt n).bind fun p => (l.drop.toPt n).map fun d => ⟨⟨l.agent, h⟩, p, d⟩
  else none

/-- The schedule a raw schedule names, on the instance `w`. -/
noncomputable def toScheduleQ (w : EQInstance) (S : RSchedule) : Option (Schedule w.n w.k) :=
  S.mapM (RLeg.toLeg w.n w.k)

/-- The encoding of a raw point. -/
def encRPt : RPt → List ℕ
  | .node v => [0, v]
  | .inner u v t => [1, u, v] ++ ratNum t

/-- The encoding of a raw schedule: the number of legs, then agent, pick-up, drop per leg. -/
def encRSchedule (S : RSchedule) : List ℕ :=
  S.length :: S.flatMap fun l => l.agent :: (encRPt l.pick ++ encRPt l.drop)

/-- The encoding of an optional answer. -/
def encOpt {β : Type*} (e : β → List ℕ) : Option β → List ℕ
  | none => [0]
  | some x => 1 :: e x

/-- The planner `f` **solves within the factor `γ`** every instance of the class `C` (the
semantics of `ESolves`): it answers `none` only when no schedule is feasible within the
budgets, and every raw schedule it returns names a schedule feasible within `γ` times the
budgets. -/
def PlannerSound (C : EQInstance → Prop) (γ : ℝ) (f : EQInstance → Option RSchedule) : Prop :=
  ∀ w, C w → (f w = none → ¬ ∃ S, Feasible (toInstanceQ w) 1 S) ∧
    ∀ S, f w = some S → ∃ S', toScheduleQ w S = some S' ∧ Feasible (toInstanceQ w) γ S'

/-- Some planner (any function) solves the class `C` within the factor `γ`. -/
def PlannerOn (C : EQInstance → Prop) (γ : ℝ) : Prop :=
  ∃ f, PlannerSound C γ f

/-- A **polynomial-time** planner solves the class `C` within the factor `γ`. -/
def PolyPlannerOn (C : EQInstance → Prop) (γ : ℝ) : Prop :=
  ∃ f, PolyTimeFun encQ (encOpt encRSchedule) f ∧ PlannerSound C γ f

theorem PolyPlannerOn.plannerOn {C : EQInstance → Prop} {γ : ℝ} (h : PolyPlannerOn C γ) :
    PlannerOn C γ :=
  let ⟨f, _, hf⟩ := h
  ⟨f, hf⟩

/-! ## The instance classes of the rows -/

/-- `general`, hardness: well formed, unweighted, equal budgets (Chalopin2013Data Thm 1). -/
def classGeneralHard (w : EIntInstance) : Prop :=
  InstanceOk axes_general (toInstance w) ∧ Unweighted w ∧ EqualBudgets w

/-- `uniform`, hardness: well formed (equal budgets by the axes), unweighted. -/
def classUniformHard (w : EIntInstance) : Prop :=
  InstanceOk axes_uniform (toInstance w) ∧ Unweighted w

/-- `planar_uniform`, hardness: well formed (planar, equal budgets by the axes). -/
def classPlanarUniformHard (w : EIntInstance) : Prop :=
  InstanceOk axes_planar_uniform (toInstance w)

/-- `path`, hardness: well formed (a path, by the axes). -/
def classPathHard (w : EIntInstance) : Prop :=
  InstanceOk axes_path (toInstance w)

/-- `general`, planners: well-formed rational instances. -/
def classGeneralQ (w : EQInstance) : Prop :=
  InstanceOk axes_general (toInstanceQ w)

/-- `path_uniform`, planners: well-formed rational instances (a path, equal budgets). -/
def classPathUniformQ (w : EQInstance) : Prop :=
  InstanceOk axes_path_uniform (toInstanceQ w)

/-! ## A witness instance: one edge of weight `c`, one agent at the source -/

/-- Two nodes `0 – 1`, one edge of weight `c`, one agent at `0` with budget `c`, the message
from `0` to `1`. -/
def wit {N : Type} (c : N) : EDInst N where
  n := 2
  edges := [(0, 1, c)]
  k := 1
  start _ := 0
  budget _ := c
  src := 0
  tgt := 1

theorem wit_adj {N : Type} (val : N → ℝ) (c : N) (u v : Fin 2) :
    ((wit c).toInst val).G.Adj u v ↔ u ≠ v := by
  simp only [EDInst.toInst, SimpleGraph.fromEdgeSet_adj, EDInst.edgeSet, wit,
    Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left]
  fin_cases u <;> fin_cases v <;> simp

theorem wit_wt {N : Type} (val : N → ℝ) (c : N) (u v : Fin 2) (h : u ≠ v) :
    ((wit c).toInst val).wt s(u, v) = val c := by
  fin_cases u <;> fin_cases v <;> simp_all [EDInst.toInst, wit, List.find?]

theorem wit_ok {N : Type} (val : N → ℝ) (c : N) (hc : 0 < val c) (ax : EDAxes) :
    InstanceOk ax ((wit c).toInst val) := by
  have hr : ∀ u v : Fin 2, ((wit c).toInst val).G.Reachable u v := by
    intro u v
    by_cases h : u = v
    · subst h; rfl
    · exact ((wit_adj val c u v).2 h).reachable
  refine ⟨@SimpleGraph.Connected.mk _ _ hr ⟨(0 : Fin 2)⟩, ?_, fun _ => hc, le_refl 1,
    fun _ _ _ => rfl, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      rw [wit_wt val c u v ((wit_adj val c u v).1 he)]
      exact hc
  · rcases ax with ⟨_, _, _, g⟩
    cases g with
    | arbitrary => trivial
    | planar =>
      show IsPlanar _
      refine ⟨fun v => (((v : ℕ) : ℝ), 0), ?_, ?_⟩
      · intro a b h
        fin_cases a <;> fin_cases b <;> simp_all
      · intro u v x y huv hxy hne
        have h1 := (wit_adj val c u v).1 huv
        have h2 := (wit_adj val c x y).1 hxy
        exfalso
        fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
    | path =>
      show IsPath _
      refine ⟨Equiv.refl _, fun u v => ?_⟩
      refine (wit_adj val c u v).trans ?_
      have hn : ((wit c).toInst val).n = 2 := rfl
      have := u.isLt
      have := v.isLt
      simp only [Equiv.refl_apply]
      omega

theorem natVal_one : natVal 1 = 1 := by simp [natVal]

theorem ratVal_one : ratVal (1, 1) = 1 := by simp [ratVal]

theorem wit_unweighted : Unweighted (wit 1) := by
  intro t ht
  cases ht with
  | head => rfl
  | tail _ h => cases h

theorem classGeneralHard_nonempty : ∃ w, classGeneralHard w :=
  ⟨wit 1, wit_ok natVal 1 (by rw [natVal_one]; norm_num) _, wit_unweighted, fun _ _ => rfl⟩

theorem classUniformHard_nonempty : ∃ w, classUniformHard w :=
  ⟨wit 1, wit_ok natVal 1 (by rw [natVal_one]; norm_num) _, wit_unweighted⟩

theorem classPlanarUniformHard_nonempty : ∃ w, classPlanarUniformHard w :=
  ⟨wit 1, wit_ok natVal 1 (by rw [natVal_one]; norm_num) _⟩

theorem classPathHard_nonempty : ∃ w, classPathHard w :=
  ⟨wit 1, wit_ok natVal 1 (by rw [natVal_one]; norm_num) _⟩

theorem classGeneralQ_nonempty : ∃ w, classGeneralQ w :=
  ⟨wit (1, 1), wit_ok ratVal (1, 1) (by rw [ratVal_one]; norm_num) _⟩

theorem classPathUniformQ_nonempty : ∃ w, classPathUniformQ w :=
  ⟨wit (1, 1), wit_ok ratVal (1, 1) (by rw [ratVal_one]; norm_num) _⟩

/-! ## No planner below factor `1` on paths with equal budgets

On the witness the message must travel from node `0` to node `1`, at distance `1`, and the only
agent has budget `1`. The position `pos` of a point along the edge never grows faster than the
distance travelled, so every schedule makes the agent travel at least `1`. -/

/-- The position of a point along the edge `0 – 1` (used on the witness only). -/
noncomputable def pos {n : ℕ} : Pt n → ℝ
  | .node v => ((v : ℕ) : ℝ)
  | .inner u _ t => if (u : ℕ) = 0 then t else 1 - t

theorem minList_ge_aux {c : ℝ} : ∀ (l : List ℝ) (a : ℝ), c ≤ a → (∀ x ∈ l, c ≤ x) →
    c ≤ l.foldl min a
  | [], _, ha, _ => ha
  | b :: l, a, ha, h => by
    simp only [List.foldl_cons]
    exact minList_ge_aux l _ (le_min ha (h b (by simp))) (fun x hx => h x (by simp [hx]))

theorem minList_ge {c : ℝ} {l : List ℝ} (hl : l ≠ []) (h : ∀ x ∈ l, c ≤ x) : c ≤ minList l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l => exact minList_ge_aux l a (h a (by simp)) (fun x hx => h x (by simp [hx]))

theorem fin2_cases {n : ℕ} (hn : n = 2) (u v : Fin n) (h : u ≠ v) :
    ((u : ℕ) = 0 ∧ (v : ℕ) = 1) ∨ ((u : ℕ) = 1 ∧ (v : ℕ) = 0) := by
  have hu := u.isLt
  have hv := v.isLt
  have : (u : ℕ) ≠ v := fun e => h (Fin.ext e)
  omega

section witness

variable {N : Type} (val : N → ℝ) (c : N)

theorem wit_n : ((wit c).toInst val).n = 2 := rfl

theorem wit_adj' (u v : Fin ((wit c).toInst val).n) :
    ((wit c).toInst val).G.Adj u v ↔ u ≠ v :=
  wit_adj val c u v

theorem wit_wt' (u v : Fin ((wit c).toInst val).n) (h : u ≠ v) :
    ((wit c).toInst val).wt s(u, v) = val c :=
  wit_wt val c u v h

theorem wit_walk (hc : val c = 1) {u v : Fin ((wit c).toInst val).n}
    (p : ((wit c).toInst val).G.Walk u v) :
    0 ≤ (p.edges.map ((wit c).toInst val).wt).sum ∧
      (u ≠ v → 1 ≤ (p.edges.map ((wit c).toInst val).wt).sum) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      wit_wt' val c _ _ ((wit_adj' val c _ _).1 h), hc]
    exact ⟨by linarith [ih.1], fun _ => by linarith [ih.1]⟩

theorem wit_ndist (hc : val c = 1) (a b : Fin ((wit c).toInst val).n) :
    ((b : ℕ) : ℝ) - ((a : ℕ) : ℝ) ≤ ndist ((wit c).toInst val) a b := by
  have : Nonempty (((wit c).toInst val).G.Walk a b) :=
    (wit_ok val c (by rw [hc]; norm_num) axes_general).1.preconnected a b
  apply le_ciInf
  intro p
  obtain ⟨h0, h1⟩ := wit_walk val c hc p
  by_cases hab : a = b
  · subst hab; simpa using h0
  · have := h1 hab
    have hb' : (b : ℕ) < 2 := b.isLt
    have hb : ((b : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hb'
    have ha : (0 : ℝ) ≤ ((a : ℕ) : ℝ) := by positivity
    linarith

theorem wit_ndist_le (hc : val c = 1) {a b : Fin ((wit c).toInst val).n}
    (p : ((wit c).toInst val).G.Walk a b) :
    ndist ((wit c).toInst val) a b ≤ (p.edges.map ((wit c).toInst val).wt).sum :=
  ciInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact (wit_walk val c hc q).1⟩ p

theorem wit_ends (hc : val c = 1) (x : Pt ((wit c).toInst val).n)
    (hx : x.Valid ((wit c).toInst val)) :
    ∀ ad ∈ ends ((wit c).toInst val) x, |pos x - ((ad.1 : ℕ) : ℝ)| ≤ ad.2 := by
  cases x with
  | node v => simp [ends, pos]
  | inner u v t =>
    obtain ⟨hadj, ht0, ht1⟩ := hx
    have huv := (wit_adj' val c u v).1 hadj
    rw [wit_wt' val c u v huv, hc] at ht1
    intro ad had
    simp only [ends, List.mem_cons, List.mem_nil_iff, or_false] at had
    rw [wit_wt' val c u v huv, hc] at had
    rcases fin2_cases (wit_n val c) u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases had with rfl | rfl <;> simp [pos, hu, hv, abs_le] <;>
      linarith

theorem wit_pdist (hc : val c = 1) (x y : Pt ((wit c).toInst val).n)
    (hx : x.Valid ((wit c).toInst val)) (hy : y.Valid ((wit c).toInst val)) :
    pos y - pos x ≤ pdist ((wit c).toInst val) x y := by
  unfold pdist
  apply minList_ge
  · have ex : ∀ z : Pt ((wit c).toInst val).n, ∃ e, e ∈ ends ((wit c).toInst val) z := by
      intro z; cases z <;> exact ⟨_, List.mem_cons_self⟩
    obtain ⟨e1, h1⟩ := ex x
    obtain ⟨e2, h2⟩ := ex y
    exact List.ne_nil_of_mem (List.mem_append_left _
      (List.mem_map_of_mem (f := fun ab : (Fin _ × ℝ) × (Fin _ × ℝ) =>
        ab.1.2 + ndist ((wit c).toInst val) ab.1.1 ab.2.1 + ab.2.2)
        (List.mem_product.2 ⟨h1, h2⟩)))
  · intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · obtain ⟨⟨⟨a, da⟩, ⟨b, db⟩⟩, hab, rfl⟩ := List.mem_map.1 hz
      have hab' := List.mem_product.1 hab
      have h1 := wit_ends val c hc x hx _ hab'.1
      have h2 := wit_ends val c hc y hy _ hab'.2
      have h3 := wit_ndist val c hc a b
      simp only at h1 h2 ⊢
      rw [abs_le] at h1 h2
      linarith [h1.1, h1.2, h2.1, h2.2]
    · cases x with
      | node _ => cases y <;> simp at hz
      | inner u v t =>
        cases y with
        | node _ => simp at hz
        | inner u' v' t' =>
          obtain ⟨hadj, -, -⟩ := hx
          have huv := (wit_adj' val c u v).1 hadj
          simp only at hz
          by_cases h1 : u = u' ∧ v = v'
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h1), List.mem_singleton] at hz
            subst hz
            obtain ⟨rfl, rfl⟩ := h1
            by_cases hu : (u : ℕ) = 0
            · simp only [pos, hu, ↓reduceIte]
              exact le_abs.2 (Or.inr (by linarith))
            · simp only [pos, hu, ↓reduceIte]
              exact le_abs.2 (Or.inl (by linarith))
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)] at hz
            by_cases h2 : u = v' ∧ v = u'
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), List.mem_singleton] at hz
              subst hz
              obtain ⟨rfl, rfl⟩ := h2
              rw [wit_wt' val c u v huv, hc]
              rcases fin2_cases (wit_n val c) u v huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · simp only [pos, hu, hv, one_ne_zero, ↓reduceIte]
                exact le_abs.2 (Or.inr (by linarith))
              · simp only [pos, hu, hv, one_ne_zero, ↓reduceIte]
                exact le_abs.2 (Or.inl (by linarith))
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hz
              simp at hz

theorem wit_chain (hc : val c = 1)
    (S : Schedule ((wit c).toInst val).n ((wit c).toInst val).k) :
    ∀ p : Pt ((wit c).toInst val).n, p.Valid ((wit c).toInst val) →
      ChainFrom ((wit c).toInst val) p S →
      (∀ l ∈ S, l.pick.Valid ((wit c).toInst val) ∧ l.drop.Valid ((wit c).toInst val)) →
      1 - pos p ≤ routeLen ((wit c).toInst val) (p :: S.flatMap fun l => [l.pick, l.drop]) := by
  induction S with
  | nil =>
    intro p _ hch _
    simp only [ChainFrom] at hch
    subst hch
    simp [routeLen, pos, wit, EDInst.toInst]
  | cons l S ih =>
    intro p hp hch hv
    obtain ⟨hpick, hch⟩ := hch
    have hl := hv l (by simp)
    have key := ih l.drop hl.2 hch (fun l' h' => hv l' (by simp [h']))
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, routeLen]
    have h1 := wit_pdist val c hc p l.pick hp hl.1
    have h2 := wit_pdist val c hc l.pick l.drop hl.1 hl.2
    rw [hpick] at h1 h2 ⊢
    have : pos p - pos p = 0 := sub_self _
    linarith

theorem wit_feasible (hc : val c = 1) : ∃ S, Feasible ((wit c).toInst val) 1 S := by
  let n0 : Fin ((wit c).toInst val).n := ⟨0, by show 0 < 2; omega⟩
  let n1 : Fin ((wit c).toInst val).n := ⟨1, by show 1 < 2; omega⟩
  let a0 : Fin ((wit c).toInst val).k := ⟨0, by show 0 < 1; omega⟩
  have h01 : n0 ≠ n1 := by simp [n0, n1, Fin.ext_iff]
  let S0 : Schedule ((wit c).toInst val).n ((wit c).toInst val).k := [⟨a0, .node n0, .node n1⟩]
  refine ⟨S0, ⟨rfl, rfl⟩, fun l hl => ?_, fun i => ?_⟩
  · simp only [S0, List.mem_singleton] at hl
    subst hl
    exact ⟨trivial, trivial⟩
  · have e0 := wit_ndist_le val c hc (SimpleGraph.Walk.nil : ((wit c).toInst val).G.Walk n0 n0)
    have e1 := wit_ndist_le val c hc
      (SimpleGraph.Walk.cons ((wit_adj' val c n0 n1).2 h01) SimpleGraph.Walk.nil)
    simp only [SimpleGraph.Walk.edges_nil, SimpleGraph.Walk.edges_cons, List.map_nil,
      List.map_cons, List.sum_nil, List.sum_cons, add_zero] at e0 e1
    rw [wit_wt' val c n0 n1 h01, hc] at e1
    have hi : i = a0 := Fin.ext (by have := i.isLt; change _ < 1 at this; show _ = 0; omega)
    subst hi
    have hit : itinerary ((wit c).toInst val) S0 a0 = [.node n0, .node n0, .node n1] := rfl
    have hpd : ∀ a b : Fin ((wit c).toInst val).n,
        pdist ((wit c).toInst val) (.node a) (.node b) = 0 + ndist ((wit c).toInst val) a b + 0 :=
      fun _ _ => rfl
    rw [hit]
    simp only [routeLen, hpd, zero_add, add_zero]
    have hb : ((wit c).toInst val).budget a0 = 1 := hc
    rw [hb]
    linarith

theorem wit_no_short (hc : val c = 1) {γ : ℝ} (hγ : γ < 1)
    (S : Schedule ((wit c).toInst val).n ((wit c).toInst val).k) :
    ¬ Feasible ((wit c).toInst val) γ S := by
  rintro ⟨hch, hv, hlen⟩
  let n0 : Fin ((wit c).toInst val).n := ⟨0, by show 0 < 2; omega⟩
  let a0 : Fin ((wit c).toInst val).k := ⟨0, by show 0 < 1; omega⟩
  have h := hlen a0
  have hfilt : S.filter (fun l => decide (l.agent = a0)) = S := by
    refine List.filter_eq_self.2 (fun l _ => ?_)
    simp only [decide_eq_true_eq]
    exact Fin.ext (by have := l.agent.isLt; change _ < 1 at this; show _ = 0; omega)
  have hit : itinerary ((wit c).toInst val) S a0 =
      Pt.node n0 :: S.flatMap fun l => [l.pick, l.drop] := by
    simp only [itinerary, hfilt]
    rfl
  have key := wit_chain val c hc S (.node n0) trivial hch hv
  rw [hit] at h
  have hb : ((wit c).toInst val).budget a0 = 1 := hc
  have hp0 : pos (Pt.node n0) = 0 := by simp [pos, n0]
  rw [hb] at h
  rw [hp0] at key
  linarith

end witness

/-- **No planner below factor `1`** on paths with equal budgets: on the witness (one agent at
`v_s`, `v_t` at distance `B = 1`) a schedule exists within the budgets, and none within `γ < 1`
times them, so no planner (whatever its running time) solves the class within `γ < 1`. -/
theorem not_plannerOn_pathUniform {γ : ℝ} (hγ : γ < 1) : ¬ PlannerOn classPathUniformQ γ := by
  rintro ⟨f, hf⟩
  have hc := ratVal_one
  obtain ⟨hnone, hsome⟩ := hf (wit (1, 1)) (wit_ok ratVal (1, 1) (by rw [hc]; norm_num) _)
  cases hfw : f (wit (1, 1)) with
  | none => exact hnone hfw (wit_feasible ratVal (1, 1) hc)
  | some S =>
    obtain ⟨S', -, hS'⟩ := hsome S hfw
    exact wit_no_short ratVal (1, 1) hc hγ S' hS'

end MobilityMatters.Assemble.EnergyDelivery.Computation
