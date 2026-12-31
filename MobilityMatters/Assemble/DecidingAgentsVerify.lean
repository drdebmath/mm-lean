module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Assemble.DecidingAgents

@[expose] public section

/-!
# Verification by mobile agents: certificates and the classes `MAV` / `co-MAV`

ADDITIVE MODULE (task #67, step 2a, 16 Nov 2026), for the variant `verification` of the family
`deciding-agents`. It extends `Assemble/DecidingAgents.lean` without changing it: the axis value
`certificate = given` lives only here (the inductive `Certificate` keeps its single constructor
`none`), and the engine (`Program`, `run`, `Know`, `AState`) is reused unchanged.

Source: [Bampas2018Mobile] (Bampas & Ilcinkas, "On Mobile Agent Verifiable Problems"), HAL
version, printed pages.
* p.6: graphs are simple, undirected and connected; strings and natural numbers are identified
  through the quasi-lexicographic order (`natBits`).
* pp.7-8: a protocol is a deterministic machine run by every agent; `M ↦ yes` means every agent
  accepts, `M ↦ n̂o` means every agent halts and some agent rejects.
* p.9, Definition 5 (`MAV`): `Π ∈ MAV` iff some protocol `M` satisfies, for every instance
  `(G, s, x)`: if `(G, s, x) ∈ Π` then `∃ y ∀ id, M(id, G, s, ⟨x, y⟩) ↦ yes`; if `(G, s, x) ∉ Π`
  then `∀ y ∀ id, M(id, G, s, ⟨x, y⟩) ↦ n̂o`. The certificate `y` is chosen before the
  identifiers. `co-X = {Π̄ : Π ∈ X}`.
* p.10, Table 2: `teamsize = {(G, s, x) : ∀ i, x_i = |s|}` and `allempty = {(G, s, x) : ∀ i,
  x_i = ε}`.

## What is defined

* `pairBits x y`: the pairing `⟨x, y⟩` of an input with a certificate, an injective encoding
  (`pairBits_inj`): every bit of `x` is prefixed by `true`, then a `false` separator, then `y`.
* `PGraph.Simple`: no loop, and distinct ports of a node lead to distinct neighbours (p.6).
* `certConfig c y`: the configuration whose inputs are the pairs `⟨x_i, y_i⟩`.
* `VerifyWF`: the well-formed configurations of the verification variant: valid ports, simple,
  connected, and the team the axis admits (`1 ≤ k` for `team = unknown`); the identifiers are
  quantified separately (injective, chosen by the adversary after the certificate).
* `AllAccept` (`↦ yes`): every agent decides and no decision is `no`.
  `SomeReject` (`↦ n̂o`): every agent decides and some agent decides `no`.
* `MAV ax Π prog`: the program `prog` verifies `Π` in the sense of Definition 5.
  `Π ∈ co-MAV` is `∃ prog, MAV ax Π.compl prog`.
* `natBits`, `teamsize`, `allempty`, `verifyAssumptions`.

## Fidelity notes

* Programs are arbitrary deterministic functions with unbounded state (`Program` of the
  assembler), a superset of the paper's Turing machines; and agents may keep moving after they
  decide (decisions are final, `dec_mono`). An impossibility over this class is at least as
  strong as the paper's.
* Non-vacuity: `allempty_MAV` (a non-trivial problem of Table 2 in `MAV`, the certificate
  ignored) and `allempty_compl_coMAV` (its complement in `co-MAV`).
-/

namespace MobilityMatters.Assemble.DecidingAgents

open MobilityMatters.Formalization

/-! ## Certificates -/

/-- The **pairing** `⟨x, y⟩` of an input `x` with a certificate `y` ([Bampas2018Mobile], Def. 5,
p.9): each bit `b` of `x` becomes `true, b`, then a separator `false`, then `y`. -/
def pairBits (x y : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ false :: y

/-- The pairing is injective. -/
theorem pairBits_inj : ∀ {x x' y y' : List Bool}, pairBits x y = pairBits x' y' → x = x' ∧ y = y'
  | [], [], _, _, h => by simpa [pairBits] using h
  | [], b :: x', _, _, h => by simp [pairBits] at h
  | b :: x, [], _, _, h => by simp [pairBits] at h
  | b :: x, b' :: x', y, y', h => by
      simp only [pairBits, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq, true_and] at h
      obtain ⟨hb, h⟩ := h
      have := pairBits_inj (x := x) (x' := x') (y := y) (y' := y') (by simpa [pairBits] using h)
      exact ⟨by rw [hb, this.1], this.2⟩

/-- A port graph is **simple** ([Bampas2018Mobile], p.6): no port leads back to its own node,
and distinct ports of a node lead to distinct neighbours. -/
def PGraph.Simple (g : PGraph) : Prop :=
  ∀ v p, p < g.deg v → g.nbr v p ≠ v ∧ ∀ q, q < g.deg v → g.nbr v p = g.nbr v q → p = q

/-- The configuration whose agents receive the pairs `⟨x_i, y_i⟩` of their inputs and
certificates. -/
def certConfig (c : Config) (y : Fin c.k → List Bool) : Config where
  g := c.g
  k := c.k
  start := c.start
  inputs i := pairBits (c.inputs i) (y i)

/-- A **well-formed** configuration of the verification variant: valid ports, a simple and
connected graph, and the team the axis admits. -/
def VerifyWF (ax : DecideAxes) (c : Config) : Prop :=
  c.g.Valid ∧ c.g.Simple ∧ c.g.Connected ∧ ax.team.ok c.k

/-- The run of the program on the configuration with the certificate `y` and the identifiers. -/
def vrun (ax : DecideAxes) (prog : Program) (c : Config) (y : Fin c.k → List Bool)
    (ids : Fin c.k → ℕ) : ℕ → Fin c.k → AState c.g.n :=
  run prog (knowOf ax (certConfig c y)) (certConfig c y) ids

/-- `M ↦ yes` ([Bampas2018Mobile], p.8): every agent decides, and every decision is yes. -/
def AllAccept (ax : DecideAxes) (prog : Program) (c : Config) (y : Fin c.k → List Bool)
    (ids : Fin c.k → ℕ) : Prop :=
  (∀ i, ∃ t, (vrun ax prog c y ids t i).dec ≠ none) ∧
    ∀ i t b, (vrun ax prog c y ids t i).dec = some b → b = true

/-- `M ↦ n̂o` ([Bampas2018Mobile], p.8): every agent decides, and some agent decides no. -/
def SomeReject (ax : DecideAxes) (prog : Program) (c : Config) (y : Fin c.k → List Bool)
    (ids : Fin c.k → ℕ) : Prop :=
  (∀ i, ∃ t, (vrun ax prog c y ids t i).dec ≠ none) ∧
    ∃ i t, (vrun ax prog c y ids t i).dec = some false

/-- **The program verifies the problem** ([Bampas2018Mobile], Definition 5, p.9): on every
well-formed yes-instance some certificate makes every agent accept, for every injective
assignment of identifiers; on every well-formed no-instance, for every certificate and every
injective assignment of identifiers, every agent decides and some agent rejects. The
certificate is chosen before the identifiers. -/
def MAV (ax : DecideAxes) (P : Problem) (prog : Program) : Prop :=
  ∀ c : Config, VerifyWF ax c →
    (P.1 c → ∃ y : Fin c.k → List Bool, ∀ ids : Fin c.k → ℕ, Function.Injective ids →
        AllAccept ax prog c y ids) ∧
    (¬ P.1 c → ∀ y : Fin c.k → List Bool, ∀ ids : Fin c.k → ℕ, Function.Injective ids →
        SomeReject ax prog c y ids)

/-- The **complement** of a problem ([Bampas2018Mobile], p.9); it is again closed under the
port-preserving isomorphisms. (`|s| = |x|` holds by the type of `Config.inputs`.) -/
def Problem.compl (P : Problem) : Problem :=
  ⟨fun c => ¬ P.1 c, fun c c' h => not_congr (P.2 c c' h)⟩

/-- `MAV` depends only on the extension of the problem. -/
theorem MAV_congr (ax : DecideAxes) {P Q : Problem} (h : ∀ c, P.1 c ↔ Q.1 c) (prog : Program) :
    MAV ax P prog ↔ MAV ax Q prog := by
  unfold MAV
  simp only [h]

theorem Problem.compl_compl_iff (P : Problem) (c : Config) : P.compl.compl.1 c ↔ P.1 c := by
  simp [Problem.compl]

/-! ## The problems of Table 2 used here -/

/-- The string of **quasi-lexicographic rank** `n` (`ε, 0, 1, 00, 01, 10, 11, 000, …`), the
paper's identification of naturals with strings ([Bampas2018Mobile], p.6): the binary
expansion of `n + 1` without its leading `1`. -/
def natBits : ℕ → List Bool
  | 0 => []
  | n + 1 => natBits (n / 2) ++ [decide (n % 2 = 1)]
decreasing_by omega

example : natBits 0 = [] := by simp [natBits]
example : natBits 1 = [false] := by simp [natBits]
example : natBits 2 = [true] := by simp [natBits]
example : natBits 3 = [false, false] := by simp [natBits]
example : natBits 6 = [true, true] := by simp [natBits]

/-- `natBits` is injective. -/
theorem natBits_injective : Function.Injective natBits := by
  intro a b h
  induction a using Nat.strong_induction_on generalizing b with
  | _ a ih =>
    match a, b, h with
    | 0, 0, _ => rfl
    | 0, b + 1, h => simp [natBits] at h
    | a + 1, 0, h => simp [natBits] at h
    | a + 1, b + 1, h =>
      rw [natBits, natBits] at h
      obtain ⟨h1, h2⟩ := List.append_inj' h rfl
      have e1 : a / 2 = b / 2 := ih _ (by omega) h1
      simp only [List.cons.injEq, decide_eq_decide, and_true] at h2
      omega

/-- A property "every input is `f k`" is invariant under port-preserving isomorphisms. -/
theorem Config.Iso.inputs_iff (c c' : Config) (h : Config.Iso c c') (f : ℕ → List Bool) :
    (∀ i, c.inputs i = f c.k) ↔ (∀ i, c'.inputs i = f c'.k) := by
  constructor
  · intro H i
    obtain ⟨j, rfl⟩ := h.σ.surjective i
    rw [h.inputs, H, h.k_eq]
  · intro H i
    rw [← h.inputs i, H, h.k_eq]

/-! ## Engine finding D5: problems do not depend on the order of the agents -/

/-- One node, no ports. -/
def d5Graph : PGraph := ⟨1, fun _ => 0, fun v _ => v, fun _ _ => 0⟩

/-- Two agents at the single node of `d5Graph`, with the inputs `inp`. -/
def d5Cfg (inp : Fin 2 → List Bool) : Config := ⟨d5Graph, 2, fun _ => ⟨0, Nat.zero_lt_one⟩, inp⟩

/-- Swapping the two agents is an isomorphism of configurations. -/
def d5Iso : Config.Iso (d5Cfg ![[true], [false]]) (d5Cfg ![[false], [true]]) where
  e := Equiv.refl _
  deg _ := rfl
  nbr _ _ _ := rfl
  back _ _ _ := rfl
  σ := (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
  start _ := rfl
  inputs i := by fin_cases i <;> rfl

/-- **Engine finding D5** (hub tasks 496, 510): the order-dependent predicate "agent `0` has
input `[true]`" is not a `Problem`, because `Config.Iso` permutes the agents. -/
theorem agent0_not_problem :
    ¬ ∃ P : Problem, ∀ c, P.1 c ↔ ∃ h : 0 < c.k, c.inputs ⟨0, h⟩ = [true] := by
  rintro ⟨P, hP⟩
  have h1 : P.1 (d5Cfg ![[true], [false]]) := (hP _).2 ⟨by decide, rfl⟩
  have h2 := (P.2 _ _ ⟨d5Iso⟩).1 h1
  obtain ⟨_, h⟩ := (hP _).1 h2
  exact absurd h (by simp [d5Cfg])

/-- `teamsize` ([Bampas2018Mobile], Table 2, p.10): every agent's input is the number of agents
`|s|` (as the string of that rank). -/
def teamsize : Problem :=
  ⟨fun c => ∀ i, c.inputs i = natBits c.k, fun c c' ⟨h⟩ => Config.Iso.inputs_iff c c' h natBits⟩

/-- `allempty` ([Bampas2018Mobile], Table 2, p.10): every agent's input is empty. -/
def allempty : Problem :=
  ⟨fun c => ∀ i, c.inputs i = [], fun c c' ⟨h⟩ => Config.Iso.inputs_iff c c' h (fun _ => [])⟩

/-- The **assumptions** of the verification variant: `certificate = given` before the
assumptions of the axes. -/
def verifyAssumptions (ax : DecideAxes) : Assumptions :=
  ("certificate", "given") :: axesToAssumptions ax

/-! ## Non-vacuity: `allempty ∈ MAV` and `allempty̅ ∈ co-MAV` -/

/-- Each agent decides at once whether the input part of its pair is empty (the certificate is
ignored). -/
def emptyCheck : Program where
  init _ _ x := if x.head? = some false then 1 else 2
  step s _ := (s, none, some (decide (s = 1)))

theorem emptyCheck_run (know : Know) (c : Config) (ids : Fin c.k → ℕ) (t : ℕ) (i : Fin c.k) :
    run emptyCheck know c ids (t + 1) i =
      ⟨emptyCheck.init know (ids i) (c.inputs i), c.start i, none,
        some (decide (emptyCheck.init know (ids i) (c.inputs i) = 1))⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show stepAll emptyCheck c (run emptyCheck know c ids (t + 1)) i = _
    simp only [stepAll]
    rw [ih]
    simp [emptyCheck, moveAgent]

theorem emptyCheck_init_pair (know : Know) (id : ℕ) (x y : List Bool) :
    emptyCheck.init know id (pairBits x y) = 1 ↔ x = [] := by
  cases x <;> simp [emptyCheck, pairBits]

/-- **`allempty ∈ MAV`**, for every axes. -/
theorem allempty_MAV (ax : DecideAxes) : MAV ax allempty emptyCheck := by
  intro c _
  have key : ∀ (y : Fin c.k → List Bool) ids t i, (vrun ax emptyCheck c y ids t i).dec ≠ none →
      (vrun ax emptyCheck c y ids t i).dec = some (decide (c.inputs i = [])) := by
    intro y ids t i h
    cases t with
    | zero => exact absurd rfl h
    | succ t =>
      simp only [vrun, emptyCheck_run, certConfig, Option.some.injEq, decide_eq_decide]
      exact emptyCheck_init_pair _ _ _ _
  have dec1 : ∀ (y : Fin c.k → List Bool) ids i, (vrun ax emptyCheck c y ids 1 i).dec ≠ none := by
    intro y ids i h
    have e := congrArg AState.dec
      (emptyCheck_run (knowOf ax (certConfig c y)) (certConfig c y) ids 0 i)
    exact absurd (e.symm.trans h) (by simp)
  refine ⟨fun hP => ⟨fun _ => [], fun ids _ => ⟨fun i => ⟨1, dec1 _ ids i⟩, ?_⟩⟩,
    fun hP y ids _ => ⟨fun i => ⟨1, dec1 _ ids i⟩, ?_⟩⟩
  · intro i t b hb
    have := key (fun _ => []) ids t i (by rw [hb]; simp)
    rw [hb] at this
    simpa [hP i] using this
  · simp only [allempty, not_forall] at hP
    obtain ⟨i, hi⟩ := hP
    refine ⟨i, 1, ?_⟩
    rw [key y ids 1 i (dec1 y ids i)]
    simp [hi]

/-- **The complement of `allempty` is in `co-MAV`**: `MAV` holds for its complement. -/
theorem allempty_compl_coMAV (ax : DecideAxes) : MAV ax allempty.compl.compl emptyCheck :=
  (MAV_congr ax (Problem.compl_compl_iff allempty) emptyCheck).2 (allempty_MAV ax)

end MobilityMatters.Assemble.DecidingAgents
