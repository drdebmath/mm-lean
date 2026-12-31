module

public import MobilityMatters.Assemble.CollisionFree

@[expose] public section

/-!
# Single-agent explorations that read the radius-2 view (hub task 7355)

The black box `Exp` of the two-agent algorithms on anonymous port-labelled graphs, with the whole
view as its input: "This is any deterministic algorithm that makes a single robot explore the graph
and then terminate, by returning the port number that should be taken at each step"
([Papin2026Deterministic] §2.2, printed p. 3, PDF p. 4); it is called as `Exp(t + 1, view)`
(Algorithm 1, line 9, printed p. 6, PDF p. 7). In a run of `Exp` there is one agent, so no other
agent is in its views. This file imports only the assembler, so a claims file can import it.

| source | Lean name | status |
|---|---|---|
| `Exp` reading the view ([Papin2026Deterministic] §2.2 and Algorithm 1, line 9) | `TwoRadius2ViewExp` | DEFINED |
| what one agent alone sees within distance 2 | `twoRadius2ViewExp_solo` | DEFINED |
| the run of `Exp` alone | `TwoRadius2ViewExp.next`, `TwoRadius2ViewExp.run` | DEFINED |
| `R(N)`, a bound on the time of `Exp` for one agent | `TwoRadius2ViewExp.ExploresWithin` | DEFINED |
| the view with the other agent left out | `twoRadius2ViewExp_bare` | DEFINED; it is the view alone: `twoRadius2ViewExp_bare_viewCore` PROVED |

The view is that of the model (`Assemble.CollisionFree.viewCore` with vision `radius2`): the walks
of length at most 2 from the node, the ports, which walks end at the same node, the edges between
the nodes of the ball, the degrees of these nodes, and the entry port. The degrees of the nodes at
distance 2 are slightly more than the induced subgraph of the source shows, so every exploration of
the source is one of the type. The states are any type, so the round number `t` and the whole
history may be kept ("Robots are computationally unbounded", [Papin2026Deterministic] §2.1.2,
printed p. 3). An exploration that stays on its node for a round before it is over is not in the
type: the source has a port returned at each step.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef

open MobilityMatters.Assemble.CollisionFree

/-- A **deterministic single-agent exploration that reads the view**: it is told the bound `N`; in
every round it reads its radius-2 view (with the port by which it entered the node) and returns the
port to take and its next state, or `none` when it is over. -/
structure TwoRadius2ViewExp where
  /-- the states of the agent -/
  State : Type
  /-- the state at the start, for the bound `N` -/
  init : ℕ → State
  /-- the port taken with the given view, and the next state -/
  step : ℕ → State → View → Option (ℕ × State)

/-- The **view of an agent that is alone** on the anonymous graph `g`, on the node `v` entered by
the port `e` (`none` before its first move). -/
def twoRadius2ViewExp_solo (g : CFGraph) (v : Fin g.n) (e : Option ℕ) : View :=
  viewCore .anonymous .radius2 g (fun _ => 0) v (fun _ => false) e

/-- One round of the single agent: node, entry port and state. -/
def TwoRadius2ViewExp.next (P : TwoRadius2ViewExp) (g : CFGraph) (N : ℕ)
    (x : Fin g.n × Option ℕ × P.State) : Fin g.n × Option ℕ × P.State :=
  match P.step N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1) with
  | some (p, s) => (g.nbr x.1 p, some (g.back x.1 p), s)
  | none => x

/-- The single agent after `s` rounds from the node `v`. -/
def TwoRadius2ViewExp.run (P : TwoRadius2ViewExp) (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ) :
    Fin g.n × Option ℕ × P.State :=
  (P.next g N)^[s] (v, none, P.init N)

/-- **The procedure explores within `R`**: on every connected graph with at least two and at most
`N` nodes, from every node, the agent alone has visited every node within `R N` rounds, is over by
then, and takes only ports of its node. -/
def TwoRadius2ViewExp.ExploresWithin (P : TwoRadius2ViewExp) (R : ℕ → ℕ) : Prop :=
  ∀ g : CFGraph, g.PortsOk → g.Connected → 2 ≤ g.n → ∀ N, g.n ≤ N → ∀ v : Fin g.n,
    (∀ u, ∃ s ≤ R N, (P.run g N v s).1 = u) ∧
    P.step N (P.run g N v (R N)).2.2
      (twoRadius2ViewExp_solo g (P.run g N v (R N)).1 (P.run g N v (R N)).2.1) = none ∧
    ∀ s p s', P.step N (P.run g N v s).2.2
        (twoRadius2ViewExp_solo g (P.run g N v s).1 (P.run g N v s).2.1) = some (p, s') →
      p < g.deg (P.run g N v s).1

/-! ## The form used by the two-agent algorithm

The agents of the two-agent algorithm restart the exploration after the handshake, so the entry
port the exploration is shown is kept with its state, and not read off the node. -/

/-- The view with the other agent left out and the entry port hidden. -/
def twoRadius2ViewExp_bare (v : View) : View :=
  { v with
    presence := false
    ball := fun ws => (v.ball ws).map fun x => (x.1, { x.2 with occupied := false })
    entry := none }

/-- **Leaving the other agent out gives the view of an agent alone**, wherever the others are. -/
theorem twoRadius2ViewExp_bare_viewCore (g : CFGraph) (v : Fin g.n) (occ : Fin g.n → Bool)
    (e : Option ℕ) :
    twoRadius2ViewExp_bare (viewCore .anonymous .radius2 g (fun _ => 0) v occ e) =
      twoRadius2ViewExp_solo g v none := by
  have hb : (twoRadius2ViewExp_bare (viewCore .anonymous .radius2 g (fun _ => 0) v occ e)).ball =
      (twoRadius2ViewExp_solo g v none).ball := by
    funext ws
    simp only [twoRadius2ViewExp_bare, twoRadius2ViewExp_solo, viewCore, CFVision.radius]
    split
    · rw [Option.map_map]; rfl
    · rfl
  unfold twoRadius2ViewExp_bare at hb ⊢
  unfold twoRadius2ViewExp_solo at hb ⊢
  simp only [viewCore] at hb ⊢
  rw [hb]

/-- The entry port in the exploration, and its state. -/
abbrev TwoRadius2ViewExp.Conf (P : TwoRadius2ViewExp) : Type := Option ℕ × P.State

/-- The start of the exploration: no entry port. -/
def TwoRadius2ViewExp.start (P : TwoRadius2ViewExp) (N : ℕ) : P.Conf := (none, P.init N)

/-- The step on the view `u` with the kept entry port; the next one is still to be read. -/
def TwoRadius2ViewExp.ask (P : TwoRadius2ViewExp) (N : ℕ) (x : P.Conf) (u : View) :
    Option (ℕ × (ℕ → P.Conf)) :=
  (P.step N x.2 { u with entry := x.1 }).map fun r => (r.1, fun e => (some e, r.2))

/-- One round of the single agent, by `ask`. -/
theorem TwoRadius2ViewExp.next_ask (P : TwoRadius2ViewExp) (g : CFGraph) (N : ℕ)
    (x : Fin g.n × P.Conf) :
    P.next g N x = match P.ask N x.2 (twoRadius2ViewExp_solo g x.1 none) with
      | some (p, f) => (g.nbr x.1 p, f (g.back x.1 p))
      | none => x := by
  show (match P.step N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1) with
    | some (p, s) => (g.nbr x.1 p, some (g.back x.1 p), s)
    | none => x) = match (P.step N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1)).map
        (fun r => (r.1, fun e => ((some e, r.2) : P.Conf))) with
      | some (p, f) => (g.nbr x.1 p, f (g.back x.1 p))
      | none => x
  cases P.step N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1) <;> rfl

/-- `ExploresWithin`, by `ask`. -/
theorem TwoRadius2ViewExp.ExploresWithin.ask {P : TwoRadius2ViewExp} {R : ℕ → ℕ}
    (hR : P.ExploresWithin R) (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected) (hn : 2 ≤ g.n)
    (N : ℕ) (hN : g.n ≤ N) (v : Fin g.n) :
    (∀ u, ∃ s ≤ R N, (P.run g N v s).1 = u) ∧
    P.ask N (P.run g N v (R N)).2 (twoRadius2ViewExp_solo g (P.run g N v (R N)).1 none) = none ∧
    ∀ s p f, P.ask N (P.run g N v s).2 (twoRadius2ViewExp_solo g (P.run g N v s).1 none) =
        some (p, f) → p < g.deg (P.run g N v s).1 := by
  obtain ⟨h1, h2, h3⟩ := hR g hg hc hn N hN v
  refine ⟨h1, Option.map_eq_none_iff.2 h2, fun s p f h => ?_⟩
  obtain ⟨⟨q, s'⟩, hq, he⟩ := Option.map_eq_some_iff.1 h
  obtain rfl : q = p := congrArg Prod.fst he
  exact h3 s q s' hq

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef
