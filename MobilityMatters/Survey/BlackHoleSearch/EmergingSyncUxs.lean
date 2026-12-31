module

public import MobilityMatters.Papers.BlackHoleModel
public import MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsUnion

@[expose] public section

/-!
# Universal exploration sequences of polynomial length (stub of hub task 400)

A **universal exploration sequence** (UXS) for `n` nodes is a list of natural numbers (offsets)
`β₁, β₂, …`: an agent at a node `x` of degree `δ`, which entered `x` through the port `e`, and
whose next offset is `β`, leaves through the port `(e + β) mod δ` ([Kaur2026Black] §3, p. 19:
"suppose agent Aᵢ enters a node v of degree δᵥ through port p, and the next element of the
sequence is β. Agent Aᵢ then exits through port (p + β) mod δᵥ").  The sequence is universal
when the walk visits every node, in every graph of the class, from every node and every entry
port.  [Kaur2026Black] (p. 20) cites [22] (Reingold) for the existence of a UXS of length
`poly(n)` for all connected graphs with at most `n` nodes; the classical existence proof is
probabilistic (Aleliunas, Karp, Lipton, Lovász, Rackoff 1979: the cover time of the random walk
is at most `2m(n-1)`, and a union bound over the finitely many port-labelled graphs).

Here the class is the instances of the generated model of `black-hole-search` on graphs
(`Assemble.BlackHole.GraphInst`): simple (`NoLoops`), 2-connected (`TwoConnected`, which
includes `n ≥ 3` and connectivity) port graphs on `Fin n`, with any bound `D` on the ports.
The start's entry port is any natural number (only its residue modulo the degree matters).

| source | Lean name | status |
|---|---|---|
| [Kaur2026Black] §3 p. 19 (offset rule) | `uxsStep`, `uxsWalk` (abbreviations of `EmergingSyncUxsCover.cstep`, `cwalk`), `Universal` | DEFINED |
| [Kaur2026Black] p. 20 via [22]; Aleliunas et al. 1979 | `uxs_poly` | PROVED (from the subtasks 453, `EmergingSyncUxsCover.hit_count`, hitting bound in counting form, and 454, `EmergingSyncUxsUnion.uxs_core`, union bound with exponent 9) |
| bridge to the counting files' walk (definitional since hub task 489) | `cwalk_eq_uxsWalk` | PROVED |

Imports: this file, `EmergingSyncUxsUnion`, `EmergingSyncUxsCover`, `Papers.BlackHoleModel` and
its closure (scripts/check_closure.py: 9 files, budget 60).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-- One step of the walk ruled by the offset `β`: at the node `s.1`, entered through the port
`s.2`, the agent leaves through the port `(s.2 + β) mod deg`; the new state is the neighbour and
the port through which it is entered.  At a node without ports the agent stays.  The one
definition is `EmergingSyncUxsCover.cstep` (hub task 489; the counting files cannot import this
file), of which this is an abbreviation. -/
abbrev uxsStep {V : Type*} {D : ℕ} (G : PortGraph V D) (s : V × ℕ) (β : ℕ) : V × ℕ :=
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover.cstep G s β

/-- The states of the walk from `s` ruled by the offsets `L`: `s`, then one state per offset
(`L.length + 1` states).  An abbreviation of `EmergingSyncUxsCover.cwalk` (hub task 489). -/
abbrev uxsWalk {V : Type*} {D : ℕ} (G : PortGraph V D) (s : V × ℕ) (L : List ℕ) :
    List (V × ℕ) :=
  MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover.cwalk G s L

/-- `L` is a **universal exploration sequence for `n` nodes**: in every simple 2-connected port
graph on `Fin n` (any bound `D` on the ports), from every node `x` and every entry port `e`, the
walk ruled by `L` visits every node. -/
def Universal (n : ℕ) (L : List ℕ) : Prop :=
  ∀ (D : ℕ) (G : PortGraph (Fin n) D), NoLoops G → TwoConnected G →
    ∀ (x : Fin n) (e : ℕ) (y : Fin n), ∃ s ∈ uxsWalk G (x, e) L, s.1 = y

/-- The walk of the counting files (`EmergingSyncUxsCover.cwalk`) is `uxsWalk`. -/
theorem cwalk_eq_uxsWalk {V : Type*} {D : ℕ} (G : PortGraph V D) (L : List ℕ) :
    ∀ s, MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsCover.cwalk G s L
      = uxsWalk G s L :=
  fun _ => rfl

/-- **Universal exploration sequences of polynomial length exist** ([Kaur2026Black] §3, p. 20,
citing [22]; Aleliunas et al. 1979): for one exponent `c`, every `n` has a universal exploration
sequence of length at most `(n + 1) ^ c`. -/
theorem uxs_poly : ∃ c : ℕ, ∀ n : ℕ, ∃ L : List ℕ, L.length ≤ (n + 1) ^ c ∧ Universal n L := by
  obtain ⟨c, hc⟩ := MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxsUnion.uxs_core
  refine ⟨c, fun n => ?_⟩
  obtain ⟨L, hL, hU⟩ := hc n
  refine ⟨L, hL, fun D G hnl h2 x e y => ?_⟩
  obtain ⟨s, hs, hy⟩ := hU D G hnl h2 x e y
  refine ⟨s, ?_, hy⟩
  rw [← cwalk_eq_uxsWalk G L (x, e)]
  exact hs

end MobilityMatters.Survey.BlackHoleSearch.EmergingSyncUxs
