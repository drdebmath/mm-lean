module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Every node of a black-hole instance has at least two ports (cleanup, hub #4926)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), p. 30 (model: the graph is simple and
2-connected). One copy of a model fact proved three times before: `TokensPortsInv.degree_two_le`
(hub #3230), `TokensLivelockIniRank.degree_two_le` (hub #3314) and
`TokensProtocolDeadlock.sus4w_two_le_degree` (hub #3219). Those names remain as thin applications.

| Source | Lean name | Status |
|---|---|---|
| p. 30 model, 2-connected with n ≥ 3: a link from `x` avoiding a given node `z ≠ x` | `exists_adj_ne` | PROVED |
| p. 30 model: every node has degree at least 2 | `degree_two_le` | PROVED |

Proof. `exists_ne_ne` (Shared/Helpers15) gives a third node; a path to it avoiding `z`
(`twoConnected`) starts with a link of `x` not leading to `z`. Taking `z := x` gives a port `p`
(its neighbour is not `x`, `noLoops`); taking `z` the neighbour through `p` gives a second port
`q ≠ p`. Standard axioms only.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.DegreeTwoLe
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

/-- For distinct nodes `x ≠ z`, `x` has a valid port leading to a node other than `z`: a path
from `x` to a third node avoiding `z` (connectivity of `twoConnected` after removing `z`) starts
with such a link. -/
theorem exists_adj_ne (w : GraphInst) (x z : Fin w.n) (hxz : x ≠ z) :
    ∃ p : Fin w.D, p.val < w.G.degree x ∧ w.G.nbr x p ≠ z := by
  obtain ⟨y, hyx, hyz⟩ := exists_ne_ne w x z
  obtain ⟨-, hconn⟩ := w.twoConnected
  rcases Relation.ReflTransGen.cases_head_iff.mp (hconn z x y hxz hyz) with
    h | ⟨c, ⟨_, hcz, p, hp, hpc⟩, _⟩
  · exact absurd h.symm hyx
  · exact ⟨p, hp, by rw [hpc]; exact hcz⟩

/-- In a simple 2-connected graph every node has at least two ports (p. 30 model). -/
theorem degree_two_le (w : GraphInst) (x : Fin w.n) : 2 ≤ w.G.degree x := by
  obtain ⟨z, hzx, -⟩ := exists_ne_ne w x x
  obtain ⟨p, hp, -⟩ := exists_adj_ne w x z (Ne.symm hzx)
  have hpx : w.G.nbr x p ≠ x := w.noLoops x p hp
  obtain ⟨q, hq, hqa⟩ := exists_adj_ne w x (w.G.nbr x p) (Ne.symm hpx)
  have hne : p.val ≠ q.val := fun h => hqa (by rw [Fin.ext h])
  omega

end MobilityMatters.Survey.BlackHoleSearch.Shared.DegreeTwoLe
