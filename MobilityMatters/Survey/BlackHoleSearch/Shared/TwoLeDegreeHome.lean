module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Shared helper: the homebase has at least two ports (hub #5059)

`two_le_degree_home_shared` is the proof common to `TokensFMovesInv.two_le_degree_home` and
`TokensMovesSafeInv.two_le_degree_home`; both keep their old names as thin applications.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), model: 2-connected graph with at
least three nodes (`TwoConnected`, `NoLoops`).

| source | Lean name | status |
|---|---|---|
| avoiding `z`, H has a port to a node other than `z` | `home_port_ne_shared` | PROVED |
| H has at least two ports | `two_le_degree_home_shared` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol

/-- Avoiding `z`, H reaches `x`, so H has a port leading to a node other than `z`. -/
theorem home_port_ne_shared (w : GraphInst) (z x : Fin w.n) (hz : w.h ≠ z) (hx : x ≠ z)
    (hxh : x ≠ w.h) : ∃ p : Fin w.D, p.val < w.G.degree w.h ∧ w.G.nbr w.h p ≠ z := by
  have hr := w.twoConnected.2 z w.h x hz hx
  rcases hr.cases_head with h | ⟨c, ⟨_, hcz, p, hp, hpc⟩, _⟩
  · exact absurd h.symm hxh
  · exact ⟨p, hp, hpc ▸ hcz⟩

/-- H has at least two ports (`TwoConnected`: at least three nodes, no cut vertex). -/
theorem two_le_degree_home_shared (w : GraphInst) : 2 ≤ w.G.degree w.h := by
  obtain ⟨a, ha, -⟩ := exists_ne_ne w w.h w.h
  obtain ⟨x, hxa, hxh⟩ := exists_ne_ne w a w.h
  obtain ⟨p, hp, -⟩ := home_port_ne_shared w a x (Ne.symm ha) hxa hxh
  obtain ⟨y, hy1, hy2⟩ := exists_ne_ne w (w.G.nbr w.h p) w.h
  have hnh : w.h ≠ w.G.nbr w.h p := (w.noLoops w.h p hp).symm
  obtain ⟨q, hq, hqp⟩ := home_port_ne_shared w (w.G.nbr w.h p) y hnh hy1 hy2
  have hne : q.val ≠ p.val := fun h => hqp (by rw [Fin.ext h])
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
