module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Tokens
public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeLive

@[expose] public section

/-!
# Black hole search, `tokens`: token exploration of large graphs

A lemma file of the family (hub task 6146): it proves no generated row.

| source | Lean name | status |
|---|---|---|
| (for [Balamohan2016Tokens] Thm 4, p. 179; another protocol, as `m` is not known here) `O(mn)` moves, `n > F(d)` | `large_graphs` | PROVED (another protocol, `d + 2` agents) |

The protocol is **not** the one of the paper: a secretary stays at the home node, `d + 1` workers try
the ports it assigns and report to it, and then every agent still active explores alone, from an empty map. The constants are `C = 56`,
`F = d` and `τ₀ = teamTau0 d`; the bound counts the moves of all agents. Our design with `d + 1` agents
has a deadlock (not formalised); this refutes that design only, and nothing here says that `d + 1` agents are insufficient.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models

/-- **Token exploration of large graphs**: one constant `C`; for every degree class `d` there is a size
`F` such that, with enough tokens per agent, `d + 2` agents meet the covering goal within
`C m n + C` moves on every instance of the class with more than `F` nodes. -/
theorem large_graphs : ∃ C : ℕ, ∀ d : ℕ, ∃ F τ₀ : ℕ, ∀ τ : ℕ, τ₀ ≤ τ →
    ∃ P : ℕ → (D : ℕ) → ProtoT .async D, ∀ w : GraphInst, maxDegree .arbitrary w ≤ d → F < w.n →
      CostBound axes_tokens (⟨P, d + 2, τ⟩ : KnownAlgo .async) w
        (C * (edges .arbitrary w * w.n) + C) := by
  exact team_large_graphs

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs
