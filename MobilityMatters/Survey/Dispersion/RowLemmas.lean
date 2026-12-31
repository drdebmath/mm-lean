module

public import MobilityMatters.Assemble.GraphAgents.Core

@[expose] public section

/-!
# Shared helper lemmas of the dispersion row files (hub task 696)

Model-independent helpers used by `Rows/Base.lean`, `Rows/Async.lean` and `Rows/Global.lean`,
which each carried their own copy before (follow-up of hub task 420).  No row is stated here;
the file imports only the graph-agent engine core (which brings `ClaimT` and `Covers`).

| source | Lean name | status |
|---|---|---|
| — (bound conversion; formerly `RowsBase.`, `RowsAsync.`, `RowsGlobal.claimT_time_bigO_mono`) | `RowLemmas.claimT_time_bigO_mono` | PROVED |
| — (graph fact; formerly `RowsBase.`, `RowsAsync.`, `RowsGlobal.one_le_D`) | `RowLemmas.one_le_D` | PROVED |
| — (arithmetic of row `global_0`; formerly `RowsGlobal.team_le_teamD`) | `RowLemmas.team_le_teamD` | PROVED |

The per-model `admitted_facts` stay in the row files (one per model): each is a three-line
projection of `composeU_admits` for its own `axes_<v>`, and a generic statement would need the
model and the axes as parameters and be no shorter.
-/

namespace MobilityMatters.Survey.Dispersion.RowLemmas

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- A claim with a time bound `O(f)` gives the claim with `O(g)` when `f = O(g)` on the
covered instances of every algorithm. -/
theorem claimT_time_bigO_mono {M : Model} {a c b : Bound M.World} {f g : M.World → ℕ} (K : ℕ)
    (hfg : ∀ alg C w, Covers M a C alg w → f w ≤ K * g w + K)
    (h : ClaimT M a c b (.bigO f)) : ClaimT M a c b (.bigO g) := by
  obtain ⟨alg, C, hin, hc, hb, ⟨⟨C', ht⟩, htb⟩, hs⟩ := h
  refine ⟨alg, C, hin, hc, hb, ⟨⟨C' * K + C', fun w hw => ?_⟩, htb⟩, hs⟩
  have h1 := ht w hw
  have h2 := hfg alg C w hw
  calc M.time alg w ≤ C' * f w + C' := h1
    _ ≤ C' * (K * g w + K) + C' := by gcongr
    _ ≤ (C' * K + C') * g w + (C' * K + C') := by nlinarith [Nat.zero_le (C' * g w)]

/-- On a connected graph with at least two nodes, the degree bound is at least one: node `0`
has a neighbour, reached through a port in `Fin D`. -/
theorem one_le_D (w : GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n) : 1 ≤ w.D := by
  let := w.hAdj
  have hne : (⟨0, by omega⟩ : Fin w.n) ≠ ⟨1, by omega⟩ := by simp
  obtain ⟨p⟩ := hc.preconnected ⟨0, by omega⟩ ⟨1, by omega⟩
  cases p with
  | cons hadj _ =>
    obtain ⟨q, -, -⟩ := (w.compat _ _).1 hadj
    exact Nat.one_le_iff_ne_zero.2 (fun h0 => (h0 ▸ q).elim0)

/-- `k ≤ k D + 1` on a connected instance with `k ≤ n`. -/
theorem team_le_teamD (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    w.team ≤ 1 * (w.team * w.D) + 1 := by
  rcases Nat.lt_or_ge w.team 2 with h | h
  · omega
  · have hD := one_le_D w hc (by omega)
    have : w.team ≤ w.team * w.D := Nat.le_mul_of_pos_right _ hD
    omega

end MobilityMatters.Survey.Dispersion.RowLemmas
