module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhOuter
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhCount

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: an exhausted bound

Piece of hub task 1892 ([Bouchard2023Almost], Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`, PDF p.19-24),
about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Lemma 5.3, answer `false` (Claim 5.3: explored edges new, in `B_{f+2l-1}`, `b = m - |H| ≥ -1`) | `geTwo_false` | PROVED |

Proved here from the pieces `geTwo_exh_outer` (`ExhOuter`) and `geTwo_exh_count` (`ExhCount`).
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- **Answer `false`** (Claim 5.3): more than `m0` new edges were explored, all in `B_{f+2l-1}`
(Prune keeps the explored tree within height `⌊l/2⌋ - 1` of a node at map distance `≤ l` from
a node of `B_f`, and `CDFS(⌊l/2⌋, ·)` explores only edges of its `⌊l/2⌋`-ball). -/
theorem geTwo_false (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) (hl : 2 ≤ l) (hm : 1 ≤ m0) :
    ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).1.1 = false → ballEdges w f + m0 < ballEdges w (f + 2 * l - 1) := by
  intro hfalse
  have _ := hm
  have hinv := geTwo_exh_outer w f l m0 M hM hl
  generalize hS : (tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w))
      ((m0 : ℤ), M, [])).run w (src w) = S at hinv
  obtain ⟨E, hE, hK, hb⟩ := hinv.expl
  have hneg : S.1.1 < 0 := by
    unfold geTwoProg at hfalse
    rw [Prog.run_bind, hS] at hfalse
    simpa [Prog.run] using hfalse
  have hcount := geTwo_exh_count w M _ f (f + 2 * l - 1) (by omega) hM E hE hK
  omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
