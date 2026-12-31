module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Shared: the endpoint view of a three-node path in the square encoding

Common proof of the `canE` helper repeated in `HypercubeUPath3FarSquare.lean`
(`HypercubeUPath3Far.canE`) and `HypercubeUPath3Near.lean` (`HypercubeUPath3Near.canE`)
(hub task #5125).  Each file defines its own `flipR`, `sqN`, `frS` and `cE` with the same bodies;
the lemma here is stated for the written-out functions, so each file's `canE` is a one-line
application (by definitional unfolding).  No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper of [Cicerone2025Gathering] Corollary 1 p.8 proofs | `canE_corner` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Cane

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- **The endpoint view in the square encoding** (`flipR`, `sqN`, `frS`, `cE` written out): the
view, in the frame `1`, of a robot at the endpoint `y` flipped at `a` of the path
`y⊕a – y – y⊕b` is the view of the canonical configuration `cE` at the corner `(true, false)`
in the frame `frS a b false`. -/
theorem canE_corner {d : ℕ} (y : Fin d → Bool) (a b : Fin d) :
    hview .none ![fun l => xor (y l) (decide (l = a)), y, fun l => xor (y l) (decide (l = b))]
        (fun l => xor (y l) (decide (l = a))) 1 =
      hview .none
        (fun r => fun l => xor (y l)
          (xor ((![(true, false), (false, false), (false, true)] r).1 && decide (l = a))
            ((![(true, false), (false, false), (false, true)] r).2 && decide (l = b))))
        (fun l => xor (y l) (xor ((true, false).1 && decide (l = a))
          ((true, false).2 && decide (l = b))))
        (if false then Equiv.swap a b else 1) := by
  have h1 : (fun r => fun l => xor (y l)
      (xor ((![(true, false), (false, false), (false, true)] r).1 && decide (l = a))
        ((![(true, false), (false, false), (false, true)] r).2 && decide (l = b)))) =
      ![fun l => xor (y l) (decide (l = a)), y, fun l => xor (y l) (decide (l = b))] := by
    funext r
    fin_cases r <;> (funext l; simp)
  have h2 : (fun l => xor (y l) (xor ((true, false).1 && decide (l = a))
      ((true, false).2 && decide (l = b)))) = fun l => xor (y l) (decide (l = a)) := by
    funext l; simp
  rw [h1, h2]
  simp

end MobilityMatters.Survey.GatheringObliviousGraphs.Cane
