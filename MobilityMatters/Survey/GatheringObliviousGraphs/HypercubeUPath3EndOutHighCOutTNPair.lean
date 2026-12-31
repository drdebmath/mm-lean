module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.TnPairGuardCommon

@[expose] public section

/-!
# Hypercubes, round robin: geometry of the distance-two pair move

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper for #1455) | `tn_pair_guard` | PROVED |

A robot at `x` sees one other occupied node `z` at distance two. A coordinate permutation `π`
sending the reference coordinates `a, e` to the two coordinates where `x` and `z` differ makes
its 0/1 view equal to the reference view of a robot at `y` with the other robot at
`y ⊕ e_a ⊕ e_e` (frame `1`). By `hD` the answer there is to stay or to flip a coordinate other
than `a, e`; through `π` the robot stays or flips a coordinate outside the difference of the
pair, so it stays at distance at least two from `z`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNPair

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word with one coordinate flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A frame word lands on `q` exactly when it is `q ⊕ p` read back through `π`. -/
theorem tnp_hframe_eq_iff {d : ℕ} (p q v : Fin d → Bool) (π : Equiv.Perm (Fin d)) :
    hframe p π v = q ↔ ∀ m, v m = xor (p (π m)) (q (π m)) :=
  Shared.TnPairGuardCommon.tnp_hframe_eq_iff p q v π

/-- Two permuted coordinates: some permutation sends `a, e` to `i, j`. -/
theorem tnp_perm {d : ℕ} {a e i j : Fin d} (hea : e ≠ a) (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin d), π a = i ∧ π e = j :=
  Shared.TnPairGuardCommon.tnp_perm hea hij

/-- **The distance-two pair move keeps the pair apart** ([Cicerone2025Gathering], Corollary 1
p.8; helper for #1455). Hypotheses: `hea : e ≠ a`, and `hD`: in the reference view, of a robot
at `y` in the two-robot configuration `![y, y ⊕ e_a ⊕ e_e]` (`flipR (flipR y a) e`), read with
no multiplicity detection (`.none`) through the identity frame `1`, the rule `u` answers
neither `some a` nor `some e` (it stays or flips a coordinate other than `a, e`).

Conclusion: for any two words `x, z` that differ in exactly two coordinates (Hamming distance
two), the adversary has a frame `π` such that the robot at `x`, seeing the two-robot
configuration `![x, z]` through `π`, moves to a node `w = hdest x π (u.move …)` that still
differs from `z` in at least two coordinates. Proof: `π` (from `tnp_perm`) sends `a, e` to the
two differing coordinates `i, j`; by `tnp_hframe_eq_iff` the view equals the reference view, so
the answer is `none` (then `w = x`) or `some k` with `k ∉ {a, e}`, and the flipped coordinate
`π k` lies outside `{i, j}`, so `w` still differs from `z` at `i` and `j`. -/
theorem tn_pair_guard (u : HRule) {d : ℕ} (y : Fin d → Bool) (a e : Fin d) (hea : e ≠ a)
    (hD : ¬ (u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨ u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e)) :
    ∀ (x z : Fin d → Bool), (Finset.univ.filter (fun l => x l ≠ z l)).card = 2 →
    ∃ π : Equiv.Perm (Fin d),
      let w := hdest x π (u.move d (hview .none ![x, z] x π))
      2 ≤ (Finset.univ.filter (fun l => w l ≠ z l)).card :=
  Shared.TnPairGuardCommon.tn_pair_guard_core u y a e hea hD

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNPair
