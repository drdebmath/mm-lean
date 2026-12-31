module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Destkind
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safeaftertower
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Twoflipssymm
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Farmove
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Avoidcollision

@[expose] public section

/-!
# The safe successor of the three-robot round-robin adversary on a hypercube

Documented shared entry point for the repeated private helper `safeSuccessor` of the
`HypercubeUPath3EndOutHighCOutTAQOutRStayWFar`, `...WIn` and `...WOut` branches
(task #5116). Given the frame choices `FrameChoices u m` and a safe ordered triple of positions
(`SafeOrder`: a tower is not adjacent to the remaining singleton, and a singleton two flips from
a tower activates only if the pair-view answer `m` is stay), some frame keeps the next ordered
triple safe. The statement is written with the definitions unfolded, so each branch applies it to
its own private `SafeOrder`, `oneFlip` and `twoFlips`, which are definitionally the same.

| Source | Lean name | Status |
| --- | --- | --- |
| helper (no survey claim) | `MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor.safeSuccessor` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices hiding knownChoices

/-- `Word d` is a position of a robot on the `d`-dimensional hypercube: a function `Fin d → Bool` assigning a bit to each of the `d` coordinates. -/
abbrev Word (d : ℕ) := Fin d → Bool

/-- `oneFlip p q` holds when `p` and `q` are adjacent on the hypercube: there is a coordinate `i` with `p = flipR q i`, that is `p` is `q` with bit `i` flipped. -/
def oneFlip {d : ℕ} (p q : Word d) : Prop :=
  ∃ i, p = flipR q i

/-- `twoFlips p q` holds when `p` is `q` with two distinct coordinates `i ≠ j` flipped: `p = flipR (flipR q i) j`. -/
def twoFlips {d : ℕ} (p q : Word d) : Prop :=
  ∃ i j, i ≠ j ∧ p = flipR (flipR q i) j

/-- `SafeOrder m p q r` says the ordered triple of positions `p, q, r` is safe for the pair-view answer `m`. Four conjuncts: `p = q` implies `q ≠ r` (a tower at `p, q` is not all three robots); if `q = r` the singleton `p` is not `oneFlip p q` from the tower; if `p = q` the singleton `r` is not `oneFlip r p` from the tower; and if `q = r` and `m ≠ none` then `p` is not `twoFlips p q` from the tower (a singleton two flips away activates only when `m` is stay). -/
def SafeOrder {d : ℕ} (m : Option (Fin d)) (p q r : Word d) : Prop :=
  (p = q → q ≠ r) ∧
  (q = r → ¬ oneFlip p q) ∧
  (p = q → ¬ oneFlip r p) ∧
  (q = r → m ≠ none → ¬ twoFlips p q)

/-- The relation `twoFlips` is symmetric: `twoFlips p q` implies `twoFlips q p`. This is the shared lemma `Shared.Twoflipssymm.twoFlipsSymm`. -/
private theorem twoFlipsSymm {d : ℕ} {p q : Word d} :
    twoFlips p q → twoFlips q p := by
  exact Shared.Twoflipssymm.twoFlipsSymm

/-- For a position `p`, a frame permutation `π` and a move answer `m`, the destination `hdest p π m` is either `p` itself (stay) or one flip away from `p` (`oneFlip (hdest p π m) p`). This is the shared lemma `Shared.Destkind.destKind`. -/
private theorem destKind {d : ℕ} (p : Word d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) : hdest p π m = p ∨ oneFlip (hdest p π m) p := by
  exact Shared.Destkind.destKind p π m

/-- If `s ≠ q` and `s` is not `oneFlip s q` from `q`, then the triple `q, q, s` is `SafeOrder m q q s` for every `m`: a tower at `q` followed by a singleton `s` that is neither at nor adjacent to the tower. This is the shared lemma `Shared.Safeaftertower.safeAfterTower`. -/
private theorem safeAfterTower {d : ℕ} {m : Option (Fin d)} {q s : Word d}
    (hne : s ≠ q) (hn : ¬ oneFlip s q) : SafeOrder m q q s :=
  Shared.Safeaftertower.safeAfterTower hne hn

/-- If `p ≠ q`, `p` is neither `oneFlip p q` nor `twoFlips p q` from `q`, and `s` is `p` or one flip from `p` (`hm`), then `s ≠ q` and `s` is not `oneFlip s q`: a single move from a position at distance at least three from `q` cannot reach or become adjacent to `q`. This is the shared lemma `Shared.Farmove.farMove`. -/
private theorem farMove {d : ℕ} {p q s : Word d} (hp : p ≠ q)
    (hn : ¬ oneFlip p q) (ht : ¬ twoFlips p q)
    (hm : s = p ∨ oneFlip s p) : s ≠ q ∧ ¬ oneFlip s q := by
  exact Shared.Farmove.farMove hp hn ht hm

/-- Given frame choices `hc : FrameChoices u m`, a safe triple `hs : SafeOrder m p q r` and the hypothesis `hd` that `q` is `oneFlip q r` from `r`, or `m ≠ none` and `twoFlips q r`, some frame permutation `π` makes the active robot avoid `r`: `nextWord u p q r π ≠ r`. This is the shared lemma `Shared.Avoidcollision.avoidCollision`. -/
private theorem avoidCollision {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Word d} (hs : SafeOrder m p q r)
    (hd : oneFlip q r ∨ (m ≠ none ∧ twoFlips q r)) :
    ∃ π, nextWord u p q r π ≠ r :=
  Shared.Avoidcollision.avoidCollision hc hs hd

/-- Auxiliary form of `safeSuccessor` stated with `SafeOrder`: from `hc : FrameChoices u m` and `hs : SafeOrder m p q r` there is a frame permutation `π` such that `SafeOrder m q r (nextWord u p q r π)`. The proof splits on `q = r` (tower case, using `twoFlipsSymm`, `destKind`, `safeAfterTower` and `farMove`) and otherwise on whether `q` is within reach of `r` (using `avoidCollision`). -/
private theorem safeSuccessorAux {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Word d} (hs : SafeOrder m p q r) :
    ∃ π, SafeOrder m q r (nextWord u p q r π) := by
  by_cases hqr : q = r
  · subst r
    have hp : p ≠ q := fun he => hs.1 he rfl
    have hn : ¬ oneFlip p q := hs.2.1 rfl
    by_cases ht : twoFlips p q
    · have hm : m = none := by
        by_contra hmn
        exact hs.2.2.2 rfl hmn ht
      obtain ⟨i, j, hij, hq⟩ := twoFlipsSymm ht
      obtain ⟨π, hπ⟩ := hc.pair p q q i j hij (by
        intro x
        rw [← hq]
        tauto)
      refine ⟨π, ?_⟩
      rw [hπ, hm]
      exact safeAfterTower hp hn
    · have hd := farMove hp hn ht
        (destKind p 1 (u.move d (hview .none ![p, q, q] p 1)))
      exact ⟨1, safeAfterTower hd.1 hd.2⟩
  · have finish : ∀ {s : Word d},
        (s = r → ¬ oneFlip q r) → (s = r → m ≠ none → ¬ twoFlips q r) →
        SafeOrder m q r s := by
      intro s hn ht
      exact ⟨fun h => (hqr h).elim, fun h => hn h.symm,
        fun h => (hqr h).elim, fun h => ht h.symm⟩
    by_cases hd : oneFlip q r ∨ (m ≠ none ∧ twoFlips q r)
    · obtain ⟨π, hπ⟩ := avoidCollision hc hs hd
      exact ⟨π, finish (fun h => (hπ h).elim) (fun h => (hπ h).elim)⟩
    · exact ⟨1, finish (fun _ h => hd (Or.inl h))
        (fun _ hm ht => hd (Or.inr ⟨hm, ht⟩))⟩

/-- **Safe successor.** If the ordered triple of positions `p, q, r` is safe (a tower is not
adjacent to the remaining singleton, and a singleton two flips from a tower activates only if the
pair-view answer `m` is stay), some frame of the active robot at `p` makes the next ordered triple
`q, r, nextWord u p q r π` safe. Shared by the `RStayW{Far,In,Out}` branches of
[Cicerone2025Gathering] Corollary 1 p.8. -/
theorem safeSuccessor {d : ℕ} {u : HRule} {m : Option (Fin d)}
    (hc : FrameChoices u m) {p q r : Fin d → Bool}
    (hs : (p = q → q ≠ r) ∧
      (q = r → ¬ ∃ i, p = flipR q i) ∧
      (p = q → ¬ ∃ i, r = flipR p i) ∧
      (q = r → m ≠ none → ¬ ∃ i j, i ≠ j ∧ p = flipR (flipR q i) j)) :
    ∃ π, (q = r → r ≠ nextWord u p q r π) ∧
      (r = nextWord u p q r π → ¬ ∃ i, q = flipR r i) ∧
      (q = r → ¬ ∃ i, nextWord u p q r π = flipR q i) ∧
      (r = nextWord u p q r π → m ≠ none →
        ¬ ∃ i j, i ≠ j ∧ q = flipR (flipR r i) j) :=
  safeSuccessorAux hc hs

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor
