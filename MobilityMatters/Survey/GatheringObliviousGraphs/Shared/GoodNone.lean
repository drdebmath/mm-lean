module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.BoutDestFlip

@[expose] public section

/-!
# Shared: moves that keep three robots on distinct nodes of the hypercube

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper of `tn_triple_guard`) | `inj_update` | PROVED |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper of `tn_triple_guard`) | `good_of_two` | PROVED |
| [Cicerone2025Gathering], Corollary 1 p.8 (helper of `tn_triple_guard`) | `good_none_core` | PROVED |

One body for three helpers that were repeated in `HypercubeUPath3EndOutHighCOutTNTriple` and
`HypercubeUPath3EndOutHighCOutTFQOutRCentreBX` (task #5124).  Copies replaced (six proof
bodies, now one-line applications of the lemmas here):
- `HypercubeUPath3EndOutHighCOutTNTriple.inj_update`, `HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.inj_update`
  → `inj_update`;
- `HypercubeUPath3EndOutHighCOutTNTriple.good_of_two`, `HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.good_of_two`
  → `good_of_two`;
- `HypercubeUPath3EndOutHighCOutTNTriple.good_none`, `HypercubeUPath3EndOutHighCOutTFQOutRCentreBX.good_none`
  → `good_none_core`.

Each file defines its own `flipR` and `Good`; the lemmas here state them unfolded
(`flipR p α = fun l => xor (p l) (decide (l = α))`, `Good` = the existential below), so both files
apply them to their own definitions, which agree by definition.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GoodNone

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Moving one robot keeps the three sites distinct: if `c` is injective and the new node `D` of
robot `i` differs from the node of every other robot `m ≠ i`, then `Function.update c i D` is
injective. -/
theorem inj_update {d : ℕ} {c : Fin 3 → (Fin d → Bool)} (hc : Function.Injective c)
    (i : Fin 3) (D : Fin d → Bool) (hD : ∀ m, m ≠ i → D ≠ c m) :
    Function.Injective (Function.update c i D) := by
  intro x y hxy
  by_cases hx : x = i <;> by_cases hy : y = i
  · rw [hx, hy]
  · subst hx
    rw [Function.update_self, Function.update_of_ne hy] at hxy
    exact absurd hxy (hD y hy)
  · subst hy
    rw [Function.update_self, Function.update_of_ne hx] at hxy
    exact absurd hxy.symm (hD x hx)
  · rw [Function.update_of_ne hx, Function.update_of_ne hy] at hxy
    exact hc hxy

/-- **The move lands on no other site.** With the frame `π`, if the destination of the active robot
`i` differs from the nodes `c jp` and `c jq` of the two other robots (`hcov`: these are all robots),
the three sites stay distinct, so `Good` of the files (here unfolded) holds by its first disjunct. -/
theorem good_of_two (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool))
    (hc : Function.Injective c) (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq)
    (π : Equiv.Perm (Fin d))
    (h1 : hdest (c i) π (u.move d (hview .none c (c i) π)) ≠ c jp)
    (h2 : hdest (c i) π (u.move d (hview .none c (c i) π)) ≠ c jq) :
    ∃ π : Equiv.Perm (Fin d),
      let c' := Function.update c i (hdest (c i) π (u.move d (hview .none c (c i) π)))
      Function.Injective c' ∨
        ∃ j k, (if forbidTwo then 3 else 2) ≤
          (Finset.univ.filter (fun l => (c' j) l ≠ (c' k) l)).card := by
  refine ⟨π, ?_⟩
  intro c'
  refine Or.inl (inj_update hc i _ (fun m hm => ?_))
  rcases hcov m with h | h | h
  · exact absurd h hm
  · rw [h]; exact h1
  · rw [h]; exact h2

/-- **No occupied neighbour.**  If neither `c jp` nor `c jq` is a neighbour of `c i` (`flipR`
unfolded), under the identity frame the robot stays on its own node or moves to an unoccupied
neighbour; `Good` of the files (unfolded) holds by `good_of_two`. -/
theorem good_none_core (u : HRule) {d : ℕ} (forbidTwo : Bool) (c : Fin 3 → (Fin d → Bool))
    (hc : Function.Injective c) (i jp jq : Fin 3) (hcov : ∀ m, m = i ∨ m = jp ∨ m = jq)
    (hip : jp ≠ i) (hiq : jq ≠ i)
    (hp : ∀ α, c jp ≠ fun l => xor (c i l) (decide (l = α)))
    (hq : ∀ α, c jq ≠ fun l => xor (c i l) (decide (l = α))) :
    ∃ π : Equiv.Perm (Fin d),
      let c' := Function.update c i (hdest (c i) π (u.move d (hview .none c (c i) π)))
      Function.Injective c' ∨
        ∃ j k, (if forbidTwo then 3 else 2) ≤
          (Finset.univ.filter (fun l => (c' j) l ≠ (c' k) l)).card := by
  cases hm : u.move d (hview .none c (c i) 1) with
  | none =>
    apply good_of_two u forbidTwo c hc i jp jq hcov 1
    · rw [hm]; show c i ≠ c jp; exact fun h => hip (hc h).symm
    · rw [hm]; show c i ≠ c jq; exact fun h => hiq (hc h).symm
  | some j =>
    apply good_of_two u forbidTwo c hc i jp jq hcov 1
    · rw [hm, BoutDestFlip.hdest_some_xor]; exact fun h => hp _ h.symm
    · rw [hm, BoutDestFlip.hdest_some_xor]; exact fun h => hq _ h.symm

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared.GoodNone
