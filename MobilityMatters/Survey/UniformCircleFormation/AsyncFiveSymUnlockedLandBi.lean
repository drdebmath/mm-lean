module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkNext
public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveSymBiWalkLand

@[expose] public section

/-!
# Five robots in ASYNC: exceptional Bi walkers land on their targets

| Source | Lean statement | Status |
| --- | --- | --- |
| Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (exceptional Bi walker selection) | `five_link_sym_unlocked_land_bi` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- Flocchini2017Uniform, Thm 5.4.3, pp. 74–75 (exceptional Bi walker selection).

Let `A → B` be a valid chain link for the five-robot walker/finish rules, with a common axis `v` of symmetry of `A` and `B`, equal target images (`A.image (target A) = B.image (target B)`), the same targets for non-walkers (`hfix`), `A` not locked, the guard that the Bi finish case does not arise for the configuration obtained by moving the walkers to their anti-feet, and `FiveBiWalkerCase (footSet A)`. Then every walker `w ∈ fiveWalker A` lands on its target: `target A w ∈ B` and the robot there is `Satisfied` in `B`.

Proof: `footSet A = A` since all robots are on the smallest enclosing circle; `five_bi_walk_next` gives the shape of `B`, `five_bi_walk_land_target` that targets are feet in `B`, and `five_bi_walk_shape` that targets lie on the circle. -/
theorem five_link_sym_unlocked_land_bi {A B : Finset P}
    (h : ValidChainLink fiveWalker fiveFinish 5 A B) {v : P}
    (hvA : IsAxis A v) (hvB : IsAxis B v)
    (ht : A.image (target A) = B.image (target B))
    (hfix : ∀ x ∈ A \ fiveWalker A, target A x = target B x)
    (hu : ¬ IsLocked A)
    (hguard :
      let M := (A \ fiveWalker A) ∪ (fiveWalker A).image (antiFoot A)
      ¬ FiveBiFinishCase (extPts M ∪ principalReloc M) (principalReloc M))
    (hb : FiveBiWalkerCase (footSet A)) :
    ∀ w ∈ fiveWalker A, target A w ∈ B ∧ Satisfied B (target A w) := by
  have hn := h.1
  have hValid := h.2.1
  have hOnSEC := h.2.2.1
  have hrA := ft_radius_pos hValid
  have hfootA : footSet A = A := by
    unfold footSet
    conv_rhs => rw [← Finset.image_id (s := A)]
    exact Finset.image_congr (fun x hx => mlg_foot_self hrA (hOnSEC x hx))
  have hCase : FiveBiWalkerCase A := by simpa only [hfootA] using hb
  obtain ⟨hcB, hrB, hB⟩ := five_bi_walk_next h hvA hvB ht hfix hCase
  have hLand := five_bi_walk_land_target h hvA hvB ht hfix hCase hcB hrB hB
  obtain ⟨-, -, -, hTarget⟩ := five_bi_walk_shape hn hValid hOnSEC hvA hCase
  intro w hw
  constructor
  · rw [hB]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (target A) hw)
  · have hSEC : OnSEC B (target A w) := by
      unfold OnSEC
      rw [hcB, hrB]
      exact (hTarget w hw).1
    have hrBpos : 0 < radius B := hrB.symm ▸ hrA
    exact (mlg_foot_self hrBpos hSEC).trans (hLand w hw).symm

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
