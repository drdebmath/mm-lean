module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInBlocks
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Five-ring tower block proof: partition an initial placement into a cyclic block order

Navarra2025Oblivious, Theorem III.3, p. 5 → `blockOrder` → PROVED.

Each slot is matched injectively to a robot on its node (cardinal inequality of `Fits`);
every unmatched robot goes to a stretchable slot on its node. Sorting this assignment
with `Tuple.sort` gives the cyclic block order.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

theorem blockOrder {k m : ℕ} (s : Fin k → ZMod 5) (c : Fin m → ZMod 5)
    (stretch : Fin m → Bool) (hf : Fits c stretch (sizeAt s)) :
    Nonempty (BlockOrder s c stretch) := by
  classical
  have hemb : ∀ x : ZMod 5,
      Nonempty ({j : Fin m // c j = x} ↪ {r : Fin k // s r = x}) := by
    intro x
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact (hf x).1
  let e : ∀ x, {j : Fin m // c j = x} ↪ {r : Fin k // s r = x} := fun x => (hemb x).some
  let g : Fin m → Fin k := fun j => (e (c j) ⟨j, rfl⟩).1
  have hg : ∀ j, s (g j) = c j := fun j => (e (c j) ⟨j, rfl⟩).2
  have ginj : Function.Injective g := by
    intro j1 j2 h
    have hc : c j1 = c j2 := by rw [← hg j1, ← hg j2, h]
    have key : ∀ x y (hx : c j1 = x) (hy : c j2 = y), x = y →
        (e x ⟨j1, hx⟩).1 = (e y ⟨j2, hy⟩).1 → j1 = j2 := by
      intro x y hx hy hxy hxy'
      subst hxy
      have := (e x).injective (Subtype.ext hxy')
      exact congrArg Subtype.val this
    exact key _ _ rfl rfl hc h
  have hex : ∀ r, (¬ ∃ j, g j = r) → ∃ j, c j = s r ∧ stretch j = true := by
    intro r hr
    have hlt : sizeAt c (s r) < sizeAt s (s r) := by
      unfold sizeAt
      have hsub : (Finset.univ.filter fun j => c j = s r).image g ⊆
          (Finset.univ.filter fun i => s i = s r).erase r := by
        intro i hi
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hr ⟨j, h⟩, by rw [hg, hj]⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ ginj,
        Finset.card_erase_of_mem (by simp)] at h1
      have h2 : 0 < (Finset.univ.filter fun i => s i = s r).card :=
        Finset.card_pos.mpr ⟨r, by simp⟩
      omega
    exact (hf (s r)).2 hlt
  let f : Fin k → Fin m := fun r =>
    if h : ∃ j, g j = r then Classical.choose h else Classical.choose (hex r h)
  have fpos : ∀ r (h : ∃ j, g j = r), f r = Classical.choose h := by
    intro r h; simp only [f]; split <;> rfl
  have fneg : ∀ r (h : ¬ ∃ j, g j = r), f r = Classical.choose (hex r h) := by
    intro r h; simp only [f]; split <;> first | rfl | contradiction
  have fs : ∀ r, s r = c (f r) := by
    intro r
    by_cases h : ∃ j, g j = r
    · rw [fpos r h, ← hg, Classical.choose_spec h]
    · rw [fneg r h]; exact (Classical.choose_spec (hex r h)).1.symm
  have fsurj : Function.Surjective f := by
    intro j
    refine ⟨g j, ?_⟩
    have h : ∃ j', g j' = g j := ⟨j, rfl⟩
    rw [fpos _ h]
    exact ginj (Classical.choose_spec h)
  have back : ∀ r, stretch (f r) = false → g (f r) = r := by
    intro r hst
    by_cases h : ∃ j, g j = r
    · rw [fpos r h]; exact Classical.choose_spec h
    · rw [fneg r h, (Classical.choose_spec (hex r h)).2] at hst
      simp at hst
  have fsing : ∀ r1 r2, f r1 = f r2 → stretch (f r1) = false → r1 = r2 := by
    intro r1 r2 h12 hst
    have hst2 : stretch (f r2) = false := by rw [← h12]; exact hst
    calc r1 = g (f r1) := (back r1 hst).symm
      _ = g (f r2) := by rw [h12]
      _ = r2 := back r2 hst2
  exact ⟨{ perm := Tuple.sort f
           block := f ∘ Tuple.sort f
           mono := Tuple.monotone_sort f
           onto := fsurj.comp (Tuple.sort f).surjective
           start := fun i => fs _
           single := fun i j h hst => (Tuple.sort f).injective (fsing _ _ h hst) }⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn
