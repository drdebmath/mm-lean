module

public import MobilityMatters.Variants.Gathering.TwoColourProgram

@[expose] public section

/-!
# Singleton-A rules in the source's local-unaware snapshots

The invariant is about the full configuration support, while the rule reads
only the source snapshot: its own light plus lights at other occupied points.
A B robot already at the A point may see no A and change to A; the destination
still remains that point. Therefore these lemmas preserve the A support, not
necessarily every robot's old colour. No native/global geometry bridge or
arbitrary-start convergence claim is made here.
-/

namespace MobilityMatters.Variants.Gathering.TwoColourProgram

open Classical MobilityMatters MobilityMatters.Plane

variable {n : ℕ}

theorem colour_cases (c : Fin 2) : c = A ∨ c = B := by
  fin_cases c <;> simp [A, B]

theorem mem_support_iff (cfg : Config n) (c : Fin 2) (x : P) :
    x ∈ support cfg c ↔ ∃ j, (cfg j).2 = c ∧ (cfg j).1 = x := by
  simp [support]

/-- Exact local-unaware visibility, with own light included and all other
colours at the observer's location excluded. -/
theorem mem_snapshotSupport_iff (cfg : Config n) (i : Fin n) (c : Fin 2) (x : P) :
    x ∈ snapshotSupport cfg i c ↔
      ((cfg i).2 = c ∧ x = (cfg i).1) ∨
      (x ≠ (cfg i).1 ∧ x ∈ support cfg c) := by
  rw [mem_support_iff]
  simp only [snapshotSupport, globalObservedPairs, Finset.mem_image, Finset.mem_filter,
    Finset.mem_insert, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, ⟨hq | ⟨⟨j, rfl⟩, hne⟩, hqc⟩, rfl⟩
    · subst hq
      exact Or.inl ⟨hqc, rfl⟩
    · exact Or.inr ⟨hne, j, hqc, rfl⟩
  · rintro (⟨hc, rfl⟩ | ⟨hne, j, hjc, rfl⟩)
    · exact ⟨cfg i, ⟨Or.inl rfl, hc⟩, rfl⟩
    · exact ⟨cfg j, ⟨Or.inr ⟨⟨j, rfl⟩, hne⟩, hjc⟩, rfl⟩

theorem own_mem_snapshotSupport (cfg : Config n) (i : Fin n) :
    (cfg i).1 ∈ snapshotSupport cfg i (cfg i).2 :=
  (mem_snapshotSupport_iff cfg i _ _).mpr (Or.inl ⟨rfl, rfl⟩)

theorem position_eq_of_A {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).2 = A) :
    (cfg i).1 = g := by
  have hm : (cfg i).1 ∈ support cfg A :=
    (mem_support_iff cfg A _).mpr ⟨i, hi, rfl⟩
  rw [hA] at hm
  exact Finset.mem_singleton.mp hm

theorem snapshot_A_singleton_of_colour {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).2 = A) :
    snapshotSupport cfg i A = {g} := by
  have hp := position_eq_of_A hA i hi
  ext x
  rw [mem_snapshotSupport_iff]
  simp [hA, hi, hp]

theorem snapshot_A_singleton_of_ne {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).1 ≠ g) :
    snapshotSupport cfg i A = {g} := by
  have hc : (cfg i).2 ≠ A := by
    intro hc
    exact hi (position_eq_of_A hA i hc)
  ext x
  rw [mem_snapshotSupport_iff]
  simp [hc, hA]
  rintro rfl h
  exact hi h.symm

theorem snapshot_A_empty_at_B {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).2 = B)
    (hp : (cfg i).1 = g) : snapshotSupport cfg i A = ∅ := by
  ext x
  rw [mem_snapshotSupport_iff]
  simp [hi, hp, A, B]
  intro hx hmem
  rw [show (0 : Fin 2) = A from rfl, hA] at hmem
  exact hx (Finset.mem_singleton.mp hmem)

/-- Every A robot stays A at the unique A point. -/
theorem globalRule_A_singleton_of_colour {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).2 = A) :
    globalRule cfg i = (A, g) := by
  have hp := position_eq_of_A hA i hi
  have hs := snapshot_A_singleton_of_colour hA i hi
  simp [globalRule, ruleCore, hs, hi, hp]

/-- A robot outside the unique A point is B, sees that A point and its own B
light, and stays B while moving toward the A point. -/
theorem globalRule_A_singleton_of_ne {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) (hi : (cfg i).1 ≠ g) :
    globalRule cfg i = (B, g) := by
  have hc : (cfg i).2 = B := by
    rcases colour_cases (cfg i).2 with hc | hc
    · exact (hi (position_eq_of_A hA i hc)).elim
    · exact hc
  have hb : (snapshotSupport cfg i B).Nonempty :=
    ⟨(cfg i).1, by simpa only [hc] using own_mem_snapshotSupport cfg i⟩
  have hs := snapshot_A_singleton_of_ne hA i hi
  unfold globalRule
  rw [hs, hc, ruleCore_mixed_singleton _ _ _ _ _ hb]
  simp [A, B]

/-- Every robot computes the unique A point as its destination. B robots
already there may change colour, but remain there. -/
theorem globalRule_A_singleton_destination {cfg : Config n} {g : P}
    (hA : support cfg A = {g}) (i : Fin n) : (globalRule cfg i).2 = g := by
  by_cases hp : (cfg i).1 = g
  · rcases colour_cases (cfg i).2 with hc | hc
    · exact congrArg Prod.snd (globalRule_A_singleton_of_colour hA i hc)
    · have hs := snapshot_A_empty_at_B hA i hc hp
      have hb : snapshotSupport cfg i B ≠ ∅ :=
        Finset.ne_empty_of_mem (by simpa only [hc] using own_mem_snapshotSupport cfg i)
      simp [globalRule, ruleCore, hs, hp, hb]
  · exact congrArg Prod.snd (globalRule_A_singleton_of_ne hA i hp)

end MobilityMatters.Variants.Gathering.TwoColourProgram
