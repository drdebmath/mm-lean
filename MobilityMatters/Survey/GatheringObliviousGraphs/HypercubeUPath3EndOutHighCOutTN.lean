module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNSafety
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNTriple
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNPair
public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTNCycle

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to a common neighbour

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1449
(`path3_bad_endOut_high_cOut`, `HypercubeUPath3EndOutHighCOut.lean`), split by the answer `T` of
the rule at the nice star reached when the centre leaves: robot at `flipR y a`, frame `1`,
occupied `flipR y a`, `flipR y b`, `flipR y f` (the centre `y` empty).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the centre leaves the square, the star view moves to a common neighbour | `path3_bad_endOut_high_cOut_tSide` | PROVED (three single robots in RR order x, z, y; subtasks #1485-#1488; the hypotheses hd4, hA, hg, hT are unused) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTN

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A robot of the nice star moves to a common neighbour of two leaves (along `b` or `f`). -/
theorem path3_bad_endOut_high_cOut_tSide (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hg : g = b ∨ g = f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The three-robot argument uses the endpoint and centre rules alone.
  clear hT hg hA hd4
  have hxy : flipR y a ≠ y := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hy] at h'
  have hzy : flipR y b ≠ y := by
    intro h
    have h' := congrFun h b
    cases hy : y b <;> simp [flipR, hy] at h'
  have hxz : flipR y a ≠ flipR y b := by
    intro h
    have h' := congrFun h a
    cases hy : y a <;> simp [flipR, hab, hy] at h'
  have hstart : Function.Injective (![flipR y a, flipR y b, y] : Fin 3 → (Fin d → Bool)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hxz hij).elim
      | exact (hxy hij).elim
      | exact (hzy hij).elim
      | exact (hxz hij.symm).elim
      | exact (hxy hij.symm).elim
      | exact (hzy hij.symm).elim
  have hNot : ¬ hSolves Models.axes_hypercube_rr u
      ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
    by_cases hHook : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = some b
    · by_cases hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some a ∨
          u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = some e
      · exact HypercubeUPath3EndOutHighCOutTNCycle.tn_hook_cycle u hd y a b e hab hea heb hE hHook hD
      · refine HypercubeUPath3EndOutHighCOutTNSafety.tn_three_safe u hd _ hstart false
          (HypercubeUPath3EndOutHighCOutTNTriple.tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC false (by simp)) ?_
        exact fun _ => HypercubeUPath3EndOutHighCOutTNPair.tn_pair_guard u y a e hea hD
    · refine HypercubeUPath3EndOutHighCOutTNSafety.tn_three_safe u hd _ hstart true
        (HypercubeUPath3EndOutHighCOutTNTriple.tn_triple_guard u y a b e hab hea heb hE f hfa hfb hC true (fun _ => hHook)) ?_
      simp
  refine ⟨3, by decide, ![flipR y a, flipR y b, y], ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, hNot⟩
  intro j
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTN
