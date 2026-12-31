module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Ordering robots by a three-valued group label

Shared helper (hub task #5109).  For a label `l : Fin k → Fin 3` some permutation `π` of `Fin k`
makes `l ∘ π` monotone (robots listed group by group).  Replaces the proof copies

* `RingRRUC.emMoveGroupOrder` (`RingRRUC/FiveTowerMoveTTowardManyAdjOutEndInMidMove.lean`),
* `RingRRUC.midMoveGroupOrder` (`RingRRUC/FiveTowerMoveTTowardManyAdjOutMidMove.lean`).

No survey claim.

| Source | Lean name | Status |
| --- | --- | --- |
| helper, no survey claim | `exists_perm_monotone_label3` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.Shared

/-- Some permutation lists the robots in nondecreasing order of their group label. -/
theorem exists_perm_monotone_label3 {k : ℕ} (l : Fin k → Fin 3) :
    ∃ π : Equiv.Perm (Fin k), Monotone (l ∘ π) := by
  classical
  let key (i : Fin k) := k * (l i).val + i.val
  have hlt {i j : Fin k} (h : l i < l j) : key i < key j := by
    have hmul := Nat.mul_le_mul_left k
      (show (l i).val + 1 ≤ (l j).val from h)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [key]
    have hi := i.isLt
    omega
  have hinj : Function.Injective key := by
    intro i j h
    have hl : l i = l j :=
      le_antisymm (le_of_not_gt fun hh => (ne_of_lt (hlt hh)) h.symm)
        (le_of_not_gt fun hh => (ne_of_lt (hlt hh)) h)
    apply Fin.ext
    simpa [key, hl] using h
  let emb : Fin k ↪ ℕ := ⟨key, hinj⟩
  let s := Finset.univ.map emb
  have hs : s.card = k := by simp [s]
  let e : Fin k ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨key i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact hinj (congrArg Subtype.val h)
      · intro y
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp y.property
        exact ⟨i, Subtype.ext hi⟩)
  let o := s.orderIsoOfFin hs
  let π := o.toEquiv.trans e.symm
  have he (i : Fin k) : key (π i) = (o i).val :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨π, ?_⟩
  intro i j hij
  apply le_of_not_gt
  intro hji
  have hk := hlt (i := π j) (j := π i) hji
  rw [he, he] at hk
  exact (not_lt_of_ge (o.monotone hij)) hk

end MobilityMatters.Survey.GatheringObliviousGraphs.Shared
