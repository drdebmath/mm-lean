module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsMacro
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsStepCases
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.DfsStepTree

@[expose] public section

/-!
# Runs of `rootedRule`: one DFS macro-step between DFS barriers (hub task 3508 split)

Between a DFS barrier at round `t` and the next DFS barrier entered at round `t'` the group took
exactly one decision of `decideDfs` (Alg. 2/4/5) and executed it:

* **forward** (kind `2`): one unsettled agent settles at an unvisited node, the head goes one
  level down the DFS tree, the old owner's `ptr` grows to `i + 1`, the new owner starts with
  `ptr = loop0 = 0` (it had them as an unsettled agent);
* **backtrack** (kind `3`): the head goes to the parent (`par`), nobody settles, pointers kept;
* **batch** (kind `1`): the head stays; either `ptr := ptr + G` (`G` = the group size, the number
  of members), or `loopFound` (`loop0 : 0 → 1`, `ptr := 1`, a gain of at least `2k + 3 - k`).

`dep` is a ghost depth of the head in the DFS tree (`par` chain), `0` at the root.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 2, 4, 5 (DFS macro-step), Thm 2 p. 19, for `rootedRule` | `dfsBarrier_step` | PROVED here (from hub subtasks #3669 `dfsBarrier_cases` and #3670 `dfs_parDepth`, both sorry-free at the 21 Dec build) |
| (helper) the head is label `0` after the start phase | `headOf_init` | PROVED |

Proof: `dep t := ldep (headOf R t)` with the ghost label depth `ldep` of `dfs_parDepth`
(`Run/DfsStepTree.lean`) and the head `headOf` of `Run/DfsStepCases.lean`; the three outcomes of
`dfsBarrier_cases` give `dep t' = dep t + 1` (the owner of the new head has `par` = old head `+ 1`),
`dep t' + 1 = dep t` (the owner of the old head has `par` = new head `+ 1`) and `dep t' = dep t`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- After the start phase every member's head is the root label `0`. -/
theorem headOf_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t0 : ℕ}
    (hinit : InitState R t0) : headOf R t0 = 0 := by
  unfold headOf
  split
  · rename_i h
    have hv := congrArg View.r (hinit.2 (Classical.choose h))
    have e : (viewOf (R.lt t0 (Classical.choose h))).r = decode (R.lt t0 (Classical.choose h)).reg :=
      rfl
    rw [← e, hv]
    split_ifs <;> rfl
  · rfl

/-- **One DFS macro-step**: from a DFS barrier at `t` (after the start phase) to the next DFS
barrier entered at `t'`, the group moved forward, backtracked, or ran a batch. -/
theorem dfsBarrier_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∃ dep : ℕ → ℕ, dep t0 = 0 ∧ ∀ t t', t0 ≤ t → t < t' → DfsBarrier R t → DfsBarrier R t' →
      ¬ Barrier R (t' - 1) → (∀ u, t ≤ u → u + 1 < t' → ¬ (¬ Barrier R u ∧ DfsBarrier R (u + 1))) →
      (unsettledCount R t' + 1 = unsettledCount R t ∧ dep t' = dep t + 1 ∧
          ptrWeight R t ≤ ptrWeight R t') ∨
        (unsettledCount R t' = unsettledCount R t ∧ dep t' + 1 = dep t ∧
          ptrWeight R t ≤ ptrWeight R t') ∨
        (unsettledCount R t' = unsettledCount R t ∧ dep t' = dep t ∧
          ptrWeight R t + memberCount R t ≤ ptrWeight R t') := by
  obtain ⟨ldep, h0, hl⟩ := dfs_parDepth R hroot hinit
  refine ⟨fun t => ldep (headOf R t), by simp only [headOf_init R hinit, h0], ?_⟩
  intro t t' ht htt hb hb' hent hnone
  rcases dfsBarrier_cases R hroot hinit ht htt hb hb' hent hnone with
    ⟨hU, hP, o, hlab, hrole, hpar⟩ | ⟨hU, hP, o, hlab, hrole, hpar⟩ | ⟨hU, hH, hP⟩
  · have h := hl t' (by omega) o hrole (by rw [hpar]; omega)
    rw [hpar, hlab, Nat.add_sub_cancel] at h
    exact Or.inl ⟨hU, h, hP⟩
  · have h := hl t ht o hrole (by rw [hpar]; omega)
    rw [hpar, hlab, Nat.add_sub_cancel] at h
    exact Or.inr (Or.inl ⟨hU, h.symm, hP⟩)
  · exact Or.inr (Or.inr ⟨hU, by show ldep (headOf R t') = ldep (headOf R t); rw [hH], hP⟩)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
