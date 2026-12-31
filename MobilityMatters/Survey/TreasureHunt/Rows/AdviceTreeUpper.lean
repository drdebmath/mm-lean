module

public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceUpper
public import MobilityMatters.Survey.TreasureHunt.Advice.TreeCore

@[expose] public section

/-!
# Treasure hunt with advice: R2 of [Miller2015Tradeoffs] on trees (open research item)

Thm 4.1 (p.14) claims advice `O(D log(e/C) + log log e)` for treasure hunt at cost `C` on trees,
`3 ≤ D ≤ C ≤ e`. The row is read with the bound `D (log₂(e/C) + 1) + log₂ log₂ e` of the coordinator
ruling of 6 Dec 2026 (weaker than the source, so not a strengthening). The source's proof does not
establish it: its last step bounds the advice by `D log(16 e^{1+β}/C)` and calls this
`O(D log(e/C))`, which drops a term `D β log e`; and Lemma 4.2's cost bound exceeds `C` when `β < 1`
(hub note of 7 Dec 2026). Coordinator ruling 9 Dec 2026: R2 is split off the #2977 tree as an open
research item. The alternative proof in `Advice/TreeCore.lean` shares a single coloring index
across all levels of the path (#3180, subtasks #3715–#3720).

The file holds the row itself: `millerTreeUpper` is the `ClaimOn` of the advice model
`model_advice_tree` over the tree class `MillerTreeRange`, and the single theorem `miller_tree_upper`
discharges it. It is the assembly only; every ingredient lives elsewhere: the claim shape and the
class in `Survey/TreasureHunt/AdviceModel.lean` (`millerTreeUpper`, `MillerTreeRange`,
`millerTreeBound`, `millerD`, `millerE`), the walker bridge in `Rows/AdviceUpper.lean`
(`claim_of_core`, `walk_solves`), and the tree core in `Advice/TreeCore.lean` (`tree_core`). This
module is not imported by the R1 row (`miller_graph_upper`), so the two bounds stay separate.

| Source | Lean | Status |
|---|---|---|
| Thm 4.1 p.14 (R2, corrected bound) | `miller_tree_upper` | PROVED (through `walk_solves` #3088 and `tree_core`, whose pieces #3715–#3720 are proved; bound read as `D (log₂(e/C) + 1) + log₂ log₂ e`, ruling of 6 Dec 2026) |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceUpper

open MobilityMatters.Formalization
open MobilityMatters.Survey.TreasureHunt.Models

/-- **R2, [Miller2015Tradeoffs] Thm 4.1 (p.14), at the corrected bound**: the row
`millerTreeUpper` holds — there is one algorithm that

* uses exactly one agent (`Bound.exact 1`), with no constraint on colours (`Bound.finite` is the
  bound of a measure the survey does not record for this variant),
* uses at most `O(millerTreeBound w)` bits of advice on the instance `w`
  (`Bound.bigO (millerTreeBound ·)`, where `millerTreeBound w = millerD w * (log₂ (millerE w / w.2) + 1)
  + log₂ log₂ (millerE w)`, i.e. `D (log₂(e/C) + 1) + log₂ log₂ e` for `D = millerD w`, `e = millerE w`
  and the budget `w.2 = C`),
* has no time bound recorded (`Bound.finite`), the cost being carried by `Solves`, which asks for the
  hunt at cost at most the budget `C` of the instance,
* admits an instance of the class (`(pathInst, 3)`, a path of four nodes with `D = C = e = 3`, which
  `pathWorld_treeRange` puts in the class), and

solves every instance the advice model admits that lies in the class
`MillerTreeRange w = MillerRange w ∧ w.1.H.IsTree`, that is, every connected instance whose graph is
a tree and whose parameters satisfy the source's range `3 ≤ D ≤ C ≤ e`.

The bound is the coordinator's reading of 6 Dec 2026, one `D` larger than `D log₂(e/C) + log₂ log₂ e`:
the `+1` is forced by the caterpillars `T(D, 2)` of §4.2 p.14 with `C = D + 1` (see the docstring of
`millerTreeBound` in `AdviceModel.lean`), so this row is weaker than the source's statement, never
stronger, and the reading is not a strengthening.

**Role.** This is the whole of the R2 row: the proof is the assembly `claim_of_core` of
`Rows/AdviceUpper.lean`, applied to the tree class `MillerTreeRange`, the bound `millerTreeBound`, the
class witness `pathWorld_treeRange` and the tree core `AdviceTreeCore.tree_core` (#3180, whose pieces
#3715–#3720 are proved). The assembly turns a decoder family `S` and a constant `K` — the output of
`tree_core`, with advice `K * millerTreeBound w + K` bits on which the walk hits the treasure within
`C` traversals — into the advised algorithm and the `bigO` bound of the row, using `walk_solves`
(#3088) to read the walk as a solution of the labelled model at cost `C`. Nothing of the source's own
argument (`FindTreasure`, its Lemma 4.2 and its `D log(16 e^{1+β}/C)` estimate) is used, which is
why the row survives the source's proof gap recorded in the module docstring. -/
theorem miller_tree_upper : millerTreeUpper :=
  claim_of_core (fun w => MillerTreeRange w) millerTreeBound pathWorld_treeRange
    AdviceTreeCore.tree_core

end MobilityMatters.Survey.TreasureHunt.AdviceUpper
