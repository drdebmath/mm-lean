module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.InfiniteGridRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTCore

@[expose] public section

/-!
# Infinite grid, round robin: algorithm `A_ST` (Theorem 5)

Source: [Cicerone2025Gathering] section 6 pp.19-23, Theorem 5 p.21 (gathering from every start not
in `U_ST`), the time `O(n + m)` epochs for the `m x n` rectangle enclosing the robots (p.23), which
is `O(Delta(C))` since `m + n <= 2 Delta + 2` (contract #267, G1).  Subtask of #774 (rows
`obligation_Cicerone2025Gathering_infinite_grid_rr_0` and `obligation_optimal_time_infinite_grid_rr`).

The proof uses a variant of the paper's algorithm. Its shrink rule moves robots inward from
the extreme rows or columns, and its transition table replaces Task 1's enlargement moves
and the table of Figure 9. It retains the nice-star endgame of Task 4.

`InfiniteGridASTCore.ast_core` gives a symmetric, local target relation `T` with the endgame
rules of Task 4 that reaches one node or the nice star within `C Δ + C` epochs.
`InfiniteGridASTEnd.endgame` gathers for good within one further epoch.
`InfiniteGridASTRun.solves_of_runs` accounts for the adversary's frames and round-robin order
and bounds `gTime` by `C Δ + C + 1`, yielding `O(Δ)` with constant `C + 1`. The class is
inhabited by `rowInstance 0` (two robots two grid edges apart on a row).

| Source | Lean name | Status |
| --- | --- | --- |
| Theorem 5 p.21, time p.23 | `grid_AST_claim` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridAST

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
  MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd in
/-- Every round-robin run of the core's relation gathers for good one epoch after reaching
one occupied node or a nice star. -/
theorem runs_gather (T : Targets) (C : ℕ) (hE : EndRules T)
    (hcore : ∀ w : GInstance, notUST w → ∀ (π : Equiv.Perm (Fin w.k)) (pos : ℕ → Fin w.k → ℤ × ℤ),
      pos 0 = w.start → IsTRun T pos (rrAct π w.one_le) →
      ∃ t₀, t₀ ≤ (C * startSpread gridGraph w.start + C) * w.k ∧
        ((occupied (pos t₀)).card = 1 ∨ ∃ a b, DiagAdj a b ∧ occupied (pos t₀) = {a, b}))
    (w : GInstance) (hw : notUST w) (π : Equiv.Perm (Fin w.k)) (pos : ℕ → Fin w.k → ℤ × ℤ)
    (h0 : pos 0 = w.start) (hr : IsTRun T pos (rrAct π w.one_le)) :
    ∃ x : ℤ × ℤ, ∀ t, (C * startSpread gridGraph w.start + C + 1) * w.k ≤ t → ∀ j,
      pos t j = x := by
  obtain ⟨t₀, ht₀, hsh⟩ := hcore w hw π pos h0 hr
  obtain ⟨x, hx⟩ := endgame T hE π w.one_le pos hr t₀ hsh
  refine ⟨x, fun t ht j => hx t ?_ j⟩
  rw [add_mul, one_mul] at ht
  omega

/-- **[Cicerone2025Gathering] Theorem 5**: one rule gathers every admitted start not in `U_ST`
within `O(startDistance)` epochs. -/
theorem grid_AST_claim :
    ClaimTOn Models.model_infinite_grid_rr notUST Bound.finite Bound.finite Bound.finite
      (Bound.bigO (fun w => Models.model_infinite_grid_rr.startDistance w)) := by
  obtain ⟨T, C, hS, hL, hE, hcore⟩ := InfiniteGridASTCore.ast_core
  have key := InfiniteGridASTRun.solves_of_runs T hS hL
    (fun w => C * startSpread gridGraph w.start + C + 1) (runs_gather T C hE hcore)
  refine ⟨InfiniteGridASTRun.ruleOf T, 0,
    ⟨rowInstance 0, ⟨rowInstance_admitted infiniteGridRrAxes 0, trivial⟩, rowInstance_notUST 0⟩, trivial, trivial,
    ⟨⟨C + 1, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => (key w hw.2).1⟩
  · have h := (key w hw.2).2.2
    show gTime infiniteGridRrAxes (InfiniteGridASTRun.ruleOf T) w ≤
      (C + 1) * startSpread gridGraph w.start + (C + 1)
    have : C * startSpread gridGraph w.start ≤ (C + 1) * startSpread gridGraph w.start :=
      Nat.mul_le_mul_right _ (Nat.le_succ C)
    omega
  · exact (key w hw.2).2.1

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridAST
