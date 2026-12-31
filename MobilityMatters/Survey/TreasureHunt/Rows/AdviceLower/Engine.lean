module

public import MobilityMatters.Survey.TreasureHunt.AdviceModel
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.TreeFacts
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Run
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Lockstep
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Cost
public import MobilityMatters.Survey.TreasureHunt.Rows.AdviceLower.Engine.Inj

@[expose] public section

/-!
# The hard tree family of [Miller2015Tradeoffs] Thm 4.2 (p.15) in the engine (hub task #2978 piece)

For every advised algorithm of `model_advice_cost`, the family `T(D, k)` of trees indexed by
`x : Fin D → Fin k` (the spine `v_0 - v_1 - ... - v_D`, start `v_0`, treasure `v_D`; node `v_i`,
`i < D`, has `k` forward ports, port `x i` leads to `v_{i+1}` and the other `k - 1` lead to
leaves), and a vector `g x` (`g x i`: the leaf exits from `v_i` before the first exit to `v_{i+1}`)
such that a solver's cost bound gives `∑ g x ≤ (C - D) / 2`, and `(advice, g)` determines `x` among
the solvers.

Assembled (hub #3085) from the pieces `Engine/Tree` (#3091, the trees `millerTree`), `Engine/TreeFacts`
(#3092, admission, tree, distance `D`, `D * k` edges), `Engine/Run` (#3093, the admitted runs are the
synchronous run `millerWalk`, a walk on the tree), `Engine/Lockstep` (#3094, the runs on `T x`, `T y`
agree on common ground), `Engine/Cost` (#3095, `D + 2 ∑ g ≤ MoveCost`) and `Engine/Inj` (#3096).
`g x := missCount x (millerWalk (a.run (T x, C)).1 …)`; every admitted run of a labelled-model
program is the synchronous run (`millerWalk_admitted`), so `g` does not depend on a choice of run.

| Source | Lean | Status |
|---|---|---|
| Thm 4.2 p.15, the family `T(D, k)` and the miss vector | `engine_family` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceLower

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models

/-- The walk depends only on the algorithm (the team proof is irrelevant). -/
theorem millerWalk_congr {D k : ℕ} {A B : GraphAgentAlgorithm} (hAB : A = B) (m : ℕ) (hm : 1 ≤ m)
    (x : Fin D → Fin k) (hA : A.program.agents = m) (hB : B.program.agents = m) :
    millerWalk A m hm x hA = millerWalk B m hm x hB := by
  subst hAB; rfl

/-- **The family and the miss vector** (Thm 4.2, p.15). -/
theorem engine_family (D k C : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) (hDC : D ≤ C)
    (a : AdvisedAlgo model_advice_hunt) :
    ∃ T : (Fin D → Fin k) → GraphAgentInstance, ∃ g : (Fin D → Fin k) → Fin D → ℕ,
      (∀ x, model_advice_cost.admits a (T x, C) ∧ (T x).H.IsTree ∧
        millerD (T x, C) = D ∧ millerE (T x, C) = D * k) ∧
      (∀ x, model_advice_cost.Solves a (T x, C) → ∑ i, g x i ≤ (C - D) / 2) ∧
      (∀ x y, model_advice_cost.Solves a (T x, C) → model_advice_cost.Solves a (T y, C) →
        a.oracle (T x, C) = a.oracle (T y, C) → g x = g y → x = y) := by
  classical
  have hm : 1 ≤ (a.prog []).1.program.agents := (a.prog []).1.program.hagents
  have hteam : ∀ x : Fin D → Fin k,
      (a.run (millerTree D k _ hm x, C)).1.program.agents = (a.prog []).1.program.agents :=
    fun x => a.sameTeam _
  have hsil : ∀ w, (a.run w).1.program.Silent := fun w => (a.run w).2 rfl
  refine ⟨fun x => millerTree D k _ hm x,
    fun x => missCount x (millerWalk (a.run (millerTree D k _ hm x, C)).1 _ hm x (hteam x)),
    fun x => ⟨⟨(hteam x).symm, millerTree_ok hD hk _ hm x⟩, millerTree_isTree hD hk _ hm x,
      millerTree_dist hD hk _ hm x, millerTree_edges hD hk _ hm x⟩, ?_, ?_⟩
  · intro x hs
    obtain ⟨-, h, hc⟩ := hs
    obtain ⟨e, he⟩ := millerWalk_exists_admitted (a.run (millerTree D k _ hm x, C)).1 _ hm x
      (hteam x)
    obtain ⟨r, hr, hcost⟩ := hc e he
    rw [millerWalk_admitted _ _ hm x (hteam x) (hsil _) e he] at hr hcost
    have hr' := congrArg Fin.val hr
    rw [millerTree_treasure hD hk _ hm x] at hr'
    have hle := le_trans (millerCost hD hk x _ (millerWalk_treeWalk _ _ hm x (hteam x)) r hr') hcost
    show ∑ i, missCount x _ i ≤ (C - D) / 2
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  · intro x y hsx hsy hor hg
    have hrun : a.run (millerTree D k _ hm x, C) = a.run (millerTree D k _ hm y, C) := by
      simp only [AdvisedAlgo.run, hor]
    have hwalk := millerWalk_congr (congrArg Subtype.val hrun) _ hm y (hteam x) (hteam y)
    simp only [] at hg
    rw [← hwalk] at hg
    obtain ⟨-, hx, hcx⟩ := hsx
    obtain ⟨-, hy, hcy⟩ := hsy
    obtain ⟨ex, hex⟩ := millerWalk_exists_admitted (a.run (millerTree D k _ hm x, C)).1 _ hm x
      (hteam x)
    obtain ⟨ey, hey⟩ := millerWalk_exists_admitted (a.run (millerTree D k _ hm y, C)).1 _ hm y
      (hteam y)
    obtain ⟨rx, hrx, -⟩ := hcx ex hex
    obtain ⟨ry, hry, -⟩ := hcy ey hey
    rw [millerWalk_admitted _ _ hm x (hteam x) (hsil _) ex hex] at hrx
    rw [millerWalk_admitted _ _ hm y (hteam y) (hsil _) ey hey, ← hwalk] at hry
    have hrx' := congrArg Fin.val hrx
    have hry' := congrArg Fin.val hry
    rw [millerTree_treasure hD hk _ hm x] at hrx'
    rw [millerTree_treasure hD hk _ hm y] at hry'
    refine millerInj hD hk x y _ _ (millerWalk_treeWalk _ _ hm x (hteam x)) ?_ rx ry hrx' hry'
      (fun t ht => millerWalk_lockstep _ _ hm x y (hteam x) (hsil _) t ht) hg
    rw [hwalk]
    exact millerWalk_treeWalk _ _ hm y (hteam y)

end MobilityMatters.Survey.TreasureHunt.AdviceLower
