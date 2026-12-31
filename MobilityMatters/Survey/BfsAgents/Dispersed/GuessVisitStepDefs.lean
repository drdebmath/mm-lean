module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import Mathlib.Logic.Relation

@[expose] public section

/-!
# bfs-agents / dispersed: the stages of one GHS phase of gvProg (GuessVisitStepDefs.lean, definitions only) (subtask of hub task 3177)

Sorry-free definitions shared by the pieces of `gv_step_of` (GuessVisitStep.lean, [Chand2025Trees] Alg. 2-6). Fix a phase `ph` (start round `k0 = ph * gvPhi B`, stamp `ph + 1`). `GvPhCtx` bundles the hypotheses of `GvStep`; `GvFrag` names the root `rt i` and depth `dd i` of every agent in the forest at `k0`; `gvWt` is the weight of an edge (the pair of the labels, smaller first); `GvMwoe` and `GvCast` specify the lightest outgoing edges per agent and per subtree; `GvAtS1`-`GvAtS6` give the state of every agent at the end of each stage as an exact record update of the state at the end of the previous stage.

| source | Lean name | status |
|---|---|---|
| hypotheses of one phase | `GvPhCtx` | definition |
| fragments at the phase start | `GvFrag` | definition |
| edge weights, lightest outgoing edges | `gvWt`, `GvMwoe`, `GvCast` | definitions |
| symmetry of the weight | `gvWt_comm` | PROVED |
| stage ends S1-S6 (Alg. 2-6) | `GvAtS1`-`GvAtS6` | definitions |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The hypotheses of `GvStep` for phase `ph`. -/
def GvPhCtx (w : GraphAgentInstance) (L B ph : ℕ) : Prop :=
  Admitted w ∧ 0 < L ∧ Fits w L ∧ maxDeg w ≤ gvK L B ∧ 2 * w.n + 2 ≤ gvT B ∧ gvFit L B ∧
    ph < gvP B ∧ GvGood w L B ph ∧ 2 ≤ (gvRoots w L B (ph * gvPhi B)).card

/-- The fragments at the start of phase `ph`: `rt i` is the root of the tree of agent `i` and
`dd i` its depth. -/
def GvFrag (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) : Prop :=
  ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) (rt i)).par = none ∧ dd i < w.n ∧
    ((gvSt w L B (ph * gvPhi B) i).par = none → rt i = i ∧ dd i = 0) ∧
    ∀ j, GvPar w L B (ph * gvPhi B) i j → rt i = rt j ∧ dd i = dd j + 1

/-- The weight of the edge between agents `i` and `j`: the pair of their labels, smaller first. -/
def gvWt (w : GraphAgentInstance) (i j : Fin w.team) : ℕ :=
  Nat.pair (min (w.labels i) (w.labels j)) (max (w.labels i) (w.labels j))

/-- The weight of an edge does not depend on the order of its ends. -/
theorem gvWt_comm (w : GraphAgentInstance) (i j : Fin w.team) : gvWt w i j = gvWt w j i := by
  simp only [gvWt, min_comm, max_comm]

/-- `lb i` is the lightest edge from agent `i` to another fragment (`⊤`: none), and when it is
finite, `lp i` is a port of `i` along such an edge of that weight. -/
def GvMwoe (w : GraphAgentInstance) (rt : Fin w.team → Fin w.team) (lb : Fin w.team → WithTop ℕ)
    (lp : Fin w.team → ℕ) : Prop :=
  ∀ i : Fin w.team,
    (∀ (p : Fin w.D) (j : Fin w.team), p.val < w.G.degree (w.start i) →
      w.G.nbr (w.start i) p = w.start j → rt j ≠ rt i → lb i ≤ ((gvWt w i j : ℕ) : WithTop ℕ)) ∧
    (lb i ≠ ⊤ → ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
      w.G.nbr (w.start i) p = w.start j ∧ rt j ≠ rt i ∧ lb i = ((gvWt w i j : ℕ) : WithTop ℕ))

/-- `aw i` is the lightest `lb` of the subtree of `i` (in the forest of the start of the phase),
`ap i` is `⊤` when `i` holds it and otherwise a port of `i` to a child holding it, and `ao i`
says that some agent of the subtree has a finite `lb`. -/
def GvCast (w : GraphAgentInstance) (L B ph : ℕ) (lb aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) : Prop :=
  ∀ i : Fin w.team,
    (∀ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j i → aw i ≤ lb j) ∧
    (∃ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j i ∧ aw i = lb j) ∧
    (lb i = aw i → ap i = ⊤) ∧
    (lb i ≠ aw i → ∃ (q : Fin w.D) (c : Fin w.team), ap i = ((q.val : ℕ) : WithTop ℕ) ∧
      q.val < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) q = w.start c ∧
      GvPar w L B (ph * gvPhi B) c i ∧ aw c = aw i) ∧
    (ao i = true ↔ ∃ j, Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j i ∧ lb j ≠ ⊤)

/-- `S1` done (offset `T`): every agent is stamped with the label of its root and its depth;
the local values of the phase are reset. -/
def GvAtS1 (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (dd : Fin w.team → ℕ) : Prop :=
  ∀ i : Fin w.team, gvSt w L B (ph * gvPhi B + gvT B) i =
    { gvSt w L B (ph * gvPhi B) i with
      clk := ph * gvPhi B + gvT B, fid := w.labels (rt i), fst := ph + 1, dep := dd i,
      lbest := ⊤, lopen := false, aw := ⊤, aport := ⊤, aopen := false, done := false,
      mtl := false }

/-- `S2` done (offset `E2`): every agent knows its lightest edge to another fragment. -/
def GvAtS2 (w : GraphAgentInstance) (L B ph : ℕ) (lb : Fin w.team → WithTop ℕ)
    (lp : Fin w.team → ℕ) : Prop :=
  ∀ i : Fin w.team, gvSt w L B (ph * gvPhi B + gvE2 L B) i =
    { gvSt w L B (ph * gvPhi B + gvT B) i with
      clk := ph * gvPhi B + gvE2 L B, lbest := lb i, lport := lp i, lopen := decide (lb i ≠ ⊤) }

/-- `S3` done (offset `E3`): the convergecast is complete everywhere. -/
def GvAtS3 (w : GraphAgentInstance) (L B ph : ℕ) (aw ap : Fin w.team → WithTop ℕ)
    (ao : Fin w.team → Bool) : Prop :=
  ∀ i : Fin w.team, ∃ c sd md ml : ℕ, gvSt w L B (ph * gvPhi B + gvE3 L B) i =
    { gvSt w L B (ph * gvPhi B + gvE2 L B) i with
      clk := ph * gvPhi B + gvE3 L B, done := true, aw := aw i, aport := ap i, aopen := ao i,
      cnt := c, sdeg := sd, mdeg := md, mlab := ml }

/-- `S4` done (offset `E4`): every agent knows the merge decision of its root. -/
def GvAtS4 (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (aw : Fin w.team → WithTop ℕ) : Prop :=
  ∀ i : Fin w.team, gvSt w L B (ph * gvPhi B + gvE4 L B) i =
    { gvSt w L B (ph * gvPhi B + gvE3 L B) i with
      clk := ph * gvPhi B + gvE4 L B, dst := ph + 1, dec := 1,
      dw := WithTop.untopD 0 (aw (rt i)) }

/-- `S5` done (offset `E5`): the endpoint of a chosen edge knows whether the other fragment
chose the same edge. -/
def GvAtS5 (w : GraphAgentInstance) (L B ph : ℕ) (rt : Fin w.team → Fin w.team)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (aw ap : Fin w.team → WithTop ℕ) :
    Prop :=
  ∀ i : Fin w.team, gvSt w L B (ph * gvPhi B + gvE5 L B) i =
    { gvSt w L B (ph * gvPhi B + gvE4 L B) i with
      clk := ph * gvPhi B + gvE5 L B,
      mtl := decide (ap i = ⊤ ∧ lb i = ((WithTop.untopD 0 (aw (rt i)) : ℕ) : WithTop ℕ) ∧
        ∃ (p : Fin w.D) (j : Fin w.team), p.val = lp i ∧ p.val < w.G.degree (w.start i) ∧
          w.G.nbr (w.start i) p = w.start j ∧
          WithTop.untopD 0 (aw (rt j)) = WithTop.untopD 0 (aw (rt i))) }

/-- `S6` done and the phase over: the merge rule applied once, the clock at the next phase. -/
def GvAtS6 (w : GraphAgentInstance) (L B ph : ℕ) : Prop :=
  ∀ i : Fin w.team, gvSt w L B ((ph + 1) * gvPhi B) i =
    { gvS6 (w.labels i) (gvSt w L B (ph * gvPhi B + gvE5 L B) i) (ph + 1) with
      clk := (ph + 1) * gvPhi B }

end MobilityMatters.Survey.BfsAgents.DispersedAbs
