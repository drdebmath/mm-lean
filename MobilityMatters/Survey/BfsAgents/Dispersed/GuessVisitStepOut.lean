module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Shared.GvgoodSub
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# bfs-agents / dispersed: with two fragments and a connected graph every root sees an outgoing edge (GuessVisitStepOut.lean, gvStep_out) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_out` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Every agent whose root is `r` lies in the subtree of `r`. -/
theorem gvOut_subtree (w : GraphAgentInstance) (L B ph : ℕ) (hg : GvGood w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd) :
    ∀ (m : ℕ) (j : Fin w.team), dd j = m →
      Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j (rt j) := by
  exact gvForest_sub w L B ph hg rt dd hf

/-- With two fragments and a connected graph every root sees an outgoing edge. -/
theorem gvStep_out (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ) (hm : GvMwoe w rt lb lp)
    (aw ap : Fin w.team → WithTop ℕ) (ao : Fin w.team → Bool)
    (hca : GvCast w L B ph lb aw ap ao) :
    ∀ i : Fin w.team, (gvSt w L B (ph * gvPhi B) i).par = none → aw i ≠ ⊤ ∧ ao i = true := by
  intro i hi
  obtain ⟨hw, -, -, -, -, -, -, hg, hcard⟩ := hc
  obtain ⟨⟨-, -, -, -, hinj, hconn, -⟩, hteam⟩ := hw
  have hbij : Function.Bijective w.start :=
    (Fintype.bijective_iff_injective_and_card w.start).2 ⟨hinj, by simp [hteam]⟩
  obtain ⟨ag, hag⟩ : ∃ ag : Fin w.n → Fin w.team, ∀ v, w.start (ag v) = v :=
    ⟨_, Function.surjInv_eq hbij.2⟩
  have hag' : ∀ j, ag (w.start j) = j := fun j => hinj (hag _)
  have hri : rt i = i := ((hf i).2.2.1 hi).1
  obtain ⟨r', hr'm, hr'i⟩ := Finset.exists_mem_ne (s := gvRoots w L B (ph * gvPhi B)) (by omega) i
  have hr'p : (gvSt w L B (ph * gvPhi B) r').par = none := (Finset.mem_filter.mp hr'm).2
  have hrr' : rt r' = r' := ((hf r').2.2.1 hr'p).1
  -- the boundary edge of the tree of `i`
  obtain ⟨d, -, hdS, hdT⟩ := (hconn.preconnected (w.start i) (w.start r')).some.exists_boundary_dart
    {v | rt (ag v) = i} (by simp [hag', hri]) (by simp [hag', hrr', hr'i])
  obtain ⟨p, hp, hpn⟩ := (w.compat _ _).mp d.adj
  set j := ag d.toProd.1
  set j' := ag d.toProd.2
  have hj : rt j = i := hdS
  have hj' : rt j' ≠ i := hdT
  have hlb : lb j ≠ ⊤ := by
    have := (hm j).1 p j' (by rw [hag]; exact hp) (by rw [hag, hag]; exact hpn)
      (by rw [hj]; exact hj')
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top) this
  have hsub : Relation.ReflTransGen (GvPar w L B (ph * gvPhi B)) j i := by
    rw [← hj]; exact gvOut_subtree w L B ph hg rt dd hf _ j rfl
  refine ⟨ne_top_of_le_ne_top hlb ((hca i).1 j hsub), ?_⟩
  exact ((hca i).2.2.2.2).mpr ⟨j, hsub, hlb⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
