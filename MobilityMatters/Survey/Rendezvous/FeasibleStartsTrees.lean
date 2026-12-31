module

public import MobilityMatters.Survey.Rendezvous.FeasibleStarts
public import MobilityMatters.Survey.Rendezvous.Models.AnonymousTreesSimultaneous
public import MobilityMatters.Assemble.GraphAgents.PerfectlySymmetrizable
public import MobilityMatters.Survey.Rendezvous.FeasibleStartsLeafCentre

@[expose] public section

/-!
# Non-vacuity of `model_anonymous_trees_simultaneous_feasible` (hub task #105 (iii), #880 W2)

`model_anonymous_trees_simultaneous_feasible` (`CoverageModels.lean`) is
`model_anonymous_trees_simultaneous.excluding fun _ w => ¬ PerfectlySymmetrizable w`; its `admits`
and `Solves` at `w` are those of `model_anonymous_trees_simultaneous` together with
`¬ PerfectlySymmetrizable w` (`Model.excluding`).  This file states them unfolded, so that it does
not import `CoverageModels.lean` (closure budget).  On the 3-node path `pathLeafCentre` (a leaf
and the centre; an automorphism preserves degrees, so they are not perfectly symmetrizable),
some algorithm is admitted and meets.  A candidate: "at a node of degree `1` take port `0`,
otherwise stay".

Hub task #3102.  The program is `FeasibleStartsLeafCentre.leafProgram` (task #3100: two anonymous
agents, one state, no register, silent), reused, not redefined.  Every active agent ends its round
at the centre (`FeasibleStartsLeafCentre.leaf_pos_succ`); under the synchronous scheduler of the
variant both agents are active in round `0`, so both are at the centre at round `1`.

Not perfectly symmetrizable ([Fraigniaud2013Delays] Definition 1.2, PDF p.2): an automorphism `f`
of the path `0 - 1 - 2` with `f 0 = 1` maps the edges `{0,1}`, `{1,2}` to edges, so `f 1` is a leaf
and `f 2` is the centre `= f 0`, against injectivity (the port labelling plays no role).  The
path is a tree (`pathGraph_three_isTree`: connected, with two edges), so the instance is
admitted by the tree topology of the variant.

| source | Lean | status |
|---|---|---|
| leaf and centre not perfectly symmetrizable ([Fraigniaud2013Delays] Def 1.2, p.2) | `not_perfectlySymmetrizable_pathLeafCentre` | PROVED |
| the 3-node path is a tree | `pathGraph_three_isTree` | PROVED |
| `pathLeafCentre` is a well-formed instance of the variant (a tree) | `trees_instanceOk` | PROVED |
| non-vacuity (iii), [Fraigniaud2013Delays] Fact 1.1 (p.2) reading | `trees_simultaneous_solves_pathLeafCentre` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-- The leaf and the centre of the 3-node path are not perfectly symmetrizable
([Fraigniaud2013Delays] Definition 1.2). -/
theorem not_perfectlySymmetrizable_pathLeafCentre : ¬ PerfectlySymmetrizable pathLeafCentre := by
  rintro ⟨_, _, _, f, _, hf⟩
  have hn : pathLeafCentre.n = 3 := rfl
  have hadj : ∀ x y : Fin pathLeafCentre.n,
      pathLeafCentre.H.Adj x y ↔ (x.val + 1 = y.val ∨ y.val + 1 = x.val) := by
    intro x y
    exact SimpleGraph.pathGraph_adj
  let x0 : Fin pathLeafCentre.n := ⟨0, by decide⟩
  let x1 : Fin pathLeafCentre.n := ⟨1, by decide⟩
  let x2 : Fin pathLeafCentre.n := ⟨2, by decide⟩
  have hf' : (f x0).val = 1 := congrArg Fin.val hf
  have h01 := (hadj _ _).mp (f.map_adj_iff.mpr ((hadj x0 x1).mpr (Or.inl rfl)))
  have h12 := (hadj _ _).mp (f.map_adj_iff.mpr ((hadj x1 x2).mpr (Or.inl rfl)))
  have h20 : (f x2).val ≠ (f x0).val := fun h =>
    absurd (congrArg Fin.val (f.injective (Fin.ext h))) (by decide)
  have := (f x1).isLt
  have := (f x2).isLt
  omega

/-- **The 3-node path is a tree**: it is connected, and it has `2 = 3 - 1` edges
(`SimpleGraph.isTree_iff_connected_and_card`). -/
theorem pathGraph_three_isTree : (SimpleGraph.pathGraph 3).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected 2, ?_⟩
  let _ : DecidableRel (SimpleGraph.pathGraph 3).Adj :=
    fun _ _ => decidable_of_iff _ SimpleGraph.pathGraph_adj.symm
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide

/-- `pathLeafCentre` is a well-formed instance of `anonymous_trees_simultaneous`: the 3-node path
is a tree. -/
theorem trees_instanceOk :
    parts_anonymous_trees_simultaneous.instanceOk axes_anonymous_trees_simultaneous
      pathLeafCentre :=
  ⟨(by decide : 1 ≤ 2), trivial, fun _ => Nat.zero_lt_two,
    ⟨by decide, le_rfl, fun _ => rfl⟩, trivial, pathGraph_three_isTree,
    fun _ => SimpleGraph.pathGraph_connected 2,
    fun _ _ _ huv => huv.symm, (by decide : 1 ≤ 2), ComposeFacts.finite_ok _, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- **Non-vacuity (iii)**: an algorithm admitted by and meeting in
`model_anonymous_trees_simultaneous` on `pathLeafCentre`. -/
theorem trees_simultaneous_solves_pathLeafCentre :
    ∃ alg : model_anonymous_trees_simultaneous.Algo,
      model_anonymous_trees_simultaneous.admits alg pathLeafCentre ∧
        model_anonymous_trees_simultaneous.Solves alg pathLeafCentre := by
  refine ⟨⟨FeasibleStartsLeafCentre.leafAlgorithm,
    fun _ => FeasibleStartsLeafCentre.leafProgram_silent⟩, ⟨rfl, trees_instanceOk⟩, ?_⟩
  refine ⟨rfl, ⟨fun _ => FeasibleStartsLeafCentre.leafProgram_silent, ?_⟩,
    fun h => absurd (h : Assemble.GraphAgents.GraphAgentFamily.rendezvous = .exploration)
      (by decide), fun _ => rfl, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨r, -, rfl⟩
    exact (Assemble.GraphAgents.GraphAgentProgram.regBits_of_not_usesReg _ rfl r).le
  · intro h e hT h0 hok
    have hT' : ∀ t, e.sched t = Set.univ := hT
    have hstep : ∀ t i, e.FollowsStep t i := hok.1
    let a : Fin FeasibleStartsLeafCentre.leafProgram.agents := ⟨0, by decide⟩
    let b : Fin FeasibleStartsLeafCentre.leafProgram.agents := ⟨1, by decide⟩
    have ha : a ∈ e.sched 0 := by rw [hT' 0]; exact Set.mem_univ _
    have hb : b ∈ e.sched 0 := by rw [hT' 0]; exact Set.mem_univ _
    exact ⟨1, a, b, Fin.ne_of_val_ne Nat.zero_ne_one,
      (FeasibleStartsLeafCentre.leaf_pos_succ e 0 a (hstep 0 a) ha).trans
        (FeasibleStartsLeafCentre.leaf_pos_succ e 0 b (hstep 0 b) hb).symm⟩

end MobilityMatters.Survey.Rendezvous.FeasibleStartsTrees
