module

public import MobilityMatters.Assemble.DecidingAgentsVerify
public import MobilityMatters.Survey.DecidingAgents.Models.Base
public import MobilityMatters.Survey.DecidingAgents.Models.Single
public import MobilityMatters.Survey.DecidingAgents.Models.SingleMap
public import MobilityMatters.Survey.DecidingAgents.Models.SingleSize
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The concrete decision problems of [Fraigniaud2017Decidability]: `path`, `tree`, `#nodes`

LEMMA MODULE (task #191, step 2, 18 Nov 2026; APPROVAL #191 of 18 Nov 2026). The impossibility
rows of the variants `base` and `single` of the family `deciding-agents` are restated
(coordinator, step 2b, `scripts/formalize.py`; statement previews in
`Formalization/Previews/DecidingAgents/{Base,Single}.lean`) as `QuestionOnT` over the concrete
model, on the class of instances whose problem is one of the concrete problems below and whose
graph is simple (engine findings D1, D2 of the engine `decide`). This module gives the problems
and the non-vacuity of those classes. It proves no impossibility (brief item 3).

Source: Fraigniaud & Pelc, "Decidability classes for mobile agents computing", arXiv 1011.2719
(`papers/Fraigniaud2017Decidability.arxiv.pdf`), printed pages.
* p.2, §2.1: "Agents operate in simple undirected connected graphs without node labels."
* p.3: an instance is `(G, S, Id, w)`; "`#nodes = {(G, S, Id, n) : |V(G)| = n}`, where agents are
  provided with the integer `n`"; "the (input-free) decision problem `tree = {(G, S, Id, ε) : G is
  a tree}`".
* p.4: "neither `#nodes` nor `tree` belongs to MAD (even `path = {(G, S, Id, ε) : G is a path}` is
  not in MAD ...)".

## What is defined

* `PGraph.graph g`: the simple graph underlying the port graph (`SimpleGraph.fromRel g.Adj`, the
  graph whose diameter the assembler reads); `graphIso`: a port-preserving isomorphism of
  configurations is an isomorphism of these graphs.
* `pathProb`, `treeProb`, `nodesProb`: the problems `path`, `tree` and `#nodes`, each with its
  invariance under port-preserving isomorphisms (the `Problem` subtype). The input-free problems
  require the empty input `ε = []` at every agent, as the paper writes them.
* `met_{path,tree,nodes}_{base,single}`: `QuestionOnT.Met` for each restated class
  (`w.prob = P ∧ w.c.g.Simple`): a lone agent at the node of the one-node graph, which is a path
  and a tree, with the input `ε` (resp. `natBits 1`), is decided by the program that says yes at
  once.
* `sanity ax k`: in the assembled model of any axes admitting `k ≥ 1` agents, some algorithm
  solves an admitted instance and some algorithm fails on one (the sanity facts of the brief).
* (task #192, step 2, ruling of 18 Nov 2026 on CONTRACT #192) `PIso g h`: a port-preserving
  isomorphism of port graphs (the graph part of `Config.Iso`, `isoGraph`), with `refl`, `symm`,
  `trans`; `isoProb H`: the problem "the graph is `H`" ([Fraigniaud2017Decidability], p.13:
  `map = {(G, S, Id, H) : G = H}`, here with `H` fixed and no input read), with its invariance;
  `met_iso_single_size H`: for every valid, connected, simple `H` the restated single-size class
  `w.prob = isoProb H ∧ w.c.g.Simple` is met (a lone agent on `H` itself, `yesProg`);
  `met_simple_single_map`: the single-map class `w.c.g.Simple` is met (`oneNode`);
  `sanity_single_map`, `sanity_single_size`: the two sanity facts of #192.
* (hub task 346) `fin_one_eq` is deprecated in favour of `Subsingleton.elim`; the `isoProb`
  docstring records that the single-size impossibility also holds for plain-graph isomorphism.
  `PIso` is kept as is: it is the graph part of `Config.Iso` (`isoGraph` derives it), and
  `Config.Iso` relates configurations (team, starts, inputs), so `PIso` cannot be defined as a
  special case of it without changing `isoProb`'s definition, which `#342` and the generated
  statements read.

## Fidelity notes

* `PGraph.Simple` is the definition of `Assemble/DecidingAgentsVerify.lean` (task #67), reused;
  under it `PGraph.graph` has the paper's edges, one per port pair.
* "`G` is a path" is `PGraph.graph g ≃g pathGraph m` for some `m`; "`G` is a tree" is Mathlib's
  `IsTree` of `PGraph.graph g`.
-/

namespace MobilityMatters.Survey.DecidingAgents.Problems

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models

/-- The simple graph underlying a port graph. -/
def PGraph.graph (g : PGraph) : SimpleGraph (Fin g.n) := SimpleGraph.fromRel g.Adj

/-- The adjacency of port graphs is preserved by a port-preserving isomorphism. -/
theorem adj_iff_of_iso {c c' : Config} (h : Config.Iso c c') (v w : Fin c.g.n) :
    c'.g.Adj (h.e v) (h.e w) ↔ c.g.Adj v w := by
  constructor
  · rintro ⟨p, hp, hpw⟩
    rw [h.deg] at hp
    refine ⟨p, hp, h.e.injective ?_⟩
    rw [← h.nbr v p hp, hpw]
  · rintro ⟨p, hp, hpw⟩
    exact ⟨p, by rw [h.deg]; exact hp, by rw [h.nbr v p hp, hpw]⟩

/-- A port-preserving isomorphism of configurations is an isomorphism of the underlying
simple graphs. -/
def graphIso {c c' : Config} (h : Config.Iso c c') : PGraph.graph c.g ≃g PGraph.graph c'.g where
  toEquiv := h.e
  map_rel_iff' := by
    intro v w
    simp only [PGraph.graph, SimpleGraph.fromRel_adj, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, adj_iff_of_iso h]

/-- Isomorphic configurations have the same number of nodes. -/
theorem n_eq_of_iso {c c' : Config} (h : Config.Iso c c') : c.g.n = c'.g.n := by
  simpa using Fintype.card_congr h.e

/-- **The problem `path`** ([Fraigniaud2017Decidability], p.4): every agent has the empty input
`ε` and the graph is a path. -/
def pathProb : Problem :=
  ⟨fun c => (∀ i, c.inputs i = []) ∧ ∃ m, Nonempty (PGraph.graph c.g ≃g SimpleGraph.pathGraph m),
    by
      rintro c c' ⟨h⟩
      constructor
      · rintro ⟨hin, m, ⟨f⟩⟩
        refine ⟨fun i => ?_, m, ⟨(graphIso h).symm.trans f⟩⟩
        obtain ⟨j, rfl⟩ := h.σ.surjective i
        rw [h.inputs, hin]
      · rintro ⟨hin, m, ⟨f⟩⟩
        exact ⟨fun i => by rw [← h.inputs i, hin], m, ⟨(graphIso h).trans f⟩⟩⟩

/-- **The problem `tree`** ([Fraigniaud2017Decidability], p.3, input-free): every agent has the
empty input `ε` and the graph is a tree. -/
def treeProb : Problem :=
  ⟨fun c => (∀ i, c.inputs i = []) ∧ (PGraph.graph c.g).IsTree,
    by
      rintro c c' ⟨h⟩
      show (_ ∧ _) ↔ (_ ∧ _)
      rw [(graphIso h).isTree_iff]
      constructor
      · rintro ⟨hin, ht⟩
        refine ⟨fun i => ?_, ht⟩
        obtain ⟨j, rfl⟩ := h.σ.surjective i
        rw [h.inputs, hin]
      · rintro ⟨hin, ht⟩
        exact ⟨fun i => by rw [← h.inputs i, hin], ht⟩⟩

/-- **The problem `#nodes`** ([Fraigniaud2017Decidability], p.3): every agent is given the same
integer `m`, and the graph has `m` nodes. `natBits m` (the binary string of `m`, from
`Assemble/DecidingAgentsVerify.lean`) encodes the paper's integer `n` as the input string in
`{0,1}*` (p.3: inputs are binary strings). -/
def nodesProb : Problem :=
  ⟨fun c => ∃ m, (∀ i, c.inputs i = natBits m) ∧ c.g.n = m,
    by
      rintro c c' ⟨h⟩
      constructor
      · rintro ⟨m, hin, hn⟩
        refine ⟨m, fun i => ?_, (n_eq_of_iso h).symm.trans hn⟩
        obtain ⟨j, rfl⟩ := h.σ.surjective i
        rw [h.inputs, hin]
      · rintro ⟨m, hin, hn⟩
        exact ⟨m, fun i => by rw [← h.inputs i, hin], (n_eq_of_iso h).trans hn⟩⟩

/-! ## Non-vacuity -/

/-- Any two elements `a b : Fin 1` are equal, since `Fin 1` has a single element. Deprecated (hub task 346): use `Subsingleton.elim`. Kept so that no declaration is removed. -/
@[deprecated "use `Subsingleton.elim`" (since := "2026-11-20")]
theorem fin_one_eq (a b : Fin 1) : a = b := Subsingleton.elim a b

/-- One node, no port. -/
def oneNode : PGraph := ⟨1, fun _ => 0, fun v _ => v, fun _ _ => 0⟩

/-- `oneNode` is valid (`PGraph.Valid`): every node has degree `0`, so there is no port `p` with `p < oneNode.deg v`, and the port round-trip conditions of `Valid` hold vacuously. -/
theorem oneNode_valid : oneNode.Valid := fun _ p hp => absurd hp (Nat.not_lt_zero p)
/-- `oneNode` is simple (`PGraph.Simple`): every node has degree `0`, so there is no port `p` with `p < oneNode.deg v`, and the no-loop and distinct-port conditions of `Simple` hold vacuously. -/
theorem oneNode_simple : oneNode.Simple := fun _ p hp => absurd hp (Nat.not_lt_zero p)
/-- `oneNode` is connected (`PGraph.Connected`): its number of nodes is `1`, hence positive, and any two nodes `v w : Fin 1` are equal, so they are joined by the reflexive `Relation.ReflTransGen`. -/
theorem oneNode_connected : oneNode.Connected := ⟨Nat.one_pos, fun v w => by
  have : v = w := Subsingleton.elim (α := Fin 1) v w
  subst this; exact Relation.ReflTransGen.refl⟩

/-- `k` agents at the node of `oneNode`, each with input `x`, identifiers `0, …, k-1`. -/
def teamInst (k : ℕ) (P : Problem) (x : List Bool) : DInstance :=
  ⟨P, ⟨oneNode, k, fun _ => ⟨0, Nat.one_pos⟩, fun _ => x⟩, fun i => i.val⟩

/-- A lone agent at the node of `oneNode`, with input `x`. -/
abbrev loneInst (P : Problem) (x : List Bool) : DInstance := teamInst 1 P x

/-- Says yes in its first step. -/
def yesProg : Program := ⟨fun _ _ _ => 0, fun _ _ => (0, none, some true)⟩

/-- The decision component after one `moveAgent` step: it is `a.dec.or out`, so a decision already made in `a.dec` is kept and otherwise `out` is taken. The graph `g`, the new state `st` and the move `mv` do not affect the decision. -/
theorem moveAgent_dec (g : PGraph) (a : AState g.n) (st : ℕ) (mv : Option ℕ)
    (out : Option Bool) :
    (moveAgent g a st mv out).dec = a.dec.or out := by
  unfold moveAgent
  cases a.dec <;> cases mv <;> simp <;> split <;> rfl

/-- In the run of `yesProg` from knowledge `know` on configuration `c` with identifiers `ids`, every agent `i` is undecided (`none`) at round `t = 0` and has decided `some true` at every round `t + 1`. -/
theorem yesProg_dec (know : Know) (c : Config) (ids : Fin c.k → ℕ) :
    ∀ t i, (run yesProg know c ids t i).dec = (if t = 0 then none else some true)
  | 0, _ => rfl
  | t + 1, i => by
    show (stepAll yesProg c (run yesProg know c ids t) i).dec = _
    have h := yesProg_dec know c ids t i
    simp only [stepAll, moveAgent_dec, h]
    split <;> rfl

/-- On a yes-instance, the program that says yes at once decides it. -/
theorem yesProg_decides (ax : DecideAxes) (w : DInstance) (hw : w.prob.1 w.c) :
    Decides ax (fun _ => yesProg) w := by
  refine ⟨fun i => ⟨1, ?_⟩, fun _ i t b h => ?_, fun h => absurd hw h⟩
  · simp [runOf, yesProg_dec]
  · have := yesProg_dec (knowOf ax w.c) w.c w.ids t i
    simp only [runOf] at h; rw [this] at h; split at h <;> simp_all

/-- `teamInst k P x` is a well-formed instance (`InstanceOk ax`) whenever the axes admit `k` agents (`h : ax.team.ok k`): the graph is `oneNode`, hence valid and connected, the team size is `k` by `h`, and the identifiers `fun i => i.val` are injective. -/
theorem teamInst_ok (ax : DecideAxes) (k : ℕ) (h : ax.team.ok k) (P : Problem) (x : List Bool) :
    InstanceOk ax (teamInst k P x) :=
  ⟨oneNode_valid, oneNode_connected, h, fun _ _ hab => Fin.ext hab⟩

/-- `loneInst P x` is a well-formed instance (`InstanceOk ax`) whenever the axes admit one agent (`h : ax.team.ok 1`); this is `teamInst_ok` at `k = 1`, since `loneInst` is `teamInst 1`. -/
theorem loneInst_ok (ax : DecideAxes) (h : ax.team.ok 1) (P : Problem) (x : List Bool) :
    InstanceOk ax (loneInst P x) :=
  teamInst_ok ax 1 h P x

/-- The class `Q` over the assembled model `assemble ax decidingGoal` is met (`QuestionOnT.Met`, bound `.finite`) from a lone-agent witness: the axes admit one agent (`h`), the witness `loneInst P x` satisfies `Q` (`hQ`) and the problem `P` on its configuration (`hP : P.1 (loneInst P x).c`). The witness algorithm is `yesProg`, which decides every yes-instance (`yesProg_decides`), and the witness instance is well formed by `loneInst_ok`. -/
theorem met_of_lone (ax : DecideAxes) (h : ax.team.ok 1) (Q : DInstance → Prop) (P : Problem)
    (x : List Bool) (hQ : Q (loneInst P x)) (hP : P.1 (loneInst P x).c) :
    QuestionOnT.Met (assemble ax decidingGoal) Q .finite :=
  ⟨fun _ => yesProg, 0, loneInst P x, ⟨loneInst_ok ax h P x, trivial⟩, hQ,
    loneInst_ok ax h P x, yesProg_decides ax _ hP⟩

/-- The underlying simple graph `PGraph.graph oneNode` is a tree (`SimpleGraph.IsTree`): its vertex type `Fin oneNode.n` is a subsingleton (`Fin 1`) and nonempty, so a subsingleton graph is a tree. -/
theorem oneNode_isTree : (PGraph.graph oneNode).IsTree := by
  have : Subsingleton (Fin oneNode.n) := inferInstanceAs (Subsingleton (Fin 1))
  have : Nonempty (Fin oneNode.n) := inferInstanceAs (Nonempty (Fin 1))
  exact SimpleGraph.IsTree.of_subsingleton

/-- The underlying simple graph `PGraph.graph oneNode` is isomorphic to `SimpleGraph.pathGraph 1`: the identity equivalence on `Fin 1` works, since both graphs have no edges (`oneNode` has degree `0` everywhere). -/
theorem oneNode_path : Nonempty (PGraph.graph oneNode ≃g SimpleGraph.pathGraph 1) := by
  refine ⟨⟨Equiv.refl _, ?_⟩⟩
  intro a b
  have : a = b := Subsingleton.elim (α := Fin 1) a b
  subst this
  simp [PGraph.graph]

/-- The configuration of `loneInst pathProb []` is a yes-instance of `pathProb`: its sole agent has the empty input `[]`, and its graph `oneNode` is a path, with witness `m = 1` given by `oneNode_path`. -/
theorem pathProb_lone : pathProb.1 (loneInst pathProb []).c := ⟨fun _ => rfl, 1, oneNode_path⟩
theorem treeProb_lone : treeProb.1 (loneInst treeProb []).c := ⟨fun _ => rfl, oneNode_isTree⟩
theorem nodesProb_lone : nodesProb.1 (loneInst nodesProb (natBits 1)).c := ⟨1, fun _ => rfl, rfl⟩

/-- The program that never decides. -/
def silentProg : Program := ⟨fun _ _ _ => 0, fun _ _ => (0, none, none)⟩

theorem silentProg_dec (know : Know) (c : Config) (ids : Fin c.k → ℕ) :
    ∀ t i, (run silentProg know c ids t i).dec = none
  | 0, _ => rfl
  | t + 1, i => by
    show (stepAll silentProg c (run silentProg know c ids t) i).dec = _
    simp only [stepAll, moveAgent_dec, silentProg_dec know c ids t i]
    rfl

/-- **Sanity facts** (brief, step 1): in the assembled model of axes admitting `k ≥ 1` agents,
some algorithm solves an admitted instance (the yes-program, `k` agents at the one node, the
trivial problem), and not every algorithm does (the silent program on the same instance). -/
theorem sanity (ax : DecideAxes) (k : ℕ) (hk : 1 ≤ k) (h : ax.team.ok k) :
    (∃ alg w, (assemble ax decidingGoal).admits alg w ∧ (assemble ax decidingGoal).Solves alg w) ∧
    (∃ alg w, (assemble ax decidingGoal).admits alg w ∧
      ¬ (assemble ax decidingGoal).Solves alg w) := by
  let triv : Problem := ⟨fun _ => True, fun _ _ _ => Iff.rfl⟩
  have hw := teamInst_ok ax k h triv []
  refine ⟨⟨fun _ => yesProg, teamInst k triv [], hw, hw, yesProg_decides ax _ trivial⟩,
    ⟨fun _ => silentProg, teamInst k triv [], hw, fun hs => ?_⟩⟩
  obtain ⟨t, ht⟩ := hs.2.1 ⟨0, hk⟩
  exact ht (silentProg_dec _ _ _ t _)

theorem sanity_base :
    (∃ alg w, model_base.admits alg w ∧ model_base.Solves alg w) ∧
    (∃ alg w, model_base.admits alg w ∧ ¬ model_base.Solves alg w) :=
  sanity axes_base 1 le_rfl (show 1 ≤ 1 from le_rfl)

theorem sanity_single :
    (∃ alg w, model_single.admits alg w ∧ model_single.Solves alg w) ∧
    (∃ alg w, model_single.admits alg w ∧ ¬ model_single.Solves alg w) :=
  sanity axes_single 1 le_rfl rfl

/-! ## The restated classes are met (`QuestionOnT.Met`) -/

theorem met_path_base :
    QuestionOnT.Met model_base (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple) .finite :=
  met_of_lone axes_base (show 1 ≤ 1 from le_rfl) _ pathProb [] ⟨rfl, oneNode_simple⟩ pathProb_lone

theorem met_tree_base :
    QuestionOnT.Met model_base (fun w : DInstance => w.prob = treeProb ∧ w.c.g.Simple) .finite :=
  met_of_lone axes_base (show 1 ≤ 1 from le_rfl) _ treeProb [] ⟨rfl, oneNode_simple⟩ treeProb_lone

theorem met_nodes_base :
    QuestionOnT.Met model_base (fun w : DInstance => w.prob = nodesProb ∧ w.c.g.Simple) .finite :=
  met_of_lone axes_base (show 1 ≤ 1 from le_rfl) _ nodesProb (natBits 1) ⟨rfl, oneNode_simple⟩
    nodesProb_lone

theorem met_path_single :
    QuestionOnT.Met model_single (fun w : DInstance => w.prob = pathProb ∧ w.c.g.Simple) .finite :=
  met_of_lone axes_single rfl _ pathProb [] ⟨rfl, oneNode_simple⟩ pathProb_lone

theorem met_tree_single :
    QuestionOnT.Met model_single (fun w : DInstance => w.prob = treeProb ∧ w.c.g.Simple) .finite :=
  met_of_lone axes_single rfl _ treeProb [] ⟨rfl, oneNode_simple⟩ treeProb_lone

theorem met_nodes_single :
    QuestionOnT.Met model_single (fun w : DInstance => w.prob = nodesProb ∧ w.c.g.Simple)
      .finite :=
  met_of_lone axes_single rfl _ nodesProb (natBits 1) ⟨rfl, oneNode_simple⟩ nodesProb_lone

/-! ## The problem "`G` is a given graph" (task #192) -/

/-- A **port-preserving isomorphism of port graphs** (the graph part of `Config.Iso`). -/
structure PIso (g h : PGraph) where
  e : Fin g.n ≃ Fin h.n
  deg : ∀ v, h.deg (e v) = g.deg v
  nbr : ∀ v p, p < g.deg v → h.nbr (e v) p = e (g.nbr v p)
  back : ∀ v p, p < g.deg v → h.back (e v) p = g.back v p

/-- The identity. -/
def PIso.refl (g : PGraph) : PIso g g :=
  ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The inverse. -/
def PIso.symm {g h : PGraph} (f : PIso g h) : PIso h g where
  e := f.e.symm
  deg v := by rw [← f.deg, Equiv.apply_symm_apply]
  nbr v p hp := by
    have hp' : p < g.deg (f.e.symm v) := by rw [← f.deg, Equiv.apply_symm_apply]; exact hp
    apply f.e.injective
    rw [Equiv.apply_symm_apply, ← f.nbr _ p hp', Equiv.apply_symm_apply]
  back v p hp := by
    have hp' : p < g.deg (f.e.symm v) := by rw [← f.deg, Equiv.apply_symm_apply]; exact hp
    rw [← f.back _ p hp', Equiv.apply_symm_apply]

/-- The composition. -/
def PIso.trans {g h k : PGraph} (f : PIso g h) (f' : PIso h k) : PIso g k where
  e := f.e.trans f'.e
  deg v := by simp only [Equiv.trans_apply, f'.deg, f.deg]
  nbr v p hp := by
    simp only [Equiv.trans_apply]
    rw [f'.nbr _ p (by rw [f.deg]; exact hp), f.nbr v p hp]
  back v p hp := by
    simp only [Equiv.trans_apply]
    rw [f'.back _ p (by rw [f.deg]; exact hp), f.back v p hp]

/-- The graph part of a port-preserving isomorphism of configurations. -/
def isoGraph {c c' : Config} (h : Config.Iso c c') : PIso c.g c'.g :=
  ⟨h.e, h.deg, h.nbr, h.back⟩

/-- **The problem "`G` is the graph `H`"** ([Fraigniaud2017Decidability], p.13: the problem
`map = {(G, S, Id, H) : G = H}`, with the graph `H` fixed instead of given as input): the graph of
the configuration is port-preservingly isomorphic to `H`. It reads no input and no start node.

The paper's `G = H` is read here as port-preserving isomorphism. The impossibility of the restated
single-size rows (`∃ H`, hub task 346) does not depend on this reading: it also holds for
plain-graph isomorphism (`PGraph.graph c.g ≃g PGraph.graph H`), because its witnesses
`trianglesG` (yes) and `hexG` (no) are not isomorphic as plain graphs either
(`RestatedProofsSingle.hex_not_graphIso_triangles`: `trianglesG` has a triangle, `hexG` has
none), and the lone agent's run is the same on both (`Proofs.equal_size_simulation`). -/
def isoProb (H : PGraph) : Problem :=
  ⟨fun c => Nonempty (PIso c.g H), by
    rintro c c' ⟨h⟩
    exact ⟨fun ⟨f⟩ => ⟨(isoGraph h).symm.trans f⟩, fun ⟨f⟩ => ⟨(isoGraph h).trans f⟩⟩⟩

/-- A lone agent at node `0` of the graph `H`, with the empty input. -/
def hostInst (P : Problem) (H : PGraph) (hn : 0 < H.n) : DInstance :=
  ⟨P, ⟨H, 1, fun _ => ⟨0, hn⟩, fun _ => []⟩, fun i => i.val⟩

theorem hostInst_ok (ax : DecideAxes) (h : ax.team.ok 1) (P : Problem) (H : PGraph)
    (hv : H.Valid) (hc : H.Connected) : InstanceOk ax (hostInst P H hc.1) :=
  ⟨hv, hc, h, fun _ _ hab => Fin.ext hab⟩

/-- **Non-vacuity of the restated single-size rows**: for every valid, connected, simple `H`,
the class `w.prob = isoProb H ∧ w.c.g.Simple` of `model_single_size` is met (a lone agent on `H`
itself, decided by the program that says yes at once). -/
theorem met_iso_single_size (H : PGraph) (hv : H.Valid) (hc : H.Connected) (hs : H.Simple) :
    QuestionOnT.Met model_single_size
      (fun w : DInstance => w.prob = isoProb H ∧ w.c.g.Simple) .finite :=
  ⟨fun _ => yesProg, 0, hostInst (isoProb H) H hc.1,
    ⟨hostInst_ok axes_single_size rfl _ H hv hc, trivial⟩, ⟨rfl, hs⟩,
    hostInst_ok axes_single_size rfl _ H hv hc,
    yesProg_decides axes_single_size _ ⟨PIso.refl H⟩⟩

/-- **Non-vacuity of the restated single-map row**: the class of simple graphs of
`model_single_map` is met (a lone agent on `oneNode`). -/
theorem met_simple_single_map :
    QuestionOnT.Met model_single_map (fun w : DInstance => w.c.g.Simple) .finite :=
  met_of_lone axes_single_map rfl _ (isoProb oneNode) [] oneNode_simple
    ⟨PIso.refl oneNode⟩

theorem sanity_single_map :
    (∃ alg w, model_single_map.admits alg w ∧ model_single_map.Solves alg w) ∧
    (∃ alg w, model_single_map.admits alg w ∧ ¬ model_single_map.Solves alg w) :=
  sanity axes_single_map 1 le_rfl rfl

theorem sanity_single_size :
    (∃ alg w, model_single_size.admits alg w ∧ model_single_size.Solves alg w) ∧
    (∃ alg w, model_single_size.admits alg w ∧ ¬ model_single_size.Solves alg w) :=
  sanity axes_single_size 1 le_rfl rfl

end MobilityMatters.Survey.DecidingAgents.Problems
