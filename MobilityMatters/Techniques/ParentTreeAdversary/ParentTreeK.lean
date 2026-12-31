module

public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Techniques.ParentTreeAdversary.ParentTree

@[expose] public section

/-!
# Collaborative exploration, `tree_global`: parent-array trees with a team of `k` agents (subtask of hub task 465)

[Disser2020General] Thm 2.1 (p.4, proof pp.9-10) runs the revealer of Lemma 4.1 (pp.6-9) against
a team of `k` agents, `1 ≤ k ≤ n log^c n` (`k` may exceed `n`).  The parent-array trees of
`TreeNAgents/ParentTree.lean` (hub task 474: `ParentOk`, `ptGraph`, `ptH`, `ptCompat`, `lvl`,
port bound `n`) are reused; only the team changes: `ptInstK` has `k` agents at the root, labels
`0, …, k - 1`.  The run lemmas are those of `TreeNAgents/ParentTreeRun.lean` (hub task 475) for
the team `k` and the variant `tree_global` (whose parts differ from `tree_n_agents` only in the
team meaning, `Team.Any`).

Moved here from `Survey/CollaborativeExploration/TreeGlobal/ParentTreeK.lean` (same names and namespace, hub task
7299), so that dispersion files can import it; `ptInstK_ok` (with `N = n` the instance is admitted by the variant)
stays there.  The run starts from `revealInitialConf`.

Lemmas: `ptPosK_zero`, `ptPosK_step`, `ptPosK_extend` (indistinguishability: extending the tree
below a set `S` that the old run avoids before `T` does not change the run up to `T`).
`ptInstK_depth` is proved here from `ptInst_dist` (hub task 474).

## Results

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.1 p.4: the instance is a tree on `n` nodes, team `k ≥ 1` at the root | `ptH_isTree` here; `ptInstK_ok` in the family file | PROVED |
| depth = largest level | `ptInstK_depth` | PROVED (from `ptInst_dist`, hub task 474) |
| Sect. 3 pp.5-6: all agents start at the root | `ptPosK_zero` | PROVED |
| one synchronous round moves an agent along at most one edge | `ptPosK_step` (via `ptNbr_cases`) | PROVED |
| Sect. 3 pp.5-6, Lemma 4.1 pp.6-9: indistinguishability for the revealer | `ptPosK_extend` (via `look_old`, `round_old`) | PROVED |

`ptPosK_extend` is a simulation of the two canonical runs.  Off `S` an old node has the same
children (`kids_old`: the new nodes come after index `N`, so they hang only below `S` or below
new nodes), hence the same degree, ports (`ptNbr_old`) and reverse ports (`ptRev_old`: a node's
index among its parent's children is unchanged, new children come last), the same label and the
same co-located agents; so the views agree (`look_old`), and so do the outputs of *Compute* and
the moves (`round_old`).  The four lemmas use only the definitions of hub task 474's file; its
unproved lemmas enter only as the proof fields of `ptGraph` and `ptCompat` carried by the
instance, and `ptInstK_depth` uses `ptInst_dist`.  The file is final once hub task 474 is done.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- The instance: the tree of the parent array, `k` agents at the root, labels `0, …, k - 1`,
visible node labels, port bound `n`. -/
noncomputable def ptInstK (n N k : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N)
    (hNn : N ≤ n) (hk : 1 ≤ k) : GraphAgentInstance where
  n := N
  D := n
  G := ptGraph n N par hpar hNn
  H := ptH N par
  hAdj := ptH_decAdj N par
  compat := ptCompat n N par hpar hNn
  team := k
  hteam := hk
  start := fun _ => ⟨0, hN⟩
  labels := fun i => i.val
  blackHole := ⟨0, hN⟩
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := ⟨0, hN⟩
  labelsVisible := true

/-- The depth of the instance is the largest level (from `ptInst_dist`, hub task 474). -/
theorem ptInstK_depth (n N k : ℕ) (par : ℕ → ℕ) (hpar : ParentOk N par) (hN : 1 ≤ N)
    (hNn : N ≤ n) (hk : 1 ≤ k) :
    MobilityMatters.Assemble.CollaborativeExploration.depth (ptInstK n N k par hpar hN hNn hk) =
      Finset.univ.sup (fun v : Fin N => lvl par v.val) := by
  show (Finset.univ.sup fun v : Fin N => (ptH N par).dist ⟨0, hN⟩ v) = _
  exact Finset.sup_congr rfl (fun v _ => ptInst_dist n N par hpar hN hNn v)

/-- Every node of `ptH N par` is reachable from the root `⟨0, hN⟩`. The hypothesis `hpar : ParentOk N par` says every non-root node `x < N` has a parent `par x < x`, and `hN : 1 ≤ N` makes the root a term of `Fin N`; for a node `v` with `v.val = m`, strong induction on `m` follows the parent chain down to the root. -/
theorem ptH_reach_root {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    ∀ m (v : Fin N), v.val = m → (ptH N par).Reachable ⟨0, hN⟩ v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    by_cases h0 : v.val = 0
    · have : v = ⟨0, hN⟩ := Fin.ext h0
      subst this; exact SimpleGraph.Reachable.refl _
    · have h1 : 1 ≤ v.val := Nat.one_le_iff_ne_zero.mpr h0
      have hlt := hpar v.val h1 v.isLt
      have hpN : par v.val < N := lt_trans hlt v.isLt
      have hr := ih (par v.val) (hv ▸ hlt) ⟨par v.val, hpN⟩ rfl
      refine hr.trans (SimpleGraph.Adj.reachable ?_)
      rw [ptH, SimpleGraph.fromRel_adj]
      refine ⟨fun e => ?_, Or.inr ⟨h1, rfl⟩⟩
      have := congrArg Fin.val e
      simp at this; omega

/-- The parent-array graph `ptH N par` is connected. The hypothesis `hN : 1 ≤ N` provides the root `⟨0, hN⟩` as a node of `Fin N`, and `ptH_reach_root` reaches every node from the root, in either direction. -/
theorem ptH_connected {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    (ptH N par).Connected := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (ptH_reach_root hpar hN _ u rfl).symm.trans (ptH_reach_root hpar hN _ v rfl)

/-- The edge of a non-root node to its parent. -/
def ptEdge {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par)
    (x : {x : Fin N // 1 ≤ x.val}) : (ptH N par).edgeSet :=
  ⟨s(x.1, ⟨par x.1.val, lt_trans (hpar _ x.2 x.1.isLt) x.1.isLt⟩), by
    rw [SimpleGraph.mem_edgeSet, ptH, SimpleGraph.fromRel_adj]
    refine ⟨fun e => ?_, Or.inl ⟨x.2, rfl⟩⟩
    have h1 := congrArg Fin.val e
    have h2 := hpar _ x.2 x.1.isLt
    simp only at h1; omega⟩

/-- The map `ptEdge hpar` from non-root nodes `{x : Fin N // 1 ≤ x.val}` to the edge set of `ptH N par` is bijective: each edge joins a non-root node to its parent, and `hpar : ParentOk N par` makes the parent smaller than the child, so an edge has exactly one such orientation. -/
theorem ptEdge_bij {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) :
    Function.Bijective (ptEdge hpar) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have h' := congrArg Subtype.val h
    simp only [ptEdge, Sym2.eq_iff] at h'
    cases h' with
    | inl h => exact Subtype.ext h.1
    | inr h =>
      exfalso
      have a := hpar _ hx x.isLt
      have b := hpar _ hy y.isLt
      have e1 := congrArg Fin.val h.1
      have e2 := congrArg Fin.val h.2
      simp only at e1 e2; omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet, ptH, SimpleGraph.fromRel_adj] at he
      rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨a, h1⟩, Subtype.ext ?_⟩
        simp [ptEdge, h2]
      · refine ⟨⟨b, h1⟩, Subtype.ext ?_⟩
        simp [ptEdge, h2]

/-- The parent-array graph `ptH N par` is a tree. Connectivity comes from `ptH_connected`, and the edge count comes from `ptEdge_bij`: the edges are in bijection with the non-root nodes, so there are `N - 1` of them. -/
theorem ptH_isTree {N : ℕ} {par : ℕ → ℕ} (hpar : ParentOk N par) (hN : 1 ≤ N) :
    (ptH N par).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨ptH_connected hpar hN, ?_⟩
  rw [← Nat.card_eq_of_bijective _ (ptEdge_bij hpar)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card, Fintype.card_fin]
  have : (Finset.univ.filter fun x : Fin N => 1 ≤ x.val) = Finset.univ.erase ⟨0, hN⟩ := by
    ext x; simp [Fin.ext_iff]; omega
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

/-- A `getD` lookup in the child list `kids N par v` either falls back to `d` (when the index `p` is out of range) or returns an actual entry `x` of the list, in which case `1 ≤ x` and `par x = v`. No hypothesis on `par` is needed. -/
theorem getD_kids_cases (N : ℕ) (par : ℕ → ℕ) (v p d : ℕ) :
    (kids N par v).getD p d = d ∨
      (1 ≤ (kids N par v).getD p d ∧ par ((kids N par v).getD p d) = v) := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (kids N par v)[p]? with _ | x
  · left; rfl
  · right
    have hm := List.mem_of_getElem? h
    simp only [kids, List.mem_filter, decide_eq_true_eq] at hm
    exact hm.2

/-- A port leads to the node itself, a child, or the parent. -/
theorem ptNbr_cases (N : ℕ) (par : ℕ → ℕ) (v p : ℕ) :
    ptNbr N par v p = v ∨ (1 ≤ ptNbr N par v p ∧ par (ptNbr N par v p) = v) ∨
      (1 ≤ v ∧ par v = ptNbr N par v p) := by
  unfold ptNbr
  by_cases h0 : v = 0
  · subst h0
    simp only [↓reduceIte]
    rcases getD_kids_cases N par 0 p 0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp only [h0, ↓reduceIte]
    by_cases hp : p = 0
    · subst hp; exact Or.inr (Or.inr ⟨Nat.one_le_iff_ne_zero.mpr h0, by simp⟩)
    · simp only [hp, ↓reduceIte]
      rcases getD_kids_cases N par v (p - 1) v with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- Extending the node range from `N` to `N'` appends only new children. Under `hNN' : N ≤ N'` and `hagree` (the parent arrays agree on non-root nodes below `N`), the child list of `u` in the larger array is the old list followed by the indices in `List.range' N (N' - N)` that are non-root and have parent `u` under `par'`. -/
theorem kids_ext {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x) (u : ℕ) :
    kids N' par' u = kids N par u ++
      (List.range' N (N' - N)).filter (fun x => decide (1 ≤ x ∧ par' x = u)) := by
  unfold kids
  have hr : List.range N' = List.range N ++ List.range' N (N' - N) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := @List.range'_append 0 N (N' - N) 1
    simp only [Nat.zero_add, Nat.one_mul] at this
    rw [this]; congr 1; omega
  rw [hr, List.filter_append]
  congr 1
  apply List.filter_congr
  intro x hx
  rw [List.mem_range] at hx
  by_cases h1 : 1 ≤ x
  · rw [hagree x h1 hx]
  · simp [h1]

/-- Under the extension hypotheses of `kids_ext`, a node `u < N` outside `S` gains no new child: every new node `x` with `N ≤ x < N'` whose parent is below `N` has its parent in `S` by `hnew`, and `u ∉ S` excludes `u`. Hence its child list is unchanged. -/
theorem kids_old {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    {u : ℕ} (hu : u < N) (huS : u ∉ S) :
    kids N' par' u = kids N par u := by
  rw [kids_ext hNN' hagree u]
  have : (List.range' N (N' - N)).filter (fun x => decide (1 ≤ x ∧ par' x = u)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx hpx
    rw [List.mem_range'_1] at hx
    simp only [decide_eq_true_eq] at hpx
    exact huS (hpx.2 ▸ hnew x hx.1 (by omega) (hpx.2 ▸ hu))
  rw [this, List.append_nil]

/-- Under the extension hypotheses of `kids_ext` and `hnew`, the degree `ptDeg` of a node `v < N` outside `S` is unchanged: `ptDeg` is the length of `kids N par v` plus a parent term depending only on whether `v = 0`, and `kids_old` gives the same child list. -/
theorem ptDeg_old {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    {v : ℕ} (hv : v < N) (hvS : v ∉ S) :
    ptDeg N' par' v = ptDeg N par v := by
  unfold ptDeg; rw [kids_old hNN' hagree S hnew hv hvS]

/-- Under the extension hypotheses of `kids_ext` and `hnew`, the neighbour behind port `p` of a node `v < N` outside `S` is unchanged: the child list is the same by `kids_old`, and when `v ≠ 0` the parent port uses `hagree` to give the same parent. -/
theorem ptNbr_old {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    {v : ℕ} (hv : v < N) (hvS : v ∉ S) (p : ℕ) :
    ptNbr N' par' v p = ptNbr N par v p := by
  unfold ptNbr
  rw [kids_old hNN' hagree S hnew hv hvS]
  by_cases h0 : v = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [hagree v (Nat.one_le_iff_ne_zero.mpr h0) hv]

/-- Under the extension hypotheses of `kids_ext` and `hnew`, the reverse port `ptRev` of port `p` at a node `v < N` outside `S` is unchanged: `ptDeg_old` gives the same degree bound, and `v` keeps its index among its parent's children because `kids_ext` only appends new children after the old ones. -/
theorem ptRev_old {N N' : ℕ} {par par' : ℕ → ℕ} (hNN' : N ≤ N')
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    {v : ℕ} (hv : v < N) (hvS : v ∉ S) (p : ℕ) :
    ptRev N' par' v p = ptRev N par v p := by
  unfold ptRev
  rw [ptDeg_old hNN' hagree S hnew hv hvS]
  by_cases h0 : v = 0
  · simp [h0]
  · have h1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr h0
    rw [hagree v h1 hv, kids_ext hNN' hagree (par v),
      List.idxOf_append_of_mem]
    simp only [kids, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hv, h1, trivial⟩

/-- The position after a round: the old node or a neighbour behind a port. -/
theorem run_succ_pos (w : GraphAgentInstance) (p : GraphAgentProgram) (c₀ : GraphAgentConf w p)
    (t : ℕ) (i : Fin p.agents) :
    (graphAgentRun w p c₀ (t + 1) i).1.1 = (graphAgentRun w p c₀ t i).1.1 ∨
      ∃ q : Fin w.D, (graphAgentRun w p c₀ (t + 1) i).1.1 = w.G.nbr (graphAgentRun w p c₀ t i).1.1 q := by
  show (Common.step (graphAgentSystem w p) (p.toAlgorithm w) Set.univ ⟨fun _ => 0, ()⟩
      (graphAgentRun w p c₀ t) i).1.1 = _ ∨ ∃ q : Fin w.D, (Common.step (graphAgentSystem w p)
      (p.toAlgorithm w) Set.univ ⟨fun _ => 0, ()⟩ (graphAgentRun w p c₀ t) i).1.1 = _
  simp only [Common.step, Set.mem_univ, ite_true]
  generalize ((p.toAlgorithm w).compute _ _).2.2 = a
  cases a with
  | stay => exact Or.inl rfl
  | leave q =>
    by_cases hq : q.val < w.G.degree (graphAgentRun w p c₀ t i).1.1
    · exact Or.inr ⟨q, if_pos hq⟩
    · exact Or.inl (if_neg hq)
  | terminate => exact Or.inl rfl

/-- The agent snapshot seen by agent `i` is the same in the extended instance `ptInstK n N' k par' …` as in the old instance `ptInstK n N k par …`, provided the two configurations agree on every agent's position (`hpos`) and light (`hlight`) and the old position of `i` avoids `S`. The parent arrays agree below `N` (`hagree`), new parents below `N` lie in `S` (`hnew`), and the port bounds `hNn`, `hN'n` and `hk` keep both instances well formed; `ptDeg_old` and `ptRev_old` then give the same degree and arrival ports at `i`. -/
theorem look_old (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N')
    (hNn : N ≤ n) (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (c' : GraphAgentConf (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k))
    (c : GraphAgentConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k))
    (hpos : ∀ j, (c' j).1.1.val = (c j).1.1.val) (hlight : ∀ j, (c' j).1.2 = (c j).1.2)
    (i : Fin (u.runProgram k).agents) (hS : (c i).1.1.val ∉ S) :
    ((graphAgentSystem (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i :
          AgentSnap (Fin (u.runProgram k).agents) ((u.runProgram k).Mem n) (Fin n) ℕ ℕ) =
      (graphAgentSystem (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i := by
  have hv := (c i).1.1.isLt
  have hpos_iff : ∀ a, (c' a).1.1 = (c' i).1.1 ↔ (c a).1.1 = (c i).1.1 := by
    intro a
    exact ⟨fun h => Fin.ext ((hpos a).symm.trans ((congrArg Fin.val h).trans (hpos i))),
      fun h => Fin.ext ((hpos a).trans ((congrArg Fin.val h).trans (hpos i).symm))⟩
  have hdeg : (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 =
      (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 := by
    show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
    rw [hpos]; exact ptDeg_old hNN' hagree S hnew hv hS
  simp only [graphAgentSystem, labelledAgentSystem]
  congr 1
  · rw [hlight]
  · funext q
    by_cases hq : q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1
    · have hq' : q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      refine (if_pos hq').trans (Eq.trans ?_ (if_pos hq).symm)
      apply Fin.ext
      show ptRev N' par' (c' i).1.1.val q.val = ptRev N par (c i).1.1.val q.val
      rw [hpos]; exact ptRev_old hNN' hagree S hnew hv hS q.val
    · have hq' : ¬ q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      exact (if_neg hq').trans (if_neg hq).symm
  · exact hlight i
  · funext a
    rw [hlight a]
    split_ifs
    all_goals first
      | rfl
      | exact absurd ((hpos_iff a).1 ‹_›) ‹_›
      | exact absurd ((hpos_iff a).2 ‹_›) ‹_›
  · congr 1; ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hpos_iff a
  · show some (c' i).1.1.val = some (c i).1.1.val
    rw [hpos]

/-- One synchronous round preserves the agreement between the extended and old instances. Under the hypotheses of `look_old`, together with agreement of every agent's state (`hst`) and every old position avoiding `S` (`hS`), agent `i` computes the same output from the same snapshot (`look_old`), moves through the same neighbour (`ptNbr_old`), and so the new position (as a natural), light and state of `i` agree. -/
theorem round_old (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hN' : 1 ≤ N') (hNN' : N ≤ N')
    (hNn : N ≤ n) (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (c' : GraphAgentConf (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k))
    (c : GraphAgentConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k))
    (hpos : ∀ j, (c' j).1.1.val = (c j).1.1.val) (hlight : ∀ j, (c' j).1.2 = (c j).1.2)
    (hst : ∀ j, (c' j).2 = (c j).2) (hS : ∀ j, (c j).1.1.val ∉ S) (i : Fin (u.runProgram k).agents) :
    (graphAgentRound (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).1.1.val =
        (graphAgentRound (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).1.1.val ∧
      (graphAgentRound (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).1.2 =
        (graphAgentRound (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).1.2 ∧
      (graphAgentRound (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k) c' i).2 =
        (graphAgentRound (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) c i).2 := by
  have hl := look_old u n N N' k par par' hpar hpar' hN hN' hNN' hNn hN'n hk hagree S hnew c' c
    hpos hlight i (hS i)
  have hout : ((u.runProgram k).toAlgorithm (ptInstK n N' k par' hpar' hN' hN'n hk)).compute (c' i).2
      ((graphAgentSystem (ptInstK n N' k par' hpar' hN' hN'n hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c' j).1) i) =
      ((u.runProgram k).toAlgorithm (ptInstK n N k par hpar hN hNn hk)).compute (c i).2
      ((graphAgentSystem (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i) := by
    show (u.runProgram k).computeFixed n (c' i).2 _ = (u.runProgram k).computeFixed n (c i).2 _
    rw [hst i, hl]
  simp only [graphAgentRound, Common.step, Set.mem_univ, ite_true]
  rw [hout]
  refine ⟨?_, rfl, rfl⟩
  generalize (((u.runProgram k).toAlgorithm (ptInstK n N k par hpar hN hNn hk)).compute (c i).2
      ((graphAgentSystem (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)).look
        ⟨fun _ => 0, ()⟩ (fun j => (c j).1) i)).2.2 = a
  cases a with
  | stay => exact hpos i
  | leave q =>
    have hdeg : (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 =
        (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 := by
      show ptDeg N' par' (c' i).1.1.val = ptDeg N par (c i).1.1.val
      rw [hpos i]; exact ptDeg_old hNN' hagree S hnew (c i).1.1.isLt (hS i)
    show (if q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 then
        (ptInstK n N' k par' hpar' hN' hN'n hk).G.nbr (c' i).1.1 q else (c' i).1.1).val =
      (if q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1 then
        (ptInstK n N k par hpar hN hNn hk).G.nbr (c i).1.1 q else (c i).1.1).val
    by_cases hq : q.val < (ptInstK n N k par hpar hN hNn hk).G.degree (c i).1.1
    · have hq' : q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      refine (congrArg Fin.val (if_pos hq')).trans (Eq.trans ?_ (congrArg Fin.val (if_pos hq)).symm)
      show ptNbr N' par' (c' i).1.1.val q.val = ptNbr N par (c i).1.1.val q.val
      rw [hpos i]; exact ptNbr_old hNN' hagree S hnew (c i).1.1.isLt (hS i) q.val
    · have hq' : ¬ q.val < (ptInstK n N' k par' hpar' hN' hN'n hk).G.degree (c' i).1.1 := by omega
      exact (congrArg Fin.val (if_neg hq')).trans ((hpos i).trans (congrArg Fin.val (if_neg hq)).symm)
  | terminate => exact hpos i

/-- The node of the agent `i` in the round `t` of the canonical run of `u` on `ptInstK`. -/
noncomputable def ptPosK (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (t : ℕ)
    (i : Fin (u.runProgram k).agents) : Fin N :=
  (graphAgentRun (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)
    (revealInitialConf (ptInstK n N k par hpar hN hNn hk) (u.runProgram k)
      (Nat.max_eq_right hk)) t i).1.1

/-- Every agent starts at the root. -/
theorem ptPosK_zero (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k)
    (i : Fin (u.runProgram k).agents) :
    (ptPosK u n N k par hpar hN hNn hk 0 i).val = 0 := by
  rfl

/-- One round: stay, move to a child, or move to the parent. -/
theorem ptPosK_step (u : GraphUniformProgram) (n N k : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk N par) (hN : 1 ≤ N) (hNn : N ≤ n) (hk : 1 ≤ k) (t : ℕ)
    (i : Fin (u.runProgram k).agents) :
    (ptPosK u n N k par hpar hN hNn hk (t + 1) i).val =
        (ptPosK u n N k par hpar hN hNn hk t i).val ∨
      (1 ≤ (ptPosK u n N k par hpar hN hNn hk (t + 1) i).val ∧
        par (ptPosK u n N k par hpar hN hNn hk (t + 1) i).val =
          (ptPosK u n N k par hpar hN hNn hk t i).val) ∨
      (1 ≤ (ptPosK u n N k par hpar hN hNn hk t i).val ∧
        par (ptPosK u n N k par hpar hN hNn hk t i).val =
          (ptPosK u n N k par hpar hN hNn hk (t + 1) i).val) := by
  rcases run_succ_pos (ptInstK n N k par hpar hN hNn hk) (u.runProgram k) _ t i with h | ⟨q, h⟩
  · exact Or.inl (congrArg Fin.val h)
  · have e : (ptPosK u n N k par hpar hN hNn hk (t + 1) i).val =
        ptNbr N par (ptPosK u n N k par hpar hN hNn hk t i).val q.val :=
      congrArg Fin.val h
    rw [e]
    exact ptNbr_cases N par _ q.val

/-- **Indistinguishability.**  Extending the tree below the nodes of `S` (and below new nodes)
does not change the run before an agent reaches `S`. -/
theorem ptPosK_extend (u : GraphUniformProgram) (n N N' k : ℕ) (par par' : ℕ → ℕ)
    (hpar : ParentOk N par) (hpar' : ParentOk N' par') (hN : 1 ≤ N) (hNN' : N ≤ N')
    (hN'n : N' ≤ n) (hk : 1 ≤ k)
    (hagree : ∀ x, 1 ≤ x → x < N → par' x = par x)
    (S : Finset ℕ) (hnew : ∀ x, N ≤ x → x < N' → par' x < N → par' x ∈ S)
    (T : ℕ)
    (havoid : ∀ t < T, ∀ i, (ptPosK u n N k par hpar hN (le_trans hNN' hN'n) hk t i).val ∉ S) :
    ∀ t ≤ T, ∀ i,
      (ptPosK u n N' k par' hpar' (le_trans hN hNN') hN'n hk t i).val =
        (ptPosK u n N k par hpar hN (le_trans hNN' hN'n) hk t i).val := by
  have key : ∀ t ≤ T, ∀ i,
      (graphAgentRun (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.1.val =
        (graphAgentRun (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.1.val ∧
      (graphAgentRun (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.2 =
        (graphAgentRun (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).1.2 ∧
      (graphAgentRun (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N' k par' hpar' (le_trans hN hNN') hN'n hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).2 =
        (graphAgentRun (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk) (u.runProgram k)
        (revealInitialConf (ptInstK n N k par hpar hN (le_trans hNN' hN'n) hk)
          (u.runProgram k) (Nat.max_eq_right hk)) t i).2 := by
    intro t
    induction t with
    | zero => intro _ i; exact ⟨rfl, rfl, rfl⟩
    | succ t ih =>
      intro ht i
      have ih' := ih (by omega)
      exact round_old u n N N' k par par' hpar hpar' hN (le_trans hN hNN') hNN'
        (le_trans hNN' hN'n) hN'n hk hagree S hnew _ _ (fun j => (ih' j).1) (fun j => (ih' j).2.1)
        (fun j => (ih' j).2.2) (fun j => havoid t (by omega) j) i
  intro t ht i
  exact (key t ht i).1

end MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree
