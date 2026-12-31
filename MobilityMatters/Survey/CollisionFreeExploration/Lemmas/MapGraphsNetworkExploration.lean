module

public import MobilityMatters.Survey.CollisionFreeExploration.MapTrees
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.MapGraphsTreeGraph

@[expose] public section

/-!
# Network-Exploration: `n ∆*` rounds on every graph with a map (hub task 901)

[Czyzowicz2017Collisionfree, Proposition 3.3, p. 9 (printed; PDF p. 10)]: every agent computes,
from the map, the same spanning tree of minimum degree and the same proper edge colouring of it
with `∆*` colours, and runs *Tree-Exploration* (`MapTrees`) on that tree; after `n ∆*` rounds
every agent is back on its start node, having visited every node, without a collision, for
every team at pairwise different nodes.

| statement | Lean | status |
|---|---|---|
| one algorithm solves every instance with a map and no agent moves after `n ∆*` rounds | `network_exploration` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.MapGraphsNetwork

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.MapTrees

/-- The spanning-tree port data of the brief: degrees, neighbours and back ports on the nodes of
`g`. -/
abbrev TData (g : CFGraph) : Type :=
  (Fin g.n → ℕ) × (Fin g.n → ℕ → Fin g.n) × (Fin g.n → ℕ → ℕ)

/-- The port-labelled graph of tree data, on the nodes of `g`. -/
def mkT (g : CFGraph) (x : TData g) : CFGraph := CFGraph.mk g.n x.1 x.2.1 x.2.2

/-- `∆*` of the graph under the ports. -/
noncomputable def dstar (g : CFGraph) : ℕ :=
  MobilityMatters.Graphs.minSpanningTreeDegree g.toSimpleGraph

/-- What the tree data must satisfy (the clauses of `MapGraphsTree.exists_treeGraph`). -/
def TOk (g : CFGraph) (x : TData g) : Prop :=
  (mkT g x).PortsOk ∧ (mkT g x).Connected ∧
    (TreeCover.graphOf (mkT g x)).IsAcyclic ∧ (∀ v, x.1 v ≤ dstar g) ∧
    ∀ v p, p < x.1 v → ∃ q, q < g.deg v ∧ g.nbr v q = x.2.1 v p

/-- For a graph `g` whose ports are well formed (`g.PortsOk`), which is connected (`g.Connected`), and with at least one node (`0 < g.n`), there is tree data `x : TData g` satisfying `TOk g x`: the port-labelled graph `mkT g x` is port-ok and connected, its underlying graph is acyclic, every degree `x.1 v` is at most `dstar g`, and every port `p < x.1 v` of `v` in that tree is realised by a port `q < g.deg v` of `g` with `g.nbr v q = x.2.1 v p`. -/
theorem exists_tdata (g : CFGraph) (h : g.PortsOk ∧ g.Connected ∧ 0 < g.n) :
    ∃ x : TData g, TOk g x := by
  obtain ⟨a, b, c, hh⟩ := MapGraphsTree.exists_treeGraph g h.1 h.2.1 h.2.2
  exact ⟨(a, b, c), hh⟩

open Classical in
/-- The tree data every agent computes from the map. -/
noncomputable def tdata (g : CFGraph) : TData g :=
  if h : g.PortsOk ∧ g.Connected ∧ 0 < g.n then Classical.choose (exists_tdata g h)
  else (g.deg, g.nbr, g.back)

/-- The chosen minimum degree spanning tree, as a port-labelled graph on the nodes of `g`. -/
noncomputable def tree (g : CFGraph) : CFGraph := mkT g (tdata g)

/-- Under the same hypotheses as `exists_tdata` (`g.PortsOk`, `g.Connected` and `0 < g.n`), the tree data `tdata g` chosen from the map satisfies `TOk g (tdata g)`: `mkT g (tdata g)` is port-ok and connected, its underlying graph is acyclic, its degrees are at most `dstar g`, and each of its ports is realised by a port of `g`. -/
theorem tree_ok (g : CFGraph) (h : g.PortsOk ∧ g.Connected ∧ 0 < g.n) : TOk g (tdata g) := by
  unfold tdata
  rw [dif_pos h]
  exact Classical.choose_spec (exists_tdata g h)

/-- Under the same hypotheses as `exists_tdata`, there is a colouring `col` of the chosen tree `tree g` satisfying `ColOk (tree g) (dstar g) col`: every used colour is below `dstar g`, the colour is the same at both ends of an edge, and distinct ports at a node receive distinct colours. -/
theorem exists_col (g : CFGraph) (h : g.PortsOk ∧ g.Connected ∧ 0 < g.n) :
    ∃ col, ColOk (tree g) (dstar g) col := by
  obtain ⟨h1, h2, h3, h4, -⟩ := tree_ok g h
  obtain ⟨col, hc⟩ := tree_colouring (tree g) h1 h2 h3 h.2.2
  have hle : maxDeg (tree g) ≤ dstar g := Finset.sup_le fun v _ => h4 v
  exact ⟨col, ⟨fun u p hp => (hc.lt u p hp).trans_le hle, hc.sym, hc.inj⟩⟩

open Classical in
/-- The colouring of the tree every agent computes from the map. -/
noncomputable def ncol (g : CFGraph) : Fin g.n → ℕ → ℕ :=
  if h : ∃ col, ColOk (tree g) (dstar g) col then Classical.choose h else fun _ _ => 0

/-- Under the same hypotheses as `exists_tdata`, the colouring `ncol g` chosen from the map is a valid colouring of the chosen tree: `ColOk (tree g) (dstar g) (ncol g)`, i.e. all colours are below `dstar g`, colours agree at both ends of an edge, and ports at a node have distinct colours. -/
theorem ncol_ok (g : CFGraph) (h : g.PortsOk ∧ g.Connected ∧ 0 < g.n) :
    ColOk (tree g) (dstar g) (ncol g) := by
  have hex := exists_col g h
  unfold ncol
  rw [dif_pos hex]
  exact Classical.choose_spec hex

open Classical in
/-- The action in round `o` at the node of index `a`: go where the tree walk goes, by a port of
`g`. -/
noncomputable def netAct (g : CFGraph) (o a : ℕ) : CFAction :=
  if ha : a < g.n then
    if cstep (tree g) (ncol g) (o % dstar g) ⟨a, ha⟩ = ⟨a, ha⟩ then .stay
    else if hb : ∃ q, q < g.deg ⟨a, ha⟩ ∧
        g.nbr ⟨a, ha⟩ q = cstep (tree g) (ncol g) (o % dstar g) ⟨a, ha⟩ then .move (Nat.find hb)
    else .stay
  else .stay

/-- **The rule of Network-Exploration**: Tree-Exploration on the tree in the rounds below
`n ∆*`, stop in the round `n ∆*`. -/
noncomputable def netRule (g : CFGraph) (o a : ℕ) : CFAction :=
  if o < g.n * dstar g then netAct g o a else .stop

/-- The rule, from what the agent was told and its views. -/
noncomputable def netKAct (K : Know) (h : List View) : CFAction :=
  match K.map, h.getLast? with
  | some M, some v => netRule (mapGraph M) (h.length - 1) (v.label - 1)
  | _, _ => .stop

/-- **The algorithm** *Network-Exploration*: no pebbles. -/
noncomputable def netAlg : CFAlgo where
  colours := 0
  oracle := fun _ _ => 0
  act := netKAct

/-- The algorithm `netAlg` is admissible for every choice of axes `axes`: it uses `0` colours and its oracle is constantly `0`, so both admissibility requirements hold by reflexivity. -/
theorem netAlg_admissible (axes : CFAxes) : Admissible axes netAlg :=
  ⟨fun _ _ => le_rfl, fun _ => rfl⟩

/-- Applying the action `netAct g o u.val` at node `u` in graph `g` (whose ports are well formed, which is connected, and with `0 < g.n`, so that `tree_ok` applies), with any entry `e` and history `h`, moves the position to the one-round tree walk `cstep (tree g) (ncol g) (o % dstar g) u`, leaves the history `h` unchanged, and does not stop the agent. -/
theorem applyAct_netAct (g : CFGraph) (hP : g.PortsOk ∧ g.Connected ∧ 0 < g.n) (o : ℕ)
    (u : Fin g.n) (e : Option ℕ) (h : List View) :
    (applyAct g u e h (netAct g o u.val)).pos = cstep (tree g) (ncol g) (o % dstar g) u ∧
      (applyAct g u e h (netAct g o u.val)).hist = h ∧
      (applyAct g u e h (netAct g o u.val)).stopped = false := by
  classical
  unfold netAct
  rw [dif_pos u.isLt]
  simp only [Fin.eta]
  split_ifs with h1 h2
  · exact ⟨h1.symm, rfl, rfl⟩
  · refine ⟨?_, rfl, rfl⟩
    simp only [applyAct, CFGraph.after, (Nat.find_spec h2).1, ite_true]
    exact (Nat.find_spec h2).2
  · exfalso
    rcases cstep_spec (tree g) (ncol g) (o % dstar g) u with ⟨h3, -⟩ | ⟨p, hp, -, hx⟩
    · exact h1 h3
    · obtain ⟨q, hq, hqx⟩ := (tree_ok g hP).2.2.2.2 u p hp
      exact h2 ⟨q, hq, hqx.trans hx⟩

/-- The last round of moves: `n ∆*`. -/
noncomputable def Tn (w : CFInstance) : ℕ := w.g.n * dstar w.g

/-- A well-formed instance `w` for `axes` has a port-ok, connected graph `w.g` with at least one node: `w.g.PortsOk ∧ w.g.Connected ∧ 0 < w.g.n`. (Well-formedness in fact gives at least two nodes.) -/
theorem wf_P {axes : CFAxes} (w : CFInstance) (hw : WellFormed axes w) : w.g.PortsOk ∧ w.g.Connected ∧ 0 < w.g.n :=
  ⟨hw.1, hw.2.1, by have := wellFormed_two_le_n hw; omega⟩

/-- For axes with a map (`ha : MapAxes axes`), a well-formed instance `w`, and all agents awake from round `0` (`w.wake i = 0` for every `i`), every agent `i` follows the tree walk from its start node up to round `Tn w`: at every `t ≤ Tn w`, its position is `cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) t`, its history has length `t`, and it is not stopped. -/
theorem run_eq {axes : CFAxes} (ha : MapAxes axes) (w : CFInstance) (hw : WellFormed axes w)
    (hwake : ∀ i, w.wake i = 0) : ∀ t, t ≤ Tn w → ∀ i,
    (run axes netAlg w t i).pos = cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) t ∧
      (run axes netAlg w t i).hist.length = t ∧ (run axes netAlg w t i).stopped = false
  | 0, _, i => ⟨rfl, rfl, rfl⟩
  | t + 1, ht, i => by
    obtain ⟨h1, h2, h3⟩ := run_eq ha w hw hwake t (by omega) i
    rw [run_succ_of_awake axes netAlg w t i (by rw [hwake]; omega) h3]
    obtain ⟨M, hM, hMg⟩ := know_toGraph ha w i
    set e := (run axes netAlg w t i).entry
    set hh := (run axes netAlg w t i).hist ++ [viewAt axes netAlg w (pos axes netAlg w t) i e]
    have hlast : hh.getLast? = some (viewAt axes netAlg w (pos axes netAlg w t) i e) := by
      simp [hh]
    have hlen : hh.length - 1 = t := by simp [hh, h2]
    have hlab : (viewAt axes netAlg w (pos axes netAlg w t) i e).label - 1 =
        (run axes netAlg w t i).pos.val := by
      show labelOf axes.nodeIds _ - 1 = _
      rw [ha.ids]; simp [labelOf, pos]
    have hact : netAlg.act (know axes w i) hh =
        netAct w.g t (run axes netAlg w t i).pos.val := by
      show netKAct (know axes w i) hh = _
      unfold netKAct
      rw [hM, hlast]
      simp only
      rw [hlen, hlab, hMg, netRule, if_pos (by unfold Tn at ht; omega)]
    obtain ⟨p1, p2, p3⟩ := applyAct_netAct w.g (wf_P w hw) t
      (run axes netAlg w t i).pos e hh
    rw [hact]
    refine ⟨?_, by rw [p2]; simp [hh, h2], p3⟩
    rw [p1, h1]; rfl

/-- For axes with a map, a well-formed instance `w`, and all agents awake from round `0`, the round after the last move, `Tn w + 1`, leaves agent `i` at the position reached by the tree walk at `Tn w` and marks it stopped: `(run axes netAlg w (Tn w + 1) i).stopped = true`. -/
theorem run_Tn_succ {axes : CFAxes} (ha : MapAxes axes) (w : CFInstance) (hw : WellFormed axes w)
    (hwake : ∀ i, w.wake i = 0) (i : Fin w.k) :
    (run axes netAlg w (Tn w + 1) i).pos =
        cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) (Tn w) ∧
      (run axes netAlg w (Tn w + 1) i).stopped = true := by
  obtain ⟨h1, h2, h3⟩ := run_eq ha w hw hwake (Tn w) le_rfl i
  rw [run_succ_of_awake axes netAlg w _ i (by rw [hwake]; omega) h3]
  obtain ⟨M, hM, hMg⟩ := know_toGraph ha w i
  set e := (run axes netAlg w (Tn w) i).entry
  set hh := (run axes netAlg w (Tn w) i).hist ++
    [viewAt axes netAlg w (pos axes netAlg w (Tn w)) i e]
  have hlast : hh.getLast? = some (viewAt axes netAlg w (pos axes netAlg w (Tn w)) i e) := by
    simp [hh]
  have hlen : hh.length - 1 = Tn w := by simp [hh, h2]
  have hact : netAlg.act (know axes w i) hh = .stop := by
    show netKAct (know axes w i) hh = _
    unfold netKAct
    rw [hM, hlast]
    simp only
    rw [hlen, hMg, netRule, if_neg (by unfold Tn; omega)]
  rw [hact]
  exact ⟨h1, rfl⟩

/-- For axes with a map, a well-formed instance `w`, and all agents awake from round `0`, the position `pos axes netAlg w t i` of agent `i` at round `t` is the tree walk `cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) t` while `t ≤ Tn w`, and stays at the walk's position at `Tn w` thereafter. -/
theorem pos_eq {axes : CFAxes} (ha : MapAxes axes) (w : CFInstance) (hw : WellFormed axes w)
    (hwake : ∀ i, w.wake i = 0) (t : ℕ) (i : Fin w.k) :
    pos axes netAlg w t i =
      if t ≤ Tn w then cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) t
      else cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) (Tn w) := by
  split_ifs with h
  · exact (run_eq ha w hw hwake t h i).1
  · unfold pos
    obtain ⟨s, rfl⟩ : ∃ s, t = Tn w + 1 + s := ⟨t - (Tn w + 1), by omega⟩
    rw [run_add_of_stopped axes netAlg w _ i (run_Tn_succ ha w hw hwake i).2 s]
    exact (run_Tn_succ ha w hw hwake i).1

/-- For axes with a map (`ha : MapAxes axes`), a well-formed instance `w`, and all agents awake from round `0`, `netAlg` solves `w` and settles by `Tn w`: `Solves axes netAlg w ∧ SettledBy axes netAlg w (Tn w)`. In particular the agents never collide, cover every node, and return to their start nodes, stopping after the walk of length `Tn w`. -/
theorem net_solves {axes : CFAxes} (ha : MapAxes axes) (w : CFInstance) (hw : WellFormed axes w)
    (hwake : ∀ i, w.wake i = 0) : Solves axes netAlg w ∧ SettledBy axes netAlg w (Tn w) := by
  have hP := wf_P w hw
  obtain ⟨hT1, hT2, hT3, -, -⟩ := tree_ok w.g hP
  have hT1 : (tree w.g).PortsOk := hT1
  have hT2 : (tree w.g).Connected := hT2
  have hT3 : (TreeCover.graphOf (tree w.g)).IsAcyclic := hT3
  have hc := ncol_ok w.g hP
  have hd : 0 < dstar w.g := by
    have : Nontrivial (Fin w.g.n) := Fin.nontrivial_iff_two_le.2 (wellFormed_two_le_n hw)
    exact MobilityMatters.Graphs.one_le_minSpanningTreeDegree
      (wellFormed_toSimpleGraph_connected hw)
  have hfull : ∀ ρ : Fin w.g.n, cw (tree w.g) (ncol w.g) (dstar w.g) ρ (Tn w) = ρ ∧
      ∀ u, ∃ o, o < Tn w ∧ cw (tree w.g) (ncol w.g) (dstar w.g) ρ o = u :=
    fun ρ => cw_full (g := tree w.g) ρ hT3 hT1 hT2 hc hd
  have hhome : ∀ i, cw (tree w.g) (ncol w.g) (dstar w.g) (w.start i) (Tn w) = w.start i :=
    fun i => (hfull (w.start i)).1
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro t i j hij
    rw [pos_eq ha w hw hwake, pos_eq ha w hw hwake]
    split_ifs
    · exact fun h => hij (hw.2.2.1 (cw_injective hT1 hc t h))
    · rw [hhome, hhome]; exact fun h => hij (hw.2.2.1 h)
  · unfold Covers; rw [ha.cov]
    intro i v
    obtain ⟨o, ho, hov⟩ := (hfull (w.start i)).2 v
    exact ⟨o, by rw [pos_eq ha w hw hwake, if_pos (by unfold Tn; exact ho.le), hov]⟩
  · intro i
    refine ⟨Tn w + 1, (run_Tn_succ ha w hw hwake i).2, fun _ => ?_⟩
    unfold pos; rw [(run_Tn_succ ha w hw hwake i).1, hhome]
  · have hl : lastWake w = 0 :=
      Nat.eq_zero_of_le_zero (Finset.sup_le fun j _ => by rw [hwake])
    intro i s
    rw [hl, zero_add, pos_eq ha w hw hwake, pos_eq ha w hw hwake, if_pos le_rfl]
    split_ifs with h
    · rw [show s = 0 by omega, add_zero]
    · rfl

/-- **Network-Exploration** [Czyzowicz2017Collisionfree, Proposition 3.3]. -/
theorem network_exploration :
    ∃ alg : CFAlgo, (∀ axes : CFAxes, Admissible axes alg) ∧
      ∀ axes : CFAxes, MapAxes axes → ∀ w : CFInstance, WellFormed axes w →
        (∀ i, w.wake i = 0) →
        Solves axes alg w ∧ SettledBy axes alg w
          (w.g.n * MobilityMatters.Graphs.minSpanningTreeDegree w.g.toSimpleGraph) := by
  exact ⟨netAlg, netAlg_admissible, fun axes ha w hw hwake => net_solves ha w hw hwake⟩

end MobilityMatters.Survey.CollisionFreeExploration.MapGraphsNetwork
