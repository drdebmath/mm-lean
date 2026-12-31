module

public import MobilityMatters.Survey.DecidingAgents.Problems
public import MobilityMatters.Survey.DecidingAgents.Proofs

@[expose] public section

/-!
# Deciding agents: the lone-agent witnesses (hub task 455)

A lemma file of the family: it proves no generated row.  It holds the one copy of the lone-agent
witnesses that `RestatedProofs.lean` (hub task 342), `Rows/Base.lean` (hub task 412) and
`Rows/Single.lean` (hub task 414) used to copy from each other, stated over any decide-axes value
whose agents are told nothing (`knowledge = .none`) and that admits a lone agent
(`team = .unknown` or `.single`).

Fraigniaud & Pelc [Fraigniaud2017Decidability], p.4 and footnote 2: whether `G` is a path, a tree,
or has a given number of nodes cannot be decided.

* **`path` and `tree`**: a lone agent that decides after `T` rounds cannot tell the consistently
  labelled 3-cycle `cycleG` from the centre of the consistently labelled path on `2T + 3` nodes
  (`Proofs.simulation`); the path is a path (`pathGraphIso`) and a tree (`pathG_isTree`), the
  3-cycle is neither (`cycleG_not_pathGraph`, `cycleG_not_tree`).  One lemma
  (`lone_fails_path_cycle`) serves both problems.
* **`#nodes`**: the lone agent with the input `natBits 3` sees the same on the 3-cycle (a
  yes-instance) and on the consistently labelled 6-cycle `ring6G` (a no-instance) in every round
  (`ring_simulation`).

| source | Lean | status |
|---|---|---|
| p.4 + fn. 2, `path` (lone agent) | `lone_path_fails` | PROVED (lemma, no row) |
| p.4 + fn. 2, `tree` (lone agent) | `lone_tree_fails` | PROVED (lemma, no row) |
| p.3-4, `#nodes` (lone agent, covering `C_3` / `C_6`) | `lone_nodes_fails` | PROVED (lemma, no row) |
| `QuestionOnT` shape of the restated rows (#191) | `questionOnT_of_fails` | PROVED (lemma, no row) |

Declared deviations of the audit #191 the lemmas rely on: D1 (the classes carry `w.c.g.Simple`;
all witness graphs are simple), D2 (the problem is fixed in the class), D3 (problems read no
identifiers); `nodesProb` puts the integer in the input.
-/

namespace MobilityMatters.Survey.DecidingAgents.LoneAgent

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DecidingAgents
open MobilityMatters.Survey.DecidingAgents.Models
open MobilityMatters.Survey.DecidingAgents.Problems
open MobilityMatters.Survey.DecidingAgents.Proofs

/-! ## The witness graphs: simplicity, the path, the 3-cycle -/

/-- The three-node cycle `cycleG` is simple (`PGraph.Simple`): no port `p` with `p < cycleG.deg v` leads back to `v` itself, and distinct ports from the same `v` lead to distinct neighbours. -/
theorem cycleG_simple : cycleG.Simple := by
  have h1 : ∀ (v : Fin 3) (p : Fin 2), cycleG.nbr v p.val ≠ v := by decide
  have h2 : ∀ (v : Fin 3) (p q : Fin 2), cycleG.nbr v p.val = cycleG.nbr v q.val → p = q := by
    decide
  intro v p hp
  refine ⟨h1 v ⟨p, hp⟩, fun q hq heq => ?_⟩
  exact congrArg Fin.val (h2 v ⟨p, hp⟩ ⟨q, hq⟩ heq)

/-- For `hL : 2 ≤ L`, the path `pathG L` is simple (`PGraph.Simple`): no port `p` with `p < (pathG L).deg v` leads back to `v` itself, and distinct ports from the same `v` lead to distinct neighbours. -/
theorem pathG_simple {L : ℕ} (hL : 2 ≤ L) : (pathG L).Simple := by
  intro v p hp
  have hp' : p < degN L v.val := hp
  refine ⟨fun h => ?_, fun q hq h => ?_⟩
  · have h' : nbrN L v.val p = v.val := congrArg Fin.val h
    unfold degN at hp'
    unfold nbrN at h'
    split_ifs at hp' h' <;> omega
  · have h' : nbrN L v.val p = nbrN L v.val q := congrArg Fin.val h
    have hq' : q < degN L v.val := hq
    unfold degN at hp' hq'
    unfold nbrN at h'
    split_ifs at hp' hq' h' <;> omega

/-- Distinct nodes `x y : Fin 3` are adjacent in the simple graph `PGraph.graph cycleG`: `hxy : x ≠ y` gives the adjacency of the three-node cycle. -/
theorem cycleG_adj_of_ne (x y : Fin 3) (hxy : x ≠ y) : (PGraph.graph cycleG).Adj x y := by
  rw [PGraph.graph, SimpleGraph.fromRel_adj]
  refine ⟨hxy, Or.inl ?_⟩
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd rfl hxy
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact absurd rfl hxy

/-- There is no graph isomorphism `f : PGraph.graph cycleG ≃g SimpleGraph.pathGraph 3` from the three-node cycle to the path on three nodes. -/
theorem cycleG_not_pathGraph_three (f : PGraph.graph cycleG ≃g SimpleGraph.pathGraph 3) :
    False := by
  obtain ⟨u, hu⟩ := f.toEquiv.surjective 0
  obtain ⟨v, hv⟩ := f.toEquiv.surjective 2
  have hne : u ≠ v := by
    intro huv
    subst huv
    have : (0 : Fin 3) = 2 := hu.symm.trans hv
    exact absurd this (by decide)
  have hadj : (PGraph.graph cycleG).Adj u v := cycleG_adj_of_ne u v hne
  have hadj' : (SimpleGraph.pathGraph 3).Adj 0 2 := by
    have h : (SimpleGraph.pathGraph 3).Adj (f u) (f v) := f.map_rel_iff.mpr hadj
    change (SimpleGraph.pathGraph 3).Adj (f.toEquiv u) (f.toEquiv v) at h
    rwa [hu, hv] at h
  rw [SimpleGraph.pathGraph_adj] at hadj'
  revert hadj'
  decide

/-- For every `m : ℕ`, there is no graph isomorphism from `PGraph.graph cycleG` to `SimpleGraph.pathGraph m`: any such isomorphism would force `m = 3`, and `cycleG_not_pathGraph_three` rules that case out. -/
theorem cycleG_not_pathGraph (m : ℕ) :
    ¬ Nonempty (PGraph.graph cycleG ≃g SimpleGraph.pathGraph m) := by
  rintro ⟨f⟩
  have hm : m = 3 := by simpa using Fintype.card_congr f.toEquiv.symm
  subst hm
  exact cycleG_not_pathGraph_three f

/-- In `SimpleGraph.pathGraph L`, nodes `u v : Fin L` are adjacent exactly when their indices differ by one: `u.val + 1 = v.val ∨ v.val + 1 = u.val`. -/
theorem pathGraph_adj_iff (L : ℕ) (u v : Fin L) :
    (SimpleGraph.pathGraph L).Adj u v ↔ u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  rw [SimpleGraph.pathGraph_adj]

def pathGraphIso (L : ℕ) (hL : 3 ≤ L) :
    PGraph.graph (pathG L) ≃g SimpleGraph.pathGraph L where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    simp only [Equiv.refl_apply, PGraph.graph, SimpleGraph.fromRel_adj]
    rw [pathGraph_adj_iff]
    constructor
    · rintro (h | h)
      · refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl ?_⟩
        have hadj := pathG_adj_up u.val (by omega : u.val + 1 < L)
        have hu : (⟨u.val, u.isLt⟩ : Fin L) = u := Fin.ext rfl
        have hv : (⟨u.val + 1, by omega⟩ : Fin L) = v := Fin.ext h
        rwa [hu, hv] at hadj
      · refine ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr ?_⟩
        have hadj := pathG_adj_up v.val (by omega : v.val + 1 < L)
        have hv : (⟨v.val, v.isLt⟩ : Fin L) = v := Fin.ext rfl
        have hu : (⟨v.val + 1, by omega⟩ : Fin L) = u := Fin.ext h
        rwa [hv, hu] at hadj
    · rintro ⟨_, h | h⟩
      · obtain ⟨p, hp, hnbr⟩ := h
        have hp' : p < degN L u.val := hp
        have hnbr' : nbrN L u.val p = v.val := congrArg Fin.val hnbr
        unfold degN at hp'
        unfold nbrN at hnbr'
        split_ifs at hp' hnbr' <;> omega
      · obtain ⟨p, hp, hnbr⟩ := h
        have hp' : p < degN L v.val := hp
        have hnbr' : nbrN L v.val p = u.val := congrArg Fin.val hnbr
        unfold degN at hp'
        unfold nbrN at hnbr'
        split_ifs at hp' hnbr' <;> omega

/-! ## Trees: the path is one, the 3-cycle is not -/

/-- Every edge of `pathGraph N` is a bridge: a walk that avoids the edge `{a, a + 1}` and starts
at a node `≤ a` stays at nodes `≤ a`.  (Hub task 455 checked the hub's Mathlib by build: none of
`SimpleGraph.isAcyclic_pathGraph`, `SimpleGraph.pathGraph_isAcyclic`,
`SimpleGraph.isTree_pathGraph`, `SimpleGraph.pathGraph_isTree` exists, so the proof stays.) -/
theorem pathGraph_isAcyclic (N : ℕ) : (SimpleGraph.pathGraph N).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro v w hvw
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  have key : ∀ (a : ℕ), ((v.val = a ∧ w.val = a + 1) ∨ (w.val = a ∧ v.val = a + 1)) →
      ∀ (x y : Fin N)
        (q : ((SimpleGraph.pathGraph N).deleteEdges {s(v, w)}).Walk x y),
        x.val ≤ a → y.val ≤ a := by
    intro a hva x y q
    induction q with
    | nil => exact id
    | @cons x z y h q ih =>
      intro hx
      apply ih
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.pathGraph_adj] at h
      obtain ⟨hadj, hnot⟩ := h
      by_contra hz
      have hxz : x.val + 1 = z.val := by rcases hadj with h | h <;> omega
      apply hnot
      rw [Set.mem_singleton_iff]
      rcases hva with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hxv : x = v := Fin.ext (by omega)
        have hzw : z = w := Fin.ext (by omega)
        rw [hxv, hzw]
      · have hxw : x = w := Fin.ext (by omega)
        have hzv : z = v := Fin.ext (by omega)
        rw [hxw, hzv]
        exact Sym2.eq_swap
  have hvw2 := hvw
  rw [SimpleGraph.pathGraph_adj] at hvw2
  rcases hvw2 with h | h
  · have := key v.val (Or.inl ⟨rfl, h.symm⟩) v w p le_rfl
    omega
  · have := key w.val (Or.inr ⟨rfl, h.symm⟩) w v p.reverse le_rfl
    omega

/-- The path `SimpleGraph.pathGraph (n + 1)` is a tree (`SimpleGraph.IsTree`): it is connected (`SimpleGraph.pathGraph_connected`) and acyclic (`pathGraph_isAcyclic`). -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree :=
  ⟨SimpleGraph.pathGraph_connected n, pathGraph_isAcyclic (n + 1)⟩

/-- The path on `2T + 3` nodes is a tree. -/
theorem pathG_isTree (T : ℕ) : (PGraph.graph (pathG (2 * T + 3))).IsTree :=
  (pathGraphIso (2 * T + 3) (by omega)).isTree_iff.mpr (pathGraph_isTree (2 * T + 2))

/-- The 3-cycle is not a tree: `0 → 1 → 2 → 0` is a cycle. -/
theorem cycleG_not_tree : ¬ (PGraph.graph cycleG).IsTree := by
  intro ht
  have h01 := cycleG_adj_of_ne 0 1 (by decide)
  have h12 := cycleG_adj_of_ne 1 2 (by decide)
  have h20 := cycleG_adj_of_ne 2 0 (by decide)
  have hc : (SimpleGraph.Walk.cons h01 (SimpleGraph.Walk.cons h12
      (SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil))).IsCycle := by
    rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.cons_isPath_iff,
      SimpleGraph.Walk.cons_isPath_iff]
    refine ⟨⟨⟨SimpleGraph.Walk.IsPath.nil, ?_⟩, ?_⟩, ?_⟩ <;>
      first | decide | simp
  exact ht.2 _ hc

/-! ## The 6-cycle and the two lone-agent configurations of `#nodes` -/

/-- The consistently labelled 6-cycle: port `0` forward, port `1` backward. -/
@[reducible] def ring6G : PGraph where
  n := 6
  deg _ := 2
  nbr v p := if p = 0 then v + 1 else v - 1
  back _ p := if p = 0 then 1 else 0

/-- The consistently labelled 6-cycle `ring6G` is a valid port graph (`PGraph.Valid`). -/
theorem ring6G_valid : ring6G.Valid := by
  unfold PGraph.Valid ring6G
  decide

/-- The consistently labelled 6-cycle `ring6G` is simple (`PGraph.Simple`): no port `p` with `p < ring6G.deg v` leads back to `v` itself, and distinct ports from the same `v` lead to distinct neighbours. -/
theorem ring6G_simple : ring6G.Simple := by
  have h1 : ∀ (v : Fin 6) (p : Fin 2), ring6G.nbr v p.val ≠ v := by decide
  have h2 : ∀ (v : Fin 6) (p q : Fin 2), ring6G.nbr v p.val = ring6G.nbr v q.val → p = q := by
    decide
  intro v p hp
  refine ⟨h1 v ⟨p, hp⟩, fun q hq heq => ?_⟩
  exact congrArg Fin.val (h2 v ⟨p, hp⟩ ⟨q, hq⟩ heq)

/-- The consistently labelled 6-cycle `ring6G` is connected (`PGraph.Connected`): `0 < 6`, and any two nodes `v w : Fin 6` are joined by a reflexive-transitive chain of `ring6G.Adj` steps. -/
theorem ring6G_connected : ring6G.Connected := by
  refine ⟨show 0 < 6 by decide, ?_⟩
  have step : ∀ v : Fin 6, Relation.ReflTransGen ring6G.Adj v (v + 1) := fun v =>
    Relation.ReflTransGen.single ⟨0, show (0 : ℕ) < 2 by decide,
      show (if (0 : ℕ) = 0 then v + 1 else v - 1) = v + 1 by simp⟩
  have hw : ∀ v w : Fin 6, w = v ∨ w = v + 1 ∨ w = v + 1 + 1 ∨ w = v + 1 + 1 + 1 ∨
      w = v + 1 + 1 + 1 + 1 ∨ w = v + 1 + 1 + 1 + 1 + 1 := by decide
  intro v w
  rcases hw v w with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact step v
  · exact (step v).trans (step (v + 1))
  · exact ((step v).trans (step (v + 1))).trans (step (v + 1 + 1))
  · exact (((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans
      (step (v + 1 + 1 + 1))
  · exact ((((step v).trans (step (v + 1))).trans (step (v + 1 + 1))).trans
      (step (v + 1 + 1 + 1))).trans (step (v + 1 + 1 + 1 + 1))

/-- One agent on the 3-cycle with the input `3` (a yes-instance of `#nodes`). -/
@[reducible] def ring3Cfg : Config := ⟨cycleG, 1, fun _ => 0, fun _ => natBits 3⟩

/-- One agent on the 6-cycle with the input `3` (a no-instance of `#nodes`). -/
@[reducible] def ring6Cfg : Config := ⟨ring6G, 1, fun _ => 0, fun _ => natBits 3⟩

/-- **The lone agent sees the same on the two cycles in every round**: its view is
`(2, entry, ∅)` on both, and the entry port depends on the port taken only. -/
theorem ring_simulation (prog : Program) (K : Know) : ∀ t,
    (run prog K ring6Cfg (fun _ => 0) t 0).st = (run prog K ring3Cfg (fun _ => 0) t 0).st ∧
    (run prog K ring6Cfg (fun _ => 0) t 0).entry =
      (run prog K ring3Cfg (fun _ => 0) t 0).entry ∧
    (run prog K ring6Cfg (fun _ => 0) t 0).dec = (run prog K ring3Cfg (fun _ => 0) t 0).dec := by
  intro t
  induction t with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hent, hdec⟩ := ih
    set a := run prog K ring6Cfg (fun _ => 0) t 0 with ha
    set b := run prog K ring3Cfg (fun _ => 0) t 0 with hb
    have hdeg : ring6G.deg a.node = cycleG.deg b.node := rfl
    have hA : run prog K ring6Cfg (fun _ => 0) (t + 1) 0 =
        moveAgent ring6G a (prog.step a.st (viewOf ring6Cfg _ 0)).1
          (prog.step a.st (viewOf ring6Cfg _ 0)).2.1
          (prog.step a.st (viewOf ring6Cfg _ 0)).2.2 := rfl
    have hB : run prog K ring3Cfg (fun _ => 0) (t + 1) 0 =
        moveAgent cycleG b (prog.step b.st (viewOf ring3Cfg _ 0)).1
          (prog.step b.st (viewOf ring3Cfg _ 0)).2.1
          (prog.step b.st (viewOf ring3Cfg _ 0)).2.2 := rfl
    rw [view_single _ rfl, ← ha, hdeg, hst, hent] at hA
    rw [view_single _ rfl, ← hb] at hB
    rw [hA, hB]
    generalize prog.step b.st ⟨cycleG.deg b.node, b.entry, 0⟩ = r
    obtain ⟨st, mv, out⟩ := r
    rcases mv with _ | p
    · rw [moveAgent_none, moveAgent_none]
      exact ⟨rfl, rfl, by rw [hdec]⟩
    · by_cases hp : p < 2
      · rw [moveAgent_some_lt _ _ _ _ _ (show p < ring6G.deg a.node from hp),
          moveAgent_some_lt _ _ _ _ _ (show p < cycleG.deg b.node from hp)]
        exact ⟨rfl, rfl, by rw [hdec]⟩
      · rw [moveAgent_some_ge _ _ _ _ _ (show ¬ p < ring6G.deg a.node from hp),
          moveAgent_some_ge _ _ _ _ _ (show ¬ p < cycleG.deg b.node from hp)]
        exact ⟨rfl, rfl, by rw [hdec]⟩

/-! ## A lone agent told nothing fails: `path`, `tree`, `#nodes` -/

/-- A variant that admits a lone agent (`team = .unknown` or `.single`). -/
theorem lone_ok_one (ax : DecideAxes) (hteam : ax.team = .unknown ∨ ax.team = .single) :
    ax.team.ok 1 := by
  rcases hteam with h | h <;> rw [h] <;> simp [Team.ok]

/-- With `knowledge = .none` and a team that is not known, the agents are told nothing. -/
theorem lone_knowOf (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (c : Config) :
    knowOf ax c = ⟨none, none, none⟩ := by
  have hnt : ax.team ≠ .known := by rcases hteam with h | h <;> rw [h] <;> decide
  simp [knowOf, hknow, hnt]

/-- **A lone agent fails on every problem that holds on the long paths and fails on the
3-cycle**, over the simple graphs. -/
theorem lone_fails_path_cycle (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (P : Problem)
    (hyes : ∀ T, P.1 (pathCfg T)) (hno : ¬ P.1 cycleCfg) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → (w.prob = P ∧ w.c.g.Simple) → DSolves ax alg w := by
  intro hall
  have hok : ax.team.ok 1 := lone_ok_one ax hteam
  have hK := lone_knowOf ax hknow hteam
  set prog := alg P
  have hC := hall ⟨P, cycleCfg, fun _ => 0⟩
    ⟨cycleG_valid, cycleG_connected, hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, cycleG_simple⟩
  obtain ⟨-, -, -, hnoC⟩ := hC
  obtain ⟨i, T, hT⟩ := hnoC hno
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hP := hall ⟨P, pathCfg T, fun _ => 0⟩
    ⟨pathG_valid (by omega), pathG_connected (by omega), hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, pathG_simple (by omega)⟩
  obtain ⟨-, -, hyesP, -⟩ := hP
  have hsim := (simulation prog ⟨none, none, none⟩ T T le_rfl).2.2.1
  have hT' : (run prog ⟨none, none, none⟩ cycleCfg (fun _ => 0) T 0).dec = some false := by
    have := hT
    simp only [runOf, hK] at this
    exact this
  have := hyesP (hyes T) 0 T false (by
    simp only [runOf, hK]
    rw [hsim, hT'])
  exact absurd this (by decide)

/-- No algorithm `alg` decides `pathProb` on all simple instances admitted by `ax` (`InstanceOk ax w` and `w.prob = pathProb ∧ w.c.g.Simple`): `hknow : ax.knowledge = .none` and `hteam : ax.team = .unknown ∨ ax.team = .single` say a lone agent is told nothing about the team. -/
theorem lone_path_fails (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → (w.prob = pathProb ∧ w.c.g.Simple) → DSolves ax alg w :=
  lone_fails_path_cycle ax hknow hteam pathProb
    (fun T => ⟨fun _ => rfl, 2 * T + 3, ⟨pathGraphIso (2 * T + 3) (by omega)⟩⟩)
    (by rintro ⟨-, m, ⟨f⟩⟩; exact cycleG_not_pathGraph m ⟨f⟩) alg

/-- No algorithm `alg` decides `treeProb` on all simple instances admitted by `ax` (`InstanceOk ax w` and `w.prob = treeProb ∧ w.c.g.Simple`): `hknow : ax.knowledge = .none` and `hteam : ax.team = .unknown ∨ ax.team = .single` say a lone agent is told nothing about the team. -/
theorem lone_tree_fails (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → (w.prob = treeProb ∧ w.c.g.Simple) → DSolves ax alg w :=
  lone_fails_path_cycle ax hknow hteam treeProb (fun T => ⟨fun _ => rfl, pathG_isTree T⟩)
    (by rintro ⟨-, ht⟩; exact cycleG_not_tree ht) alg

theorem lone_nodes_fails (ax : DecideAxes) (hknow : ax.knowledge = .none)
    (hteam : ax.team = .unknown ∨ ax.team = .single) (alg : Problem → Program) :
    ¬ ∀ w, InstanceOk ax w → (w.prob = nodesProb ∧ w.c.g.Simple) → DSolves ax alg w := by
  intro hall
  have hok : ax.team.ok 1 := lone_ok_one ax hteam
  have hK := lone_knowOf ax hknow hteam
  set prog := alg nodesProb
  have hC := hall ⟨nodesProb, ring6Cfg, fun _ => 0⟩
    ⟨ring6G_valid, ring6G_connected, hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, ring6G_simple⟩
  obtain ⟨-, -, -, hnoC⟩ := hC
  have hnot : ¬ nodesProb.1 ring6Cfg := by
    rintro ⟨m, hin, hn⟩
    have h6 : m = 6 := hn.symm
    subst h6
    exact absurd (natBits_injective (hin 0)) (by decide)
  obtain ⟨i, T, hT⟩ := hnoC hnot
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have hP := hall ⟨nodesProb, ring3Cfg, fun _ => 0⟩
    ⟨cycleG_valid, cycleG_connected, hok, fun i j _ => Subsingleton.elim i j⟩
    ⟨rfl, cycleG_simple⟩
  obtain ⟨-, -, hyesP, -⟩ := hP
  have hsim := (ring_simulation prog ⟨none, none, none⟩ T).2.2
  have hT' : (run prog ⟨none, none, none⟩ ring6Cfg (fun _ => 0) T 0).dec = some false := by
    have := hT
    simp only [runOf, hK] at this
    exact this
  have hyes3 : nodesProb.1 ring3Cfg := ⟨3, fun _ => rfl, rfl⟩
  have := hyesP hyes3 0 T false (by
    simp only [runOf, hK]
    rw [← hsim, hT'])
  exact absurd this (by decide)

/-! ## The `QuestionOnT` shape of the restated rows -/

/-- If no algorithm decides `P` on the simple graphs of the variant, the restated row
`QuestionOnT` over `assemble ax decidingGoal` holds. -/
theorem questionOnT_of_fails (ax : DecideAxes) (P : Problem)
    (h : ∀ alg : Problem → Program, ¬ ∀ w, InstanceOk ax w →
      (w.prob = P ∧ w.c.g.Simple) → DSolves ax alg w) :
    QuestionOnT (assemble ax decidingGoal)
      (fun w : DInstance => w.prob = P ∧ w.c.g.Simple)
      .finite .finite .finite .finite := by
  rintro ⟨alg, C, -, -, -, -, hall⟩
  exact h alg fun w hw hP => hall w ⟨⟨hw, trivial⟩, hP⟩

end MobilityMatters.Survey.DecidingAgents.LoneAgent
