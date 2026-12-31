module

public import MobilityMatters.Assemble.CollaborativeExplorationCore
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Techniques.GraphInstances.PathInstance
public import MobilityMatters.Assemble.GraphAgents.Compose
public import MobilityMatters.Survey.CollaborativeExploration.Shared.RoundPos

@[expose] public section

/-!
# Collaborative exploration, large teams: the path instance of the distance lower bound

Family lemma file (hub task 676, cleanup of hub tasks 462 and 466).  The parts-independent half of
the distance lower bound `Ω(D)` of `large_global` (`LargeGlobal/DepthLower.lean`) and `large_local`
(`LargeLocal/DepthLower.lean`): the hard instance, its depth, its membership in the large-team
class, and the fact that in a fully synchronous run from node `0` an agent's node index is at most
the round.  It imports no `Models/Large*.lean` file and no row's proof file.

Hard instance: the path of `m + 2` nodes (`Dispersion.PathInstance`, a shared lemma file), every
agent on the end node `0`, labelled nodes, a team of `k = (m + 2) · (m + 2)^⌈c⌉` agents, so
`depth · n^c = (m + 1)(m + 2)^c ≤ k` (`LargeTeamClass`) and `n ≤ k`.

| source | Lean name | status |
|---|---|---|
| [Dereniowski2015Fast] p.38 (time = first visit of every node; agents start at r): the path instance, its depth `m + 1` | `pInst`, `path_connected`, `walk_val_le`, `dist_le_val`, `pInst_depth` | PROVED |
| the team `k = (m + 2)(m + 2)^⌈c⌉`, in the class `depth · n^c ≤ k` | `kOf`, `kOf_pos`, `kOf_ge`, `pInst_class` | PROVED |
| one round moves the node index by at most one (engine locality, a private copy `path_round_pos` of `GraphAgentsFacts.round_pos`, and the ports of the path), from any configuration with every agent on node `0` | `pnbr_le`, `path_run_pos_le` | PROVED |

The variant-specific parts stay in the two `DepthLower.lean` files: the well-formedness
`pInst_ok`, the canonical run `canon` with `canon_admitted`, and the time bridge `depth_le_time`
read the variant's `parts_large_*`, `axes_large_*` and `model_large_*`; a version over an arbitrary
`Compose.Parts` would need the timing and `execOk` conditions as unfolded hypotheses, so it is not
free and was not made.  `TreeSilentAdversary.canonical` is a third copy of `canon` (not touched).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamPathDepth

open MobilityMatters.Assemble.CollaborativeExploration

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Dispersion.PathInstance in
/-- The hard instance: the path of `m + 2` nodes, `k` agents on node `0`, labelled nodes. -/
noncomputable def pInst (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  { pathInst m k hk with labelsVisible := true }

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The path is connected. -/
theorem path_connected (m : ℕ) : (SimpleGraph.pathGraph (m + 2)).Connected :=
  (pathGraph_isTree (m + 1)).1

/-- A walk on the path raises the node index by at most its length. -/
theorem walk_val_le {n : ℕ} {u v : Fin n} (p : (SimpleGraph.pathGraph n).Walk u v) :
    v.val ≤ u.val + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [SimpleGraph.Walk.length_cons]
    rcases SimpleGraph.pathGraph_adj.mp h with h' | h' <;> omega

/-- The distance from `0` to the node `j` is at most `j`. -/
theorem dist_le_val (m j : ℕ) (hj : j < m + 2) :
    (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨j, hj⟩ ≤ j := by
  induction j with
  | zero =>
    rw [show (⟨0, hj⟩ : Fin (m + 2)) = 0 from rfl, SimpleGraph.dist_self]
  | succ j ih =>
    have h1 := ih (by omega)
    have hadj : (SimpleGraph.pathGraph (m + 2)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
    have h2 := (path_connected m).dist_triangle (u := 0) (v := ⟨j, by omega⟩) (w := ⟨j + 1, hj⟩)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at h2
    omega

/-- The depth of the path instance is `m + 1`. -/
theorem pInst_depth (m k : ℕ) (hk : 1 ≤ k) : depth (pInst m k hk) = m + 1 := by
  unfold depth
  apply le_antisymm
  · apply Finset.sup_le
    intro v _
    have hv : v.val < m + 2 := v.isLt
    have := dist_le_val m v.val hv
    exact (show (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨v.val, hv⟩ ≤ m + 1 by omega)
  · have hle := Finset.le_sup (f := fun v : Fin (pInst m k hk).n =>
      (pInst m k hk).H.dist ((pInst m k hk).start ⟨0, (pInst m k hk).hteam⟩) v)
      (Finset.mem_univ (⟨m + 1, by show m + 1 < m + 2; omega⟩ : Fin (pInst m k hk).n))
    refine le_trans ?_ hle
    change m + 1 ≤ (SimpleGraph.pathGraph (m + 2)).dist 0 ⟨m + 1, by omega⟩
    obtain ⟨p, hp⟩ := (path_connected m).exists_walk_length_eq_dist 0 ⟨m + 1, by omega⟩
    have := walk_val_le p
    simp only [Fin.val_zero] at this
    omega

/-- The team of the hard instance of size `m + 2`. -/
noncomputable def kOf (c : ℝ) (m : ℕ) : ℕ := (m + 2) * (m + 2) ^ ⌈c⌉₊

/-- The team `kOf c m` has at least one agent: `(m + 2) * (m + 2)^⌈c⌉₊` is a product of positive naturals. -/
theorem kOf_pos (c : ℝ) (m : ℕ) : 1 ≤ kOf c m :=
  Nat.one_le_iff_ne_zero.mpr (by unfold kOf; positivity)

/-- The team `kOf c m` has at least `m + 2` agents, i.e. at least one per node of the path, since the factor `(m + 2)^⌈c⌉₊` is positive. -/
theorem kOf_ge (c : ℝ) (m : ℕ) : m + 2 ≤ kOf c m :=
  Nat.le_mul_of_pos_right _ (by positivity)

/-- The hard instance belongs to the class: `depth · n^c ≤ k`. -/
theorem pInst_class (c : ℝ) (m : ℕ) :
    ((depth (pInst m (kOf c m) (kOf_pos c m)) : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) ^ c ≤
      ((kOf c m : ℕ) : ℝ) := by
  rw [pInst_depth]
  unfold kOf
  push_cast
  have hx : (1 : ℝ) ≤ (m : ℝ) + 2 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hpow : ((m : ℝ) + 2) ^ c ≤ ((m : ℝ) + 2) ^ ⌈c⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx (Nat.le_ceil c)
  have hm : (m : ℝ) + 1 ≤ (m : ℝ) + 2 := by linarith
  exact mul_le_mul hm hpow (Real.rpow_nonneg (by linarith) _) (by linarith)

open MobilityMatters.Survey.Dispersion.PathInstance in
/-- A port of the path raises the node index by at most one. -/
theorem pnbr_le (m : ℕ) (v : Fin (m + 2)) (q : Fin 2) : (pnbr m v q).val ≤ v.val + 1 := by
  unfold pnbr
  split_ifs <;> simp only <;> omega

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose in
/-- **Locality** (the 8-line lemma `round_pos` of `Assemble/GraphAgentsFacts.lean`, re-proved here
as `HardTreeAdversary.round_pos'` does, so that the two `DepthLower.lean` files stay within the
closure budget of 60: importing `GraphAgentsFacts` would add one file): in a round an agent stays
or moves through a port of its node. -/
private theorem path_round_pos (w : GraphAgentInstance) (p : GraphAgentProgram)
    (c : GraphAgentConf w p) (i : Fin p.agents) :
    (graphAgentRound w p c i).1.1 = (c i).1.1 ∨
      ∃ r, (graphAgentRound w p c i).1.1 = w.G.nbr (c i).1.1 r := by
  exact MobilityMatters.Survey.CollaborativeExploration.Shared.graphAgentRound_pos w p c i

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- **One edge per round**: in the fully synchronous run of any program on the path, from a
configuration with every agent on node `0`, the node index of every agent is at most the round. -/
theorem path_run_pos_le (m k : ℕ) (hk : 1 ≤ k) (p : GraphAgentProgram)
    (c0 : GraphAgentConf (pInst m k hk) p) (h0 : ∀ i, (c0 i).1.1.val = 0) :
    ∀ t i, (graphAgentRun (pInst m k hk) p c0 t i).1.1.val ≤ t := by
  intro t
  induction t with
  | zero => intro i; exact (h0 i).le
  | succ t ih =>
    intro i
    let w := pInst m k hk
    let c := graphAgentRun w p c0 t
    have hc : ∀ j, (c j).1.1.val ≤ t := ih
    change (graphAgentRound w p c i).1.1.val ≤ t + 1
    rcases path_round_pos w p c i with h | ⟨q, h⟩
    · rw [h]; have := hc i; omega
    · rw [h]
      have h1 := pnbr_le m (c i).1.1 q
      have h2 := hc i
      change (MobilityMatters.Survey.Dispersion.PathInstance.pnbr m (c i).1.1 q).val ≤ t + 1
      omega

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamPathDepth
