module

public import MobilityMatters.Survey.Dispersion.Models.TreeRooted
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealAdversary
public import MobilityMatters.Assemble.ParentTreeRevealParts
public import MobilityMatters.Survey.Dispersion.Shared.TwoMulSqLe

@[expose] public section

/-!
# Rooted trees, `k = n`: `Ω(D²)` rounds ([Disser2020General] Thm 2.5)

Subtask of hub task 425 (row `obligation_lb_Disser2020General_tree_rooted_0`).
[Disser2020General] (arXiv 1610.01753v1) Thm 2.5 p. 5 (proof p. 10, Lemma 4.1 pp. 6-9 with
`L = 1`): with `k = n` agents from a common vertex, every deterministic strategy needs `D²/3`
rounds on some tree of height `D = ω(1)`.  Transferred to dispersion: with `k = n` a dispersed
configuration occupies every node.  Stated on the class `k = n` (the source's precondition); the
row (class `True`) follows.  The statement is over the generated model `model_tree_rooted`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeRootedDepthLower

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- The program `u` with the node label of its view erased (copied from `Rows/Tree.lean`,
`eraseNode`, hub task 424).

**Status of this file** (hub task 515, subtask of 425):

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.5 p.5 (proof p.10, Lemma 4.1 pp.6-9 with `L = 1`), transferred to dispersion ([Augustine2018Tradeoffs] §3.1 p.5) | `treeRooted_depthSquaredLower` | PROVED over `model_tree_rooted` (class `k = n`) |
| Lemma 4.1 with `L = 1` (the revealer's tree) | `CollaborativeExploration.TreeNAgentsRevealAdversary.reveal_adversary` | PROVED (hub tasks 471, 474-476, 490, 491; imported) |
| anonymous nodes: the run is the labelled run of the program with the node label erased | `eraseNode`, `anonInst`, `canon_conf`, `canon_pos` | PROVED |
| the hard tree is admitted (tree, `k = n`, all agents at the root, labels `[0, k)`, anonymous) | `anonInst_ok` | PROVED |
| dispersed with `k = n` means every node occupied: the time bridge | `time_ge_of_unvisited` | PROVED |
| height ≤ diameter ≤ 2·height | `height_le_diam`, `diam_le_two_height` | PROVED |
| `(2m)² ≤ 12 ⌊m(m-1)/2⌋` for `m ≥ 3` | `two_mul_sq_le` | PROVED |

The helpers are adapted from `Survey/Dispersion/Rows/Tree.lean` (hub task 424, variant `tree`);
the only change of reading is the start: `initial = rooted` (`Graphs.Rooted`, every agent at the
root, `anonInst_ok`) instead of `arbitrary`.  The witness family: height `m = N + 3`,
`n = 4 (m²)^m` nodes and `k = n` agents (`team = size`, the class of the statement), so the
diameter `D ∈ [m, 2m]` grows like `√(log n)`: the paper's existential reading (p.5, "there
exists a tree ... with height D = ω(1)"), not a bound for every diameter.  Constant `c = 12`:
`D² ≤ 4 m² ≤ 12 ⌊m(m-1)/2⌋ ≤ 12 · time`.  The proof does not use that the program solves the
variant; an unbounded time meets the bound by its left disjunct.

**Caveats** (as in `TreeNAgents/DepthSquaredLower.lean`): the source's explorers see node labels
and communicate globally (GA-global: an engine proof certifies local programs only); the engine's
agents see less (anonymous nodes, local communication, finding E4: the arrival port reveals
nothing since every parent edge is port `0`), so the adversary, proved against the engine's
view with the port bound `n` the program reads (finding "degree bound D"), applies.  Declared
readings used: adversarial ports (GA-ports; the witness fixes them), stabilisation time (only the
dispersed conjunct of the goal at the time bound is used), labels `[0, k)` (`labelBound = 0`).
The paper fixes recorded in `RevealAdversary.lean` (`i·a(v) + 1` leaves, padding to exactly `n`
nodes) are inherited. -/
def eraseNode (u : Assemble.GraphAgents.GraphUniformProgram) :
    Assemble.GraphAgents.GraphUniformProgram :=
  { u with compute := fun D s v => u.compute D s { v with node := none } }

/-- The parent-array tree with anonymous nodes. -/
noncomputable def anonInst (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) :
    Assemble.GraphAgents.GraphAgentInstance :=
  { CollaborativeExploration.TreeNAgentsParentTree.ptInst n n par hpar hn le_rfl with
    labelsVisible := false }

/-- The canonical (fully synchronous, fault-free) run of `u` on the instance `w` of
`model_tree_rooted`. -/
noncomputable def canon (u : Assemble.GraphAgents.GraphUniformProgram)
    (w : Assemble.GraphAgents.GraphAgentInstance) :
    Assemble.GraphAgents.GraphAgentExecution (u.runAlgorithm w.team) w :=
  (Assemble.GraphAgents.graphAgentExecution w (u.runProgram w.team)
    (parts_tree_rooted.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam))).toRelaxed

/-- The canonical run is admitted by `model_tree_rooted`. -/
theorem canon_admitted (u : Assemble.GraphAgents.GraphUniformProgram)
    (w : Assemble.GraphAgents.GraphAgentInstance) :
    parts_tree_rooted.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_tree_rooted.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree_rooted.execOk axes_tree_rooted w (Nat.max_eq_right w.hteam) (canon u w) ∧
    Assemble.GraphAgents.execDelay (canon u w) = 0 := by
  have hf : MobilityMatters.Schedule.IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, Assemble.GraphAgents.execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

/-- **Label masking**: the canonical run on the anonymous tree is, round by round, the labelled
run (with the initial configuration of `tree_n_agents`) of the program with the node label
erased. -/
theorem canon_conf (u : Assemble.GraphAgents.GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) :
    ∀ t, (canon u (anonInst n par hpar hn)).conf t =
      Assemble.GraphAgents.graphAgentRun
        (CollaborativeExploration.TreeNAgentsParentTree.ptInst n n par hpar hn le_rfl)
        ((eraseNode u).runProgram n)
        (CollaborativeExploration.TreeNAgentsParentTree.parts_reveal.initialConf
          (CollaborativeExploration.TreeNAgentsParentTree.ptInst n n par hpar hn le_rfl)
          ((eraseNode u).runProgram n) (Nat.max_eq_right (le_trans hn le_rfl))) t
  | 0 => rfl
  | t + 1 => by
    show Assemble.GraphAgents.graphAgentRound (anonInst n par hpar hn) (u.runProgram n)
        ((canon u (anonInst n par hpar hn)).conf t) = _
    rw [canon_conf u n par hpar hn t]
    rfl

theorem canon_pos (u : Assemble.GraphAgents.GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) (t : ℕ)
    (i : Fin (u.runProgram n).agents) :
    ((canon u (anonInst n par hpar hn)).conf t i).1.1.val =
      (CollaborativeExploration.TreeNAgentsParentTree.ptPos (eraseNode u) n n par hpar hn le_rfl
        t i).val := by
  rw [canon_conf u n par hpar hn t]
  rfl

/-- The anonymous tree is admitted by the variant `tree_rooted` (`k = n` agents, all at the
root, anonymous nodes). -/
theorem anonInst_ok (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) :
    parts_tree_rooted.instanceOk axes_tree_rooted (anonInst n par hpar hn) := by
  refine ⟨show Graphs.AtMostNodes n n from ⟨hn, le_rfl⟩, fun a b hab => Fin.ext hab,
    fun i => by show i.val < n + 0; have : i.val < n := i.isLt; omega,
    ⟨show 1 ≤ n from hn, le_rfl, fun _ => rfl⟩, fun _ _ => rfl,
    CollaborativeExploration.TreeNAgentsParentTree.ptH_isTree hpar hn,
    fun _ => (CollaborativeExploration.TreeNAgentsParentTree.ptH_isTree hpar hn).1,
    fun _ _ _ h => h.symm, show 1 ≤ n from hn,
    inferInstanceAs (Countable (Fin n)), rfl, show 0 ≤ 0 from le_rfl⟩

/-- **The time bridge**: if no agent of the erased program reaches `v` before the round `L`
on the labelled tree, a bounded dispersion time on the anonymous tree is at least `L`
(dispersed with `k = n` means every node occupied). -/
theorem time_ge_of_unvisited (alg : model_tree_rooted.Algo) (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n)
    (v : ℕ) (hv : v < n) (L : ℕ)
    (hmiss : ∀ t, t < L → ∀ i,
      (CollaborativeExploration.TreeNAgentsParentTree.ptPos (eraseNode alg.1) n n par hpar hn
        le_rfl t i).val ≠ v)
    (hb : model_tree_rooted.timeBounded alg (anonInst n par hpar hn)) :
    L ≤ model_tree_rooted.time alg (anonInst n par hpar hn) := by
  obtain ⟨h, t, ht⟩ := hb
  show L ≤ Assemble.GraphAgents.Compose.leastTime
    (parts_tree_rooted.TimeBound axes_tree_rooted
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
  obtain ⟨htim, hconf, hok, hdel⟩ := canon_admitted alg.1 (anonInst n par hpar hn)
  obtain ⟨r, hr, hgoal⟩ := Assemble.GraphAgents.Compose.leastTime_spec
    (B := parts_tree_rooted.TimeBound axes_tree_rooted
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
    h ⟨t, ht⟩ (canon alg.1 (anonInst n par hpar hn)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  have hinj := hgoal.1
  let f : Fin (alg.1.runProgram n).agents → Fin n := fun i =>
    ((canon alg.1 (anonInst n par hpar hn)).conf r i).1.1
  have hcard : (alg.1.runProgram n).agents = n := Nat.max_eq_right hn
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra hne
    refine hinj i j ?_ ?_ hne hij
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show i.val < n from by have := i.isLt; omega⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val < n from by have := j.isLt; omega⟩
  have hfs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by simp [hcard]⟩).2
  obtain ⟨a, ha⟩ := hfs ⟨v, hv⟩
  by_contra hlt
  have := canon_pos alg.1 n par hpar hn r a
  exact hmiss r (by omega) a (by rw [← this]; exact congrArg Fin.val ha)

/-- The height of the tree is at most its diameter. -/
theorem height_le_diam (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) :
    Finset.univ.sup (fun v : Fin n => CollaborativeExploration.TreeNAgentsParentTree.lvl par v.val)
      ≤ graphDiameter
          (CollaborativeExploration.TreeNAgentsParentTree.ptH n par) := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun v : Fin n => CollaborativeExploration.TreeNAgentsParentTree.lvl par v.val)
  rw [hv, ← CollaborativeExploration.TreeNAgentsParentTree.ptH_dist hpar hn v]
  exact dist_le_graphDiameter
    (CollaborativeExploration.TreeNAgentsParentTree.ptH_connected hpar hn) _ _

/-- The diameter of the tree is at most twice its height. -/
theorem diam_le_two_height (n : ℕ) (par : ℕ → ℕ)
    (hpar : CollaborativeExploration.TreeNAgentsParentTree.ParentOk n par) (hn : 1 ≤ n) :
    graphDiameter (CollaborativeExploration.TreeNAgentsParentTree.ptH n par)
      ≤ 2 * Finset.univ.sup
        (fun v : Fin n => CollaborativeExploration.TreeNAgentsParentTree.lvl par v.val) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, b, hab⟩ := SimpleGraph.exists_dist_eq_diam
    (G := CollaborativeExploration.TreeNAgentsParentTree.ptH n par)
  have hle : ∀ x : Fin n, CollaborativeExploration.TreeNAgentsParentTree.lvl par x.val ≤
      Finset.univ.sup
        (fun v : Fin n => CollaborativeExploration.TreeNAgentsParentTree.lvl par v.val) :=
    fun x => Finset.le_sup
      (f := fun v : Fin n => CollaborativeExploration.TreeNAgentsParentTree.lvl par v.val)
      (Finset.mem_univ x)
  have htri := (CollaborativeExploration.TreeNAgentsParentTree.ptH_connected hpar hn).dist_triangle
    (u := a) (v := ⟨0, hn⟩) (w := b)
  rw [SimpleGraph.dist_comm (u := a) (v := ⟨0, hn⟩),
    CollaborativeExploration.TreeNAgentsParentTree.ptH_dist hpar hn a,
    CollaborativeExploration.TreeNAgentsParentTree.ptH_dist hpar hn b] at htri
  show (CollaborativeExploration.TreeNAgentsParentTree.ptH n par).diam ≤ _
  rw [← hab]
  have := hle a
  have := hle b
  omega

/-- `3 ≤ m` gives `(2m)² ≤ 12 ⌊m(m-1)/2⌋`. -/
theorem two_mul_sq_le (m : ℕ) (hm : 3 ≤ m) : (2 * m) ^ 2 ≤ 12 * (m * (m - 1) / 2) :=
  Shared.TwoMulSqLe.two_mul_sq_le m hm

/-- **[Disser2020General] Thm 2.5** over `model_tree_rooted`, on the instances with `k = n`:
time `Ω(diameter²)`. -/
theorem treeRooted_depthSquaredLower :
    NeedsOmegaTimeT model_tree_rooted (fun w => model_tree_rooted.diameter w ^ 2)
      (fun w => model_tree_rooted.team w = model_tree_rooted.size w) := by
  intro alg _
  refine ⟨12, by norm_num, fun N => ?_⟩
  set m := N + 3 with hmdef
  have hm : 3 ≤ m := by omega
  set n := 4 * (m ^ 2) ^ m with hndef
  have hmn : 4 * (m ^ 2) ^ m ≤ n := le_rfl
  have hn1 : 1 ≤ n := by
    have : 0 < (m ^ 2) ^ m := by positivity
    omega
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ :=
    CollaborativeExploration.TreeNAgentsRevealAdversary.reveal_adversary
      (eraseNode alg.1) m n hm hmn hn1
  have hadm : model_tree_rooted.admits alg (anonInst n par hpar hn1) :=
    (Assemble.GraphAgents.Compose.composeU_admits axes_tree_rooted familyGoal false
      parts_tree_rooted alg _).2 (anonInst_ok n par hpar hn1)
  have hdiam : model_tree_rooted.diameter (anonInst n par hpar hn1) =
      graphDiameter
        (CollaborativeExploration.TreeNAgentsParentTree.ptH n par) := rfl
  have hlo := height_le_diam n par hpar hn1
  have hhi := diam_le_two_height n par hpar hn1
  rw [hdep] at hlo hhi
  refine ⟨anonInst n par hpar hn1, hadm, rfl, ?_, ?_⟩
  · show N ≤ model_tree_rooted.diameter (anonInst n par hpar hn1) ^ 2
    rw [hdiam]
    have : graphDiameter
        (CollaborativeExploration.TreeNAgentsParentTree.ptH n par) ≤
        graphDiameter
          (CollaborativeExploration.TreeNAgentsParentTree.ptH n par) ^ 2 := by
      rcases Nat.eq_zero_or_pos (graphDiameter
          (CollaborativeExploration.TreeNAgentsParentTree.ptH n par)) with h | h
      · rw [h]; simp
      · exact Nat.le_self_pow (by norm_num) _
    omega
  · by_cases hb : model_tree_rooted.timeBounded alg (anonInst n par hpar hn1)
    · right
      show model_tree_rooted.diameter (anonInst n par hpar hn1) ^ 2 ≤ _
      rw [hdiam]
      have ht := time_ge_of_unvisited alg n par hpar hn1 v hv _ hmiss hb
      have h3 := two_mul_sq_le m hm
      have h4 : graphDiameter
          (CollaborativeExploration.TreeNAgentsParentTree.ptH n par) ^ 2 ≤ (2 * m) ^ 2 :=
        Nat.pow_le_pow_left hhi 2
      nlinarith
    · left; exact hb

end MobilityMatters.Survey.Dispersion.TreeRootedDepthLower
