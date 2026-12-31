module

public import MobilityMatters.Survey.Dispersion.Models.Tree
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Tree
public import MobilityMatters.Formalization.Claims.Dispersion.Tree
public import MobilityMatters.Assemble.GraphAgents.ComposeFacts
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealAdversary
public import MobilityMatters.Assemble.ParentTreeRevealParts
public import MobilityMatters.Survey.Dispersion.Shared.TwoMulSqLe

@[expose] public section

/-!
# Dispersion, `tree`: the `Ω(D²)` time row ([Disser2020General] Thm 2.5; hub task 424)

| source | Lean name | status |
|---|---|---|
| [Disser2020General] Thm 2.5 p.5 (proof p.10, Lemma 4.1 pp.6-9 with `L = 1`), transferred to dispersion ([Augustine2018Tradeoffs] §3.1 p.5) | `obligation_lb_Disser2020General_tree_0` | PROVED over `model_tree` |
| the run on anonymous nodes is the labelled run of the program with the node label erased | `eraseNode`, `anonInst`, `canon_conf`, `canon_pos` | PROVED |
| the hard tree is admitted (`k = n`, all agents at the root) | `anonInst_ok` | PROVED |
| dispersed with `k = n` means every node occupied: the time bridge | `time_ge_of_unvisited` | PROVED |
| height ≤ diameter ≤ 2·height | `height_le_diam`, `diam_le_two_height` | PROVED |
| `(2m)² ≤ 12 ⌊m(m-1)/2⌋` for `m ≥ 3` | `two_mul_sq_le` | PROVED |

**Where the bound comes from.**  The adversary is the one proved for collaborative exploration,
`TreeNAgentsRevealAdversary.reveal_adversary` (hub task 471 and its subtasks 474, 475, 476, 490,
491; `Survey/CollaborativeExploration/TreeNAgents/`): for every uniform program, `m ≥ 3` and
`n ≥ 4 (m²)^m` it builds a tree on exactly `n` nodes of height `m` (parent array, port bound `n`,
`n` agents at the root) with a node no agent reaches before the round `m(m-1)/2`.  That lemma is
stated for visible node labels; dispersion on `tree` has anonymous nodes, so it is applied to the
program `eraseNode u`, which ignores the node label: its labelled run is, round by round, the run
of `u` on the same tree with anonymous nodes (`canon_conf`, by `rfl` on each round).  The paper
fixes recorded in `RevealAdversary.lean` (`i·a(v) + 1` leaves, padding to exactly `n` nodes) are
inherited.  With `k = n` agents on `n` nodes, the first conjunct of the dispersion goal
(pairwise distinct nodes) makes the positions a bijection, so the unreached node bounds a
bounded time from below.  The witness family: height `m = N + 3`, `n = 4 (m²)^m` nodes, so the
diameter `D ∈ [m, 2m]` grows like `√(log n)`, the paper's existential reading (p.5 "there exists
a tree ... with height D = ω(1)"); the bound is not claimed for larger diameters.  The constant:
`D² ≤ 4 m² ≤ 12 ⌊m(m-1)/2⌋ ≤ 12 · time`.  The proof does not use that the algorithm solves the
variant: an unbounded time meets `NeedsOmegaTimeT` by its left disjunct.

**The audit's transfer (hub task 216, R3) is now Lean-checked**: the rooted start with `k = n` is
admitted (`initial = arbitrary`, `count = k-le-n`); anonymous nodes are handled by `eraseNode`; the
program reads the port bound `n` (finding "degree bound D", the source's strategy may depend on
`n`) and the arrival ports (finding E4), both part of the engine view the adversary is proved
against; `D` is `Model.diameter` and the source's `D` the height, related by `height_le_diam` and
`diam_le_two_height`.  Declared readings used: adversarial ports (GA-ports; the witness fixes
them), stabilisation time (finding "stabilisation vs termination"; only the dispersed conjunct of
the goal at the time bound is used), labels `[0, k)` (label space `.team`, `labelBound = 0`).
-/

namespace MobilityMatters.Survey.Dispersion.RowsTree

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree

/-- The program `u` with the node label of its view erased. -/
def eraseNode (u : GraphUniformProgram) : GraphUniformProgram :=
  { u with compute := fun D s v => u.compute D s { v with node := none } }

/-- The parent-array tree with anonymous nodes. -/
noncomputable def anonInst (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    GraphAgentInstance :=
  { ptInst n n par hpar hn le_rfl with labelsVisible := false }

/-- The canonical run of `u` on the instance `w` of the dispersion model. -/
noncomputable def canon (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    (parts_tree.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam))).toRelaxed

open MobilityMatters.Schedule in
/-- The canonical run `canon u w` is admitted by the variant `tree`: its schedule satisfies the
fully synchronous timing predicate, it starts in the initial configuration, it satisfies the
execution conditions `execOk` (no faults), and its delay is `0`. -/
theorem canon_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_tree.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_tree.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree.execOk axes_tree w (Nat.max_eq_right w.hteam) (canon u w) ∧
    execDelay (canon u w) = 0 := by
  have hf : IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

/-- The canonical run on the anonymous tree is the labelled run of the program with the node
label erased. -/
theorem canon_conf (u : GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) : ∀ t, (canon u (anonInst n par hpar hn)).conf t =
      graphAgentRun (ptInst n n par hpar hn le_rfl) ((eraseNode u).runProgram n)
        (parts_reveal.initialConf
          (ptInst n n par hpar hn le_rfl) ((eraseNode u).runProgram n)
          (Nat.max_eq_right (le_trans hn le_rfl))) t
  | 0 => rfl
  | t + 1 => by
    show graphAgentRound (anonInst n par hpar hn) (u.runProgram n)
        ((canon u (anonInst n par hpar hn)).conf t) = _
    rw [canon_conf u n par hpar hn t]
    rfl

/-- At every round `t`, the node of agent `i` in the canonical run of `u` on the anonymous tree
equals the position `ptPos` of `i` under the node-erased program `eraseNode u` on the labelled tree. -/
theorem canon_pos (u : GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) (t : ℕ) (i : Fin (u.runProgram n).agents) :
    ((canon u (anonInst n par hpar hn)).conf t i).1.1.val =
      (ptPos (eraseNode u) n n par hpar hn le_rfl t i).val := by
  rw [canon_conf u n par hpar hn t]
  rfl

/-- The anonymous tree is admitted by the variant `tree`. -/
theorem anonInst_ok (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    parts_tree.instanceOk axes_tree (anonInst n par hpar hn) := by
  refine ⟨show Graphs.AtMostNodes n n from ⟨hn, le_rfl⟩, fun a b hab => Fin.ext hab,
    fun i => by show i.val < n + 0; have : i.val < n := i.isLt; omega,
    ⟨show 1 ≤ n from hn, le_rfl, fun _ => rfl⟩, trivial, ptH_isTree hpar hn,
    fun _ => (ptH_isTree hpar hn).1, fun _ _ _ h => h.symm, show 1 ≤ n from hn,
    inferInstanceAs (Countable (Fin n)), rfl, show 0 ≤ 0 from le_rfl⟩

/-- **The time bridge**: if no agent of the erased program reaches `v` before the round `L`
on the labelled tree, a bounded dispersion time on the anonymous tree is at least `L`
(dispersed with `k = n` means every node occupied). -/
theorem time_ge_of_unvisited (alg : model_tree.Algo) (n : ℕ) (par : ℕ → ℕ)
    (hpar : ParentOk n par) (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (L : ℕ)
    (hmiss : ∀ t, t < L → ∀ i, (ptPos (eraseNode alg.1) n n par hpar hn le_rfl t i).val ≠ v)
    (hb : model_tree.timeBounded alg (anonInst n par hpar hn)) :
    L ≤ model_tree.time alg (anonInst n par hpar hn) := by
  obtain ⟨h, t, ht⟩ := hb
  show L ≤ leastTime
    (parts_tree.TimeBound axes_tree
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
  obtain ⟨htim, hconf, hok, hdel⟩ := canon_admitted alg.1 (anonInst n par hpar hn)
  obtain ⟨r, hr, hgoal⟩ := leastTime_spec
    (B := parts_tree.TimeBound axes_tree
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
theorem height_le_diam (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    Finset.univ.sup (fun v : Fin n => lvl par v.val) ≤ graphDiameter (ptH n par) := by
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun v : Fin n => lvl par v.val)
  rw [hv, ← ptH_dist hpar hn v]
  exact dist_le_graphDiameter (ptH_connected hpar hn) _ _

/-- The diameter of the tree is at most twice its height. -/
theorem diam_le_two_height (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    graphDiameter (ptH n par) ≤ 2 * Finset.univ.sup (fun v : Fin n => lvl par v.val) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨a, b, hab⟩ := SimpleGraph.exists_dist_eq_diam (G := ptH n par)
  have hle : ∀ x : Fin n, lvl par x.val ≤ Finset.univ.sup (fun v : Fin n => lvl par v.val) :=
    fun x => Finset.le_sup (f := fun v : Fin n => lvl par v.val) (Finset.mem_univ x)
  have htri := (ptH_connected hpar hn).dist_triangle (u := a) (v := ⟨0, hn⟩) (w := b)
  rw [SimpleGraph.dist_comm (u := a) (v := ⟨0, hn⟩), ptH_dist hpar hn a, ptH_dist hpar hn b] at htri
  show (ptH n par).diam ≤ _
  rw [← hab]
  have := hle a
  have := hle b
  omega

/-- `3 ≤ m` gives `(2m)² ≤ 12 ⌊m(m-1)/2⌋`. -/
theorem two_mul_sq_le (m : ℕ) (hm : 3 ≤ m) : (2 * m) ^ 2 ≤ 12 * (m * (m - 1) / 2) :=
  Shared.TwoMulSqLe.two_mul_sq_le m hm

/-- **[Disser2020General] Thm 2.5, transferred to dispersion on trees**: `Ω(D²)` rounds,
`D` the diameter, on anonymous trees with `k = n` agents at the root. -/
theorem obligation_lb_Disser2020General_tree_0 :
    Claims.dispersion.obligation_lb_Disser2020General_tree_0 model_tree
      model_tree_assumptions := by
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
    MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsRevealAdversary.reveal_adversary
      (eraseNode alg.1) m n hm hmn hn1
  have hadm : model_tree.admits alg (anonInst n par hpar hn1) :=
    (composeU_admits axes_tree familyGoal false parts_tree alg _).2
      (anonInst_ok n par hpar hn1)
  have hdiam : model_tree.diameter (anonInst n par hpar hn1) = graphDiameter (ptH n par) := rfl
  have hlo := height_le_diam n par hpar hn1
  have hhi := diam_le_two_height n par hpar hn1
  rw [hdep] at hlo hhi
  refine ⟨anonInst n par hpar hn1, hadm, trivial, ?_, ?_⟩
  · show N ≤ model_tree.diameter (anonInst n par hpar hn1) ^ 2
    rw [hdiam]
    have : graphDiameter (ptH n par) ≤ graphDiameter (ptH n par) ^ 2 := by
      rcases Nat.eq_zero_or_pos (graphDiameter (ptH n par)) with h | h
      · rw [h]; simp
      · exact Nat.le_self_pow (by norm_num) _
    omega
  · by_cases hb : model_tree.timeBounded alg (anonInst n par hpar hn1)
    · right
      show model_tree.diameter (anonInst n par hpar hn1) ^ 2 ≤ _
      rw [hdiam]
      have ht := time_ge_of_unvisited alg n par hpar hn1 v hv _ hmiss hb
      have h3 := two_mul_sq_le m hm
      have h4 : graphDiameter (ptH n par) ^ 2 ≤ (2 * m) ^ 2 := Nat.pow_le_pow_left hhi 2
      nlinarith
    · left; exact hb

end MobilityMatters.Survey.Dispersion.RowsTree
