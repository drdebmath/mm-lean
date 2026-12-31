module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Tree
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.TreeRooted
public import MobilityMatters.Techniques.ParentTreeAdversary.RevealStage
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Trees and rooted trees, `k = n`: `Ω(D²)` rounds for every height `D` ([Disser2020General] Lemma 4.1)

Hub task 7299.  The two time rows `obligation_lb_Disser2020General_tree_0` and
`obligation_lb_Disser2020General_tree_rooted_0` were proved (hub tasks 424, 425) from one number of
nodes per height, `n = 4 (m²)^m`.  This file proves the source's lower bound over the same models
`model_tree` and `model_tree_rooted` for the source's whole range of `n`, `L`, `m` at `k = n`.

**Source.**  [Disser2020General] (arXiv 1610.01753v1), Lemma 4.1 p. 6 (proof pp. 6-9): for
`n ≥ L 16^m` and `k ≤ n^(1+1/m) / (6 L (m+1)² (2L)^(1/m))` every deterministic strategy with `k`
agents needs `L ⌊m(m-1)/2⌋` rounds on some tree on `n` nodes of height `L m`.  Thm 2.5 p. 5 (proof
p. 10) is the case `k = n`, `L = 1`, `m = ⌈√(log n)⌉`: `D²/3` rounds at one height per `n`.
Transferred to dispersion by [Augustine2018Tradeoffs] §3.1 p. 5: with `k = n` a dispersed
configuration occupies every node.

| source | Lean name | status |
|---|---|---|
| Lemma 4.1 p. 6 at `k = n`, every `L ≥ 1`, `m ≥ 2`, `n ≥ 4 L (2 L m²)^(m-1) + 2` | `tree_lemma41`, `treeRooted_lemma41` | PROVED |
| the range of Lemma 4.1 at `k = n` (its hypothesis on `k`, real exponents) is inside that range | `threshold_of_source` | PROVED |
| `D²/3` rounds for **every** `D ≥ 3` and every `n ≥ 4 (2D²)^(D-1) + 2` (Lemma 4.1 with `L = 1`) | `tree_everyD`, `treeRooted_everyD` | PROVED |
| Thm 2.5 p. 5, for every `n ≥ 2^49` and at **every** height `3 ≤ D ≤ √(log₂ n)`, not only one | `tree_thm25`, `treeRooted_thm25` | PROVED |
| row `obligation_lb_Disser2020General_tree_0` | `obligation_lb_Disser2020General_tree_0_everyD` | PROVED, as generated, from `tree_everyD` (also `RowsTree`, hub task 424) |
| row `obligation_lb_Disser2020General_tree_rooted_0` | `obligation_lb_Disser2020General_tree_rooted_0_everyD` | PROVED, as generated, from `treeRooted_everyD` (also `RowsTreeRooted`, hub task 425) |
| row `obligation_Augustine2018Tradeoffs_tree_rooted_0` | not here | PROVED as generated in `Rows/TreeRooted.lean` (hub task 425); an upper bound, so "existential in `D`" does not concern it |
| row `obligation_optimal_memory_tree_rooted` | not here | PROVED as generated in `Rows/TreeRooted.lean` (hub task 425); that upper bound and `Ω(log k)` memory, so "existential in `D`" does not concern it |
| `Ω(D²)` for every pair `D < n` (no source claims it) | `not_everyPair_of_linear_time`, `tree_not_everyPair`, `treeRooted_not_everyPair` | REFUTED (CONDITIONAL: the statement of the `O(k)`-round row `obligation_Kshemkalyani2025Almost_tree_1`, resp. `_tree_rooted_1`, is a hypothesis; both rows are proved, in `TourWalkRows` and `GroupDFSRows`, which are not imported because of the import budget; a one-off hub build of hub task 7299 applied both corollaries to them) |

**What "every `D`" means.**  For every height `D ≥ 3` there are trees that need `D²/3` rounds, for
all large `n` (`n ≥ 4 (2D²)^(D-1) + 2`, that is `D` up to order `log n / log log n`).  It cannot mean every pair
`D < n`: with `k = n` the `O(k)`-round programs take `O(n)` rounds on every tree, less than any
`D² / c` when `D` is much larger than `√n`.  For heights between these two ranges the source gives only
`L ⌊m(m-1)/2⌋`, about `D (m-1) / 2` rounds at height `D = L m`; whether `D²` holds there is the
survey's open question on the variant `tree-rooted` and stays open.

**The proof.**  The revealer is the one proved for collaborative exploration
(`TreeGlobalReveal.reveal_base`, `reveal_stage`, `reveal_final`, hub tasks 487, 488), at the team
`k = n` and with `r = 2 L m²`; its paper fixes are inherited (`L (i+1) a(v) + 1` new leaves instead of
`L (i+1) a(v)`, which is none for `a(v) = 0`; padding to exactly `n` nodes).  It is stated for visible node labels, so
it is applied to the program that ignores them (`eraseNode`), whose run is the run on anonymous
nodes (`canon_conf`), as in `Rows/Tree.lean` and `TreeRootedDepthLower.lean`; those files are over
the import budget and only treat `L = 1`, so the short bridge is repeated here for the general
revealer.  The proofs do not use that the program solves the variant; an unbounded time is the left disjunct.

**Readings.**  The source's `D` is the height, here `CollaborativeExploration.depth` (the largest
distance from the common start); the rows' `D` is the diameter, and `D ≤ diameter ≤ 2 D`.  The
source's strategies see node labels and communicate globally; the engine's agents see less, so the
bound transfers.  Time is the stabilisation time; ports are adversarial (the witness fixes them);
labels are `0, …, k - 1`.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.TreeLowerEveryD

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalParentTree
open MobilityMatters.Survey.CollaborativeExploration.TreeGlobalReveal

/-! ## Arithmetic -/

/-- With `r = 2 L m²` and `n ≥ 4 L (2 L m²)^(m-1) + 2` the size hypothesis of the revealer holds at
the team `k = n`. -/
theorem size_condition (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hn : 4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n) :
    2 ≤ 2 * L * m ^ 2 ∧
      (2 * L * m ^ 2) * (1 + 2 * L * (2 * L * m ^ 2) ^ (m - 1)) + L * n * m ^ 2 ≤
        (2 * L * m ^ 2) * n := by
  have hq : 1 ≤ L * m ^ 2 := Nat.mul_pos hL (Nat.pow_pos (by omega))
  refine ⟨by nlinarith, ?_⟩
  generalize (2 * L * m ^ 2) ^ (m - 1) = P at hn ⊢
  have h := Nat.mul_le_mul_left (L * m ^ 2) hn
  nlinarith

/-- The natural-number form of the source's range at `k = n` is inside the range of this file. -/
theorem threshold_of_pow (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hn : 2 * L * (6 * L * (m + 1) ^ 2) ^ m ≤ n) :
    4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n := by
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hbase : 2 * L * (e + 1) ^ 2 ≤ 6 * L * (e + 1 + 1) ^ 2 := by
    have : (e + 1) ^ 2 ≤ (e + 1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.mul_le_mul (by omega) this
  have hP := Nat.pow_le_pow_left hbase e
  have hsix : 6 ≤ 6 * L * (e + 1 + 1) ^ 2 := by
    have : 1 ≤ L * (e + 1 + 1) ^ 2 := Nat.mul_pos hL (Nat.pow_pos (by omega))
    nlinarith
  have hQ1 : 1 ≤ (6 * L * (e + 1 + 1) ^ 2) ^ e := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ] at hn
  generalize (6 * L * (e + 1 + 1) ^ 2) ^ e = Q at hn hP hQ1
  generalize (2 * L * (e + 1) ^ 2) ^ e = P at hP ⊢
  have h1 : Q * 6 ≤ Q * (6 * L * (e + 1 + 1) ^ 2) := Nat.mul_le_mul_left _ hsix
  have h2 : 2 * L * (Q * 6) ≤ n := (Nat.mul_le_mul_left _ h1).trans hn
  have h3 : L * P ≤ L * Q := Nat.mul_le_mul_left _ hP
  have h4 : 1 ≤ L * Q := Nat.mul_pos hL hQ1
  nlinarith

/-- **The source's range.**  The hypothesis of [Disser2020General] Lemma 4.1 (p. 6) on the number
of agents, at `k = n`, gives the size hypothesis of `tree_lemma41` and `treeRooted_lemma41` (the
source's further hypothesis `n ≥ L 16^m` is not needed). -/
theorem threshold_of_source (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m) (hn1 : 1 ≤ n)
    (hk : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (m : ℝ)) /
      (6 * (L : ℝ) * ((m : ℝ) + 1) ^ 2 * (2 * (L : ℝ)) ^ (1 / (m : ℝ)))) :
    4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n := by
  apply threshold_of_pow n L m hL hm
  have hm0 : m ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  rw [one_div] at hk
  have hb : (0 : ℝ) < (2 * (L : ℝ)) ^ ((m : ℝ)⁻¹) := Real.rpow_pos_of_pos (by positivity) _
  have hA : (0 : ℝ) < 6 * (L : ℝ) * ((m : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ (mul_pos hA hb), Real.rpow_add hnpos, Real.rpow_one] at hk
  have hroot := le_of_mul_le_mul_left hk hnpos
  have hpow := pow_le_pow_left₀ (mul_pos hA hb).le hroot m
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hm0,
    Real.rpow_inv_natCast_pow hnpos.le hm0] at hpow
  have h : (((2 * L * (6 * L * (m + 1) ^ 2) ^ m : ℕ)) : ℝ) ≤ (n : ℝ) := by
    push_cast
    rw [mul_comm]
    exact hpow
  exact_mod_cast h

/-- `2 D² ≤ 2^D` for `D ≥ 7`. -/
theorem two_mul_sq_le_two_pow (D : ℕ) (hD : 7 ≤ D) : 2 * D ^ 2 ≤ 2 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ D hD ih =>
    rw [pow_succ 2 D]
    nlinarith

/-- Every height `3 ≤ D ≤ √(log₂ n)` is in the range, for `n ≥ 2^49`. -/
theorem threshold_of_log (n D : ℕ) (hn : 2 ^ 49 ≤ n) (hD : 3 ≤ D)
    (hDn : D ^ 2 ≤ Nat.log 2 n) : 4 * (2 * D ^ 2) ^ (D - 1) + 2 ≤ n := by
  rcases Nat.lt_or_ge D 7 with h | h
  · refine le_trans ?_ hn
    interval_cases D <;> norm_num
  · have h1 : 2 ^ (D ^ 2) ≤ n :=
      (Nat.pow_le_pow_right (by norm_num) hDn).trans (Nat.pow_log_le_self 2 (by
        have : 0 < 2 ^ 49 := by norm_num
        omega))
    refine le_trans ?_ h1
    have h2 := Nat.pow_le_pow_left (two_mul_sq_le_two_pow D h) (D - 1)
    rw [← pow_mul] at h2
    have h3 : 2 ^ (D * (D - 1) + 3) ≤ 2 ^ (D ^ 2) := by
      apply Nat.pow_le_pow_right (by norm_num)
      obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    rw [pow_add] at h3
    have h4 : 1 ≤ 2 ^ (D * (D - 1)) := Nat.one_le_two_pow
    omega

/-- `D² ≤ 3 ⌊D(D-1)/2⌋` for `D ≥ 3` (the `D²/3` of [Disser2020General] Thm 2.5). -/
theorem sq_le_three_mul (D : ℕ) (hD : 3 ≤ D) : D ^ 2 ≤ 3 * (D * (D - 1) / 2) := by
  obtain ⟨e, rfl⟩ : ∃ e, D = e + 1 := ⟨D - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hev : (e + 1) * e % 2 = 0 := by
    have := Nat.even_mul_succ_self e
    rw [Nat.mul_comm] at this
    exact Nat.even_iff.1 this
  have hd := Nat.div_add_mod ((e + 1) * e) 2
  nlinarith

/-! ## The hard tree and the run on anonymous nodes -/

/-- **The revealer's tree at `k = n`** ([Disser2020General] Lemma 4.1): height `L m`, exactly `n`
nodes, and a node that no agent visits before the round `L ⌊m(m-1)/2⌋`. -/
theorem revealer_tree (u : GraphUniformProgram) (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hn : 4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n) (hn1 : 1 ≤ n) :
    ∃ par : ℕ → ℕ, ∃ hpar : ParentOk n par,
      Finset.univ.sup (fun v : Fin n => lvl par v.val) = L * m ∧
      ∃ v : ℕ, v < n ∧ ∀ t, t < L * (m * (m - 1) / 2) → ∀ i,
        (ptPosK u n n n par hpar hn1 le_rfl hn1 t i).val ≠ v := by
  obtain ⟨hr, hcond⟩ := size_condition n L m hL hm hn
  have key : ∀ j, j + 2 ≤ m → RevealState u n n L m (2 * L * m ^ 2) (j + 1) hn1 := by
    intro j
    induction j with
    | zero => intro _; exact reveal_base u n n L m _ hn1 hL hm hr hcond
    | succ j ih =>
      intro hj
      exact reveal_stage u n n L m _ (j + 1) hn1 hL hr (by omega) (by omega) hcond (ih (by omega))
  have hst := key (m - 2) (by omega)
  rw [show m - 2 + 1 = m - 1 by omega] at hst
  exact reveal_final u n n L m _ hn1 hL hm hr hn1 hcond hst

/-- The program `u` with the node label of its view erased. -/
def eraseNode (u : GraphUniformProgram) : GraphUniformProgram :=
  { u with compute := fun D s v => u.compute D s { v with node := none } }

/-- The parent-array tree with `n` anonymous nodes and `n` agents at the root. -/
noncomputable def anonInst (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) :
    GraphAgentInstance :=
  { ptInstK n n n par hpar hn le_rfl hn with labelsVisible := false }

/-- The synchronous fault-free run of `u` on the instance `w`. -/
noncomputable def canon (u : GraphUniformProgram) (w : GraphAgentInstance) :
    GraphAgentExecution (u.runAlgorithm w.team) w :=
  (graphAgentExecution w (u.runProgram w.team)
    (parts_tree.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam))).toRelaxed

/-- The run on the anonymous tree is the labelled run of the program with the node label erased. -/
theorem canon_conf (u : GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) : ∀ t, (canon u (anonInst n par hpar hn)).conf t =
      graphAgentRun (ptInstK n n n par hpar hn le_rfl hn) ((eraseNode u).runProgram n)
        (revealInitialConf
          (ptInstK n n n par hpar hn le_rfl hn) ((eraseNode u).runProgram n)
          (Nat.max_eq_right hn)) t
  | 0 => rfl
  | t + 1 => by
    show graphAgentRound (anonInst n par hpar hn) (u.runProgram n)
        ((canon u (anonInst n par hpar hn)).conf t) = _
    rw [canon_conf u n par hpar hn t]
    rfl

/-- The nodes of the agents in the run on the anonymous tree are those of the labelled run of
`eraseNode u`. -/
theorem canon_pos (u : GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) (t : ℕ) (i : Fin (u.runProgram n).agents) :
    ((canon u (anonInst n par hpar hn)).conf t i).1.1.val =
      (ptPosK (eraseNode u) n n n par hpar hn le_rfl hn t i).val := by
  rw [canon_conf u n par hpar hn t]
  rfl

/-- **Dispersed with `k = n` means every node occupied**: if the node `v` is unvisited before the
round `T` and the agents stand on pairwise different nodes in the round `r`, then `T ≤ r`. -/
theorem le_of_injective (u : GraphUniformProgram) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (T r : ℕ)
    (hmiss : ∀ t, t < T → ∀ i,
      (ptPosK (eraseNode u) n n n par hpar hn le_rfl hn t i).val ≠ v)
    (f : Fin (u.runProgram n).agents → Fin n)
    (hf : ∀ i, f i = ((canon u (anonInst n par hpar hn)).conf r i).1.1)
    (hfi : Function.Injective f) : T ≤ r := by
  have hcard : (u.runProgram n).agents = n := Nat.max_eq_right hn
  have hfs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by simp [hcard]⟩).2
  obtain ⟨a, ha⟩ := hfs ⟨v, hv⟩
  by_contra hlt
  have := canon_pos u n par hpar hn r a
  refine hmiss r (by omega) a ?_
  rw [← this, ← hf a, ha]

/-- The least uniform bound is a bound when there is one (the statement of
`Compose.leastTime_spec`, whose file is not imported because of the import budget). -/
theorem leastTime_isBound {a : GraphAgentAlgorithm} {w : GraphAgentInstance}
    {B : a.program.agents = w.team → ℕ → Prop} (h : a.program.agents = w.team)
    (hex : ∃ t, B h t) : B h (leastTime B) := by
  classical
  unfold leastTime
  rw [dite_eq_left h, dite_eq_left hex]
  exact Nat.find_spec hex

/-- **The shape of the witnesses**: a tree on exactly `n` nodes, `k = n` agents at one common
node, the height `h` measured from that node, and `h ≤ diameter ≤ 2 h`. -/
def RootedFullTree (w : GraphAgentInstance) (n h : ℕ) : Prop :=
  w.n = n ∧ w.team = n ∧ (∀ i j, w.start i = w.start j) ∧ w.H.IsTree ∧
    MobilityMatters.Assemble.CollaborativeExploration.depth w = h ∧
    h ≤ graphDiameter w.H ∧ graphDiameter w.H ≤ 2 * h

/-- The anonymous parent-array tree has the shape `RootedFullTree`, with its largest level as the
height. -/
theorem anonInst_shape (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par) (hn : 1 ≤ n) (h : ℕ)
    (hh : Finset.univ.sup (fun v : Fin n => lvl par v.val) = h) :
    RootedFullTree (anonInst n par hpar hn) n h := by
  have hle : ∀ x : Fin n, lvl par x.val ≤ h := fun x => by
    rw [← hh]
    exact Finset.le_sup (f := fun v : Fin n => lvl par v.val) (Finset.mem_univ x)
  have hconn := MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree.ptH_connected
    hpar hn
  refine ⟨rfl, rfl, fun _ _ => rfl,
    MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree.ptH_isTree hpar hn,
    (ptInstK_depth n n n par hpar hn le_rfl hn).trans hh, ?_, ?_⟩
  · show h ≤ graphDiameter (ptH n par)
    obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun v : Fin n => lvl par v.val)
    rw [← hh, hv, ← ptH_dist hpar hn v]
    exact dist_le_graphDiameter hconn _ _
  · show (ptH n par).diam ≤ _
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨a, b, hab⟩ := SimpleGraph.exists_dist_eq_diam (G := ptH n par)
    have htri := hconn.dist_triangle (u := a) (v := ⟨0, hn⟩) (w := b)
    rw [SimpleGraph.dist_comm (u := a) (v := ⟨0, hn⟩), ptH_dist hpar hn a,
      ptH_dist hpar hn b] at htri
    rw [← hab]
    have := hle a
    have := hle b
    omega

/-! ## The variant `tree` -/

/-- The anonymous tree is admitted by the variant `tree`, for every program. -/
theorem tree_admits (alg : model_tree.Algo) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) : model_tree.admits alg (anonInst n par hpar hn) := by
  have hT := MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree.ptH_isTree
    hpar hn
  have hok : parts_tree.instanceOk axes_tree (anonInst n par hpar hn) := by
    refine ⟨show Graphs.AtMostNodes n n from ⟨hn, le_rfl⟩, fun a b hab => Fin.ext hab,
      fun i => by show i.val < n + 0; have : i.val < n := i.isLt; omega,
      ⟨show 1 ≤ n from hn, le_rfl, fun _ => rfl⟩, trivial, hT,
      fun _ => hT.1, fun _ _ _ h => h.symm, show 1 ≤ n from hn,
      inferInstanceAs (Countable (Fin n)), rfl, show 0 ≤ 0 from le_rfl⟩
  exact ⟨(Nat.max_eq_right hn).symm, hok⟩

/-- The synchronous run is admitted by the variant `tree`. -/
theorem tree_canon_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_tree.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_tree.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree.execOk axes_tree w (Nat.max_eq_right w.hteam) (canon u w) ∧
    execDelay (canon u w) = 0 := by
  have hf : MobilityMatters.Schedule.IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

/-- **The time bridge** for `model_tree`: a node that no agent reaches before the round `T` bounds a
bounded dispersion time from below. -/
theorem tree_time_ge (alg : model_tree.Algo) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (T : ℕ)
    (hmiss : ∀ t, t < T → ∀ i,
      (ptPosK (eraseNode alg.1) n n n par hpar hn le_rfl hn t i).val ≠ v)
    (hb : model_tree.timeBounded alg (anonInst n par hpar hn)) :
    T ≤ model_tree.time alg (anonInst n par hpar hn) := by
  obtain ⟨h, t, ht⟩ := hb
  show T ≤ leastTime
    (parts_tree.TimeBound axes_tree
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
  obtain ⟨htim, hconf, hok, hdel⟩ := tree_canon_admitted alg.1 (anonInst n par hpar hn)
  obtain ⟨r, hr, hgoal⟩ := leastTime_isBound
    (B := parts_tree.TimeBound axes_tree
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
    h ⟨t, ht⟩ (canon alg.1 (anonInst n par hpar hn)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  have hinj := hgoal.1
  refine le_trans (le_of_injective alg.1 n par hpar hn v hv T r hmiss
    (fun i => ((canon alg.1 (anonInst n par hpar hn)).conf r i).1.1) (fun _ => rfl) ?_) hr
  have hcard : (alg.1.runProgram n).agents = n := Nat.max_eq_right hn
  intro i j hij
  by_contra hne
  refine hinj i j ?_ ?_ hne hij
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show i.val < n from by have := i.isLt; omega⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val < n from by have := j.isLt; omega⟩

/-- **[Disser2020General] Lemma 4.1 (p. 6) over `model_tree`, at `k = n`, for every `L` and `m`**:
against every program, on some tree with exactly `n` nodes, `n` agents at one node and height
`L m`, the dispersion time is unbounded or at least `L ⌊m(m-1)/2⌋`.  By `threshold_of_source` the
size hypothesis covers the source's range. -/
theorem tree_lemma41 (alg : model_tree.Algo) (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hn : 4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n) :
    ∃ w : GraphAgentInstance, model_tree.admits alg w ∧ RootedFullTree w n (L * m) ∧
      (¬ model_tree.timeBounded alg w ∨
        L * (m * (m - 1) / 2) ≤ model_tree.time alg w) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ := revealer_tree (eraseNode alg.1) n L m hL hm hn hn1
  refine ⟨anonInst n par hpar hn1, tree_admits alg n par hpar hn1,
    anonInst_shape n par hpar hn1 _ hdep, ?_⟩
  by_cases hb : model_tree.timeBounded alg (anonInst n par hpar hn1)
  · exact Or.inr (tree_time_ge alg n par hpar hn1 v hv _ hmiss hb)
  · exact Or.inl hb

/-- **`Ω(D²)` rounds for every height `D ≥ 3`, over `model_tree`** ([Disser2020General] Lemma 4.1 with
`L = 1`): for every program and every `n ≥ 4 (2D²)^(D-1) + 2` some tree with exactly `n` nodes,
`n` agents at one node and height exactly `D` needs at least `D²/3` rounds.  The constant depends on
nothing. -/
theorem tree_everyD (alg : model_tree.Algo) (D n : ℕ) (hD : 3 ≤ D)
    (hn : 4 * (2 * D ^ 2) ^ (D - 1) + 2 ≤ n) :
    ∃ w : GraphAgentInstance, model_tree.admits alg w ∧ RootedFullTree w n D ∧
      (¬ model_tree.timeBounded alg w ∨ D ^ 2 ≤ 3 * model_tree.time alg w) := by
  obtain ⟨w, hadm, hw, ht⟩ := tree_lemma41 alg n 1 D le_rfl (by omega) (by simpa using hn)
  rw [one_mul] at hw
  refine ⟨w, hadm, hw, ht.imp_right fun ht => ?_⟩
  rw [one_mul] at ht
  exact (sq_le_three_mul D hD).trans (Nat.mul_le_mul_left 3 ht)

/-- **[Disser2020General] Thm 2.5 (p. 5) over `model_tree`, at every height up to `√(log₂ n)`**: for
every `n ≥ 2^49`, every program and every `3 ≤ D ≤ √(log₂ n)` some tree with exactly `n` nodes,
`n` agents at one node and height exactly `D` needs at least `D²/3` rounds.  The source states it for
one height `D(n)`, chosen as `⌈√(log n)⌉` (p. 10, for `n` large enough). -/
theorem tree_thm25 (alg : model_tree.Algo) (n D : ℕ) (hn : 2 ^ 49 ≤ n) (hD : 3 ≤ D)
    (hDn : D ^ 2 ≤ Nat.log 2 n) :
    ∃ w : GraphAgentInstance, model_tree.admits alg w ∧ RootedFullTree w n D ∧
      (¬ model_tree.timeBounded alg w ∨ D ^ 2 ≤ 3 * model_tree.time alg w) :=
  tree_everyD alg D n hD (threshold_of_log n D hn hD hDn)

/-- The row `obligation_lb_Disser2020General_tree_0`, exactly as generated, from `tree_everyD`
(`D² ≤ (2 · height)² ≤ 12 · time` for the diameter `D`). -/
theorem obligation_lb_Disser2020General_tree_0_everyD :
    Claims.dispersion.obligation_lb_Disser2020General_tree_0 model_tree
      model_tree_assumptions := by
  intro alg _
  refine ⟨12, by norm_num, fun N => ?_⟩
  obtain ⟨w, hadm, ⟨-, -, -, -, -, hlo, hhi⟩, ht⟩ := tree_everyD alg (N + 3) _ (by omega) le_rfl
  have hlo' : N + 3 ≤ model_tree.diameter w := hlo
  have hhi' : model_tree.diameter w ≤ 2 * (N + 3) := hhi
  refine ⟨w, hadm, trivial, ?_, ht.imp_right fun ht => ?_⟩
  · show N ≤ model_tree.diameter w ^ 2
    nlinarith
  · show model_tree.diameter w ^ 2 ≤ _
    have := Nat.pow_le_pow_left hhi' 2
    nlinarith

/-! ## The variant `tree_rooted` -/

/-- The anonymous tree is admitted by the variant `tree_rooted`, for every program. -/
theorem treeRooted_admits (alg : model_tree_rooted.Algo) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) : model_tree_rooted.admits alg (anonInst n par hpar hn) := by
  have hT := MobilityMatters.Survey.CollaborativeExploration.TreeNAgentsParentTree.ptH_isTree
    hpar hn
  have hok : parts_tree_rooted.instanceOk axes_tree_rooted (anonInst n par hpar hn) := by
    refine ⟨show Graphs.AtMostNodes n n from ⟨hn, le_rfl⟩, fun a b hab => Fin.ext hab,
      fun i => by show i.val < n + 0; have : i.val < n := i.isLt; omega,
      ⟨show 1 ≤ n from hn, le_rfl, fun _ => rfl⟩, fun _ _ => rfl, hT,
      fun _ => hT.1, fun _ _ _ h => h.symm, show 1 ≤ n from hn,
      inferInstanceAs (Countable (Fin n)), rfl, show 0 ≤ 0 from le_rfl⟩
  exact ⟨(Nat.max_eq_right hn).symm, hok⟩

/-- The synchronous run is admitted by the variant `tree_rooted`. -/
theorem treeRooted_canon_admitted (u : GraphUniformProgram) (w : GraphAgentInstance) :
    parts_tree_rooted.timing.predicate (canon u w).sched ∧
    (canon u w).conf 0 =
      parts_tree_rooted.initialConf w (u.runProgram w.team) (Nat.max_eq_right w.hteam) ∧
    parts_tree_rooted.execOk axes_tree_rooted w (Nat.max_eq_right w.hteam) (canon u w) ∧
    execDelay (canon u w) = 0 := by
  have hf : MobilityMatters.Schedule.IsFSync (canon u w).sched := by intro t; rfl
  refine ⟨hf, rfl, ?_, execDelay_of_FSync _ hf⟩
  refine ⟨MobilityMatters.Common.Execution.noFaults _, ?_, ?_, ?_⟩
  · intro _ t v; rfl
  · intro _; rfl
  · intro h
    exact absurd h (by decide)

/-- **The time bridge** for `model_tree_rooted`: a node that no agent reaches before the round `T` bounds a
bounded dispersion time from below. -/
theorem treeRooted_time_ge (alg : model_tree_rooted.Algo) (n : ℕ) (par : ℕ → ℕ) (hpar : ParentOk n par)
    (hn : 1 ≤ n) (v : ℕ) (hv : v < n) (T : ℕ)
    (hmiss : ∀ t, t < T → ∀ i,
      (ptPosK (eraseNode alg.1) n n n par hpar hn le_rfl hn t i).val ≠ v)
    (hb : model_tree_rooted.timeBounded alg (anonInst n par hpar hn)) :
    T ≤ model_tree_rooted.time alg (anonInst n par hpar hn) := by
  obtain ⟨h, t, ht⟩ := hb
  show T ≤ leastTime
    (parts_tree_rooted.TimeBound axes_tree_rooted
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
  obtain ⟨htim, hconf, hok, hdel⟩ := treeRooted_canon_admitted alg.1 (anonInst n par hpar hn)
  obtain ⟨r, hr, hgoal⟩ := leastTime_isBound
    (B := parts_tree_rooted.TimeBound axes_tree_rooted
      (alg.1.runAlgorithm (anonInst n par hpar hn).team) (anonInst n par hpar hn))
    h ⟨t, ht⟩ (canon alg.1 (anonInst n par hpar hn)) htim hconf hok
  rw [hdel, Nat.zero_add] at hr
  have hinj := hgoal.1
  refine le_trans (le_of_injective alg.1 n par hpar hn v hv T r hmiss
    (fun i => ((canon alg.1 (anonInst n par hpar hn)).conf r i).1.1) (fun _ => rfl) ?_) hr
  have hcard : (alg.1.runProgram n).agents = n := Nat.max_eq_right hn
  intro i j hij
  by_contra hne
  refine hinj i j ?_ ?_ hne hij
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show i.val < n from by have := i.isLt; omega⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, show j.val < n from by have := j.isLt; omega⟩

/-- **[Disser2020General] Lemma 4.1 (p. 6) over `model_tree_rooted`, at `k = n`, for every `L` and `m`**:
against every program, on some tree with exactly `n` nodes, `n` agents at one node and height
`L m`, the dispersion time is unbounded or at least `L ⌊m(m-1)/2⌋`.  By `threshold_of_source` the
size hypothesis covers the source's range. -/
theorem treeRooted_lemma41 (alg : model_tree_rooted.Algo) (n L m : ℕ) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hn : 4 * L * (2 * L * m ^ 2) ^ (m - 1) + 2 ≤ n) :
    ∃ w : GraphAgentInstance, model_tree_rooted.admits alg w ∧ RootedFullTree w n (L * m) ∧
      (¬ model_tree_rooted.timeBounded alg w ∨
        L * (m * (m - 1) / 2) ≤ model_tree_rooted.time alg w) := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨par, hpar, hdep, v, hv, hmiss⟩ := revealer_tree (eraseNode alg.1) n L m hL hm hn hn1
  refine ⟨anonInst n par hpar hn1, treeRooted_admits alg n par hpar hn1,
    anonInst_shape n par hpar hn1 _ hdep, ?_⟩
  by_cases hb : model_tree_rooted.timeBounded alg (anonInst n par hpar hn1)
  · exact Or.inr (treeRooted_time_ge alg n par hpar hn1 v hv _ hmiss hb)
  · exact Or.inl hb

/-- **`Ω(D²)` rounds for every height `D ≥ 3`, over `model_tree_rooted`** ([Disser2020General] Lemma 4.1 with
`L = 1`): for every program and every `n ≥ 4 (2D²)^(D-1) + 2` some tree with exactly `n` nodes,
`n` agents at one node and height exactly `D` needs at least `D²/3` rounds.  The constant depends on
nothing. -/
theorem treeRooted_everyD (alg : model_tree_rooted.Algo) (D n : ℕ) (hD : 3 ≤ D)
    (hn : 4 * (2 * D ^ 2) ^ (D - 1) + 2 ≤ n) :
    ∃ w : GraphAgentInstance, model_tree_rooted.admits alg w ∧ RootedFullTree w n D ∧
      (¬ model_tree_rooted.timeBounded alg w ∨ D ^ 2 ≤ 3 * model_tree_rooted.time alg w) := by
  obtain ⟨w, hadm, hw, ht⟩ := treeRooted_lemma41 alg n 1 D le_rfl (by omega) (by simpa using hn)
  rw [one_mul] at hw
  refine ⟨w, hadm, hw, ht.imp_right fun ht => ?_⟩
  rw [one_mul] at ht
  exact (sq_le_three_mul D hD).trans (Nat.mul_le_mul_left 3 ht)

/-- **[Disser2020General] Thm 2.5 (p. 5) over `model_tree_rooted`, at every height up to `√(log₂ n)`**: for
every `n ≥ 2^49`, every program and every `3 ≤ D ≤ √(log₂ n)` some tree with exactly `n` nodes,
`n` agents at one node and height exactly `D` needs at least `D²/3` rounds.  The source states it for
one height `D(n)`, chosen as `⌈√(log n)⌉` (p. 10, for `n` large enough). -/
theorem treeRooted_thm25 (alg : model_tree_rooted.Algo) (n D : ℕ) (hn : 2 ^ 49 ≤ n) (hD : 3 ≤ D)
    (hDn : D ^ 2 ≤ Nat.log 2 n) :
    ∃ w : GraphAgentInstance, model_tree_rooted.admits alg w ∧ RootedFullTree w n D ∧
      (¬ model_tree_rooted.timeBounded alg w ∨ D ^ 2 ≤ 3 * model_tree_rooted.time alg w) :=
  treeRooted_everyD alg D n hD (threshold_of_log n D hn hD hDn)

/-- The row `obligation_lb_Disser2020General_tree_rooted_0`, exactly as generated, from `treeRooted_everyD`
(`D² ≤ (2 · height)² ≤ 12 · time` for the diameter `D`). -/
theorem obligation_lb_Disser2020General_tree_rooted_0_everyD :
    Claims.dispersion.obligation_lb_Disser2020General_tree_rooted_0 model_tree_rooted
      model_tree_rooted_assumptions := by
  intro alg _
  refine ⟨12, by norm_num, fun N => ?_⟩
  obtain ⟨w, hadm, ⟨-, -, -, -, -, hlo, hhi⟩, ht⟩ := treeRooted_everyD alg (N + 3) _ (by omega) le_rfl
  have hlo' : N + 3 ≤ model_tree_rooted.diameter w := hlo
  have hhi' : model_tree_rooted.diameter w ≤ 2 * (N + 3) := hhi
  refine ⟨w, hadm, trivial, ?_, ht.imp_right fun ht => ?_⟩
  · show N ≤ model_tree_rooted.diameter w ^ 2
    nlinarith
  · show model_tree_rooted.diameter w ^ 2 ≤ _
    have := Nat.pow_le_pow_left hhi' 2
    nlinarith

/-! ## No bound for every pair `D < n` -/

/-- **The reading that is false**: for every program that disperses `k = n` agents there is a
constant `c` such that for **every** pair `3 ≤ D < n` some instance with `n` nodes, `n` agents and
diameter at least `D` needs `D² / c` rounds. -/
def EveryPairLower (M : Model) : Prop :=
  ∀ alg : M.Algo, (∀ w, M.admits alg w → M.team w = M.size w → M.Solves alg w) →
    ∃ c : ℕ, 0 < c ∧ ∀ n D : ℕ, 3 ≤ D → D < n →
      ∃ w, M.admits alg w ∧ M.size w = n ∧ M.team w = n ∧ D ≤ M.diameter w ∧
        (¬ M.timeBounded alg w ∨ D ^ 2 ≤ c * M.time alg w + c)

/-- A claim with the time `O(k)` refutes `EveryPairLower`: at `k = n` and `D = n - 1` its time is
`O(n)`, below `D² / c`. -/
theorem not_everyPair_of_linear_time (M : Model) (b : Bound M.World)
    (h : ClaimT M Bound.finite Bound.finite b (Bound.bigO (fun w => M.team w))) :
    ¬ EveryPairLower M := by
  intro hE
  obtain ⟨alg, C, -, -, -, ⟨⟨K, hK⟩, hbd⟩, hs⟩ := h
  have hcov : ∀ w, M.admits alg w → Covers M Bound.finite C alg w :=
    fun w hw => (Covers_finite M C alg w).2 hw
  obtain ⟨c, hc, hall⟩ := hE alg (fun w hw _ => hs w (hcov w hw))
  obtain ⟨w, hw, -, hteam, -, ht⟩ :=
    hall (c * (3 * K + 1) + 3 + 1) (c * (3 * K + 1) + 3) (by omega) (by omega)
  have h1 : M.time alg w ≤ K * M.team w + K := hK w (hcov w hw)
  rcases ht with ht | ht
  · exact ht (hbd w (hcov w hw))
  · rw [hteam] at h1
    have h2 := Nat.mul_le_mul_left c h1
    set X := c * (3 * K + 1) + 3 with hX
    have h3 : X ^ 2 ≤ c * (K * (X + 1) + K) + c := by omega
    have h4 : X ^ 2 = (c * K) * X * 3 + c * X + 3 * X := by
      rw [pow_two]
      nth_rewrite 1 [hX]
      ring
    have h5 : c * (K * (X + 1) + K) + c = (c * K) * X + 2 * (c * K) + c := by ring
    have hX3 : 3 ≤ X := by omega
    have h6 : (c * K) * 1 ≤ (c * K) * X := Nat.mul_le_mul_left _ (by omega)
    have h7 : c * 1 ≤ c * X := Nat.mul_le_mul_left _ (by omega)
    omega

/-- Over `model_tree`, `Ω(D²)` for every pair `D < n` is false, given the statement of the `O(k)` row
`obligation_Kshemkalyani2025Almost_tree_1` (proved:
`TourWalkRows.obligation_Kshemkalyani2025Almost_tree_1_walk`). -/
theorem tree_not_everyPair
    (h : Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_1 model_tree
      model_tree_assumptions) : ¬ EveryPairLower model_tree :=
  not_everyPair_of_linear_time model_tree _ h

/-- Over `model_tree_rooted`, `Ω(D²)` for every pair `D < n` is false, given the statement of the `O(k)`
row `obligation_Kshemkalyani2025Almost_tree_rooted_1` (proved:
`GroupDFSRows.obligation_Kshemkalyani2025Almost_tree_rooted_1_dfs`). -/
theorem treeRooted_not_everyPair
    (h : Claims.dispersion.obligation_Kshemkalyani2025Almost_tree_rooted_1 model_tree_rooted
      model_tree_rooted_assumptions) : ¬ EveryPairLower model_tree_rooted :=
  not_everyPair_of_linear_time model_tree_rooted _ h

end MobilityMatters.Survey.Dispersion.TreeLowerEveryD
