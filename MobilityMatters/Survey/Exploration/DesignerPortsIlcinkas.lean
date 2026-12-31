module

public import MobilityMatters.Survey.Exploration.Models.DesignerPorts
public import MobilityMatters.Survey.Exploration.Models.Assumptions.DesignerPorts
public import MobilityMatters.Survey.Exploration.Lemmas.DesignerPortsTree
public import MobilityMatters.Techniques.GraphInstances.PathInstance

@[expose] public section

/-!
# Periodic exploration with designer ports: Small-Ports and a three-state automaton, period
`≤ 4n − 2` ([Ilcinkas2008Ports] Theorem 1; hub task 137)

Over the generated model `model_designer_ports` (`Assemble/GraphAgents/DesignerPorts.lean`): an
algorithm is a port labelling chosen by the designer and a Mealy automaton, the time the
**period** (the length of the cycle of the configuration orbit `(node, state, entry port)`,
maximised over the start node), the memory `⌈log₂ #states⌉` bits.

**The construction** ([Ilcinkas2008Ports], SIROCCO 2006 version `Ilcinkas2008Ports.sirocco2006.pdf`,
§2.1-2.2, pp. 4-5; ports numbered from `0` here, from `1` in the paper).
* *Small-Ports* (§2.1, p. 4): pick a rooted spanning tree `T`; at a node other than the root,
  port `0` leads to the parent; the other tree edges get the ports `1, …, |F_v| − 1`; the
  non-tree edges the remaining ports.  At the root, port `0` is a tree edge.  Here `T` is a
  breadth-first tree from a node `r` (`bpar`, `desc`, `bfsCert`), the edge with both ports `0` is
  `{r, r₁}` for a neighbour `r₁` of `r` (`tpar`), and the ports of `v` are its neighbours ranked
  by a key that puts the parent first, then the children, then the other neighbours (`tkey`,
  `rk`, `rankPG`, `ilcPorts`).  The labelling is the designer's: it is computed from the
  instance's graph `w.H` only.
* *The automaton `A`* (§2.2, p. 5): states `N`, `T`, `B` (`0`, `1`, `2`);
  `f(N, i, d) = (N, 0)` if `i + 1 = d`, else `(T, i + 1)`; `f(T, i, d)` is `f(N, i, d)` if
  `i = 0`, else `(B, i)`; `f(B, i, d) = (N, 0)` (`ilcStep`, `ilcAuto`).  The model starts the
  agent in state `0` with no entry port; the automaton then leaves through port `0` in state
  `N`, as from state `B` (the paper's theorem holds from any state and position, p. 5).

**The count** (p. 6, the Claim).  Entering `v` through its port `0` in state `N` or `T`, the agent
explores the subtree `T_v` and leaves `v` through port `0` in state `N` after at most
`4|T_v| − 2` traversals (`ExcP`, `exc`): each child subtree costs `4|T_c| − 2` plus the two
traversals of the edge to the child, and the first non-tree port costs at most two more (the
`T → B` bounce), so `Σ (4|T_c|) + 2 = 4|T_v| − 2`.  The proof is by induction on `|T_v|`
(`exc_le`), with an inner induction over the ports of `v` (`loop`).  The two subtrees of the
root edge partition the nodes, so the closed walk through `(r, N, port 0)` has length
`≤ 4n − 2` (`closed_walk`) and meets every node and the exit configuration of every node; the
first move from any start is such an exit configuration (`move_start`, the paper's transient of
at most two steps, p. 7), so every cycle has length `≤ 4n − 2` and every node is visited
infinitely often (`cycle_bound_explores`).  On the one-node graph the agent stays and the cycle
has length `1 ≤ 2` (`one_node`).  The bound `4n − 2` is a counting argument over the run, not
a charge built into the model.

**Reading.**  The paper's period is the number of traversals between two visits of a node in the
same configuration; the model's period is the length of the configuration cycle, which is the
length of the closed walk `P` of the paper, so the paper's bound is the one proved.  The memory
is `⌈log₂ 3⌉ = 2` bits, constant (`Bound.bigO 1`).

| source | Lean name | status |
|---|---|---|
| [Ilcinkas2008Ports] Thm 1 (sirocco2006 p. 5, §1.2 p. 4): 3 states, period `≤ 4n − 2`, the survey's row `obligation_Ilcinkas2008Ports_designer_ports_0` | `obligation_Ilcinkas2008Ports_designer_ports_0_proved` | PROVED |
| §2.1 Small-Ports, tree-oriented labelling | `ilcPorts`, `rankPG`, `rk_par`, `rk_child`, `rk_other`, `rk_up`, `rk_back_ne` | DEFINED / PROVED |
| §2.2 the automaton `A` | `ilcStep`, `ilcAuto`, `ilc` | DEFINED |
| p. 6, the Claim (`≤ 4n' − 2` per subtree) | `exc`, `loop` | PROVED |
| p. 7, the closed walk `P` and the transient | `closed_walk`, `move_start`, `cycle_bound_explores` | PROVED |
| a spanning tree with a root edge (BFS) | `bfsCert`, `exists_cert` | PROVED |
| the theorem on every admitted instance | `admitted_bound` | PROVED |
| non-vacuity: an admitted instance (two-node path) | `path_admitted` | PROVED |
| [Kosowski2012Decomposition] Thm 3, oblivious agent (`0` bits), `4n − 2`: the row `obligation_Kosowski2012Decomposition_designer_ports_3` | the same name in `Rows/DesignerPortsOblivious.lean` | PROVED there (hub task 7363) |

**The stretch row (Kosowski2012Decomposition, oblivious)** is not formalised here.  The proof
above uses the state `B` to come back from a non-tree edge after one traversal each way, and the
state `T` to tell a tree port from a non-tree one; an oblivious agent has neither, and no argument
in [Ilcinkas2008Ports] bounds the basic walk `f(i, d) = (i + 1) mod d` on a Small-Ports labelling
by `4n − 2`.  Kosowski and Navarra obtain the oblivious `4n − 2` with a different labelling
(Theorems 3-4 of [Kosowski2012Decomposition]), which this file does not formalise; the row is
proved in `Rows/DesignerPortsOblivious.lean`.
-/

noncomputable section

open Classical

namespace MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas

open MobilityMatters.Formalization
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Assemble.GraphAgents.DesignerPorts
open MobilityMatters.Survey.Exploration.Models

/-! ## The ranks of the tree-oriented labelling -/

section Ranks

variable {V : Type*} [Fintype V] {H : SimpleGraph V} {par : V → V} (T : TreeCert H par)

omit [Fintype V] in
/-- The classification `cls par v u` is `0` at the parent: by definition it is `0` when
`u = par v`, and here `u` is exactly `par v`. -/
theorem cls_par (v : V) : cls par v (par v) = 0 := by simp [cls]

omit [Fintype V] in
/-- The classification `cls par v u` is `1` for a child `u` of `v`: hypothesis `h` gives
`par u = v` and `u ≠ par v`, so the first branch of `cls` (parent) is skipped and the second
branch (child) is taken. -/
theorem cls_child {v u : V} (h : IsChild par v u) : cls par v u = 1 := by
  unfold cls; rw [ite_eq_right h.2, ite_eq_left h.1]

omit [Fintype V] in
/-- `cls par v u = 0` forces `u` to be the parent of `v`: by definition `cls` returns `0`
only in the first branch, which is taken exactly when `u = par v`. -/
theorem cls_eq_zero {v u : V} (h : cls par v u = 0) : u = par v := by
  unfold cls at h; split_ifs at h with h1
  exact h1

omit [Fintype V] in
/-- `cls par v u = 1` forces `u` to be a child of `v`: by definition `cls` returns `1` only in the child branch, which is taken exactly when `u ≠ par v` and `par u = v`. Hypothesis `h` is that value. -/
theorem cls_eq_one {v u : V} (h : cls par v u = 1) : IsChild par v u := by
  unfold cls at h; split_ifs at h with h1 h2 <;> first | exact ⟨h2, h1⟩ | omega

omit [Fintype V] in
/-- If `u` is neither the parent of `v` nor a child of `v`, then `cls par v u = 2`: hypothesis `h1` skips the parent branch of `cls` and `h2` skips the child branch, leaving the final value `2`. -/
theorem cls_other {v u : V} (h1 : u ≠ par v) (h2 : ¬ IsChild par v u) : cls par v u = 2 := by
  unfold cls; rw [ite_eq_right h1, ite_eq_right (fun h => h2 ⟨h, h1⟩)]

/-- A strictly smaller class gives a strictly smaller Small-Ports key: `h` compares the classes of `u₁` and `u₂` at `v`, and the class block of `tkey` (offset `cls * Fintype.card V`, width `Fintype.card V`) separates the two keys. -/
theorem tkey_lt_of_cls_lt {v u₁ u₂ : V} (h : cls par v u₁ < cls par v u₂) :
    tkey par v u₁ < tkey par v u₂ := by
  have h1 := tkey_lt par v u₁
  have h2 := tkey_ge par v u₂
  have h3 : (cls par v u₁ + 1) * Fintype.card V ≤ cls par v u₂ * Fintype.card V :=
    Nat.mul_le_mul_right _ h
  omega

/-- A strictly smaller Small-Ports key gives a no-larger class: hypothesis `h` compares `tkey par v u₁` with `tkey par v u₂`, and a strictly larger class for `u₁` would, by `tkey_lt_of_cls_lt`, force the reverse key inequality. -/
theorem cls_le_of_tkey_lt {v u₁ u₂ : V} (h : tkey par v u₁ < tkey par v u₂) :
    cls par v u₁ ≤ cls par v u₂ := by
  by_contra hc
  exact absurd (tkey_lt_of_cls_lt (lt_of_not_ge hc)) (lt_asymm h)

include T in
/-- The parent `par v` is a neighbour of `v`: the certificate `T` gives `H.Adj v (par v)`, and membership in `nbrs H v` is exactly adjacency. -/
theorem par_mem_nbrs (v : V) : par v ∈ nbrs H v := (mem_nbrs H).mpr (T.adj v)

include T in
/-- A child `u` of `v` is a neighbour of `v`: hypothesis `h` gives `par u = v`, so the certificate `T`'s adjacency `H.Adj u (par u)` is `H.Adj u v`, which is symmetric. -/
theorem child_mem_nbrs {v u : V} (h : IsChild par v u) : u ∈ nbrs H v := by
  rw [mem_nbrs]
  have := T.adj u
  rw [h.1] at this
  exact this.symm

/-- The number of tree ports at `v`: the parent and the children. -/
def tdeg (par : V → V) (v : V) : ℕ := 1 + (children par v).card

/-- The parent `par v` is not itself a child of `v`: membership in `children par v` would require `par v ≠ par v`, contradicting `IsChild`. -/
theorem par_not_child (v : V) : par v ∉ children par v := by
  rw [mem_children]; exact fun h => h.2 rfl

include T in
/-- The parent and the children of `v` are all neighbours of `v`: every element of `insert (par v) (children par v)` is either `par v` (by `par_mem_nbrs`) or a child (by `child_mem_nbrs`). -/
theorem tree_sub (v : V) : insert (par v) (children par v) ⊆ nbrs H v := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact par_mem_nbrs T v
  · exact child_mem_nbrs T (mem_children.mp hx)

include T in
/-- The tree degree `tdeg par v` (one for the parent plus the number of children) does not exceed the number of neighbours of `v`: `tree_sub` injects the parent-and-children finset into `nbrs H v`, and `par_not_child` makes its cardinality `tdeg par v`. -/
theorem tdeg_le (v : V) : tdeg par v ≤ (nbrs H v).card := by
  have := Finset.card_le_card (tree_sub T v)
  rw [Finset.card_insert_of_notMem (par_not_child v)] at this
  unfold tdeg; omega

/-- The parent `par v` has Small-Ports rank `0` at `v`: no neighbour `u` has `tkey par v u < tkey par v (par v)`, since that would force `cls par v u ≤ 0`, hence `u = par v`, contradicting the strict key inequality. -/
theorem rk_par (v : V) : rk H (tkey par) v (par v) = 0 := by
  unfold rk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ hu
  have := cls_le_of_tkey_lt hu
  rw [cls_par] at this
  have h0 := cls_eq_zero (Nat.le_zero.mp this)
  rw [h0] at hu
  exact lt_irrefl _ hu

include T in
/-- A child `u` of `v` has Small-Ports rank at least `1` and below `tdeg par v`: hypothesis `h` makes `u` a child, so the parent (class `0`, below the child's class `1`) is counted in its rank, and every neighbour with a smaller key is the parent or another child. -/
theorem rk_child {v u : V} (h : IsChild par v u) :
    1 ≤ rk H (tkey par) v u ∧ rk H (tkey par) v u < tdeg par v := by
  constructor
  · unfold rk
    apply Finset.card_pos.mpr
    refine ⟨par v, Finset.mem_filter.mpr ⟨par_mem_nbrs T v, tkey_lt_of_cls_lt ?_⟩⟩
    rw [cls_par, cls_child h]; omega
  · have hsub : (nbrs H v).filter (fun u' => tkey par v u' < tkey par v u) ⊆
        insert (par v) ((children par v).erase u) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hc := cls_le_of_tkey_lt hx.2
      rw [cls_child h] at hc
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1
      · exact Finset.mem_insert.mpr (Or.inl (cls_eq_zero h0))
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨?_, ?_⟩))
        · rintro rfl; exact lt_irrefl _ hx.2
        · exact mem_children.mpr (cls_eq_one h1)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le (par v) ((children par v).erase u)
    have h3 := Finset.card_erase_of_mem (mem_children.mpr h)
    have h4 : 0 < (children par v).card := Finset.card_pos.mpr ⟨u, mem_children.mpr h⟩
    unfold rk tdeg
    omega

include T in
/-- A neighbour `u` of `v` that is neither its parent nor a child has Small-Ports rank at least `tdeg par v`: hypotheses `h1` and `h2` give class `2` for `u`, so every parent and child (classes `0` and `1`) has a smaller key and is counted in the rank. -/
theorem rk_other {v u : V} (h1 : u ≠ par v) (h2 : ¬ IsChild par v u) :
    tdeg par v ≤ rk H (tkey par) v u := by
  have hsub : insert (par v) (children par v) ⊆
      (nbrs H v).filter (fun u' => tkey par v u' < tkey par v u) := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨tree_sub T v hx, tkey_lt_of_cls_lt ?_⟩
    rw [cls_other h1 h2]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [cls_par]; omega
    · rw [cls_child (mem_children.mp hx)]; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (par_not_child v)] at this
  unfold rk tdeg; omega

include T in
theorem nbrAt_zero (v : V) :
    nbrAt H (tkey par) (tkey_inj par) v 0 = par v := by
  have := nbrAt_rk H (tkey par) (tkey_inj par) (par_mem_nbrs T v)
  rwa [rk_par (H := H)] at this

include T in
theorem nbrAt_child {v : V} {p : ℕ} (h1 : 1 ≤ p) (h2 : p < tdeg par v) :
    IsChild par v (nbrAt H (tkey par) (tkey_inj par) v p) := by
  have hp : p < (nbrs H v).card := lt_of_lt_of_le h2 (tdeg_le T v)
  obtain ⟨hu, hrk⟩ := nbrAt_spec H (tkey par) (tkey_inj par) hp
  set u := nbrAt H (tkey par) (tkey_inj par) v p
  by_cases hpar : u = par v
  · rw [hpar, rk_par (H := H)] at hrk; omega
  by_cases hch : IsChild par v u
  · exact hch
  · have := rk_other T hpar hch; omega

include T in
theorem nbrAt_other {v : V} {p : ℕ} (h1 : tdeg par v ≤ p) (h2 : p < (nbrs H v).card) :
    nbrAt H (tkey par) (tkey_inj par) v p ≠ par v ∧
      ¬ IsChild par v (nbrAt H (tkey par) (tkey_inj par) v p) := by
  obtain ⟨hu, hrk⟩ := nbrAt_spec H (tkey par) (tkey_inj par) h2
  set u := nbrAt H (tkey par) (tkey_inj par) v p
  have ht : 1 ≤ tdeg par v := by unfold tdeg; omega
  refine ⟨fun hpar => ?_, fun hch => ?_⟩
  · rw [hpar, rk_par (H := H)] at hrk; omega
  · have := (rk_child T hch).2; omega

/-- At a child, the parent's port is `0`. -/
theorem rk_up {v u : V} (h : IsChild par v u) : rk H (tkey par) u v = 0 := by
  rw [← h.1]; exact rk_par (H := H) u

include T in
/-- Across a non-tree edge, the port at the far end is not `0`. -/
theorem rk_back_ne {v u : V} (hu : u ∈ nbrs H v) (h1 : u ≠ par v) (h2 : ¬ IsChild par v u) :
    rk H (tkey par) u v ≠ 0 := by
  intro h0
  have hv : v ∈ nbrs H u := (mem_nbrs H).mpr ((mem_nbrs H).mp hu).symm
  have e := rk_inj H (tkey par) (tkey_inj par) hv (par_mem_nbrs T u) (h0.trans (rk_par (H := H) u).symm)
  exact h2 ⟨e.symm, h1⟩

end Ranks


/-! ## The automaton and the algorithm -/

/-- **The automaton `A` of [Ilcinkas2008Ports] §2.2** (p. 5), with ports numbered from `0`: the
states `N = 0` (normal), `T = 1` (test), `B = 2` (backtrack); `j` is the entry port, `d` the
degree.  `f(N, j, d) = (N, 0)` if `j + 1 = d`, `(T, j + 1)` otherwise; `f(T, j, d)` is `f(N, j, d)`
if `j = 0` and `(B, j)` otherwise; `f(B, j, d) = (N, 0)`.  Before the first move (no entry port)
the agent leaves through its port `0` in state `N`. -/
def ilcStep (s : Fin 3) (e : Option ℕ) (d : ℕ) : Fin 3 × ℕ :=
  match e with
  | none => (0, 0)
  | some j =>
    if s.val = 2 then (0, 0)
    else if s.val = 1 ∧ j ≠ 0 then (2, j)
    else if j + 1 = d then (0, 0) else (1, j + 1)

/-- The three-state automaton. -/
def ilcAuto : PortAutomaton where
  states := 3
  states_pos := by norm_num
  step := ilcStep

/-- The parent map of the designer's spanning tree on the instance (any tree certificate). -/
def parOf (w : GraphAgentInstance) : Fin w.n → Fin w.n :=
  if h : ∃ par : Fin w.n → Fin w.n, Nonempty (TreeCert w.H par) then Classical.choose h else id

/-- **Small-Ports** ([Ilcinkas2008Ports] §2.1): at every node, port `0` to the parent, then the
children, then the other edges. -/
def ilcPorts : PortChoice where
  relabel w := rankPG w.H (tkey (parOf w)) (tkey_inj _) w.D (nbrs_card_le w)
  compat w := rankPG_compat w.H (tkey (parOf w)) (tkey_inj _) w.D (nbrs_card_le w)

/-- **The algorithm**: Small-Ports and the automaton `A`. -/
def ilc : DPAlgo := ⟨ilcPorts, ilcAuto⟩

/-! ## The run of the automaton -/

section Run

variable {w : GraphAgentInstance} (hD : 0 < w.D)

/-- A port number as a port. -/
def mkp (j : ℕ) : Fin w.D := ⟨j % w.D, Nat.mod_lt _ hD⟩

/-- The configuration at `v`, in state `s`, entered through the port `j`. -/
def cf (v : Fin w.n) (s : Fin 3) (j : ℕ) : Conf ilc w := (v, s, some (mkp hD j))

theorem move_cf (v : Fin w.n) (s : Fin 3) (j : ℕ) (hj : j < w.D) (hdeg : 0 < (nbrs w.H v).card) (q : ℕ)
    (hq : q < (nbrs w.H v).card) (s' : Fin 3) (hout : ilcStep s (some j) ((nbrs w.H v).card) = (s', q)) :
    move ilc w (cf hD v s j) = cf hD ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v q)) s' ((rk w.H (tkey (parOf w)) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v q)) v)) := by
  have hmod : j % w.D = j := Nat.mod_eq_of_lt hj
  have hout' : output ilc w (cf hD v s j) = (s', q) := by
    show ilcStep s (some (j % w.D)) ((nbrs w.H v).card) = (s', q)
    rw [hmod]; exact hout
  unfold move
  split
  · rename_i h
    have hex : (exitPort ilc w (cf hD v s j) h).val = q := by
      show (output ilc w (cf hD v s j)).2 % ((nbrs w.H v).card) = q
      rw [hout']; exact Nat.mod_eq_of_lt hq
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (exitPort ilc w (cf hD v s j) h).val) = (nbrAt w.H (tkey (parOf w)) (tkey_inj _) v q)
      rw [hex]
    · show (output ilc w (cf hD v s j)).1 = s'
      rw [hout']
    · show some _ = some _
      congr 1
      apply Fin.ext
      show (rk w.H (tkey (parOf w)) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (exitPort ilc w (cf hD v s j) h).val)) v) % w.D = _
      rw [hex]; rfl
  · rename_i h
    exact absurd hdeg h

end Run


/-! ## The excursion into a subtree ([Ilcinkas2008Ports] p. 6, the Claim) -/

section Excursion

variable {w : GraphAgentInstance} (T : TreeCert w.H (parOf w)) (hD : 0 < w.D)

/-- The configuration in which the agent has just left `v` through its port `0` in state `N`. -/
def exitConf (v : Fin w.n) : Conf ilc w := cf hD (parOf w v) 0 ((rk w.H (tkey (parOf w)) (parOf w v) v))

/-- **The Claim** at `v`: entering `v` through its port `0` in state `N` or `T`, the agent leaves
`v` through its port `0` in state `N` after `k + 1` moves with `k ≤ 4|T_v| − 2`, having visited
every node of the subtree `T_v` and passed through the exit configuration of each of them. -/
def ExcP (v : Fin w.n) (s : Fin 3) : Prop :=
  ∃ k, k + 2 ≤ 4 * (T.S v).card ∧ (move ilc w)^[k+1] (cf hD v s 0) = exitConf hD v ∧
    ∀ x ∈ T.S v, (∃ i ≤ k, ((move ilc w)^[i] (cf hD v s 0)).1 = x) ∧
      ∃ i ≤ k + 1, (move ilc w)^[i] (cf hD v s 0) = exitConf hD x

include T in
theorem dg_pos (v : Fin w.n) : 0 < (nbrs w.H v).card := Finset.card_pos.mpr ⟨_, par_mem_nbrs T v⟩

include T in
theorem move_exit (v : Fin w.n) (s : Fin 3) (j : ℕ) (hj : j < w.D)
    (hout : ilcStep s (some j) ((nbrs w.H v).card) = (0, 0)) :
    move ilc w (cf hD v s j) = exitConf hD v := by
  rw [move_cf hD v s j hj (dg_pos T v) 0 (dg_pos T v) 0 hout]
  unfold exitConf
  rw [nbrAt_zero T v]

theorem ilcStep_NT (s : Fin 3) (j d : ℕ) (hs : s.val = 0 ∨ (s.val = 1 ∧ j = 0)) :
    ilcStep s (some j) d = if j + 1 = d then (0, 0) else (1, j + 1) := by
  have h2 : ¬ s.val = 2 := by omega
  have h1 : ¬ (s.val = 1 ∧ j ≠ 0) := by omega
  simp only [ilcStep, h2, h1, ite_false]

/-- **The loop over the ports of `v`**: from the entry port `j` (state `N`, or `T` at `j = 0`),
the agent explores the subtrees of the children of rank above `j` and leaves through port `0`. -/
theorem loop (v : Fin w.n)
    (ih : ∀ u, IsChild (parOf w) v u → ∀ s : Fin 3, s.val ≤ 1 → ExcP T hD u s) :
    ∀ m j, tdeg (parOf w) v = j + 1 + m → ∀ s : Fin 3, (s.val = 0 ∨ (s.val = 1 ∧ j = 0)) →
      ∃ k, k ≤ 4 * ∑ u ∈ (children (parOf w) v).filter (fun u => j < (rk w.H (tkey (parOf w)) v u)), (T.S u).card
          + 2 ∧
        (move ilc w)^[k+1] (cf hD v s j) = exitConf hD v ∧
        ∀ u ∈ children (parOf w) v, j < (rk w.H (tkey (parOf w)) v u) → ∀ x ∈ T.S u,
          (∃ i ≤ k, ((move ilc w)^[i] (cf hD v s j)).1 = x) ∧
            ∃ i ≤ k + 1, (move ilc w)^[i] (cf hD v s j) = exitConf hD x := by
  have hdeg := dg_pos T v
  have htd := tdeg_le T v
  have hDv := nbrs_card_le w v
  intro m
  induction m with
  | zero =>
    intro j ht s hs
    have hjD : j < w.D := by omega
    have hout := ilcStep_NT s j ((nbrs w.H v).card) hs
    by_cases hjd : j + 1 = (nbrs w.H v).card
    · rw [ite_eq_left hjd] at hout
      refine ⟨0, by omega, move_exit T hD v s j hjD hout, ?_⟩
      intro u hu hju
      have := (rk_child T (mem_children.mp hu)).2
      omega
    · rw [ite_eq_right hjd] at hout
      have hjd' : j + 1 < (nbrs w.H v).card := by omega
      obtain ⟨hu_mem, hu_rk⟩ := nbrAt_spec w.H (tkey (parOf w)) (tkey_inj _) hjd'
      obtain ⟨hne, hnc⟩ := nbrAt_other T (by omega : tdeg (parOf w) v ≤ j + 1) hjd'
      have hv_mem : v ∈ nbrs w.H ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) :=
        (mem_nbrs w.H).mpr ((mem_nbrs w.H).mp hu_mem).symm
      have hq0 := rk_back_ne T hu_mem hne hnc
      have hq := rk_lt w.H (tkey (parOf w)) hv_mem
      have hDu := nbrs_card_le w ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1)))
      have hdegu : 0 < (nbrs w.H ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1)))).card := by omega
      have e1 := move_cf hD v s j hjD hdeg (j + 1) hjd' 1 hout
      have e2 := move_cf hD ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) 1 ((rk w.H (tkey (parOf w)) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) v)) (by omega)
        hdegu ((rk w.H (tkey (parOf w)) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) v)) hq 2 (by simp [ilcStep, hq0])
      have hback : (nbrAt w.H (tkey (parOf w)) (tkey_inj _) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) ((rk w.H (tkey (parOf w)) ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1))) v))) = v :=
        nbrAt_rk w.H (tkey (parOf w)) (tkey_inj _) hv_mem
      rw [hback] at e2
      have hrk : (rk w.H (tkey (parOf w)) v ((nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1)))) = j + 1 := hu_rk
      rw [hrk] at e2
      have e3 := move_exit T hD v 2 (j + 1) (by omega) (by simp [ilcStep])
      refine ⟨2, by omega, ?_, ?_⟩
      · show move ilc w (move ilc w (move ilc w (cf hD v s j))) = _
        rw [e1, e2, e3]
      · intro u hu hju
        have := (rk_child T (mem_children.mp hu)).2
        omega
  | succ m ihm =>
    intro j ht s hs
    have hjD : j < w.D := by omega
    have hout := ilcStep_NT s j ((nbrs w.H v).card) hs
    have hjd : ¬ j + 1 = (nbrs w.H v).card := by omega
    rw [ite_eq_right hjd] at hout
    have hjd' : j + 1 < (nbrs w.H v).card := by omega
    have hch := nbrAt_child T (v := v) (p := j + 1) (by omega) (by omega)
    obtain ⟨hu_mem, hu_rk⟩ := nbrAt_spec w.H (tkey (parOf w)) (tkey_inj _) hjd'
    set u := (nbrAt w.H (tkey (parOf w)) (tkey_inj _) v (j + 1)) with hu_def
    have hrk : (rk w.H (tkey (parOf w)) v u) = j + 1 := hu_rk
    have hup : (rk w.H (tkey (parOf w)) u v) = 0 := rk_up hch
    have e1 := move_cf hD v s j hjD hdeg (j + 1) hjd' 1 hout
    rw [← hu_def, hup] at e1
    obtain ⟨ku, hku, hrun, hcov⟩ := ih u hch 1 (by decide)
    have hrun' : (move ilc w)^[ku + 1] (cf hD u 1 0) = cf hD v 0 (j + 1) := by
      rw [hrun]
      unfold exitConf
      rw [hch.1, hrk]
    obtain ⟨k', hk', hrun2, hcov2⟩ := ihm (j + 1) (by omega) 0 (Or.inl rfl)
    -- the children of rank above `j`: `u`, and those of rank above `j + 1`
    have hfilt : (children (parOf w) v).filter (fun x => j < (rk w.H (tkey (parOf w)) v x)) =
        insert u ((children (parOf w) v).filter (fun x => j + 1 < (rk w.H (tkey (parOf w)) v x))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hjx⟩
        by_cases hxe : (rk w.H (tkey (parOf w)) v x) = j + 1
        · left
          exact rk_inj w.H (tkey (parOf w)) (tkey_inj _)
            (child_mem_nbrs T (mem_children.mp hx)) hu_mem (hxe.trans hrk.symm)
        · right; exact ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hjx⟩)
        · exact ⟨mem_children.mpr hch, by omega⟩
        · exact ⟨hx, by omega⟩
    have hnot : u ∉ (children (parOf w) v).filter (fun x => j + 1 < (rk w.H (tkey (parOf w)) v x)) := by
      simp [hrk]
    have hstart : ∀ i, (move ilc w)^[i + 1] (cf hD v s j) = (move ilc w)^[i] (cf hD u 1 0) := by
      intro i
      rw [Function.iterate_succ_apply, e1]
    have hmid : ∀ i, (move ilc w)^[i + (ku + 2)] (cf hD v s j) =
        (move ilc w)^[i] (cf hD v 0 (j + 1)) := by
      intro i
      rw [show i + (ku + 2) = i + (ku + 1) + 1 by omega, hstart, Function.iterate_add_apply,
        hrun']
    refine ⟨k' + ku + 2, ?_, ?_, ?_⟩
    · rw [hfilt, Finset.sum_insert hnot]
      rw [Nat.mul_add]
      omega
    · rw [show k' + ku + 2 + 1 = (k' + 1) + (ku + 2) by omega, hmid]
      exact hrun2
    · intro u' hu' hju' x hx
      by_cases hue : u' = u
      · subst hue
        obtain ⟨⟨i, hi, hix⟩, ⟨i', hi', hix'⟩⟩ := hcov x hx
        refine ⟨⟨i + 1, by omega, ?_⟩, ⟨i' + 1, by omega, ?_⟩⟩
        · rw [hstart]; exact hix
        · rw [hstart]; exact hix'
      · have hju2 : j + 1 < (rk w.H (tkey (parOf w)) v u') := by
          by_contra hc
          apply hue
          exact rk_inj w.H (tkey (parOf w)) (tkey_inj _)
            (child_mem_nbrs T (mem_children.mp hu')) hu_mem (by omega)
        obtain ⟨⟨i, hi, hix⟩, ⟨i', hi', hix'⟩⟩ := hcov2 u' hu' hju2 x hx
        refine ⟨⟨i + (ku + 2), by omega, ?_⟩, ⟨i' + (ku + 2), by omega, ?_⟩⟩
        · rw [hmid]; exact hix
        · rw [hmid]; exact hix'

theorem exc_of_ih (v : Fin w.n)
    (ih : ∀ u, IsChild (parOf w) v u → ∀ s : Fin 3, s.val ≤ 1 → ExcP T hD u s)
    (s : Fin 3) (hs : s.val ≤ 1) : ExcP T hD v s := by
  obtain ⟨k, hk, hrun, hcov⟩ :=
    loop T hD v ih (tdeg (parOf w) v - 1) 0 (by unfold tdeg; omega) s (by omega)
  have hfilt : (children (parOf w) v).filter (fun u => 0 < (rk w.H (tkey (parOf w)) v u)) = children (parOf w) v :=
    Finset.filter_true_of_mem (fun u hu => (rk_child T (mem_children.mp hu)).1)
  rw [hfilt] at hk
  have hc := T.card_le v
  refine ⟨k, by omega, hrun, ?_⟩
  intro x hx
  rcases T.cover v x hx with rfl | ⟨u, hu, hxu⟩
  · exact ⟨⟨0, Nat.zero_le _, rfl⟩, ⟨k + 1, le_rfl, hrun⟩⟩
  · exact hcov u (mem_children.mpr hu) (rk_child T hu).1 x hxu

/-- **The Claim of [Ilcinkas2008Ports] p. 6**, at every node, by induction on the subtree. -/
theorem exc_le : ∀ N v, (T.S v).card ≤ N → ∀ s : Fin 3, s.val ≤ 1 → ExcP T hD v s := by
  intro N
  induction N with
  | zero =>
    intro v hv
    have := Finset.card_pos.mpr ⟨v, T.self_mem v⟩
    omega
  | succ N ih =>
    intro v hv
    apply exc_of_ih T hD v
    intro u hu s hs
    apply ih u _ s hs
    have h1 := T.card_le v
    have h2 : (T.S u).card ≤ ∑ u' ∈ children (parOf w) v, (T.S u').card :=
      Finset.single_le_sum (f := fun u' => (T.S u').card) (fun _ _ => Nat.zero_le _)
        (mem_children.mpr hu)
    omega

theorem exc (v : Fin w.n) (s : Fin 3) (hs : s.val ≤ 1) : ExcP T hD v s :=
  exc_le T hD _ v le_rfl s hs

end Excursion


/-! ## The closed walk ([Ilcinkas2008Ports] pp. 6-7) -/

section Cycle

variable {w : GraphAgentInstance} (T : TreeCert w.H (parOf w)) (hD : 0 < w.D)

include T in
/-- The first move from the start configuration: through port `0`, in state `N`. -/
theorem move_start (v₀ : Fin w.n) :
    move ilc w (startConf ilc w v₀) = exitConf hD v₀ := by
  have hdeg := dg_pos T v₀
  have hout : (output ilc w (startConf ilc w v₀)).2 = 0 := rfl
  unfold move
  split
  · rename_i h
    have hex : (exitPort ilc w (startConf ilc w v₀) h).val = 0 := by
      show (output ilc w (startConf ilc w v₀)).2 % (nbrs w.H v₀).card = 0
      rw [hout]; exact Nat.zero_mod _
    have hz : nbrAt w.H (tkey (parOf w)) (tkey_inj _) v₀ 0 = parOf w v₀ := nbrAt_zero T v₀
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show nbrAt w.H (tkey (parOf w)) (tkey_inj _) v₀ (exitPort ilc w (startConf ilc w v₀) h).val =
        parOf w v₀
      rw [hex, hz]
    · rfl
    · show some _ = some _
      congr 1
      apply Fin.ext
      show rk w.H (tkey (parOf w))
        (nbrAt w.H (tkey (parOf w)) (tkey_inj _) v₀ (exitPort ilc w (startConf ilc w v₀) h).val)
          v₀ % w.D = _
      rw [hex, hz]; rfl
  · rename_i h
    exact absurd hdeg h

/-- **The closed walk `P`**: from the root configuration, the agent returns after
`L ≤ 4n − 2` moves, and meets every node and every exit configuration on the way. -/
theorem closed_walk :
    ∃ L, 0 < L ∧ L + 2 ≤ 4 * w.n ∧
      (move ilc w)^[L] (cf hD T.r 0 0) = cf hD T.r 0 0 ∧
      ∀ x, (∃ i, ((move ilc w)^[i] (cf hD T.r 0 0)).1 = x) ∧
        ∃ i, (move ilc w)^[i] (cf hD T.r 0 0) = exitConf hD x := by
  set r := T.r
  set r₁ := parOf w r
  have hrr : parOf w r₁ = r := T.root
  have e0 : exitConf hD r = cf hD r₁ 0 0 := by
    unfold exitConf
    have : rk w.H (tkey (parOf w)) r₁ r = 0 := by
      rw [← hrr]; exact rk_par (H := w.H) r₁
    rw [this]
  have e1 : exitConf hD r₁ = cf hD r 0 0 := by
    unfold exitConf
    rw [hrr, rk_par (H := w.H) r]
  obtain ⟨k0, hk0, hrun0, hcov0⟩ := exc T hD r 0 (by decide)
  obtain ⟨k1, hk1, hrun1, hcov1⟩ := exc T hD r₁ 0 (by decide)
  rw [e0] at hrun0
  rw [e1] at hrun1
  have hshift : ∀ i, (move ilc w)^[i + (k0 + 1)] (cf hD r 0 0) =
      (move ilc w)^[i] (cf hD r₁ 0 0) := by
    intro i
    rw [Function.iterate_add_apply, hrun0]
  have hcard : (T.S r).card + (T.S r₁).card ≤ w.n := by
    have := T.root_card
    rw [Fintype.card_fin] at this
    exact this
  refine ⟨(k1 + 1) + (k0 + 1), by omega, by omega, ?_, ?_⟩
  · rw [hshift, hrun1]
  · intro x
    rcases T.root_cover x with hx | hx
    · obtain ⟨⟨i, -, hi⟩, ⟨i', -, hi'⟩⟩ := hcov0 x hx
      exact ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩
    · obtain ⟨⟨i, -, hi⟩, ⟨i', -, hi'⟩⟩ := hcov1 x hx
      refine ⟨⟨i + (k0 + 1), ?_⟩, ⟨i' + (k0 + 1), ?_⟩⟩
      · rw [hshift]; exact hi
      · rw [hshift]; exact hi'

include T hD in
/-- **[Ilcinkas2008Ports] Theorem 1 on a graph with a spanning-tree certificate**: from every
start node the cycle of the run has length at most `4n − 2`, and the agent visits every node
infinitely often. -/
theorem cycle_bound_explores :
    (∀ v₀ : Fin w.n, cycleLength ilc w v₀ + 2 ≤ 4 * w.n) ∧ Explores ilc w := by
  obtain ⟨L, hL0, hL, hper, hreach⟩ := closed_walk T hD
  have hP : Function.IsPeriodicPt (move ilc w) L (cf hD T.r 0 0) := hper
  -- after one move, the run is on the closed walk
  have hon : ∀ v₀ : Fin w.n, ∃ i0, ∀ t, orbit ilc w v₀ (t + 1) =
      (move ilc w)^[t + i0] (cf hD T.r 0 0) := by
    intro v₀
    obtain ⟨i0, hi0⟩ := (hreach v₀).2
    refine ⟨i0, fun t => ?_⟩
    unfold orbit
    rw [Function.iterate_succ_apply, move_start T hD v₀, ← hi0, Function.iterate_add_apply]
  constructor
  · intro v₀
    obtain ⟨i0, hi0⟩ := hon v₀
    have hcpos : 0 < Fintype.card (Conf ilc w) :=
      Fintype.card_pos_iff.mpr ⟨startConf ilc w v₀⟩
    have hcs : cycleStart ilc w v₀ =
        (move ilc w)^[Fintype.card (Conf ilc w) - 1 + i0] (cf hD T.r 0 0) := by
      unfold cycleStart
      rw [← hi0, Nat.sub_add_cancel hcpos]
    have hper' : Function.IsPeriodicPt (move ilc w) L (cycleStart ilc w v₀) := by
      rw [hcs]; exact hP.apply_iterate _
    have := hper'.minimalPeriod_le hL0
    unfold cycleLength
    omega
  · intro v₀ u t
    obtain ⟨i0, hi0⟩ := hon v₀
    obtain ⟨iu, hiu⟩ := (hreach u).1
    have hM : t + i0 ≤ L * (t + i0) := Nat.le_mul_of_pos_left _ hL0
    refine ⟨iu + L * (t + i0) - i0 + 1, by omega, ?_⟩
    show (orbit ilc w v₀ (iu + L * (t + i0) - i0 + 1)).1 = u
    rw [hi0, show iu + L * (t + i0) - i0 + i0 = iu + L * (t + i0) by omega,
      Function.iterate_add_apply, (hP.mul_const (t + i0)).eq]
    exact hiu

end Cycle


/-! ## The survey's row -/

/-- The parent map of the instance carries a tree certificate when some parent map does. -/
theorem cert_parOf (w : GraphAgentInstance)
    (h : ∃ par : Fin w.n → Fin w.n, Nonempty (TreeCert w.H par)) :
    Nonempty (TreeCert w.H (parOf w)) := by
  unfold parOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- **The one-node graph**: the agent stays, the cycle has length `1 ≤ 4 · 1 − 2`. -/
theorem one_node (w : GraphAgentInstance) (hn : w.n = 1) :
    (∀ v₀ : Fin w.n, cycleLength ilc w v₀ + 2 ≤ 4 * w.n) ∧ Explores ilc w := by
  have hsub : ∀ u v : Fin w.n, u = v := fun u v => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  have hdeg : ∀ v : Fin w.n, (nbrs w.H v).card = 0 := by
    intro v
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    rw [mem_nbrs, hsub u v] at hu
    exact hu.ne rfl
  have hfix : ∀ v₀ : Fin w.n, move ilc w (startConf ilc w v₀) = startConf ilc w v₀ := by
    intro v₀
    unfold move
    split
    · rename_i h
      change 0 < (nbrs w.H v₀).card at h
      rw [hdeg] at h
      exact absurd h (lt_irrefl 0)
    · rfl
  have horb : ∀ v₀ t, orbit ilc w v₀ t = startConf ilc w v₀ := fun v₀ t =>
    Function.iterate_fixed (hfix v₀) t
  constructor
  · intro v₀
    have hp : Function.IsPeriodicPt (move ilc w) 1 (cycleStart ilc w v₀) := by
      show move ilc w (cycleStart ilc w v₀) = cycleStart ilc w v₀
      unfold cycleStart
      rw [horb]
      exact hfix v₀
    have := hp.minimalPeriod_le Nat.one_pos
    unfold cycleLength
    omega
  · intro v₀ u t
    exact ⟨t, le_rfl, hsub _ _⟩

/-- **[Ilcinkas2008Ports] Theorem 1 on every admitted instance**: the period is at most
`4n − 2`, and the agent explores the graph periodically from every start node. -/
theorem admitted_bound (w : GraphAgentInstance)
    (hw : parts_designer_ports.instanceOk axes_designer_ports w) :
    period ilc w + 2 ≤ 4 * w.n ∧ Explores ilc w := by
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 trivial
  have hcyc : (∀ v₀ : Fin w.n, cycleLength ilc w v₀ + 2 ≤ 4 * w.n) ∧ Explores ilc w := by
    obtain ⟨v⟩ := hconn.nonempty
    have hne : 0 < w.n := by have := v.isLt; omega
    by_cases hn : w.n = 1
    · exact one_node w hn
    · have h2 : 2 ≤ w.n := by omega
      obtain ⟨T⟩ := cert_parOf w (exists_cert hconn ⟨0, by omega⟩ ⟨1, by omega⟩
        (fun h => by have := congrArg Fin.val h; simp at this))
      have hD : 0 < w.D := by
        have h1 := dg_pos T ⟨0, by omega⟩
        have h2 := nbrs_card_le w ⟨0, by omega⟩
        omega
      exact cycle_bound_explores T hD
  refine ⟨?_, hcyc.2⟩
  have hsup : period ilc w ≤ 4 * w.n - 2 :=
    Finset.sup_le (fun v₀ _ => by have := hcyc.1 v₀; omega)
  obtain ⟨v⟩ := hconn.nonempty
  have hne : 0 < w.n := by have := v.isLt; omega
  omega


open MobilityMatters.Survey.Dispersion.PathInstance in
/-- The path of two nodes with one agent is an admitted instance (the inhabitation guard). -/
theorem path_admitted :
    model_designer_ports.admits ilc (pathInst 0 1 le_rfl) := by
  have hconn : (SimpleGraph.pathGraph 2).Connected := SimpleGraph.pathGraph_connected 1
  refine ⟨rfl, ?_⟩
  dsimp only [Parts.instanceOk]
  refine ⟨?_, trivial, ?_, ⟨le_rfl, le_rfl, fun _ => rfl⟩, trivial, hconn, fun _ => hconn,
    fun _ u v huv => huv.symm, ?_, ?_, rfl, LabelSpaceOk.of_zero _ _ rfl⟩
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · intro i
    exact i.isLt
  · exact (le_rfl : (1 : ℕ) ≤ 1)
  · exact (inferInstance : Countable (Fin 2))

/-- **[Ilcinkas2008Ports] Theorem 1** (SIROCCO 2006 version p. 5; §1.2 p. 4), the generated row
`obligation_Ilcinkas2008Ports_designer_ports_0` over the generated model: the labelling
Small-Ports and the three-state automaton `A` explore every admitted instance periodically, from
every start node, with period at most `4n − 2`, and constant memory (`⌈log₂ 3⌉` bits). -/
theorem obligation_Ilcinkas2008Ports_designer_ports_0_proved :
    Claims.exploration.obligation_Ilcinkas2008Ports_designer_ports_0 model_designer_ports
      model_designer_ports_assumptions := by
  refine ⟨ilc, 0, ⟨⟨_, (Covers_finite _ _ _ _).mpr path_admitted⟩, trivial,
    ⟨Nat.clog 2 3, fun w _ => ?_⟩, ⟨fun w hw => ?_, fun w _ => ?_⟩, fun w hw => ?_⟩⟩
  · show Nat.clog 2 3 ≤ Nat.clog 2 3 * 1 + Nat.clog 2 3
    omega
  · have h := admitted_bound w ((Covers_finite _ _ _ _).mp hw).2
    show period ilc w ≤ 4 * w.n - 2
    omega
  · exact modelDesignerPorts_timeBounded _ _ _ _ _
  · have hadm := (Covers_finite _ _ _ _).mp hw
    exact ⟨hadm.1, (admitted_bound w hadm.2).2⟩

end MobilityMatters.Survey.Exploration.DesignerPortsIlcinkas
