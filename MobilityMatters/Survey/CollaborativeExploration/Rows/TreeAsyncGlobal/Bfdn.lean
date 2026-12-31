module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeAsyncGlobal
public import MobilityMatters.Assemble.CollaborativeExplorationTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.BfdnState
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Breadth-first depth-next explores a tree asynchronously ([Cosson2023BFDN] Proposition 6)

Row `obligation_Cosson2023BFDN_tree_async_global_0` of the variant `tree_async_global` of the family
`collaborative-exploration` (hub task 6303), over the global view (hub task 362): a team of `k`
robots explores every tree with `n` nodes and depth `D` in `2 n + O(k D² (log k + 2))` moves, with
the factor `2` of the source. A move is an activation granted by the adversary, a stay included.

**The algorithm** is BFDN with the change of [Cosson2023BFDN] p. 13: only the robots that may move
take part. A robot activated at the root is anchored at an open node of least depth and, among
these, of least load (`anchor`, `rea`); it goes to its anchor (`transit`), and then takes a dangling
port, or goes up when there is none (`act`). It acts as if it were the only active robot.

**The shared map in the lights.** A node is named by its port path from the root. The history has one
entry for each round with an active robot: the labels of the active robots and the child ports they
saw. An activated robot writes the history it recovered and what it sees now. So the robots of the
last such round are those with the longest history, and the next robot recovers the history
from the lights (`recover_spec`), also when the adversary activates several robots at once. From it
each robot recomputes the state of the team (`stOf`). A node whose ports no activated robot has seen
counts as open (`openS`). The history stops when no node is open.

**The moves** (sequential schedules). The account `Q.acc` gives
`moves + 2 ≤ idle + 2 |visited| + 2 ∑ d · (assignments at depth d)` with `idle ≤ 1`. The assignments
at one depth `d ≥ 1` are at most `k (log₂ k + 4)` (`cnt_le`): a robot is back at the root only when
its anchor is closed, the loads of the open nodes of depth `d` differ by at most one, and the node
closed when `u` nodes are open holds at most `k / u + 1` robots (`close_sum`).

**All fair schedules.** The task and the bound on the registers are read over every fair schedule,
with any set of active robots in a round. There every activation lowers the potential `pot` of the
robot (`pot_step`), so the history is bounded (`hT_len`) and every node is visited
(`exists_closed`).

| source | Lean name | status |
|---|---|---|
| [Cosson2023BFDN] Proposition 6, p. 13 (row `tree_async_global_0`) | `obligation_Cosson2023BFDN_tree_async_global_0_at_model` | PROVED |
| [Cosson2023BFDN] Lemma 2, p. 7, without its `log Δ` branch, with `log₂` and the constant 4 | `Async.cnt_le` | PROVED |
| [Cosson2023BFDN] Claims 1-3, p. 7, and Claim 3 restated, p. 13 | `Async.Q` (kept by `Async.Q.step`) | PROVED |
| every admitted run is the run of the algorithm | `Async.engine_inv` | PROVED |
| [Cosson2023BFDN] Proposition 6 for rounds in which several robots move | none | NOT STATED: the row bounds the moves of sequential schedules (`moveBound`); for the other fair schedules exploration is proved without a bound on the moves |

Readings: the moves are counted to the first round by which every node has been visited
(`TeamExploresBy`); the source asks that all edges are visited, which in a tree is the same event.
The return to the root is not asked (source p. 13). The bound of the source is on the average
`A(M) = (1/k) ∑ M_t^i`; the row is its `k`-fold. The logarithm is `Nat.log2 (max 2 k)`, as in the row.
The measures are `measuresAt axes_tree_async_global _ true` (hub task 364), those of the lower
bound of this variant. The program does not use the labels of the nodes.

The port tree of an instance and the code of the registers (`Nd`, `nxt` to `tree_chT`, `enc`) are in
`Lemmas/PortTree.lean`, exported here under `Async`. The state of the algorithm (`St`, `openS`,
`asg`, `transit`), the program over any rule (`bfdnProg`, of which `bfdn` is the instance at `rule`)
and the reading of the global view (`engine_step`, `lights_viewE`) are in `Lemmas/BfdnState.lean`,
shared with `Rows/TreeGlobal/Bfdn.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn

namespace Async

export MobilityMatters.Survey.CollaborativeExploration.PortTree (Tree tree_chT Nd nxt arr nodeOf upL chOf chT nxt_eq arr_eq nxt_adj nxt_inj nxt_arr mem_chT closer_unique dist_nodeOf_aux dist_nodeOf nodeOf_inj nodeOf_surj Rnd Pay exists_enc enc dec dec_enc dec_zero lastObs histOf upsOf obsOf image_fst_pair obsOf_pair rd toAct onePort oneInst rt Kw Kw_nonempty suffix_strict suffix_tail suffix_unique rev_rev adj_nbr dist_eq_zero_iff adj_dist exists_upPort upPort_unique tree_not_mem_support tree_parent_unique tree_adj_dist tree_last_step)

/-! ## The port tree and the state of the team -/



open Classical in
/-- The anchor that `Reanchor` gives in the state `s`. -/
noncomputable def anchor (K : Finset ℕ) (s : St) : List ℕ :=
  if h : (openS s).Nonempty then (exists_anchor (openS s) (load K s) h).choose else []

open Classical in
/-- **`Reanchor`** ([Cosson2023BFDN] Algorithm 1) for the active robots `A` at the root. Each of
them computes its anchor from the state `s`, as if it were the only active robot. -/
noncomputable def rea (K : Finset ℕ) (s : St) (A : Finset ℕ) : St :=
  { s with
    anc := fun i => if i ∈ A ∧ s.pos i = [] then anchor K s else s.anc i
    bf := fun i => s.bf i ∨ (i ∈ A ∧ s.pos i = [])
    cnt := fun d => s.cnt d +
      if d = (anchor K s).length then (A.filter fun i => s.pos i = []).card else 0 }


open Classical in
/-- The move of a robot at `p` with the anchor `a` and the breadth-first flag `b`, which sees the
child ports `c`, when the nodes `V` are visited. -/
noncomputable def pick (V : Finset (List ℕ)) (b : Prop) (p a : List ℕ) (c : Finset ℕ) : Option ℕ :=
  if h : b ∧ ∃ q, (q :: p) <:+ a then some h.2.choose
  else (c.filter fun q => q :: p ∉ V).toList.head?

/-- **The move of robot `i`**, which sees the child ports `c` of its node: a breadth-first move
towards the anchor, or a depth-next move through a dangling port, and up (`none`) when there is
none. The robots that are not active do not count ([Cosson2023BFDN] p. 13). -/
noncomputable def act (s : St) (c : Finset ℕ) (i : ℕ) : Option ℕ :=
  pick s.vis (s.bf i) (s.pos i) (s.anc i) c


open Classical in
/-- **The active robots `A` move**; `o i` is the set of the child ports robot `i` sees. -/
noncomputable def mv (s : St) (A : Finset ℕ) (o : ℕ → Finset ℕ) : St where
  vis := s.vis ∪ A.image fun i => npos (s.pos i) (act s (o i) i)
  kn := s.kn ∪ A.image s.pos
  cs := fun p => if h : ∃ i ∈ A, s.pos i = p then o h.choose else s.cs p
  pos := fun i => if i ∈ A then npos (s.pos i) (act s (o i) i) else s.pos i
  anc := s.anc
  bf := fun i => if i ∈ A then transit s i else s.bf i
  cnt := s.cnt
  idle := s.idle + (A.filter fun i => act s (o i) i = none ∧ s.pos i = []).card
  tm := s.tm + A.card

/-! ## Lists -/

/-! The suffix lemmas are in `Lemmas/PortTree.lean`. -/

/-! ## The invariant of every run -/


/-- **The invariant of the run**, for every set of active robots. -/
structure W (ch : List ℕ → Finset ℕ) (K : Finset ℕ) (s : St) : Prop where
  root : [] ∈ s.vis
  nd : ∀ p ∈ s.vis, Nd ch p
  knvis : s.kn ⊆ s.vis
  hcs : ∀ p ∈ s.kn, s.cs p = ch p
  par : ∀ q p, q :: p ∈ s.vis → p ∈ s.kn
  hpos : ∀ i ∈ K, s.pos i ∈ s.vis
  hanc : ∀ i ∈ K, s.anc i ∈ s.vis
  bfs : ∀ i ∈ K, s.bf i → s.pos i <:+ s.anc i
  nbf : ∀ i ∈ K, ¬ s.bf i → s.anc i ∈ openS s → s.anc i <:+ s.pos i
  /-- every open node has a robot in its subtree -/
  occ : ∀ p ∈ openS s, ∃ i ∈ K, p <:+ s.pos i

section
variable {ch : List ℕ → Finset ℕ} {D : ℕ} {K A : Finset ℕ} {s : St}


/-- Every open node is visited: `openS s` filters `s.vis`, so membership in it already gives `p ∈ s.vis`. -/
theorem openS_sub {p : List ℕ} (h : p ∈ openS s) : p ∈ s.vis := by
  classical
  exact (Finset.mem_filter.1 h).1

/-- The visited set of a state satisfying `W` is closed under suffixes: if `r` is visited and `p` is a suffix of `r` (`p <:+ r`, obtained by dropping leading ports), then `p` is visited too. This uses `W.knvis` and `W.par` to step from a visited child to its parent. -/
theorem W.suffix (w : W ch K s) {p r : List ℕ} (hr : r ∈ s.vis) (h : p <:+ r) : p ∈ s.vis := by
  induction r with
  | nil => simpa [List.suffix_nil.1 h] using hr
  | cons x r ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact hr
    · exact ih (w.knvis (w.par x r hr)) h

/-- **When no node is open, every node has been visited.** -/
theorem W.complete (w : W ch K s) (h : openS s = ∅) {p : List ℕ} (hp : Nd ch p) :
    p ∈ s.vis := by
  induction hp with
  | root => exact w.root
  | @child q p _ hq ih =>
    by_contra hc
    have : p ∈ openS s := (mem_openS w.hcs).2 ⟨ih, Or.inr ⟨q, hq, hc⟩⟩
    rw [h] at this
    simp at this

/-- A robot in breadth-first mode that makes no breadth-first move is at its anchor. -/
theorem W.at_anchor (w : W ch K s) {i : ℕ} (hi : i ∈ K) (hb : s.bf i) (ht : ¬ transit s i) :
    s.pos i = s.anc i := by
  by_contra hne
  exact ht ⟨hb, suffix_strict (w.bfs i hi hb) hne⟩

/-- The initial state `St.init` satisfies `W`, provided the team `K` is nonempty (`hK`): every robot is at the root `[]`, the only visited node, and the only open node is `[]`, which is occupied by any robot of `K`. -/
theorem W_init (hK : K.Nonempty) : W ch K St.init := by
  classical
  refine ⟨by simp [St.init], ?_, by simp [St.init], by simp [St.init], by simp [St.init],
    by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init], ?_⟩
  · intro p hp
    simp only [St.init, Finset.mem_singleton] at hp
    subst hp; exact .root
  · intro p hp
    obtain ⟨i, hi⟩ := hK
    have : p = [] := by simpa [St.init] using openS_sub hp
    exact ⟨i, hi, by simp [this]⟩

/-! ## The anchor assignment -/

/-- When `openS s` is nonempty (`h`), the anchor `anchor K s` is itself open, has least length among the open nodes, and, among open nodes of that least length, has least `load K s` (the number of robots of `K` anchored there). -/
theorem anchor_spec (h : (openS s).Nonempty) : anchor K s ∈ openS s ∧
    (∀ u ∈ openS s, (anchor K s).length ≤ u.length) ∧
    ∀ u ∈ openS s, u.length = (anchor K s).length → load K s (anchor K s) ≤ load K s u := by
  unfold anchor
  rw [dite_eq_left h]
  exact (exists_anchor (openS s) (load K s) h).choose_spec

/-- Reanchoring (`rea`) does not change the open nodes: it only updates `anc`, `bf` and `cnt`, leaving `vis`, `kn` and `cs` — the data `openS` reads — untouched. -/
theorem openS_rea : openS (rea K s A) = openS s := rfl

/-- An active robot `i ∈ A` at the root (`s.pos i = []`) is reanchored: in `rea K s A` its breadth-first flag is set and its anchor becomes `anchor K s`. -/
theorem rea_root {i : ℕ} (hi : i ∈ A) (hp : s.pos i = []) :
    (rea K s A).bf i ∧ (rea K s A).anc i = anchor K s :=
  ⟨Or.inr ⟨hi, hp⟩, ite_eq_left ⟨hi, hp⟩⟩

/-- A robot that is not active at the root — i.e. `¬ (i ∈ A ∧ s.pos i = [])` — keeps its breadth-first flag and its anchor under `rea`. -/
theorem rea_off {i : ℕ} (h : ¬ (i ∈ A ∧ s.pos i = [])) :
    ((rea K s A).bf i ↔ s.bf i) ∧ (rea K s A).anc i = s.anc i :=
  ⟨or_iff_left h, ite_eq_right h⟩

/-- Reanchoring preserves the invariant `W` when some node is open (`hne`): robots active at the root are anchored at `anchor K s`, which is open and hence visited, and every other robot keeps its anchor and flag. -/
theorem W.rea (w : W ch K s) (hne : (openS s).Nonempty) : W ch K (rea K s A) := by
  classical
  refine ⟨w.root, w.nd, w.knvis, w.hcs, w.par, w.hpos, ?_, ?_, ?_, w.occ⟩
  · intro i hi
    by_cases h : i ∈ A ∧ s.pos i = []
    · rw [(rea_root h.1 h.2).2]; exact openS_sub (anchor_spec hne).1
    · rw [(rea_off h).2]; exact w.hanc i hi
  · intro i hi hb
    by_cases h : i ∈ A ∧ s.pos i = []
    · show s.pos i <:+ _; rw [h.2]; exact List.nil_suffix
    · rw [(rea_off h).2]; exact w.bfs i hi ((rea_off h).1.1 hb)
  · intro i hi hb ho
    by_cases h : i ∈ A ∧ s.pos i = []
    · exact absurd (rea_root h.1 h.2).1 hb
    · rw [(rea_off h).2] at ho ⊢
      exact w.nbf i hi (fun h' => hb ((rea_off h).1.2 h')) ho

/-! ## One round of moves keeps the invariant -/

variable {o : ℕ → Finset ℕ}

/-- A robot in transit (`transit s i`: its breadth-first flag is set and some child `q :: s.pos i` is a suffix of its anchor `s.anc i`) moves breadth-first: `act s c i` is `some q` for such a `q`, and that child is still a suffix of the anchor. -/
theorem act_transit {i : ℕ} {c : Finset ℕ} (h : transit s i) :
    ∃ q, act s c i = some q ∧ (q :: s.pos i) <:+ s.anc i :=
  ⟨h.2.choose, by unfold act pick; exact dite_eq_left h, h.2.choose_spec⟩

open Classical in
/-- A robot not in transit (`¬ transit s i`) makes a depth-next move: `act s c i` is the first port in the list of seen child ports `c` whose child `q :: s.pos i` is not yet visited, or `none` when there is no such dangling port. -/
theorem act_dn {i : ℕ} {c : Finset ℕ} (h : ¬ transit s i) :
    act s c i = (c.filter fun q => q :: s.pos i ∉ s.vis).toList.head? := by
  unfold act pick; exact dite_eq_right h

/-- If a robot not in transit (`¬ transit s i`) moves through a port (`act s c i = some q`), then `q` is among the child ports `c` it sees and its child `q :: s.pos i` is not yet visited. -/
theorem act_some {i q : ℕ} {c : Finset ℕ} (h : ¬ transit s i) (ha : act s c i = some q) :
    q ∈ c ∧ q :: s.pos i ∉ s.vis := by
  classical
  rw [act_dn h] at ha
  have := List.mem_of_mem_head? (Option.mem_def.2 ha)
  rw [Finset.mem_toList] at this
  exact Finset.mem_filter.1 this

/-- **A robot goes up only when its node has no dangling port.** -/
theorem act_none {i q : ℕ} {c : Finset ℕ} (h : ¬ transit s i)
    (ha : act s c i = none) (hq : q ∈ c) : q :: s.pos i ∈ s.vis := by
  classical
  by_contra hv
  rw [act_dn h, List.head?_eq_none_iff, Finset.toList_eq_nil] at ha
  have : q ∈ c.filter fun q => q :: s.pos i ∉ s.vis := Finset.mem_filter.2 ⟨hq, hv⟩
  rw [ha] at this
  simp at this

/-- If robot `i` sees the child ports `c` and its move `act s c i` is `none` (it goes up), then `i` is not in transit in `s`: `transit s i` would give a breadth-first move to a child `q :: s.pos i` that is a suffix of `s.anc i`, so `act s c i` would be `some q`. -/
theorem not_transit_of_none {i : ℕ} {c : Finset ℕ} (ha : act s c i = none) : ¬ transit s i :=
  fun ht => by obtain ⟨q, h1, -⟩ := act_transit (c := c) ht; rw [ha] at h1; cases h1

/-- The known set of `mv s A o` is `s.kn` together with the pre-move positions `s.pos i` of the active robots `i ∈ A`: the robots that moved have seen (and hence known) the node they left. -/
theorem mv_kn {p : List ℕ} : p ∈ (mv s A o).kn ↔ p ∈ s.kn ∨ ∃ i ∈ A, s.pos i = p := by
  simp [mv]

/-- The visited set of `mv s A o` is `s.vis` together with the post-move positions `npos (s.pos i) (act s (o i) i)` of the active robots `i ∈ A`, where `o i` is the set of child ports robot `i` sees. -/
theorem mv_vis {p : List ℕ} : p ∈ (mv s A o).vis ↔
    p ∈ s.vis ∨ ∃ i ∈ A, npos (s.pos i) (act s (o i) i) = p := by
  simp [mv]

/-- An active robot `i ∈ A` (with hypothesis `h`) is at `npos (s.pos i) (act s (o i) i)` after `mv s A o`: it follows the move `act s (o i) i` computed from the child ports `o i` it sees. -/
theorem mv_pos {i : ℕ} (h : i ∈ A) : (mv s A o).pos i = npos (s.pos i) (act s (o i) i) :=
  ite_eq_left h

/-- A robot `i ∉ A` (with hypothesis `h`) does not move in `mv s A o` and stays at `s.pos i`. -/
theorem mv_pos' {i : ℕ} (h : i ∉ A) : (mv s A o).pos i = s.pos i := ite_eq_right h

/-- For an active robot `i ∈ A` (with hypothesis `h`), the breadth-first flag after `mv s A o` is recomputed from the pre-move state: `(mv s A o).bf i` holds exactly when `transit s i` holds in `s`, i.e. when `s.bf i` and some child `q :: s.pos i` is a suffix of `s.anc i`. -/
theorem mv_bf {i : ℕ} (h : i ∈ A) : (mv s A o).bf i ↔ transit s i :=
  iff_of_eq (ite_eq_left h)

/-- A robot `i ∉ A` (with hypothesis `h`) keeps its breadth-first flag in `mv s A o`: `(mv s A o).bf i` holds exactly when `s.bf i` holds. -/
theorem mv_bf' {i : ℕ} (h : i ∉ A) : (mv s A o).bf i ↔ s.bf i := iff_of_eq (ite_eq_right h)

/-- Under the invariant `W ch K s` (hypothesis `w`) and the hypothesis `ho` that every active robot `i ∈ A` sees the true child ports `ch (s.pos i)`, the recorded child ports of `mv s A o` are correct on its known set: for every `p ∈ (mv s A o).kn`, `(mv s A o).cs p = ch p`. -/
theorem mv_cs (w : W ch K s) (ho : ∀ i ∈ A, o i = ch (s.pos i)) :
    ∀ p ∈ (mv s A o).kn, (mv s A o).cs p = ch p := by
  classical
  intro p hp
  unfold mv
  dsimp only
  split_ifs with h
  · rw [ho _ h.choose_spec.1, h.choose_spec.2]
  · rcases mv_kn.1 hp with h' | h'
    · exact w.hcs p h'
    · exact absurd h' h

/-- The position after the move is visited before, or it is a new child. -/
theorem npos_cases (w : W ch K s) {i : ℕ} (hi : i ∈ K) :
    npos (s.pos i) (act s (o i) i) ∈ s.vis ∨ ∃ q, ¬ transit s i ∧ act s (o i) i = some q := by
  by_cases ht : transit s i
  · obtain ⟨q, h1, h2⟩ := act_transit (c := o i) ht
    rw [h1]
    exact Or.inl (w.suffix (w.hanc i hi) h2)
  · cases h : act s (o i) i with
    | some q => exact Or.inr ⟨q, ht, rfl⟩
    | none => exact Or.inl (w.suffix (w.hpos i hi) (List.tail_suffix _))

/-- A node `p` visited after `mv s A o` but not before (`h : p ∈ (mv s A o).vis` and `hn : p ∉ s.vis`) is a new child discovered by an active robot: under the invariant `W ch K s` (hypothesis `w`) and `hA : A ⊆ K`, there are `i ∈ A` and `q` with `¬ transit s i`, `act s (o i) i = some q` (a depth-next move through a dangling port) and `p = q :: s.pos i`. -/
theorem new_node (w : W ch K s) (hA : A ⊆ K) {p : List ℕ} (h : p ∈ (mv s A o).vis)
    (hn : p ∉ s.vis) :
    ∃ i ∈ A, ∃ q, ¬ transit s i ∧ act s (o i) i = some q ∧ p = q :: s.pos i := by
  rcases mv_vis.1 h with h | ⟨i, hi, rfl⟩
  · exact absurd h hn
  · rcases npos_cases (o := o) w (hA hi) with h | ⟨q, ht, h⟩
    · exact absurd h hn
    · exact ⟨i, hi, q, ht, h, by rw [h]; rfl⟩

/-- A closed node stays closed. -/
theorem open_old (w : W ch K s) (ho : ∀ i ∈ A, o i = ch (s.pos i)) {p : List ℕ}
    (h : p ∈ openS (mv s A o)) (hv : p ∈ s.vis) : p ∈ openS s := by
  obtain ⟨-, h⟩ := (mem_openS (mv_cs w ho)).1 h
  refine (mem_openS w.hcs).2 ⟨hv, ?_⟩
  rcases h with h | ⟨q, hq, h⟩
  · exact Or.inl fun hk => h (mv_kn.2 (Or.inl hk))
  · exact Or.inr ⟨q, hq, fun hk => h (mv_vis.2 (Or.inl hk))⟩

/-- A node `p` that is open after `mv s A o` (`h : p ∈ openS (mv s A o)`) but was not visited before (`hv : p ∉ s.vis`) is a new child of an active robot, and the node that robot left was already open: under the invariant `W ch K s` (hypothesis `w`), `hA : A ⊆ K` and `ho` that every active robot sees the true child ports, there are `i ∈ A` and `q` with `¬ transit s i`, `act s (o i) i = some q`, `p = q :: s.pos i` and `s.pos i ∈ openS s`. -/
theorem open_new (w : W ch K s) (hA : A ⊆ K) (ho : ∀ i ∈ A, o i = ch (s.pos i)) {p : List ℕ}
    (h : p ∈ openS (mv s A o)) (hv : p ∉ s.vis) :
    ∃ i ∈ A, ∃ q, ¬ transit s i ∧ act s (o i) i = some q ∧ p = q :: s.pos i ∧
      s.pos i ∈ openS s := by
  obtain ⟨i, hi, q, ht, ha, rfl⟩ := new_node w hA (openS_sub h) hv
  have := act_some ht ha
  rw [ho i hi] at this
  exact ⟨i, hi, q, ht, ha, rfl,
    (mem_openS w.hcs).2 ⟨w.hpos i (hA hi), Or.inr ⟨q, this.1, this.2⟩⟩⟩

/-- **A node that a robot leaves upwards is closed.** -/
theorem closed_of_none (w : W ch K s) (ho : ∀ i ∈ A, o i = ch (s.pos i)) {i : ℕ} (hi : i ∈ A)
    (ha : act s (o i) i = none) : s.pos i ∉ openS (mv s A o) := by
  intro h
  obtain ⟨-, h⟩ := (mem_openS (mv_cs w ho)).1 h
  rcases h with h | ⟨q, hq, h⟩
  · exact h (mv_kn.2 (Or.inr ⟨i, hi, rfl⟩))
  · exact h (mv_vis.2 (Or.inl (act_none (not_transit_of_none ha) ha (by rw [ho i hi]; exact hq))))

/-- A robot does not leave the subtree of a node that stays open. -/
theorem stay_below (w : W ch K s) (ho : ∀ i ∈ A, o i = ch (s.pos i)) {i : ℕ}
    {p : List ℕ} (hp : p ∈ openS (mv s A o)) (h : p <:+ s.pos i) :
    p <:+ (mv s A o).pos i := by
  by_cases hi : i ∈ A
  · rw [mv_pos hi]
    cases ha : act s (o i) i with
    | some q => exact h.trans (List.suffix_cons _ _)
    | none =>
      refine suffix_tail h ?_
      rintro rfl
      exact closed_of_none w ho hi ha hp
  · rw [mv_pos' hi]; exact h

/-- The invariant `W` is preserved by a round of moves: if `w : W ch K s`, `hA : A ⊆ K` and every active robot `i ∈ A` sees the true child ports (`ho : ∀ i ∈ A, o i = ch (s.pos i)`), then `W ch K (mv s A o)` holds. -/
theorem W.mv (w : W ch K s) (hA : A ⊆ K) (ho : ∀ i ∈ A, o i = ch (s.pos i)) :
    W ch K (mv s A o) := by
  classical
  refine ⟨mv_vis.2 (Or.inl w.root), ?_, ?_, mv_cs w ho, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hv : p ∈ s.vis
    · exact w.nd p hv
    · obtain ⟨i, hi, q, ht, ha, rfl⟩ := new_node w hA hp hv
      refine .child (w.nd _ (w.hpos i (hA hi))) ?_
      rw [← ho i hi]; exact (act_some ht ha).1
  · intro p hp
    rcases mv_kn.1 hp with h | ⟨i, hi, rfl⟩
    · exact mv_vis.2 (Or.inl (w.knvis h))
    · exact mv_vis.2 (Or.inl (w.hpos i (hA hi)))
  · intro q p h
    by_cases hv : q :: p ∈ s.vis
    · exact mv_kn.2 (Or.inl (w.par q p hv))
    · obtain ⟨i, hi, q', -, -, h⟩ := new_node w hA h hv
      simp only [List.cons.injEq] at h
      exact mv_kn.2 (Or.inr ⟨i, hi, h.2.symm⟩)
  · intro i hi
    by_cases h : i ∈ A
    · rw [mv_pos h]; exact mv_vis.2 (Or.inr ⟨i, h, rfl⟩)
    · rw [mv_pos' h]; exact mv_vis.2 (Or.inl (w.hpos i hi))
  · exact fun i hi => mv_vis.2 (Or.inl (w.hanc i hi))
  · intro i hi hb
    show _ <:+ s.anc i
    by_cases h : i ∈ A
    · obtain ⟨q, h1, h2⟩ := act_transit (c := o i) ((mv_bf h).1 hb)
      rw [mv_pos h, h1]; exact h2
    · rw [mv_pos' h]; exact w.bfs i hi ((mv_bf' h).1 hb)
  · intro i hi hb hop
    have hop : s.anc i ∈ openS (Async.mv s A o) := hop
    have hop' : s.anc i ∈ openS s := open_old w ho hop (w.hanc i hi)
    refine stay_below w ho hop ?_
    by_cases h : i ∈ A
    · have ht : ¬ transit s i := fun ht => hb ((mv_bf h).2 ht)
      by_cases hbi : s.bf i
      · rw [w.at_anchor hi hbi ht]; exact List.suffix_rfl
      · exact w.nbf i hi hbi hop'
    · exact w.nbf i hi (fun h' => hb ((mv_bf' h).2 h')) hop'
  · intro p hp
    by_cases hv : p ∈ s.vis
    · obtain ⟨i, hi, h⟩ := w.occ p (open_old w ho hp hv)
      exact ⟨i, hi, stay_below w ho hp h⟩
    · obtain ⟨i, hi, q, -, ha, rfl, -⟩ := open_new w hA ho hp hv
      refine ⟨i, hA hi, ?_⟩
      rw [mv_pos hi, ha]; exact List.suffix_rfl

/-! ## The balanced loads at one depth

The urn game of [Cosson2023BFDN] Section 3, counted by the size of the set of open nodes. -/


/-- The cost of closing `m` nodes: a node closed when `u` nodes are open holds at most
`k / u + 1` robots. -/
def g (k m : ℕ) : ℕ := ∑ u ∈ Finset.range m, (k / (u + 1) + 1)

/-- The depth `d` is not reached yet, or it is the least depth of an open node or past, and the
loads of its open nodes are balanced. -/
def Ph (K : Finset ℕ) (d : ℕ) (s : St) : Prop :=
  ((∃ p ∈ openS s, p.length < d) ∧ s.cnt d = 0 ∧ ∀ i ∈ K, (s.anc i).length < d) ∨
    ((∀ p ∈ openS s, d ≤ p.length) ∧
      (∀ u ∈ U d s, ∀ v ∈ U d s, load K s u ≤ load K s v + 1) ∧
      s.cnt d + g K.card (U d s).card ≤ ∑ v ∈ U d s, load K s v + g K.card K.card)


/-- The loads of the nodes of `V` do not exceed the size of the team: `∑ v ∈ V, load K s v ≤ K.card`, since `load K s v` counts the robots `i ∈ K` anchored at `v` (`s.anc i = v`), and the sets of robots anchored at distinct nodes of `V` are disjoint. -/
theorem sum_load_le (V : Finset (List ℕ)) : ∑ v ∈ V, load K s v ≤ K.card := by
  classical
  have h : (K.filter fun i => s.anc i ∈ V).card = ∑ v ∈ V, load K s v := by
    have e := Finset.card_eq_sum_card_fiberwise (f := s.anc) (t := V)
      (s := K.filter fun i => s.anc i ∈ V)
      (by intro i hi; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
    rw [e]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold load
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hv⟩, h2⟩
  rw [← h]
  exact Finset.card_filter_le _ _

/-- Monotonicity of `g` in its second argument: if `h : a ≤ b`, then `g k a ≤ g k b`, since `Finset.range a ⊆ Finset.range b` and every summand `k / (u + 1) + 1` is nonnegative. -/
theorem g_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : g k a ≤ g k b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **The cost of closing nodes** under balanced loads. -/
theorem close_sum (k : ℕ) (f : List ℕ → ℕ) (V : Finset (List ℕ)) :
    ∀ (n : ℕ) (B : Finset (List ℕ)), B.card = n → V ⊆ B → (∀ u ∈ B, ∀ v ∈ B, f u ≤ f v + 1) →
      ∑ v ∈ B, f v ≤ k → ∑ v ∈ B, f v + g k V.card ≤ ∑ v ∈ V, f v + g k B.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro B hB hV _ _
    have h1 : B = ∅ := Finset.card_eq_zero.1 hB
    subst h1
    rw [Finset.subset_empty.1 hV]
  | succ n ih =>
    intro B hB hV hbal hsum
    by_cases hVB : V = B
    · subst hVB; exact le_rfl
    · obtain ⟨v, hv, hvV⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hV, hVB⟩)
      have hc : (B.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hB]; rfl
      have hs := Finset.add_sum_erase B f hv
      have hsub : ∀ {u}, u ∈ B.erase v → u ∈ B := fun h => Finset.mem_of_mem_erase h
      have h1 := ih (B.erase v) hc
        (fun u hu => Finset.mem_erase.2 ⟨fun h => hvV (h ▸ hu), hV hu⟩)
        (fun u hu w hw => hbal u (hsub hu) w (hsub hw)) (by omega)
      have h2 : f v ≤ k / (n + 1) + 1 := by
        have h3 : B.card • (f v - 1) ≤ ∑ u ∈ B, f u :=
          Finset.card_nsmul_le_sum _ _ _ fun u hu => by have := hbal v hv u hu; omega
        rw [hB, smul_eq_mul] at h3
        have h4 : f v - 1 ≤ k / (n + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos n), mul_comm]; exact h3.trans hsum
        omega
      have h5 : g k B.card = g k (B.erase v).card + (k / (n + 1) + 1) := by
        rw [hB, hc]; exact Finset.sum_range_succ _ _
      omega

/-- At most `k` nodes of one depth are open: each has a robot in its subtree. -/
theorem card_U_le (w : W ch K s) (d : ℕ) : (U d s).card ≤ K.card := by
  classical
  have h : ∀ p ∈ U d s, ∃ i, i ∈ K ∧ p <:+ s.pos i := fun p hp => by
    obtain ⟨i, hi, h⟩ := w.occ p (mem_U.1 hp).1
    exact ⟨i, hi, h⟩
  choose! f hf using h
  apply Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1)
  intro p hp r hr hpr
  refine suffix_unique (hf p hp).2 (hpr ▸ (hf r hr).2) ?_
  rw [(mem_U.1 hp).2, (mem_U.1 hr).2]

/-- Assigning the anchor `v` to robot `i` preserves `Ph K d`. Assume `h : Ph K d s`, `w : W ch K s`, `hd : 1 ≤ d`, `hi : i ∈ K`, `hp : s.pos i = []`, `hb : ¬ s.bf i`, `hv : v ∈ openS s`, `hmin : ∀ u ∈ openS s, v.length ≤ u.length` (so `v` is an open node of least depth) and `hload : ∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u` (so `v` has least load among the open nodes at that depth). Then `Ph K d (asg s i v)`. -/
theorem Ph.asg {d : ℕ} (h : Ph K d s) (w : W ch K s) (hd : 1 ≤ d) {i : ℕ}
    (hi : i ∈ K) (hp : s.pos i = []) (hb : ¬ s.bf i) {v : List ℕ} (hv : v ∈ openS s)
    (hmin : ∀ u ∈ openS s, v.length ≤ u.length)
    (hload : ∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u) :
    Ph K d (asg s i v) := by
  classical
  have hU : U d (Bfdn.asg s i v) = U d s := rfl
  rcases h with ⟨⟨p, hpo, hpl⟩, hc, ha⟩ | ⟨hge, hbal, hcn⟩
  · have hvl : v.length < d := (hmin p hpo).trans_lt hpl
    refine Or.inl ⟨⟨p, hpo, hpl⟩, ?_, ?_⟩
    · simp [Bfdn.asg, hvl.ne', hc]
    · intro j hj
      by_cases h : j = i
      · subst h; simpa [Bfdn.asg] using hvl
      · simpa [Bfdn.asg, h] using ha j hj
  · right
    refine ⟨hge, ?_⟩
    rcases (hge v hv).lt_or_eq with hlt | heq
    · -- the depth `d` is over
      have hemp : U d s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have := hmin p (mem_U.1 hp).1
        rw [(mem_U.1 hp).2] at this
        omega
      rw [hU]
      rw [hemp] at hcn ⊢
      refine ⟨by simp, ?_⟩
      simpa [Bfdn.asg, hlt.ne] using hcn
    · have hvU : v ∈ U d s := mem_U.2 ⟨hv, heq.symm⟩
      have hanc : s.anc i ∉ U d s := by
        intro h
        have h1 := w.nbf i hi hb (mem_U.1 h).1
        rw [hp, List.suffix_nil] at h1
        have := (mem_U.1 h).2
        rw [h1] at this
        simp at this; omega
      have hcnt : (Bfdn.asg s i v).cnt d = s.cnt d + 1 := by simp [Bfdn.asg, heq]
      have hanc_ne : ∀ j, j ≠ i → (Bfdn.asg s i v).anc j = s.anc j := fun j h => by
        simp [Bfdn.asg, h]
      have hanc_i : (Bfdn.asg s i v).anc i = v := by simp [Bfdn.asg]
      have hvmin : ∀ u ∈ U d s, load K s v ≤ load K s u := fun u hu =>
        hload u (mem_U.1 hu).1 ((mem_U.1 hu).2.trans heq)
      have hld : ∀ u ∈ U d s, load K (Bfdn.asg s i v) u =
          load K s u + if u = v then 1 else 0 := by
        intro u hu
        unfold load
        by_cases h : u = v
        · subst h
          rw [ite_eq_left rfl, ← Finset.card_insert_of_notMem (a := i)]
          · congr 1
            ext j
            simp only [Finset.mem_filter, Finset.mem_insert]
            by_cases h : j = i
            · subst h; simp [hi, hanc_i]
            · rw [hanc_ne j h]; simp [h]
          · intro h
            exact hanc ((Finset.mem_filter.1 h).2 ▸ hu)
        · rw [ite_eq_right h, Nat.add_zero]
          congr 1
          ext j
          simp only [Finset.mem_filter]
          by_cases h' : j = i
          · subst h'
            rw [hanc_i]
            constructor
            · rintro ⟨-, h'⟩; exact absurd h'.symm h
            · rintro ⟨-, h'⟩; exact absurd (h' ▸ hu) hanc
          · rw [hanc_ne j h']
      refine ⟨?_, ?_⟩
      · intro u hu u' hu'
        rw [hU] at hu hu'
        rw [hld u hu, hld u' hu']
        have h1 := hbal u hu u' hu'
        split_ifs with h h' <;> try omega
        subst h; have := hvmin u' hu'; omega
      · rw [hU, hcnt, Finset.sum_congr rfl hld, Finset.sum_add_distrib, Finset.sum_ite_eq']
        rw [ite_eq_left hvU]
        omega

/-- A move preserves `Ph K d`. Assume `h : Ph K d s`, `w : W ch K s`, `hA : A ⊆ K`, `ho : ∀ i ∈ A, o i = ch (s.pos i)` (each active robot sees the child ports of its node) and `w' : W ch K (mv s A o)`. Then `Ph K d (mv s A o)`. -/
theorem Ph.mv {d : ℕ} (h : Ph K d s) (w : W ch K s) (hA : A ⊆ K)
    (ho : ∀ i ∈ A, o i = ch (s.pos i)) (w' : W ch K (mv s A o)) : Ph K d (mv s A o) := by
  classical
  rcases h with ⟨-, hc, ha⟩ | ⟨hge, hbal, hcn⟩
  · by_cases hex : ∃ p ∈ openS (Async.mv s A o), p.length < d
    · exact Or.inl ⟨hex, hc, ha⟩
    · push Not at hex
      have hld : ∀ v ∈ U d (Async.mv s A o), load K (Async.mv s A o) v = 0 := by
        intro v hv
        unfold load
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h
        have h1 := ha i hi
        have h2 := (mem_U.1 hv).2
        rw [← h] at h2
        change (s.anc i).length = d at h2
        omega
      refine Or.inr ⟨hex, ?_, ?_⟩
      · intro u hu v hv; rw [hld u hu]; exact Nat.zero_le _
      · change s.cnt d + _ ≤ _
        rw [hc, Finset.sum_eq_zero hld]
        have := g_mono K.card (card_U_le w' d)
        omega
  · right
    have hsub : U d (Async.mv s A o) ⊆ U d s := by
      intro p hp
      obtain ⟨hp, hl⟩ := mem_U.1 hp
      by_cases hv : p ∈ s.vis
      · exact mem_U.2 ⟨open_old w ho hp hv, hl⟩
      · obtain ⟨i, -, q, -, -, rfl, h⟩ := open_new w hA ho hp hv
        have := hge _ h
        simp at hl; omega
    refine ⟨?_, fun u hu v hv => hbal u (hsub hu) v (hsub hv), ?_⟩
    · intro p hp
      by_cases hv : p ∈ s.vis
      · exact hge p (open_old w ho hp hv)
      · obtain ⟨i, -, q, -, -, rfl, h⟩ := open_new w hA ho hp hv
        have := hge _ h
        simp; omega
    · have h1 := close_sum K.card (load K s) _ _ _ rfl hsub hbal (sum_load_le _)
      change s.cnt d + _ ≤ ∑ v ∈ U d (Async.mv s A o), load K s v + _
      omega

/-! ## The account of the moves, when one robot is active at a time -/

/-- **The invariant of the sequential runs**: the account of the moves ([Cosson2023BFDN] Claims
1-3, p. 7 and p. 13) and the loads at every depth. -/
structure Q (D : ℕ) (K : Finset ℕ) (s : St) : Prop where
  acc : s.tm + ∑ i ∈ K, (s.pos i).length + 2 * ∑ i ∈ K, rem s i + 2 =
    s.idle + 2 * s.vis.card + 2 * ∑ d ∈ Finset.range (D + 1), d * s.cnt d
  idl0 : [] ∈ openS s → s.idle = 0
  idl : s.idle ≤ 1
  ph : ∀ d, 1 ≤ d → Ph K d s

/-- The invariant `Q D K` holds in the initial state `St.init`, for every `D` and `K`: the move account, the idle bounds and `Ph K d` at every depth `d` with `1 ≤ d` all hold initially. -/
theorem Q_init : Q D K St.init := by
  classical
  refine ⟨by simp [St.init, rem], fun _ => rfl, Nat.zero_le _, fun d hd =>
    Or.inl ⟨⟨[], ?_, by simp only [List.length_nil]; omega⟩, rfl, fun i _ => ?_⟩⟩
  · simp [openS, St.init]
  · simp only [St.init, List.length_nil]; omega


/-- Assigning the anchor `v` to robot `i` preserves `Q D K`. Assume `h : Q D K s`, `w : W ch K s`, `hD : ∀ p, Nd ch p → p.length ≤ D` (every node of the tree has depth at most `D`), `hi : i ∈ K`, `hp : s.pos i = []`, `hb : ¬ s.bf i`, `hv : v ∈ openS s`, `hmin : ∀ u ∈ openS s, v.length ≤ u.length` and `hload : ∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u`. Then `Q D K (asg s i v)`. -/
theorem Q.asg (h : Q D K s) (w : W ch K s) (hD : ∀ p, Nd ch p → p.length ≤ D) {i : ℕ} (hi : i ∈ K)
    (hp : s.pos i = []) (hb : ¬ s.bf i) {v : List ℕ} (hv : v ∈ openS s)
    (hmin : ∀ u ∈ openS s, v.length ≤ u.length)
    (hload : ∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u) :
    Q D K (asg s i v) := by
  classical
  refine ⟨?_, h.idl0, h.idl, fun d hd => (h.ph d hd).asg w hd hi hp hb hv hmin hload⟩
  have h1 : ∑ j ∈ K, rem (Bfdn.asg s i v) j = ∑ j ∈ K, rem s j + v.length := by
    rw [← Finset.add_sum_erase K _ hi, ← Finset.add_sum_erase K (rem s) hi, rem_asg_self v hp,
      Finset.sum_congr rfl fun j hj => rem_asg_ne v (Finset.ne_of_mem_erase hj)]
    have : rem s i = 0 := by simp [rem, hb]
    omega
  have hd : v.length ∈ Finset.range (D + 1) := by
    have := hD v (w.nd v (openS_sub hv))
    simp; omega
  have h2 : ∑ d ∈ Finset.range (D + 1), d * (Bfdn.asg s i v).cnt d =
      ∑ d ∈ Finset.range (D + 1), d * s.cnt d + v.length := by
    rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ (fun d => d * s.cnt d) hd,
      Finset.sum_congr rfl fun d hd' => ?_]
    · simp only [Bfdn.asg, Function.update_self]; ring
    · simp [Bfdn.asg, Finset.ne_of_mem_erase hd']
  have h3 := h.acc
  rw [h1, h2]
  change s.tm + ∑ j ∈ K, (s.pos j).length + _ + 2 = s.idle + 2 * s.vis.card + _
  omega

/-- One active robot at the root is given one anchor. -/
theorem rea_single {i : ℕ} (hp : s.pos i = []) : rea K s {i} = asg s i (anchor K s) := by
  classical
  unfold rea asg
  congr 1
  · funext j
    by_cases h : j = i
    · subst h; simp [hp]
    · simp [h]
  · funext j
    by_cases h : j = i
    · subst h; simp [hp]
    · simp [h]
  · funext d
    have e : (({i} : Finset ℕ).filter fun j => s.pos j = []).card = 1 := by
      rw [Finset.filter_true_of_mem (by simpa using hp)]; rfl
    by_cases h : d = (anchor K s).length
    · subst h; simp [e]
    · simp [h]

/-- Reanchoring the singleton `{i}` leaves the state unchanged when robot `i` is not at the root: if `hp : s.pos i ≠ []`, then `rea K s {i} = s`, because no robot in `{i}` is at the root, so the filter of robots at `[]` is empty and `anc`, `bf` and `cnt` are all unchanged. -/
theorem rea_single' {i : ℕ} (hp : s.pos i ≠ []) : rea K s {i} = s := by
  classical
  have h0 : ∀ j, ¬ (j ∈ ({i} : Finset ℕ) ∧ s.pos j = []) := by
    rintro j ⟨hj, h⟩; rw [Finset.mem_singleton.1 hj] at h; exact hp h
  have e : (({i} : Finset ℕ).filter fun j => s.pos j = []) = ∅ := by
    rw [Finset.filter_eq_empty_iff]; exact fun j hj h => h0 j ⟨hj, h⟩
  unfold rea
  cases s
  congr 1
  · funext j; exact ite_eq_right (h0 j)
  · funext j; exact propext (or_iff_left (h0 j))
  · funext d
    dsimp only at e ⊢
    rw [e]; simp

open Classical in
/-- The number of visited nodes after robot `i` moves alone: assume `w : W ch K s` and `hi : i ∈ K`. Then `(mv s {i} o).vis.card = s.vis.card + if ¬ transit s i ∧ act s (o i) i ≠ none then 1 else 0`. The count rises by one exactly when the move discovers a new node, i.e. when `i` is not in transit and `act s (o i) i ≠ none`. -/
theorem card_vis_mv (w : W ch K s) {i : ℕ} (hi : i ∈ K) : (mv s {i} o).vis.card =
    s.vis.card + if ¬ transit s i ∧ act s (o i) i ≠ none then 1 else 0 := by
  have h : (mv s {i} o).vis = insert (npos (s.pos i) (act s (o i) i)) s.vis := by
    ext p; rw [mv_vis, Finset.mem_insert]; simp [eq_comm, or_comm]
  rw [h]
  by_cases hn : ¬ transit s i ∧ act s (o i) i ≠ none
  · rw [ite_eq_left hn, Finset.card_insert_of_notMem]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hn.2
    rw [hq]; exact (act_some hn.1 hq).2
  · rw [ite_eq_right hn, Finset.insert_eq_of_mem, Nat.add_zero]
    rcases npos_cases (o := o) w hi with h | ⟨q, ht, h⟩
    · exact h
    · exact absurd ⟨ht, by simp [h]⟩ hn

open Classical in
/-- The account identity for a single move of robot `i`: assume `w : W ch K s` and `hi : i ∈ K`. Then `1 + ((mv s {i} o).pos i).length + 2 * rem (mv s {i} o) i` equals `(s.pos i).length + 2 * rem s i` plus `1` if `act s (o i) i = none ∧ s.pos i = []` (an idle step at the root) plus `2` if `¬ transit s i ∧ act s (o i) i ≠ none` (a new node is discovered). -/
theorem rem_mv {i : ℕ} (w : W ch K s) (hi : i ∈ K) :
    1 + ((mv s {i} o).pos i).length + 2 * rem (mv s {i} o) i =
      (s.pos i).length + 2 * rem s i +
        (if act s (o i) i = none ∧ s.pos i = [] then 1 else 0) +
        2 * (if ¬ transit s i ∧ act s (o i) i ≠ none then 1 else 0) := by
  have hm : i ∈ ({i} : Finset ℕ) := Finset.mem_singleton_self i
  by_cases ht : transit s i
  · obtain ⟨q, h1, h2⟩ := act_transit (c := o i) ht
    have hl := h2.length_le
    have e1 : rem (mv s {i} o) i = (s.anc i).length - ((s.pos i).length + 1) := by
      unfold rem
      rw [ite_eq_left ((mv_bf hm).2 ht), mv_pos hm, h1]; rfl
    have e2 : rem s i = (s.anc i).length - (s.pos i).length := by
      unfold rem; rw [ite_eq_left ht.1]
    rw [e1, e2, mv_pos hm, h1]
    simp only [npos, List.length_cons] at hl ⊢
    simp [ht]
    omega
  · have e1 : rem (mv s {i} o) i = 0 := by
      unfold rem; rw [ite_eq_right (fun h => ht ((mv_bf hm).1 h))]
    have e2 : rem s i = 0 := by
      unfold rem
      split_ifs with hb
      · rw [w.at_anchor hi hb ht]; simp
      · rfl
    rw [e1, e2, mv_pos hm]
    cases ha : act s (o i) i with
    | some q => simp [npos, ht]; omega
    | none =>
      cases hp : s.pos i with
      | nil => simp [npos]
      | cons x l => simp [npos]; omega

/-- A single move preserves `Q D K`. Assume `h : Q D K s`, `w : W ch K s`, `hi : i ∈ K`, `ho : o i = ch (s.pos i)` and `hr : s.pos i = [] → s.bf i ∧ s.anc i ∈ openS s` (a robot at the root is in breadth-first mode with an open anchor). Then `Q D K (mv s {i} o)`. -/
theorem Q.mv (h : Q D K s) (w : W ch K s) {i : ℕ} (hi : i ∈ K) (ho : o i = ch (s.pos i))
    (hr : s.pos i = [] → s.bf i ∧ s.anc i ∈ openS s) : Q D K (mv s {i} o) := by
  classical
  have hA : ({i} : Finset ℕ) ⊆ K := Finset.singleton_subset_iff.2 hi
  have ho' : ∀ j ∈ ({i} : Finset ℕ), o j = ch (s.pos j) := fun j hj => by
    rw [Finset.mem_singleton.1 hj]; exact ho
  have hidle : act s (o i) i = none → s.pos i = [] →
      [] ∈ openS s ∧ [] ∉ openS (Async.mv s {i} o) := by
    intro ha hp
    obtain ⟨hb, hanc⟩ := hr hp
    have h1 := w.at_anchor hi hb (not_transit_of_none ha)
    have h2 := closed_of_none w ho' (Finset.mem_singleton_self i) ha
    rw [hp] at h1 h2
    rw [← h1] at hanc
    exact ⟨hanc, h2⟩
  have hid : (Async.mv s {i} o).idle =
      s.idle + if act s (o i) i = none ∧ s.pos i = [] then 1 else 0 := by
    show s.idle + _ = _
    rw [Finset.filter_singleton]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, fun d hd => (h.ph d hd).mv w hA ho' (w.mv hA ho')⟩
  · have h1 := rem_mv (o := o) w hi
    have h2 := card_vis_mv (o := o) w hi
    have h3 := h.acc
    have hne : ∀ j ∈ K.erase i, (Async.mv s {i} o).pos j = s.pos j ∧
        rem (Async.mv s {i} o) j = rem s j := by
      intro j hj
      have hj : j ∉ ({i} : Finset ℕ) := by simpa using Finset.ne_of_mem_erase hj
      refine ⟨mv_pos' hj, ?_⟩
      unfold rem
      simp only [mv_bf' hj, mv_pos' hj]
      rfl
    have e1 : ∑ j ∈ K, ((Async.mv s {i} o).pos j).length + (s.pos i).length =
        ∑ j ∈ K, (s.pos j).length + ((Async.mv s {i} o).pos i).length := by
      rw [← Finset.add_sum_erase K _ hi, ← Finset.add_sum_erase K (fun j => (s.pos j).length) hi,
        Finset.sum_congr rfl fun j hj => congrArg List.length (hne j hj).1]
      omega
    have e2 : ∑ j ∈ K, rem (Async.mv s {i} o) j + rem s i =
        ∑ j ∈ K, rem s j + rem (Async.mv s {i} o) i := by
      have b1 : rem (Async.mv s {i} o) i + ∑ j ∈ K.erase i, rem (Async.mv s {i} o) j =
        ∑ j ∈ K, rem (Async.mv s {i} o) j := Finset.add_sum_erase K _ hi
      have b2 : rem s i + ∑ j ∈ K.erase i, rem s j = ∑ j ∈ K, rem s j :=
        Finset.add_sum_erase K _ hi
      have b3 : ∑ j ∈ K.erase i, rem (Async.mv s {i} o) j = ∑ j ∈ K.erase i, rem s j :=
        Finset.sum_congr rfl fun j hj => (hne j hj).2
      omega
    have e3 : (Async.mv s {i} o).tm = s.tm + 1 := rfl
    have e4 : (Async.mv s {i} o).cnt = s.cnt := rfl
    rw [h2, hid, e3, e4]
    omega
  · intro hop
    rw [hid, h.idl0 (open_old w ho' hop w.root), ite_eq_right]
    rintro ⟨ha, hp⟩
    exact (hidle ha hp).2 hop
  · rw [hid]
    split_ifs with hc
    · rw [h.idl0 (hidle hc.1 hc.2).1]
    · exact h.idl

/-! ## The potential, for every set of active robots -/

/-- The visited nodes and the closed nodes, counted together. -/
noncomputable def prg (s : St) : ℕ := by
  classical exact s.vis.card + (s.vis \ openS s).card

open Classical in
/-- A bound on the activations of robot `i` until it makes progress. -/
noncomputable def loc (D : ℕ) (s : St) (i : ℕ) : ℕ :=
  if s.bf i then (if s.anc i ∈ openS s then rem s i else rem s i + (s.anc i).length + (D + 2))
  else (s.pos i).length + (D + 2)

/-- **The potential of robot `i`.** -/
noncomputable def pot (n D : ℕ) (s : St) (i : ℕ) : ℕ := (2 * n - prg s) * (3 * D + 3) + loc D s i

/-- The local term of the potential is bounded: if `T : Tree ch n D`, `w : W ch K s` and `hi : i ∈ K`, then `loc D s i ≤ 3 * D + 2`. This uses the depth bound `D` for both `s.pos i` and `s.anc i` (via `T.depth` and `w`), and `rem s i ≤ (s.anc i).length`. -/
theorem loc_le {n : ℕ} (T : Tree ch n D) (w : W ch K s) {i : ℕ} (hi : i ∈ K) :
    loc D s i ≤ 3 * D + 2 := by
  have h1 := T.depth _ (w.nd _ (w.hpos i hi))
  have h2 := T.depth _ (w.nd _ (w.hanc i hi))
  have h3 : rem s i ≤ (s.anc i).length := by
    unfold rem; split_ifs
    · exact Nat.sub_le _ _
    · exact Nat.zero_le _
  unfold loc
  split_ifs <;> omega

/-- The potential is bounded: if `T : Tree ch n D`, `w : W ch K s` and `hi : i ∈ K`, then `pot n D s i ≤ (2 * n + 1) * (3 * D + 3)`. This follows from `loc_le` and from `(2 * n - prg s) * (3 * D + 3) ≤ 2 * n * (3 * D + 3)`, since `prg s ≥ 0`. -/
theorem pot_le {n : ℕ} (T : Tree ch n D) (w : W ch K s) {i : ℕ} (hi : i ∈ K) :
    pot n D s i ≤ (2 * n + 1) * (3 * D + 3) := by
  have h1 := loc_le T w hi
  have h2 : (2 * n - prg s) * (3 * D + 3) ≤ 2 * n * (3 * D + 3) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  unfold pot
  rw [Nat.add_mul]
  omega

/-- **Every activation lowers the potential of the robot**, and no activation raises that of
another robot. -/
theorem pot_step {n : ℕ} (T : Tree ch n D) (w : W ch K s) (hrt : ∀ i ∈ K, s.bf i → s.pos i ≠ [])
    (hne : (openS s).Nonempty) (hA : A ⊆ K) (ho : ∀ i ∈ A, o i = ch (s.pos i)) {i : ℕ}
    (hi : i ∈ K) :
    pot n D (mv (rea K s A) A o) i + 1 ≤ pot n D s i ∨
      (i ∉ A ∧ pot n D (mv (rea K s A) A o) i ≤ pot n D s i) := by
  classical
  have w1 : W ch K (rea K s A) := w.rea hne
  have ho1 : ∀ i ∈ A, o i = ch ((rea K s A).pos i) := ho
  have w' := w1.mv hA ho1
  have hv : s.vis ⊆ (mv (rea K s A) A o).vis := fun p hp => mv_vis.2 (Or.inl hp)
  have hc : s.vis \ openS s ⊆ (mv (rea K s A) A o).vis \ openS (mv (rea K s A) A o) := by
    intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
    exact Finset.mem_sdiff.2 ⟨hv h1, fun h => h2 (open_old w1 ho1 h h1)⟩
  have c1 := Finset.card_le_card hv
  have c2 := Finset.card_le_card hc
  have c3 : (mv (rea K s A) A o).vis.card ≤ n := T.card _ w'.nd
  have c4 : ((mv (rea K s A) A o).vis \ openS (mv (rea K s A) A o)).card ≤
    (mv (rea K s A) A o).vis.card := Finset.card_le_card Finset.sdiff_subset
  have p1 : prg s = s.vis.card + (s.vis \ openS s).card := rfl
  have p2 : prg (mv (rea K s A) A o) = (mv (rea K s A) A o).vis.card +
    ((mv (rea K s A) A o).vis \ openS (mv (rea K s A) A o)).card := rfl
  by_cases hp : prg s < prg (mv (rea K s A) A o)
  · left
    have h1 : (2 * n - prg (mv (rea K s A) A o) + 1) * (3 * D + 3) ≤
        (2 * n - prg s) * (3 * D + 3) := Nat.mul_le_mul_right _ (by omega)
    have h2 := loc_le T w' hi
    rw [Nat.add_mul] at h1
    unfold pot
    omega
  · have hve : s.vis = (mv (rea K s A) A o).vis := Finset.eq_of_subset_of_card_le hv (by omega)
    have hce : s.vis \ openS s = (mv (rea K s A) A o).vis \ openS (mv (rea K s A) A o) :=
      Finset.eq_of_subset_of_card_le hc (by omega)
    have hoe : ∀ p, p ∈ openS (mv (rea K s A) A o) ↔ p ∈ openS s := by
      intro p
      constructor
      · intro h; exact open_old w1 ho1 h (hve ▸ openS_sub h)
      · intro h
        by_contra h'
        have : p ∈ s.vis \ openS s := by
          rw [hce]; exact Finset.mem_sdiff.2 ⟨hv (openS_sub h), h'⟩
        exact (Finset.mem_sdiff.1 this).2 h
    have hpe : prg (mv (rea K s A) A o) = prg s := by omega
    unfold pot
    rw [hpe]
    by_cases hiA : i ∈ A
    · left
      suffices h : loc D (mv (rea K s A) A o) i + 1 ≤ loc D s i by omega
      by_cases ht : transit (rea K s A) i
      · obtain ⟨q, hq, hsuf⟩ := act_transit (c := o i) ht
        have hl := hsuf.length_le
        have e1 : loc D (mv (rea K s A) A o) i = if (rea K s A).anc i ∈ openS s then
            ((rea K s A).anc i).length - ((s.pos i).length + 1) else
            ((rea K s A).anc i).length - ((s.pos i).length + 1) +
              ((rea K s A).anc i).length + (D + 2) := by
          have e : rem (mv (rea K s A) A o) i =
              ((rea K s A).anc i).length - ((s.pos i).length + 1) := by
            unfold rem
            rw [ite_eq_left ((mv_bf hiA).2 ht), mv_pos hiA, hq]; rfl
          unfold loc
          rw [ite_eq_left ((mv_bf hiA).2 ht), e]
          exact if_congr (hoe _) rfl rfl
        change (s.pos i).length + 1 ≤ _ at hl
        by_cases hr : s.pos i = []
        · have h1 := (rea_root (K := K) hiA hr).2
          have h2 := (anchor_spec (K := K) hne).1
          have h3 := T.depth _ (w.nd _ (openS_sub h2))
          have e2 : loc D s i = D + 2 := by
            unfold loc
            rw [ite_eq_right (fun hb => hrt i hi hb hr), hr]; simp
          rw [e1, e2, h1, ite_eq_left h2]
          omega
        · have h0 := rea_off (K := K) (fun h : i ∈ A ∧ s.pos i = [] => hr h.2)
          have hb : s.bf i := h0.1.1 ht.1
          have e2 : rem s i = (s.anc i).length - (s.pos i).length := by
            unfold rem; exact ite_eq_left hb
          rw [h0.2] at e1 hl
          rw [e1]
          unfold loc
          rw [ite_eq_left hb, e2]
          split_ifs <;> omega
      · have hn : act (rea K s A) (o i) i = none := by
          cases ha : act (rea K s A) (o i) i with
          | none => rfl
          | some q =>
            exfalso
            refine (act_some ht ha).2 ?_
            show _ ∈ s.vis
            rw [hve]
            exact mv_vis.2 (Or.inr ⟨i, hiA, by rw [ha]; rfl⟩)
        have hcl : s.pos i ∉ openS s := fun h => closed_of_none w1 ho1 hiA hn ((hoe _).2 h)
        have e1 : loc D (mv (rea K s A) A o) i = (s.pos i).length - 1 + (D + 2) := by
          unfold loc
          rw [ite_eq_right (fun h => ht ((mv_bf hiA).1 h)), mv_pos hiA, hn]
          show (s.pos i).tail.length + _ = _
          rw [List.length_tail]
        have hr : s.pos i ≠ [] := by
          intro hr
          obtain ⟨h1, h2⟩ := rea_root (K := K) hiA hr
          have h3 := w1.at_anchor hi h1 ht
          rw [h2] at h3
          apply hcl
          change s.pos i = _ at h3
          rw [h3]; exact (anchor_spec hne).1
        have hl := List.length_pos_iff.2 hr
        have h0 := rea_off (K := K) (fun h : i ∈ A ∧ s.pos i = [] => hr h.2)
        rw [e1]
        unfold loc
        by_cases hb : s.bf i
        · have h3 := w1.at_anchor hi (h0.1.2 hb) ht
          rw [h0.2] at h3
          change s.pos i = _ at h3
          rw [ite_eq_left hb, ← h3, ite_eq_right hcl]
          omega
        · rw [ite_eq_right hb]; omega
    · right
      refine ⟨hiA, ?_⟩
      have h0 := rea_off (K := K) (fun h : i ∈ A ∧ s.pos i = [] => hiA h.1)
      have a1 : (mv (rea K s A) A o).bf i ↔ s.bf i := (mv_bf' hiA).trans h0.1
      have a2 : (mv (rea K s A) A o).anc i = s.anc i := h0.2
      have a3 : (mv (rea K s A) A o).pos i = s.pos i := mv_pos' hiA
      have : loc D (mv (rea K s A) A o) i = loc D s i := by
        unfold loc rem
        simp only [a1, a2, a3, hoe]
      omega

/-! ## One round -/

open Classical in
/-- **One round of the algorithm** with the active robots `A`; nothing changes once no node is
open. -/
noncomputable def step (K : Finset ℕ) (s : St) (A : Finset ℕ) (o : ℕ → Finset ℕ) : St :=
  if openS s = ∅ then s else mv (rea K s A) A o

/-- The invariant between two rounds. -/
def Good (ch : List ℕ → Finset ℕ) (K : Finset ℕ) (s : St) : Prop :=
  W ch K s ∧ ∀ i ∈ K, s.bf i → s.pos i ≠ []

/-- The between-round invariant `Good ch K` holds in the initial state: if `hK : K.Nonempty`, then `Good ch K St.init`, since `W ch K St.init` holds by `W_init` and no robot is in breadth-first mode initially. -/
theorem Good.init (hK : K.Nonempty) : Good ch K St.init :=
  ⟨W_init hK, fun i _ h => absurd h (by simp [St.init])⟩

theorem Good.step (h : Good ch K s) (hA : A ⊆ K) (ho : ∀ i ∈ A, o i = ch (s.pos i)) :
    Good ch K (step K s A o) := by
  classical
  unfold Async.step
  split_ifs with he
  · exact h
  refine ⟨(h.1.rea (Finset.nonempty_iff_ne_empty.2 he)).mv hA ho, ?_⟩
  intro i hi hb
  by_cases hiA : i ∈ A
  · obtain ⟨q, h1, -⟩ := act_transit (c := o i) ((mv_bf hiA).1 hb)
    rw [mv_pos hiA, h1]; exact List.cons_ne_nil _ _
  · rw [mv_pos' hiA]
    exact h.2 i hi ((rea_off (fun h : i ∈ A ∧ s.pos i = [] => hiA h.1)).1.1 ((mv_bf' hiA).1 hb))

theorem Q.step {n : ℕ} (T : Tree ch n D) (h : Q D K s) (hg : Good ch K s) {i : ℕ} (hi : i ∈ K)
    (ho : o i = ch (s.pos i)) : Q D K (step K s {i} o) := by
  classical
  unfold Async.step
  split_ifs with he
  · exact h
  have hne := Finset.nonempty_iff_ne_empty.2 he
  have w1 : W ch K (rea K s {i}) := hg.1.rea hne
  refine Q.mv ?_ w1 hi ho ?_
  · by_cases hp : s.pos i = []
    · rw [rea_single hp]
      obtain ⟨a1, a2, a3⟩ := anchor_spec (K := K) hne
      exact h.asg hg.1 T.depth hi hp (fun hb => hg.2 i hi hb hp) a1 a2 a3
    · rw [rea_single' hp]; exact h
  · intro hp
    obtain ⟨h1, h2⟩ := rea_root (K := K) (s := s) (Finset.mem_singleton_self i) hp
    exact ⟨h1, by rw [h2]; exact (anchor_spec hne).1⟩

/-! ## The bound -/



/-- The cost of closing at most `k` nodes. -/
theorem g_le (k : ℕ) : g k k ≤ k * (Nat.log2 k + 3) := by
  have h1 := harm_le k k
  unfold g
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  nlinarith

/-- **Lemma 2 of [Cosson2023BFDN] without its `log Δ` branch** (up to the constant): the number of
anchor assignments at each depth `d ≥ 1` is at most `k (log₂ k + 4)`. -/
theorem cnt_le {d : ℕ} (h : Ph K d s) : s.cnt d ≤ K.card * (Nat.log2 K.card + 4) := by
  rcases h with ⟨-, h, -⟩ | ⟨-, -, h1⟩
  · rw [h]; exact Nat.zero_le _
  · have h2 := sum_load_le (K := K) (s := s) (U d s)
    have h4 := g_le K.card
    nlinarith

/-- **The bound on the number of moves**, from the account. -/
theorem tm_le {n : ℕ} (T : Tree ch n D) (w : W ch K s) (h : Q D K s) :
    s.tm ≤ 2 * n + 4 * (K.card * D ^ 2 * (Nat.log2 K.card + 2)) + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = K.card := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log2 k := ⟨_, rfl⟩
  have h1 : s.vis.card ≤ n := T.card _ w.nd
  have h2 : 2 * ∑ d ∈ Finset.range (D + 1), d * s.cnt d ≤ 2 * D ^ 2 * (k * (L + 4)) := by
    have h3 : ∑ d ∈ Finset.range (D + 1), d * s.cnt d ≤
        (∑ d ∈ Finset.range (D + 1), d) * (k * (L + 4)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · rw [hL, hk]; exact Nat.mul_le_mul_left _ (cnt_le (h.ph d hd))
    have h4 := Finset.sum_range_id_mul_two (D + 1)
    rw [Nat.add_sub_cancel] at h4
    have h5 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
    have h6 : (∑ d ∈ Finset.range (D + 1), d) * 2 ≤ 2 * D ^ 2 := by rw [h4]; nlinarith
    calc _ ≤ 2 * ((∑ d ∈ Finset.range (D + 1), d) * (k * (L + 4))) := by omega
      _ = (∑ d ∈ Finset.range (D + 1), d) * 2 * (k * (L + 4)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h6
  have h7 : 2 * D ^ 2 * (k * (L + 4)) ≤ 4 * (k * D ^ 2 * (L + 2)) := by
    have : 4 * (k * D ^ 2 * (L + 2)) = 2 * D ^ 2 * (k * (L + 4)) + 2 * (D ^ 2 * k * L) := by ring
    omega
  have h9 := h.acc
  have h10 := h.idl
  rw [← hk, ← hL]
  omega

end

/-! ## The port tree of an instance (shared in `Lemmas/PortTree.lean`) -/

open MobilityMatters.Assemble.GraphAgents

/-! ## The program -/

/-! The register, its code and the readings of a register are in `Lemmas/PortTree.lean`. -/

/-- **The state of the team `K` after a history** (the last round first). -/
noncomputable def stOf (K : Finset ℕ) : List Rnd → St
  | [] => St.init
  | R :: h => step K (stOf K h) (R.image Prod.fst) (obsOf R)

open Classical in
/-- The history grows until no node is open. -/
noncomputable def ext (K : Finset ℕ) (h : List Rnd) (R : Rnd) : List Rnd :=
  if openS (stOf K h) = ∅ then h else R :: h

/-- The lights (label, register) of the robots active in the last round: those with the longest
history. -/
noncomputable def top (m : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := by
  classical exact m.filter fun x => x.2 ≠ 0 ∧
    ∀ y ∈ m, (histOf y.2).length ≤ (histOf x.2).length

open Classical in
/-- **The history that the lights `m` of the team describe.** -/
noncomputable def recover (K : Finset ℕ) (m : Finset (ℕ × ℕ)) : List Rnd :=
  if h : (top m).Nonempty then
    ext K (histOf h.choose.2) ((top m).image fun x => (x.1, lastObs x.2))
  else []

open Classical in
/-- **The rule of a robot** at a node of degree `deg` and arrival ports `ar`, with the label `l`
and the register `n`, that reads the lights `m` of the team: its new register and its port. -/
@[irreducible] noncomputable def rule (deg : ℕ) (ar : ℕ → ℕ) (l n : ℕ) (m : Finset (ℕ × ℕ)) : ℕ × Option ℕ :=
  let K := m.image Prod.fst
  let h := recover K m
  let c := chOf deg (upsOf n)
  if openS (stOf K h) = ∅ then (enc (h, c, upsOf n), none)
  else match act (rea K (stOf K h) {l}) c l with
    | some q => (enc (h, c, ar q :: upsOf n), some q)
    | none => (enc (h, c, (upsOf n).tail), (upsOf n).head?)

/-- The state after extending the history `h` by the round in which the robots `A` observe `f l` is one `step` from the state after `h`: `ext` either leaves `h` unchanged, when no node is open, or prepends the round, and `step` likewise leaves the state unchanged when no node is open. -/
theorem stOf_ext (K : Finset ℕ) (h : List Rnd) (A : Finset ℕ) (f : ℕ → Finset ℕ) :
    stOf K (ext K h (A.image fun l => (l, f l))) =
      step K (stOf K h) A (obsOf (A.image fun l => (l, f l))) := by
  unfold ext
  split_ifs with he
  · unfold step; rw [ite_eq_left he]
  · show step K _ _ _ = _
    rw [image_fst_pair]

/-- **The history is recovered from the lights**: the robots `A` active in the last round hold the
history `h`, and the others hold a shorter one, or `h` when it does not grow any more. -/
theorem recover_spec {K A : Finset ℕ} (reg : ℕ → ℕ) (h : List Rnd) (f : ℕ → Finset ℕ)
    (hne : A.Nonempty) (hA : A ⊆ K)
    (h1 : ∀ l ∈ A, reg l ≠ 0 ∧ histOf (reg l) = h ∧ lastObs (reg l) = f l)
    (h2 : ∀ l ∈ K, l ∉ A → reg l = 0 ∨ (histOf (reg l)).length < h.length ∨
      (histOf (reg l) = h ∧ openS (stOf K h) = ∅)) :
    recover K (K.image fun l => (l, reg l)) = ext K h (A.image fun l => (l, f l)) := by
  classical
  have hz : histOf 0 = [] := by simp [histOf, dec_zero]
  have hle : ∀ l ∈ K, (histOf (reg l)).length ≤ h.length := by
    intro l hl
    by_cases hlA : l ∈ A
    · rw [(h1 l hlA).2.1]
    · rcases h2 l hl hlA with h | h | h
      · rw [h, hz]; exact Nat.zero_le _
      · exact h.le
      · rw [h.1]
  obtain ⟨a, ha⟩ := hne
  have mem : ∀ x, x ∈ top (K.image fun l => (l, reg l)) ↔
      ∃ l ∈ K, x = (l, reg l) ∧ reg l ≠ 0 ∧ (histOf (reg l)).length = h.length := by
    intro x
    unfold top
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, h3, h4⟩
      have h5 := h4 _ (Finset.mem_image.2 ⟨a, hA ha, rfl⟩)
      dsimp only at h5
      rw [(h1 a ha).2.1] at h5
      exact ⟨l, hl, rfl, h3, le_antisymm (hle l hl) h5⟩
    · rintro ⟨l, hl, rfl, h3, h4⟩
      refine ⟨⟨l, hl, rfl⟩, h3, ?_⟩
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
      dsimp only
      rw [h4]; exact hle j hj
  have hh : ∀ x ∈ top (K.image fun l => (l, reg l)), histOf x.2 = h := by
    intro x hx
    obtain ⟨l, hl, rfl, h3, h4⟩ := (mem x).1 hx
    by_cases hlA : l ∈ A
    · exact (h1 l hlA).2.1
    · rcases h2 l hl hlA with h | h | h
      · exact absurd h h3
      · omega
      · exact h.1
  have hn : (top (K.image fun l => (l, reg l))).Nonempty :=
    ⟨(a, reg a), (mem _).2 ⟨a, hA ha, rfl, (h1 a ha).1, by rw [(h1 a ha).2.1]⟩⟩
  unfold recover
  rw [dite_eq_left hn, hh _ hn.choose_spec]
  by_cases he : openS (stOf K h) = ∅
  · unfold ext; rw [ite_eq_left he, ite_eq_left he]
  · congr 1
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨l, hl, rfl, h3, h4⟩ := (mem y).1 hy
      by_cases hlA : l ∈ A
      · exact ⟨l, hlA, by rw [(h1 l hlA).2.2]⟩
      · rcases h2 l hl hlA with h | h | h
        · exact absurd h h3
        · omega
        · exact absurd h.2 he
    · rintro ⟨l, hl, rfl⟩
      exact ⟨(l, reg l), (mem _).2 ⟨l, hA hl, rfl, (h1 l hl).1, by rw [(h1 l hl).2.1]⟩,
        by rw [(h1 l hl).2.2]⟩

/-! ## The run of the team on an instance -/

section
variable (w : GraphAgentInstance)

/-- What robot `l` sees after the history `h`. -/
noncomputable def see (h : List Rnd) (l : ℕ) : Finset ℕ :=
  chT w (rt w) ((stOf (Kw w) h).pos l)

open Classical in
/-- The history of the run in which the robots `As t` are active in round `t`. -/
noncomputable def hT (As : ℕ → Finset ℕ) : ℕ → List Rnd
  | 0 => []
  | t + 1 => if As t = ∅ then hT As t else
      ext (Kw w) (hT As t) ((As t).image fun l => (l, see w (hT As t) l))

/-- The state of the team in round `t`. -/
noncomputable def sT (As : ℕ → Finset ℕ) (t : ℕ) : St := stOf (Kw w) (hT w As t)

variable {w} {As : ℕ → Finset ℕ}

/-- If no robot is active in round `t` (`As t = ∅`), the history does not grow: `hT w As (t + 1)` is `hT w As t`. -/
theorem hT_empty {t : ℕ} (h : As t = ∅) : hT w As (t + 1) = hT w As t := ite_eq_left h

/-- If some robot is active in round `t` (`As t ≠ ∅`), the next history is `ext` applied to `hT w As t` with the round pairing each active robot `l` with its observation `see w (hT w As t) l`; `ext` prepends the round unless no node is open in the current state. -/
theorem hT_active {t : ℕ} (h : As t ≠ ∅) : hT w As (t + 1) =
    ext (Kw w) (hT w As t) ((As t).image fun l => (l, see w (hT w As t) l)) := ite_eq_right h

/-- If no node is open in round `t` (`openS (sT w As t) = ∅`), the history does not grow, whether or not robots are active in round `t`: `hT w As (t + 1) = hT w As t`. -/
theorem hT_closed {t : ℕ} (h : openS (sT w As t) = ∅) : hT w As (t + 1) = hT w As t := by
  by_cases h' : As t = ∅
  · exact hT_empty h'
  · rw [hT_active h']; unfold ext; exact ite_eq_left h

/-- If some robot is active in round `t` and some node is open (`openS (sT w As t) ≠ ∅`), the next history prepends the round pairing each active robot `l` with `see w (hT w As t) l` to `hT w As t`. -/
theorem hT_open {t : ℕ} (h' : As t ≠ ∅) (h : openS (sT w As t) ≠ ∅) : hT w As (t + 1) =
    ((As t).image fun l => (l, see w (hT w As t) l)) :: hT w As t := by
  rw [hT_active h']; unfold ext; exact ite_eq_right h

/-- The observations of the round `t`. -/
noncomputable def oT (w : GraphAgentInstance) (As : ℕ → Finset ℕ) (t : ℕ) : ℕ → Finset ℕ :=
  obsOf ((As t).image fun l => (l, see w (hT w As t) l))

/-- For each active robot `i ∈ As t`, the observation `oT w As t i` is the child set `chT w (rt w)` at the position `(sT w As t).pos i`. -/
theorem oT_eq (t : ℕ) : ∀ i ∈ As t, oT w As t i = chT w (rt w) ((sT w As t).pos i) :=
  fun _ hi => obsOf_pair _ (see w (hT w As t)) hi

/-- If some robot is active in round `t` (`As t ≠ ∅`), the next state is one `step` from the current state, with the active robots `As t` and the observations `oT w As t`; the `ext`/`stOf_ext` case split is the same whether or not a node is open. -/
theorem sT_succ {t : ℕ} (h : As t ≠ ∅) :
    sT w As (t + 1) = step (Kw w) (sT w As t) (As t) (oT w As t) := by
  unfold sT; rw [hT_active h, stOf_ext]; rfl

/-- If no robot is active in round `t` (`As t = ∅`), the state does not change: `sT w As (t + 1) = sT w As t`. -/
theorem sT_empty {t : ℕ} (h : As t = ∅) : sT w As (t + 1) = sT w As t := by
  unfold sT; rw [hT_empty h]

/-- If no node is open in round `t` (`openS (sT w As t) = ∅`), the state does not change, whether or not robots are active in round `t`. -/
theorem sT_closed {t : ℕ} (h : openS (sT w As t) = ∅) : sT w As (t + 1) = sT w As t := by
  have := hT_closed h
  unfold sT; rw [this]

/-- Assuming every round's active robots lie in the team (`hAs : ∀ t, As t ⊆ Kw w`), the between-round invariant `Good (chT w (rt w)) (Kw w)` holds in every round `t`, starting from `Good.init` and preserved by `Good.step` on active rounds. -/
theorem sT_good (hAs : ∀ t, As t ⊆ Kw w) (t : ℕ) : Good (chT w (rt w)) (Kw w) (sT w As t) := by
  induction t with
  | zero => exact Good.init Kw_nonempty
  | succ t ih =>
    by_cases h : As t = ∅
    · rw [sT_empty h]; exact ih
    · rw [sT_succ h]; exact ih.step (hAs t) (oT_eq t)

/-- If some robot is active in round `t` and some node is open, the next state is the move `mv` after the anchor reassignment `rea`, applied to the active robots `As t` with the observations `oT w As t`. -/
theorem sT_open {t : ℕ} (h' : As t ≠ ∅) (h : openS (sT w As t) ≠ ∅) :
    sT w As (t + 1) = mv (rea (Kw w) (sT w As t) (As t)) (As t) (oT w As t) := by
  rw [sT_succ h']; unfold step; exact ite_eq_right h

/-- Assuming every round's active robots lie in the team (`hAs : ∀ t, As t ⊆ Kw w`), every node `p` visited in round `t` was the position of some robot `l ∈ Kw w` in some earlier-or-equal round `t' ≤ t`. -/
theorem sT_visited (hAs : ∀ t, As t ⊆ Kw w) (t : ℕ) :
    ∀ p ∈ (sT w As t).vis, ∃ t' ≤ t, ∃ l ∈ Kw w, (sT w As t').pos l = p := by
  classical
  induction t with
  | zero =>
    intro p hp
    obtain ⟨l, hl⟩ := Kw_nonempty (w := w)
    have : p = [] := by simpa [sT, hT, stOf, St.init] using hp
    exact ⟨0, le_rfl, l, hl, this.symm⟩
  | succ t ih =>
    intro p hp
    have old : p ∈ (sT w As t).vis → ∃ t' ≤ t + 1, ∃ l ∈ Kw w, (sT w As t').pos l = p := fun h => by
      obtain ⟨t', ht, h⟩ := ih p h
      exact ⟨t', by omega, h⟩
    by_cases h' : As t = ∅
    · rw [sT_empty h'] at hp; exact old hp
    by_cases h : openS (sT w As t) = ∅
    · rw [sT_closed h] at hp; exact old hp
    · rw [sT_open h' h] at hp
      rcases mv_vis.1 hp with h1 | ⟨l, hl, h1⟩
      · exact old h1
      · refine ⟨t + 1, le_rfl, l, hAs t hl, ?_⟩
        rw [sT_open h' h, mv_pos hl]; exact h1

/-- A bound on the number of rounds in the history of any run. -/
noncomputable def len (w : GraphAgentInstance) : ℕ :=
  (Kw w).card * ((2 * w.n + 1) *
    (3 * MobilityMatters.Assemble.CollaborativeExploration.depth w + 3))

/-- **The history stays bounded**, whatever robots the adversary activates. -/
theorem hT_len (hw : w.H.IsTree) (hAs : ∀ t, As t ⊆ Kw w) (t : ℕ) :
    (hT w As t).length + ∑ l ∈ Kw w,
      pot w.n (MobilityMatters.Assemble.CollaborativeExploration.depth w) (sT w As t) l ≤
      len w := by
  induction t with
  | zero =>
    have h := Finset.sum_le_card_nsmul (Kw w)
      (pot w.n (MobilityMatters.Assemble.CollaborativeExploration.depth w) (sT w As 0)) _
      fun l hl => pot_le (tree_chT hw) (sT_good hAs 0).1 hl
    rw [smul_eq_mul] at h
    show 0 + _ ≤ _
    rw [Nat.zero_add]; exact h
  | succ t ih =>
    by_cases h' : As t = ∅
    · rw [sT_empty h', hT_empty h']; exact ih
    by_cases h : openS (sT w As t) = ∅
    · rw [sT_closed h, hT_closed h]; exact ih
    · have key := fun l (hl : l ∈ Kw w) => pot_step (tree_chT hw) (sT_good hAs t).1
        (sT_good hAs t).2 (Finset.nonempty_iff_ne_empty.2 h) (hAs t) (oT_eq t) hl
      have hlt : ∑ l ∈ Kw w, pot w.n
          (MobilityMatters.Assemble.CollaborativeExploration.depth w) (sT w As (t + 1)) l <
          ∑ l ∈ Kw w, pot w.n
          (MobilityMatters.Assemble.CollaborativeExploration.depth w) (sT w As t) l := by
        rw [sT_open h' h]
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.2 h'
        refine Finset.sum_lt_sum (fun l hl => ?_) ⟨a, hAs t ha, ?_⟩
        · rcases key l hl with h | h
          · omega
          · exact h.2
        · rcases key a (hAs t ha) with h | h
          · omega
          · exact absurd ha h.1
      rw [hT_open h' h, List.length_cons]
      omega

/-- **Every fair run closes all nodes.** -/
theorem exists_closed (hw : w.H.IsTree) (hAs : ∀ t, As t ⊆ Kw w)
    (hf : ∀ t, ∃ t' ≥ t, As t' ≠ ∅) : ∃ t, openS (sT w As t) = ∅ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ m, ∃ t, m ≤ (hT w As t).length := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', ht', h'⟩ := hf t
      have hmono : ∀ j, (hT w As t).length ≤ (hT w As (t + j)).length := by
        intro j
        induction j with
        | zero => exact le_rfl
        | succ j ihj =>
          refine ihj.trans ?_
          rw [← Nat.add_assoc]
          by_cases h : As (t + j) = ∅
          · rw [hT_empty h]
          · rw [hT_open h (Finset.nonempty_iff_ne_empty.1 (hcon _)), List.length_cons]
            exact Nat.le_succ _
      refine ⟨t' + 1, ?_⟩
      have h1 := hmono (t' - t)
      rw [Nat.add_sub_cancel' ht'] at h1
      rw [hT_open h' (Finset.nonempty_iff_ne_empty.1 (hcon _)), List.length_cons]
      omega
  obtain ⟨t, ht⟩ := key (len w + 1)
  have := hT_len hw hAs t
  omega

/-- The moves of a run are counted by the state while a node is open. -/
theorem sT_tm {T : ℕ} (h : ∀ t < T, openS (sT w As t) ≠ ∅) :
    (sT w As T).tm = ∑ t ∈ Finset.range T, (As t).card := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih fun t ht => h t (by omega)]
    by_cases h' : As T = ∅
    · rw [sT_empty h', h', Finset.card_empty, Nat.add_zero]
    · rw [sT_open h' (h T (Nat.lt_succ_self T))]; rfl

theorem sT_seq (hw : w.H.IsTree) (hAs : ∀ t, As t ⊆ Kw w) (h1 : ∀ t, (As t).card ≤ 1) (t : ℕ) :
    Q (MobilityMatters.Assemble.CollaborativeExploration.depth w) (Kw w) (sT w As t) := by
  induction t with
  | zero => exact Q_init
  | succ t ih =>
    by_cases h' : As t = ∅
    · rw [sT_empty h']; exact ih
    · have hc : (As t).card = 1 :=
        le_antisymm (h1 t) (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h'))
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hc
      have hm : i ∈ As t := by rw [hi]; exact Finset.mem_singleton_self i
      rw [sT_succ h']
      have := ih.step (o := oT w As t) (tree_chT hw) (sT_good hAs t) (hAs t hm) (oT_eq t i hm)
      rwa [← hi] at this


/-- **The moves until no node is open**, when one robot is active at a time. -/
theorem moves_le (hw : w.H.IsTree) (hl : Function.Injective w.labels)
    (hAs : ∀ t, As t ⊆ Kw w) (h1 : ∀ t, (As t).card ≤ 1) {T : ℕ}
    (h : ∀ t < T, openS (sT w As t) ≠ ∅) :
    ∑ t ∈ Finset.range T, (As t).card ≤ 2 * w.n +
      4 * (w.team * (MobilityMatters.Assemble.CollaborativeExploration.depth w) ^ 2 *
        (Nat.log2 (max 2 w.team) + 2)) + 1 := by
  have h2 := tm_le (tree_chT hw) (sT_good hAs T).1 (sT_seq hw hAs h1 T)
  have hK : (Kw w).card = w.team := by
    unfold Kw; rw [Finset.card_image_of_injective _ hl]; simp
  rw [sT_tm h, hK] at h2
  have h3 := Nat.mul_le_mul_left
    (w.team * (MobilityMatters.Assemble.CollaborativeExploration.depth w) ^ 2)
    (Nat.add_le_add_right (log2_le_log2 (le_max_right 2 w.team)) 2)
  omega

/-- The register of robot `l` that was last active after the history `h`; `h'` is the history after
that round. -/
noncomputable def reg (w : GraphAgentInstance) (h h' : List Rnd) (l : ℕ) : ℕ :=
  enc (h, see w h l, upL w (rt w) ((stOf (Kw w) h').pos l))

/-- **The rule follows the run**: with the lights of the round `t`, the active robot `l` computes
its register and the port to its next node. -/
theorem rule_spec (hAs : ∀ t, As t ⊆ Kw w) {t : ℕ} {l : ℕ} (hl : l ∈ As t)
    (n : ℕ) (m : Finset (ℕ × ℕ)) (hm : m.image Prod.fst = Kw w)
    (hrec : recover (Kw w) m = hT w As t)
    (hu : upsOf n = upL w (rt w) ((sT w As t).pos l)) :
    let x := nodeOf w (rt w) ((sT w As t).pos l)
    let out := rule (w.G.degree x) (arr w x) l n m
    out.1 = reg w (hT w As t) (hT w As (t + 1)) l ∧
      nodeOf w (rt w) ((sT w As (t + 1)).pos l) = out.2.elim x (nxt w x) := by
  classical
  intro x out
  have hne : As t ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨l, hl⟩
  have hout : out = if openS (sT w As t) = ∅ then
      (enc (hT w As t, see w (hT w As t) l, upL w (rt w) ((sT w As t).pos l)), none)
      else match act (rea (Kw w) (sT w As t) {l}) (see w (hT w As t) l) l with
        | some q => (enc (hT w As t, see w (hT w As t) l,
            arr w x q :: upL w (rt w) ((sT w As t).pos l)), some q)
        | none => (enc (hT w As t, see w (hT w As t) l,
            (upL w (rt w) ((sT w As t).pos l)).tail),
            (upL w (rt w) ((sT w As t).pos l)).head?) := by
    show rule _ _ _ _ _ = _
    unfold rule
    simp only [hm, hrec, hu]
    rfl
  by_cases ho : openS (sT w As t) = ∅
  · rw [hout, ite_eq_left ho, sT_closed ho, hT_closed ho]
    exact ⟨rfl, rfl⟩
  · rw [hout, ite_eq_right ho]
    have hact : act (rea (Kw w) (sT w As t) (As t)) (oT w As t l) l =
        act (rea (Kw w) (sT w As t) {l}) (see w (hT w As t) l) l := by
      rw [show oT w As t l = see w (hT w As t) l from oT_eq t l hl]
      have e1 : (rea (Kw w) (sT w As t) (As t)).anc l = (rea (Kw w) (sT w As t) {l}).anc l := by
        simp [rea, hl]
      have e2 : (rea (Kw w) (sT w As t) (As t)).bf l = (rea (Kw w) (sT w As t) {l}).bf l := by
        simp [rea, hl]
      unfold act
      rw [e1, e2]; rfl
    have hp : (sT w As (t + 1)).pos l = npos ((sT w As t).pos l)
        (act (rea (Kw w) (sT w As t) {l}) (see w (hT w As t) l) l) := by
      rw [sT_open hne ho, mv_pos hl, hact]; rfl
    unfold reg
    rw [show (stOf (Kw w) (hT w As (t + 1))).pos l = _ from hp, hp]
    cases ha : act (rea (Kw w) (sT w As t) {l}) (see w (hT w As t) l) l with
    | some q => exact ⟨rfl, rfl⟩
    | none =>
      have hnd := (sT_good hAs t).1.nd _ ((sT_good hAs t).1.hpos l (hAs t hl))
      cases hpp : (sT w As t).pos l with
      | nil => simp [npos, upL, x, hpp]
      | cons q p =>
        rw [hpp] at hnd
        cases hnd with
        | child hp hq =>
          refine ⟨rfl, ?_⟩
          have := (nxt_arr w _ (mem_chT.1 hq).1).2
          simp only [npos, upL, List.tail_cons, List.head?_cons, Option.elim, x, hpp]
          exact this.symm

theorem sT_pos_inactive {t l : ℕ} (hl : l ∉ As t) :
    (sT w As (t + 1)).pos l = (sT w As t).pos l := by
  by_cases h' : As t = ∅
  · rw [sT_empty h']
  by_cases h : openS (sT w As t) = ∅
  · rw [sT_closed h]
  · rw [sT_open h' h, mv_pos' hl]; rfl

/-- The lists over `S` with at most `n` entries. -/
def lists (S : Finset Rnd) : ℕ → Finset (List Rnd)
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ lists S n).image fun x => x.1 :: x.2)

theorem mem_lists (S : Finset Rnd) (h : List Rnd) :
    ∀ n, h.length ≤ n → (∀ R ∈ h, R ∈ S) → h ∈ lists S n := by
  induction h with
  | nil => intro n _ _; cases n <;> simp [lists]
  | cons R h ih =>
    intro n hn hS
    cases n with
    | zero => simp at hn
    | succ n =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(R, h), ?_, rfl⟩)
      exact Finset.mem_product.2 ⟨hS R List.mem_cons_self,
        ih n (by simpa using hn) fun R' h' => hS R' (List.mem_cons_of_mem _ h')⟩

/-- The histories a run of the instance can have. -/
noncomputable def hists (w : GraphAgentInstance) : Finset (List Rnd) :=
  lists (Kw w ×ˢ (Finset.range w.D).powerset).powerset (len w)

theorem hT_mem (hw : w.H.IsTree) (hAs : ∀ t, As t ⊆ Kw w) (t : ℕ) : hT w As t ∈ hists w := by
  refine mem_lists _ _ _ (by have := hT_len hw hAs t; omega) ?_
  induction t with
  | zero => intro R hR; simp [hT] at hR
  | succ t ih =>
    by_cases h' : As t = ∅
    · rw [hT_empty h']; exact ih
    by_cases h : openS (sT w As t) = ∅
    · rw [hT_closed h]; exact ih
    · rw [hT_open h' h]
      intro R hR
      rcases List.mem_cons.1 hR with rfl | hR
      · rw [Finset.mem_powerset]
        intro x hx
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hx
        refine Finset.mem_product.2 ⟨hAs t hl, Finset.mem_powerset.2 fun q hq => ?_⟩
        exact Finset.mem_range.2 ((mem_chT.1 hq).1.trans_le (w.G.degree_le _))
      · exact ih R hR

end

/-! ## The program in the engine -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.CollaborativeExploration

/-- **The program**: breadth-first depth-next, with the shared map in the lights, is the program of
`rule` ([Cosson2023BFDN] Algorithm 1). -/
noncomputable abbrev bfdn : GraphUniformProgram := bfdnProg rule


section
variable {w : GraphAgentInstance}
  {e : RelaxedExecution (graphAgentSystem w (bfdn.runProgram w.team))
    ((bfdn.runProgram w.team).toAlgorithm w)}


theorem engine_idle (t : ℕ) (i : Fin (bfdn.runProgram w.team).agents)
    (hf : (e.viewAs true).FollowsStep t i) (ha : i ∉ e.sched t) : e.conf (t + 1) i = e.conf t i :=
  RelaxedExecution.inactive_unchanged (e := e.viewAs true) hf ha

/-- The lights of the team in round `t`. -/
noncomputable def lights (e : RelaxedExecution (graphAgentSystem w (bfdn.runProgram w.team))
    ((bfdn.runProgram w.team).toAlgorithm w)) (t : ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun a => rd (lightE e t a)

open Classical in
/-- The labels of the robots active in round `t`. -/
noncomputable def actS (e : RelaxedExecution (graphAgentSystem w (bfdn.runProgram w.team))
    ((bfdn.runProgram w.team).toAlgorithm w)) (h : (bfdn.runProgram w.team).agents = w.team)
    (t : ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i => i ∈ e.sched t).image fun i => w.labels (Fin.cast h i)

theorem actS_sub (h : (bfdn.runProgram w.team).agents = w.team) (t : ℕ) :
    actS e h t ⊆ Kw w := by
  intro l hl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hl
  exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩

theorem mem_actS (hl : Function.Injective w.labels)
    (h : (bfdn.runProgram w.team).agents = w.team) {t : ℕ}
    {i : Fin (bfdn.runProgram w.team).agents} :
    w.labels (Fin.cast h i) ∈ actS e h t ↔ i ∈ e.sched t := by
  classical
  unfold actS
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hij⟩
    have : j = i := Fin.cast_injective h (hl hij)
    rw [← this]; exact (Finset.mem_filter.1 hj).2
  · intro hi; exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩

/-- **The invariant of the engine run**: in round `t` each robot is at the node that `sT` says, its
register holds its ports towards the root, and the lights describe the history `hT`. -/
structure EI (e : RelaxedExecution (graphAgentSystem w (bfdn.runProgram w.team))
    ((bfdn.runProgram w.team).toAlgorithm w)) (h : (bfdn.runProgram w.team).agents = w.team)
    (t : ℕ) : Prop where
  pos : ∀ i, (e.conf t i).1.1 =
    nodeOf w (rt w) ((sT w (actS e h) t).pos (w.labels (Fin.cast h i)))
  lab : ∀ i, (rd (lightE e t i)).1 = w.labels (Fin.cast h i)
  ups : ∀ i, upsOf (rd (lightE e t i)).2 =
    upL w (rt w) ((sT w (actS e h) t).pos (w.labels (Fin.cast h i)))
  old : ∀ i, (rd (lightE e t i)).2 = 0 ∨
    (histOf (rd (lightE e t i)).2).length < (hT w (actS e h) t).length ∨
    (histOf (rd (lightE e t i)).2 = hT w (actS e h) t ∧ openS (sT w (actS e h) t) = ∅)
  hist : recover (Kw w) (lights e t) = hT w (actS e h) t
  regs : ∀ i, (rd (lightE e t i)).2 = 0 ∨ ∃ t1 t2, (rd (lightE e t i)).2 =
    reg w (hT w (actS e h) t1) (hT w (actS e h) t2) (w.labels (Fin.cast h i))

/-- **Every admitted run is the run of the team.** -/
theorem engine_inv (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (bfdn.runProgram w.team).agents = w.team)
    (h0 : e.conf 0 = parts_tree_async_global.initialConf w (bfdn.runProgram w.team) h)
    (hok : parts_tree_async_global.execOk axes_tree_async_global w h e) (t : ℕ) : EI e h t := by
  classical
  have hnf : NoFaults (e.viewAs true) := hok.1
  have hinj : Function.Injective w.labels := hw.2.1
  have hAs : ∀ t, actS e h t ⊆ Kw w := actS_sub h
  induction t with
  | zero =>
    have hr : parts_tree_async_global.initial.ok w.start := hw.2.2.2.2.1
    have hreg : ∀ i, rd (lightE e 0 i) = (w.labels (Fin.cast h i), 0) := by
      intro i
      unfold lightE
      rw [congrFun h0 i]; rfl
    refine ⟨?_, fun i => by rw [hreg], ?_, fun i => Or.inl (by rw [hreg]), ?_,
      fun i => Or.inl (by rw [hreg])⟩
    · intro i
      rw [congrFun h0 i]
      exact hr _ _
    · intro i
      rw [hreg]
      simp [upsOf, dec_zero, sT, hT, stOf, St.init, upL]
    · show _ = []
      unfold recover
      rw [dite_eq_right]
      rintro ⟨x, hx⟩
      unfold top lights at hx
      obtain ⟨hx, h1, -⟩ := Finset.mem_filter.1 hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact h1 (by rw [hreg])
  | succ t ih =>
    have hfst : (lights e t).image Prod.fst = Kw w := by
      ext l
      simp only [lights, Kw, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h a, (ih.lab a).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h.symm a, ih.lab _⟩
    -- an inactive robot
    have idle : ∀ i, i ∉ e.sched t → e.conf (t + 1) i = e.conf t i ∧
        lightE e (t + 1) i = lightE e t i ∧
        (sT w (actS e h) (t + 1)).pos (w.labels (Fin.cast h i)) =
          (sT w (actS e h) t).pos (w.labels (Fin.cast h i)) := by
      intro i hi
      have h1 := engine_idle t i (hnf t i) hi
      exact ⟨h1, by unfold lightE; rw [h1],
        sT_pos_inactive fun h' => hi ((mem_actS hinj h).1 h')⟩
    -- an active robot
    have actv : ∀ i, i ∈ e.sched t → (e.conf (t + 1) i).1.1 =
          nodeOf w (rt w) ((sT w (actS e h) (t + 1)).pos (w.labels (Fin.cast h i))) ∧
        rd (lightE e (t + 1) i) = (w.labels (Fin.cast h i),
          reg w (hT w (actS e h) t) (hT w (actS e h) (t + 1)) (w.labels (Fin.cast h i))) := by
      intro i hi
      obtain ⟨s1, s2, -⟩ := engine_step t i (hnf t i) hi
      have p1 := ih.pos i
      have hout : outV rule w.D (viewE e t i) =
          rule (w.G.degree (nodeOf w (rt w)
              ((sT w (actS e h) t).pos (w.labels (Fin.cast h i)))))
            (arr w (nodeOf w (rt w) ((sT w (actS e h) t).pos (w.labels (Fin.cast h i)))))
            (w.labels (Fin.cast h i)) (rd (lightE e t i)).2 (lights e t) := by
        unfold outV
        rw [lights_viewE, ← p1, ← ih.lab i]
        rfl
      obtain ⟨r1, r2⟩ := rule_spec hAs ((mem_actS hinj h).2 hi) (rd (lightE e t i)).2
        (lights e t) hfst ih.hist (ih.ups i)
      rw [s1, s2, hout, p1, ih.lab i]
      exact ⟨r2.symm, by rw [r1]⟩
    have hreg1 : ∀ a b l, reg w a b l ≠ 0 ∧ histOf (reg w a b l) = a ∧
        lastObs (reg w a b l) = see w a l ∧
        upsOf (reg w a b l) = upL w (rt w) ((stOf (Kw w) b).pos l) := by
      intro a b l
      refine ⟨by simp [reg, enc], ?_, ?_, ?_⟩
      · simp [histOf, reg, dec_enc]
      · simp [lastObs, reg, dec_enc]
      · simp [upsOf, reg, dec_enc]
    have hmono : (hT w (actS e h) t).length ≤ (hT w (actS e h) (t + 1)).length := by
      by_cases h1 : actS e h t = ∅
      · rw [hT_empty h1]
      by_cases h2 : openS (sT w (actS e h) t) = ∅
      · rw [hT_closed h2]
      · rw [hT_open h1 h2, List.length_cons]; exact Nat.le_succ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i ∈ e.sched t
      · exact (actv i hi).1
      · obtain ⟨a, -, c⟩ := idle i hi
        rw [a, c]; exact ih.pos i
    · intro i
      by_cases hi : i ∈ e.sched t
      · rw [(actv i hi).2]
      · rw [(idle i hi).2.1]; exact ih.lab i
    · intro i
      by_cases hi : i ∈ e.sched t
      · rw [(actv i hi).2]; exact (hreg1 _ _ _).2.2.2
      · obtain ⟨-, b, c⟩ := idle i hi
        rw [b, c]; exact ih.ups i
    · intro i
      by_cases hi : i ∈ e.sched t
      · right
        have h1 : actS e h t ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.1 ⟨_, (mem_actS hinj h).2 hi⟩
        rw [(actv i hi).2]
        dsimp only
        rw [(hreg1 _ _ _).2.1]
        by_cases h2 : openS (sT w (actS e h) t) = ∅
        · right; rw [hT_closed h2, sT_closed h2]; exact ⟨rfl, h2⟩
        · left; rw [hT_open h1 h2, List.length_cons]; exact Nat.lt_succ_self _
      · rw [(idle i hi).2.1]
        rcases ih.old i with h1 | h1 | h1
        · exact Or.inl h1
        · exact Or.inr (Or.inl (h1.trans_le hmono))
        · refine Or.inr (Or.inr ?_)
          rw [hT_closed h1.2, sT_closed h1.2]; exact h1
    · by_cases h1 : actS e h t = ∅
      · have : lights e (t + 1) = lights e t := by
          unfold lights
          refine Finset.image_congr fun i _ => ?_
          rw [(idle i fun hi => ?_).2.1]
          have := (mem_actS (e := e) hinj h).2 hi
          rw [h1] at this; simp at this
        rw [this, hT_empty h1]; exact ih.hist
      · -- the registers as a function of the labels
        have hr : ∃ r : ℕ → ℕ, ∀ i, r (w.labels (Fin.cast h i)) = (rd (lightE e (t + 1) i)).2 := by
          have hinj' : Function.Injective fun i => w.labels (Fin.cast h i) :=
            hinj.comp (Fin.cast_injective h)
          exact ⟨Function.extend (fun i => w.labels (Fin.cast h i))
            (fun i => (rd (lightE e (t + 1) i)).2) 0, fun i => hinj'.extend_apply _ _ i⟩
        obtain ⟨r, hr⟩ := hr
        have hlab : ∀ i, (rd (lightE e (t + 1) i)).1 = w.labels (Fin.cast h i) := by
          intro i
          by_cases hi : i ∈ e.sched t
          · rw [(actv i hi).2]
          · rw [(idle i hi).2.1]; exact ih.lab i
        have hli : lights e (t + 1) = (Kw w).image fun l => (l, r l) := by
          ext x
          simp only [lights, Kw, Finset.mem_image, Finset.mem_univ, true_and,
            exists_exists_eq_and]
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨Fin.cast h a, by rw [hr, ← hlab]⟩
          · rintro ⟨a, rfl⟩
            refine ⟨Fin.cast h.symm a, ?_⟩
            have h2 := hr (Fin.cast h.symm a)
            have h3 := hlab (Fin.cast h.symm a)
            exact Prod.ext h3 h2.symm
        rw [hli, hT_active h1]
        refine recover_spec r _ _ (Finset.nonempty_iff_ne_empty.2 h1) (hAs t) ?_ ?_
        · intro l hl
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hl
          rw [hr, (actv i (Finset.mem_filter.1 hi).2).2]
          exact ⟨(hreg1 _ _ _).1, (hreg1 _ _ _).2.1, (hreg1 _ _ _).2.2.1⟩
        · intro l hl hl'
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
          have h2 := hr (Fin.cast h.symm a)
          have h3 : Fin.cast h.symm a ∉ e.sched t := fun h' => hl' ((mem_actS hinj h).2 h')
          rw [(idle _ h3).2.1] at h2
          have h4 := ih.old (Fin.cast h.symm a)
          rw [← h2] at h4
          exact h4
    · intro i
      by_cases hi : i ∈ e.sched t
      · rw [(actv i hi).2]; exact Or.inr ⟨_, _, rfl⟩
      · rw [(idle i hi).2.1]; exact ih.regs i

/-- A run explores by the first round without an open node. -/
theorem explores (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (bfdn.runProgram w.team).agents = w.team)
    (h0 : e.conf 0 = parts_tree_async_global.initialConf w (bfdn.runProgram w.team) h)
    (hok : parts_tree_async_global.execOk axes_tree_async_global w h e) {T : ℕ}
    (hT : openS (sT w (actS e h) T) = ∅) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e) T := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  intro v
  obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
  have hv := (sT_good (actS_sub (e := e) h) T).1.complete hT hp
  obtain ⟨t, ht, l, hl, rfl⟩ := sT_visited (actS_sub (e := e) h) T p hv
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
  exact ⟨t, ht, Fin.cast h.symm a, (engine_inv hw h h0 hok t).pos _⟩

/-- **Every admitted run, with any fair set of active robots in each round, closes all nodes.** -/
theorem exists_done (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (bfdn.runProgram w.team).agents = w.team)
    (htime : parts_tree_async_global.timing.predicate e.sched) :
    ∃ T, openS (sT w (actS e h) T) = ∅ := by
  refine exists_closed hw.2.2.2.2.2.1 (actS_sub h) fun t => ?_
  obtain ⟨t', ht', hi⟩ := htime (Fin.cast h.symm ⟨0, w.hteam⟩) t
  exact ⟨t', ht', Finset.nonempty_iff_ne_empty.1 ⟨_, (mem_actS hw.2.1 h).2 hi⟩⟩

end

/-- **The registers are bounded** on every instance: the history stops when the map is complete. -/
theorem regBounded {w : GraphAgentInstance}
    (hw : parts_tree_async_global.instanceOk axes_tree_async_global w) :
    parts_tree_async_global.RegBoundedOn axes_tree_async_global w (bfdn.runProgram w.team) := by
  refine ⟨((hists w ×ˢ hists w) ×ˢ Kw w).sup fun x => Nat.size (reg w x.1.1 x.1.2 x.2), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, -, h0, hok, -, -, rfl⟩, rfl⟩
  show Nat.size ((rd (lightE e t i)).2) ≤ _
  rcases (engine_inv hw h h0 hok t).regs i with h1 | ⟨t1, t2, h1⟩
  · rw [h1]; simp
  · rw [h1]
    exact Finset.le_sup (f := fun x : (List Rnd × List Rnd) × ℕ =>
        Nat.size (reg w x.1.1 x.1.2 x.2))
      (b := ((hT w (actS e h) t1, hT w (actS e h) t2), w.labels (Fin.cast h i)))
      (Finset.mem_product.2 ⟨Finset.mem_product.2
        ⟨hT_mem hw.2.2.2.2.2.1 (actS_sub h) t1, hT_mem hw.2.2.2.2.2.1 (actS_sub h) t2⟩,
        Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)

/-- **The move bound** ([Cosson2023BFDN] Proposition 6, p. 13), on every sequential fair run. -/
theorem moveBound_bfdn {w : GraphAgentInstance}
    (hw : parts_tree_async_global.instanceOk axes_tree_async_global w)
    (h : (bfdn.runProgram w.team).agents = w.team) :
    moveBound axes_tree_async_global (bfdn.runAlgorithm w.team) w h
      (2 * w.n + 4 * (w.team * (depth w) ^ 2 * (Nat.log2 (max 2 w.team) + 2)) + 4) := by
  classical
  intro e htime hseq h0 hok
  have hex := exists_done (e := e) hw h htime
  refine ⟨Nat.find hex, explores hw h h0 hok (Nat.find_spec hex), ?_⟩
  have hcard : ∀ t, (∑ i : Fin (bfdn.runAlgorithm w.team).program.agents,
      if i ∈ e.sched t then 1 else 0) = (actS e h t).card := by
    intro t
    rw [← Finset.card_filter]
    have hinj : Function.Injective fun i : Fin (bfdn.runProgram w.team).agents =>
      w.labels (Fin.cast h i) := hw.2.1.comp (Fin.cast_injective h)
    exact (Finset.card_image_of_injective _ hinj).symm
  have h1 : ∀ t, (actS e h t).card ≤ 1 := by
    intro t
    rw [Finset.card_le_one]
    intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hb
    rw [hseq t i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2]
  have h2 := moves_le (T := Nat.find hex) hw.2.2.2.2.2.1 hw.2.1 (actS_sub (e := e) h) h1
    fun t ht => Nat.find_min hex ht
  have h3 : moves e (Nat.find hex) = ∑ t ∈ Finset.range (Nat.find hex), (actS e h t).card := by
    unfold moves
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hcard t]
  rw [h3]
  omega

theorem oneInst_ok : parts_tree_async_global.instanceOk axes_tree_async_global oneInst := by
  have hc : (⊥ : SimpleGraph (Fin 1)).Connected :=
    SimpleGraph.connected_iff_exists_forall_reachable _ |>.2
      ⟨0, fun v => by rw [Subsingleton.elim v 0]⟩
  refine ⟨(le_rfl : 1 ≤ 1), fun a b _ => Subsingleton.elim (α := Fin 1) a b,
    fun i => by show 0 < 1 + 0; omega, ⟨le_rfl, le_rfl, fun _ => rfl⟩, fun a b => rfl, ?_,
    fun _ => hc, fun _ _ _ h => h.symm, (by first | exact trivial | exact le_rfl), inferInstanceAs (Countable (Fin 1)), rfl, trivial⟩
  exact ⟨hc, SimpleGraph.isAcyclic_bot⟩

end Async

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Assemble.CollaborativeExploration

/-- **Row `obligation_Cosson2023BFDN_tree_async_global_0`** ([Cosson2023BFDN] Proposition 6, p. 13):
a team of `k` robots explores every tree with `n` nodes and depth `D` in
`2 n + O(k D² (log k + 2))` moves granted by the adversary, on every sequential fair schedule. -/
theorem obligation_Cosson2023BFDN_tree_async_global_0_at_model :
    Claims.collaborative_exploration.obligation_Cosson2023BFDN_tree_async_global_0_at_model := by
  let ua : parts_tree_async_global.UniformAlgo := ⟨Async.bfdn, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨Async.oneInst, (composeU_admits _ _ _ _ ua _).2 Async.oneInst_ok⟩, 4, ?_⟩
  intro w hadm
  have hw : parts_tree_async_global.instanceOk axes_tree_async_global w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (Async.bfdn.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  refine ⟨⟨hag, ⟨fun h => absurd h (by decide), Async.regBounded hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h e htime h0 hok => ?_⟩, Async.moveBound_bfdn hw hag⟩
  obtain ⟨T, hT⟩ := Async.exists_done (e := e) hw h htime
  exact ⟨T, Async.explores hw h h0 hok hT⟩

end MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn
