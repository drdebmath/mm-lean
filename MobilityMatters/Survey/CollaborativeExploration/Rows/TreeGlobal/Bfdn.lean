module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PortTree
public import MobilityMatters.Survey.CollaborativeExploration.Shared.OneinstOk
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
# Breadth-first depth-next explores a tree with a team ([Cosson2023BFDN] Theorem 1)

Row `obligation_Cosson2023BFDN_tree_global_1` of the variant `tree_global` of the family
`collaborative-exploration` (hub task 6289), over the global view (hub task 362): a team of `k`
robots explores every tree with `n` nodes, depth `D` and maximum degree `Δ` in
`2 ⌈n / k⌉ + O(D² (min (log Δ) (log k) + 2))` rounds, with the factor `2` of the source.

**The algorithm** is BFDN ([Cosson2023BFDN] Algorithm 1, p. 6). A robot at the root is anchored at
an open node of least depth and, among these, of least load (`one`, `rea`); it goes to its anchor
(`transit`), and then takes a dangling port that no other robot of its node selects, or goes up
(`act`).

**The shared map in the lights.** A node is named by its port path from the root. The register of a
robot holds the child ports every robot saw in every past round, and its own ports towards the
root. From the lights of the team each robot recomputes the same state (`stOf`, `rule_spec`). The
lights are one round late: the ports of a node first reached in the last round are not yet known to
the other robots. Such a node counts as open (`openS`), and the ports a robot needs for its
own depth-next move it sees itself. Nothing is lost against the source, and no round is spent on
communication. The history stops when no node is open, so the registers are bounded
(`regBounded`).

**The time.** The account `W.acc` of the robot-rounds gives
`k t + 2 ≤ idle + 2 |visited| + 2 ∑ d · (assignments at depth d)`, and `idle ≤ k` (Claims 1-3 of the
source, p. 7). The assignments at one depth `d ≥ 1` are at most `k (min (log₂ Δ) (log₂ k) + 5)`
(`cnt_le`, Lemma 2 of the source). The urn game of Section 3 of the source is counted directly
instead of by its recursion (1): loads of the open nodes of depth `d` differ by at most one, so the
node closed when `u` nodes are open holds at most `min (k / u + 1) Δ` robots (`close_sum`); once each
open node holds `Δ` robots, every robot is anchored at that depth at most once more (`PB.fifo`,
`Ph.mv`).

| source | Lean name | status |
|---|---|---|
| [Cosson2023BFDN] Theorem 1, p. 4 (row `tree_global_1`) | `obligation_Cosson2023BFDN_tree_global_1_at_model` | PROVED |
| [Cosson2023BFDN] Lemma 2, p. 7, with the constant 5 in place of 2 and `log₂` | `cnt_le` | PROVED |
| [Cosson2023BFDN] Claims 1-3, p. 7 | `W.idl`, `act_inj`, `W.acc` (kept by `W.asg`, `W.mv`) | PROVED |
| every admitted run is the run of BFDN | `engine_inv` | PROVED |
| [Cosson2023BFDN] the return of the robots to the root, p. 5 | none | NOT STATED: the row measures the first round by which every node is visited |

Readings: the time is the first round by which every node has been visited (`TeamExploresBy`); the
source also counts the return to the root, a later event. `n / k` is rounded up and the
logarithms are `Nat.log2`, as in the row. The program does not use the labels of the nodes.

The state of the algorithm (`St`, `openS`, `asg`, `transit`), the program over any rule (`bfdnProg`,
of which `bfdn` is the instance at `rule`) and the reading of the global view (`engine_step`,
`lights_viewE`) are in `Lemmas/BfdnState.lean`, shared with `Rows/TreeAsyncGlobal/Bfdn.lean`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn

export MobilityMatters.Survey.CollaborativeExploration.PortTree (Nd nxt arr nodeOf upL chOf chT nxt_eq arr_eq nxt_adj nxt_inj nxt_arr mem_chT closer_unique dist_nodeOf_aux dist_nodeOf nodeOf_inj nodeOf_surj Rnd Pay exists_enc enc dec dec_enc dec_zero lastObs histOf upsOf obsOf image_fst_pair obsOf_pair rd toAct onePort oneInst rt Kw Kw_nonempty suffix_strict suffix_tail suffix_unique rev_rev adj_nbr dist_eq_zero_iff adj_dist exists_upPort upPort_unique tree_not_mem_support tree_parent_unique tree_adj_dist tree_last_step)

/-! ## The port tree and the state of the team -/



open Classical in
/-- **`Reanchor`** ([Cosson2023BFDN] Algorithm 1) for robot `i`. -/
noncomputable def one (K : Finset ℕ) (s : St) (i : ℕ) : St :=
  if h : (openS s).Nonempty then asg s i (exists_anchor (openS s) (load K s) h).choose else s

/-- `Reanchor` for all robots at the root, one after the other. -/
noncomputable def rea (K : Finset ℕ) (s : St) : St :=
  (K.filter fun i => s.pos i = []).toList.foldl (one K) s


/-- The dangling ports among the child ports `c` of `u`. -/
noncomputable def dang (s : St) (u : List ℕ) (c : Finset ℕ) : Finset ℕ :=
  c.filter fun q => q :: u ∉ s.vis

open Classical in
/-- The rank of robot `i` among the robots of its node that make a depth-next move. -/
noncomputable def rk (K : Finset ℕ) (s : St) (i : ℕ) : ℕ :=
  (K.filter fun j => j < i ∧ ¬ transit s j ∧ s.pos j = s.pos i).card

open Classical in
/-- **The move of robot `i`**, which sees the child ports `c` of its node: a breadth-first move
towards the anchor, or a depth-next move: the robot of rank `r` takes the `r`-th dangling port, and
goes up (`none`) when there is none. -/
noncomputable def act (K : Finset ℕ) (s : St) (c : Finset ℕ) (i : ℕ) : Option ℕ :=
  if h : transit s i then some h.2.choose else (dang s (s.pos i) c).toList[rk K s i]?


open Classical in
/-- **All robots move**; `o i` is the set of the child ports robot `i` sees. -/
noncomputable def mv (K : Finset ℕ) (s : St) (o : ℕ → Finset ℕ) : St where
  vis := s.vis ∪ K.image fun i => npos (s.pos i) (act K s (o i) i)
  kn := s.kn ∪ K.image s.pos
  cs := fun p => if h : ∃ i ∈ K, s.pos i = p then o h.choose else s.cs p
  pos := fun i => npos (s.pos i) (act K s (o i) i)
  anc := s.anc
  bf := fun i => transit s i
  cnt := s.cnt
  idle := s.idle + (K.filter fun i => act K s (o i) i = none ∧ s.pos i = []).card
  tm := s.tm + 1

/-! ## Lists -/

/-! The suffix lemmas are in `Lemmas/PortTree.lean`. -/

/-! ## The invariant -/

/-- The bounds of the port tree: `n` nodes, depth `D`, at most `M` child ports. -/
structure Tree (ch : List ℕ → Finset ℕ) (n D M : ℕ) : Prop where
  card : ∀ F : Finset (List ℕ), (∀ p ∈ F, Nd ch p) → F.card ≤ n
  depth : ∀ p, Nd ch p → p.length ≤ D
  deg : ∀ p, Nd ch p → (ch p).card ≤ M
  pos : 1 ≤ M


open Classical in
/-- **The invariant of the run**, apart from the count of the anchor assignments. -/
structure W (ch : List ℕ → Finset ℕ) (D : ℕ) (K : Finset ℕ) (s : St) : Prop where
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
  /-- each robot that left breadth-first mode at an open anchor explored a child of it -/
  J : ∀ p ∈ openS s, p ≠ [] → (K.filter fun i => ¬ s.bf i ∧ s.anc i = p).card ≤
    ((ch p).filter fun q => q :: p ∈ s.vis).card
  /-- the account of the robot-rounds -/
  acc : K.card * s.tm + ∑ i ∈ K, (s.pos i).length + 2 * ∑ i ∈ K, rem s i + 2 =
    s.idle + 2 * s.vis.card + 2 * ∑ d ∈ Finset.range (D + 1), d * s.cnt d
  idl0 : [] ∈ openS s → s.idle = 0
  idl : s.idle ≤ K.card

section
variable {ch : List ℕ → Finset ℕ} {D : ℕ} {K : Finset ℕ} {s : St}


/-- In a state satisfying the invariant `W ch D K s`, visitedness is closed under suffixes: if `r ∈ s.vis` and `p <:+ r`, then `p ∈ s.vis`. -/
theorem W.suffix (w : W ch D K s) {p r : List ℕ} (hr : r ∈ s.vis) (h : p <:+ r) : p ∈ s.vis := by
  induction r with
  | nil => simpa [List.suffix_nil.1 h] using hr
  | cons x r ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact hr
    · exact ih (w.knvis (w.par x r hr)) h

/-- **When no node is open, every node has been visited.** -/
theorem W.complete (w : W ch D K s) (h : openS s = ∅) {p : List ℕ} (hp : Nd ch p) :
    p ∈ s.vis := by
  induction hp with
  | root => exact w.root
  | @child q p _ hq ih =>
    by_contra hc
    have : p ∈ openS s := (mem_openS w.hcs).2 ⟨ih, Or.inr ⟨q, hq, hc⟩⟩
    rw [h] at this
    simp at this

/-- A robot that does not make a breadth-first move and is in breadth-first mode is at its
anchor. -/
theorem W.at_anchor (w : W ch D K s) {i : ℕ} (hi : i ∈ K) (hb : s.bf i) (ht : ¬ transit s i) :
    s.pos i = s.anc i := by
  by_contra hne
  exact ht ⟨hb, suffix_strict (w.bfs i hi hb) hne⟩

/-- The initial state `St.init` satisfies the invariant `W ch D K St.init`, provided the team `K` is nonempty (`hK : K.Nonempty`). -/
theorem W_init (hK : K.Nonempty) : W ch D K St.init := by
  classical
  refine ⟨by simp [St.init], ?_, by simp [St.init], by simp [St.init], by simp [St.init],
    by simp [St.init], by simp [St.init], by simp [St.init], by simp [St.init], ?_, ?_, ?_,
    by simp [St.init], by simp [St.init]⟩
  · intro p hp
    simp only [St.init, Finset.mem_singleton] at hp
    subst hp; exact .root
  · intro p hp
    obtain ⟨i, hi⟩ := hK
    have : p = [] := by
      have := (Finset.mem_filter.1 hp).1
      simpa [St.init] using this
    exact ⟨i, hi, by simp [this]⟩
  · intro p hp hne
    exact absurd (by simpa [St.init] using (Finset.mem_filter.1 hp).1) hne
  · simp [St.init, rem]
/-! ## The anchor assignment keeps the invariant -/

/-- Giving robot `i` the anchor `v` (`asg s i v`) does not change the set of open nodes: `openS (asg s i v) = openS s`. -/
theorem openS_asg (i : ℕ) (v : List ℕ) : openS (asg s i v) = openS s := rfl

/-- If `openS s` is nonempty, then `one K s i` assigns robot `i` some open node `v` of least length among the open nodes, and of least `load K s` among those of that length, and the resulting state is `asg s i v`. -/
theorem one_eq (h : (openS s).Nonempty) (i : ℕ) :
    ∃ v ∈ openS s, (∀ u ∈ openS s, v.length ≤ u.length) ∧
      (∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u) ∧ one K s i = asg s i v := by
  refine ⟨(exists_anchor (openS s) (load K s) h).choose, ?_, ?_, ?_, ?_⟩
  · exact (exists_anchor (openS s) (load K s) h).choose_spec.1
  · exact (exists_anchor (openS s) (load K s) h).choose_spec.2.1
  · exact (exists_anchor (openS s) (load K s) h).choose_spec.2.2
  · unfold one; rw [dite_eq_left h]


/-- The invariant is preserved by an anchor assignment: if `W ch D K s` holds, every port-tree node has length at most `D` (`hD`), robot `i` is in the team (`hi : i ∈ K`), is at the root (`s.pos i = []`), is not in breadth-first mode (`¬ s.bf i`), and `v` is open (`hv : v ∈ openS s`), then `W ch D K (asg s i v)` holds. -/
theorem W.asg (w : W ch D K s) (hD : ∀ p, Nd ch p → p.length ≤ D) {i : ℕ} (hi : i ∈ K)
    (hp : s.pos i = []) (hb : ¬ s.bf i) {v : List ℕ} (hv : v ∈ openS s) :
    W ch D K (asg s i v) := by
  classical
  have hvv : v ∈ s.vis := ((mem_openS w.hcs).1 hv).1
  refine ⟨w.root, w.nd, w.knvis, w.hcs, w.par, w.hpos, ?_, ?_, ?_, w.occ, ?_, ?_, w.idl0, w.idl⟩
  · intro j hj
    by_cases h : j = i
    · subst h; simpa [Bfdn.asg] using hvv
    · simpa [Bfdn.asg, h] using w.hanc j hj
  · intro j hj hbj
    by_cases h : j = i
    · subst h; show s.pos j <:+ _; rw [hp]; exact List.nil_suffix
    · simp only [Bfdn.asg, Function.update_of_ne h] at hbj ⊢
      exact w.bfs j hj hbj
  · intro j hj hbj ho
    by_cases h : j = i
    · subst h; simp [Bfdn.asg] at hbj
    · simp only [Bfdn.asg, Function.update_of_ne h] at hbj ⊢
      refine w.nbf j hj hbj ?_
      have : (Bfdn.asg s i v).anc j = s.anc j := by simp [Bfdn.asg, h]
      rw [this] at ho
      exact ho
  · intro p hpo hne
    refine (Finset.card_le_card ?_).trans (w.J p hpo hne)
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    by_cases h : j = i
    · subst h; simp [Bfdn.asg] at hj
    · simpa [Bfdn.asg, h] using hj
  · have h1 : ∑ j ∈ K, rem (Bfdn.asg s i v) j = ∑ j ∈ K, rem s j + v.length := by
      rw [← Finset.add_sum_erase K _ hi, ← Finset.add_sum_erase K (rem s) hi, rem_asg_self v hp,
        Finset.sum_congr rfl fun j hj => rem_asg_ne v (Finset.ne_of_mem_erase hj)]
      have : rem s i = 0 := by simp [rem, hb]
      omega
    have hd : v.length ∈ Finset.range (D + 1) := by
      have := hD v (w.nd v hvv)
      simp; omega
    have h2 : ∑ d ∈ Finset.range (D + 1), d * (Bfdn.asg s i v).cnt d =
        ∑ d ∈ Finset.range (D + 1), d * s.cnt d + v.length := by
      rw [← Finset.add_sum_erase _ _ hd, ← Finset.add_sum_erase _ (fun d => d * s.cnt d) hd,
        Finset.sum_congr rfl fun d hd' => ?_]
      · simp only [Bfdn.asg, Function.update_self]; ring
      · simp [Bfdn.asg, Finset.ne_of_mem_erase hd']
    have h3 := w.acc
    rw [h1, h2]
    change K.card * s.tm + ∑ j ∈ K, (s.pos j).length + _ + 2 = s.idle + 2 * s.vis.card + _
    omega

/-! ## One round of moves keeps the invariant -/

variable {o : ℕ → Finset ℕ}

/-- If robot `i` is making a breadth-first move (`transit s i`), then its move `act K s c i` is `some q` for some port `q`, and stepping to `q :: s.pos i` stays on the way to its anchor: `q :: s.pos i` is a suffix of `s.anc i`. -/
theorem act_transit {i : ℕ} {c : Finset ℕ} (h : transit s i) :
    ∃ q, act K s c i = some q ∧ (q :: s.pos i) <:+ s.anc i :=
  ⟨h.2.choose, by unfold act; rw [dite_eq_left h], h.2.choose_spec⟩

/-- If `h : ¬ transit s i`, robot `i` does not make a breadth-first move, so `act K s c i` takes the depth-next branch: it is the entry at index `rk K s i` in the list of the dangling ports `dang s (s.pos i) c`, or `none` when that index is out of range. -/
theorem act_dn {i : ℕ} {c : Finset ℕ} (h : ¬ transit s i) :
    act K s c i = (dang s (s.pos i) c).toList[rk K s i]? := by
  unfold act; rw [dite_eq_right h]

/-- If `h : ¬ transit s i` and `ha : act K s c i = some q`, then `q` was selected from the dangling ports of `s.pos i` among the child ports `c`. Hence `q ∈ c` and the child `q :: s.pos i` is not in `s.vis`. -/
theorem act_some {i q : ℕ} {c : Finset ℕ} (h : ¬ transit s i) (ha : act K s c i = some q) :
    q ∈ c ∧ q :: s.pos i ∉ s.vis := by
  rw [act_dn h] at ha
  have := List.mem_of_getElem? ha
  rw [Finset.mem_toList] at this
  exact Finset.mem_filter.1 this

/-- If `hi : i ∈ K`, `hti : ¬ transit s i`, `hp : s.pos i = s.pos j` and `h : i < j`, then `rk K s i < rk K s j`. The rank `rk K s i` counts the robots of the same node that make a depth-next move and have a smaller index; robot `i` itself is counted for `j` but not for `i`. -/
theorem rk_lt {i j : ℕ} (hi : i ∈ K) (hti : ¬ transit s i) (hp : s.pos i = s.pos j) (h : i < j) :
    rk K s i < rk K s j := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [hi, h, hti, hp]
    · simp
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2.1.trans h, ha.2.2.1, ha.2.2.2.trans hp⟩

/-- If both `i` and `j` are in `K`, neither makes a breadth-first move, both are at the same node (`hp : s.pos i = s.pos j`), and their ranks agree (`h : rk K s i = rk K s j`), then `i = j`. This follows from `rk_lt` applied in whichever order the indices are compared. -/
theorem rk_inj {i j : ℕ} (hi : i ∈ K) (hj : j ∈ K) (hti : ¬ transit s i) (htj : ¬ transit s j)
    (hp : s.pos i = s.pos j) (h : rk K s i = rk K s j) : i = j := by
  rcases lt_trichotomy i j with hl | hl | hl
  · have := rk_lt hi hti hp hl; omega
  · exact hl
  · have := rk_lt hj htj hp.symm hl; omega

/-- Two robots of one node do not select the same dangling port. -/
theorem act_inj {i j q : ℕ} {c : Finset ℕ} (hi : i ∈ K) (hj : j ∈ K) (hti : ¬ transit s i)
    (htj : ¬ transit s j) (hp : s.pos i = s.pos j) (h1 : act K s c i = some q)
    (h2 : act K s c j = some q) : i = j := by
  rw [act_dn hti] at h1
  rw [act_dn htj, ← hp] at h2
  obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.1 h2
  exact rk_inj hi hj hti htj hp
    ((List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).1 (e1.trans e2.symm))

/-- **A robot goes up only when every dangling port of its node is selected.** -/
theorem act_none {i q : ℕ} {c : Finset ℕ} (hti : ¬ transit s i)
    (h : act K s c i = none) (hq : q ∈ c) (hv : q :: s.pos i ∉ s.vis) :
    ∃ j ∈ K, ¬ transit s j ∧ s.pos j = s.pos i ∧ act K s c j = some q := by
  classical
  rw [act_dn hti, List.getElem?_eq_none_iff] at h
  have hmem : q ∈ (dang s (s.pos i) c).toList := by
    rw [Finset.mem_toList]; exact Finset.mem_filter.2 ⟨hq, hv⟩
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem hmem
  set A := K.filter fun j => j < i ∧ ¬ transit s j ∧ s.pos j = s.pos i with hA
  have himg : A.image (rk K s) = Finset.range (rk K s i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hj1, hj2, hj3, hj4⟩ := Finset.mem_filter.1 hj
      exact Finset.mem_range.2 (rk_lt hj1 hj3 hj4 hj2)
    · rw [Finset.card_range, Finset.card_image_of_injOn]
      · exact le_of_eq rfl
      · intro a ha b hb hab
        obtain ⟨ha1, ha2, ha3, ha4⟩ := Finset.mem_filter.1 ha
        obtain ⟨hb1, hb2, hb3, hb4⟩ := Finset.mem_filter.1 hb
        exact rk_inj ha1 hb1 ha3 hb3 (ha4.trans hb4.symm) hab
  have : n ∈ A.image (rk K s) := by rw [himg]; exact Finset.mem_range.2 (by omega)
  obtain ⟨j, hj, hjn⟩ := Finset.mem_image.1 this
  obtain ⟨hj1, hj2, hj3, hj4⟩ := Finset.mem_filter.1 hj
  refine ⟨j, hj1, hj3, hj4, ?_⟩
  rw [act_dn hj3, hj4, hjn, List.getElem?_eq_some_iff]
  exact ⟨hn, e⟩

/-- A node `p` is known in `mv K s o` exactly when it was already known in `s` (`p ∈ s.kn`) or some robot `i ∈ K` was at `p` before the move (`s.pos i = p`). The state `mv` adds precisely the pre-move positions of the robots in `K` to `s.kn`. -/
theorem mv_kn {p : List ℕ} : p ∈ (mv K s o).kn ↔ p ∈ s.kn ∨ ∃ i ∈ K, s.pos i = p := by
  simp [mv]

/-- A node `p` is visited in `mv K s o` exactly when it was already visited in `s` (`p ∈ s.vis`) or some robot `i ∈ K` moves to it, i.e. `npos (s.pos i) (act K s (o i) i) = p`, where `o i` is the set of child ports robot `i` sees. -/
theorem mv_vis {p : List ℕ} : p ∈ (mv K s o).vis ↔
    p ∈ s.vis ∨ ∃ i ∈ K, npos (s.pos i) (act K s (o i) i) = p := by
  simp [mv]

/-- Under the invariant `w : W ch D K s` and `ho : ∀ i ∈ K, o i = ch (s.pos i)` (every robot in `K` sees the true child ports of its node), the child-port table of `mv K s o` is correct at every node known after the move: for all `p ∈ (mv K s o).kn`, `(mv K s o).cs p = ch p`. -/
theorem mv_cs (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) :
    ∀ p ∈ (mv K s o).kn, (mv K s o).cs p = ch p := by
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
theorem npos_cases (w : W ch D K s) {i : ℕ} (hi : i ∈ K) :
    npos (s.pos i) (act K s (o i) i) ∈ s.vis ∨
      ∃ q, ¬ transit s i ∧ act K s (o i) i = some q := by
  by_cases ht : transit s i
  · obtain ⟨q, h1, h2⟩ := act_transit (K := K) (c := o i) ht
    rw [h1]
    exact Or.inl (w.suffix (w.hanc i hi) h2)
  · cases h : act K s (o i) i with
    | some q => exact Or.inr ⟨q, ht, rfl⟩
    | none => exact Or.inl (w.suffix (w.hpos i hi) (List.tail_suffix _))

/-- If `w : W ch D K s`, `h : p ∈ (mv K s o).vis` and `hn : p ∉ s.vis`, then `p` is a new node: some robot `i ∈ K` makes a depth-next move (`¬ transit s i`) with `act K s (o i) i = some q` and enters the child `p = q :: s.pos i`. -/
theorem new_node (w : W ch D K s) {p : List ℕ} (h : p ∈ (mv K s o).vis) (hn : p ∉ s.vis) :
    ∃ i ∈ K, ∃ q, ¬ transit s i ∧ act K s (o i) i = some q ∧ p = q :: s.pos i := by
  rcases mv_vis.1 h with h | ⟨i, hi, rfl⟩
  · exact absurd h hn
  · rcases npos_cases (o := o) w hi with h | ⟨q, ht, h⟩
    · exact absurd h hn
    · exact ⟨i, hi, q, ht, h, by rw [h]; rfl⟩

/-- If `w : W ch D K s`, `ho : ∀ i ∈ K, o i = ch (s.pos i)`, `h : p ∈ openS (mv K s o)` and `hv : p ∈ s.vis`, then `p` was already open before the move: `p ∈ openS s`. Openness of a previously visited node is preserved backwards. -/
theorem open_old (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) {p : List ℕ}
    (h : p ∈ openS (mv K s o)) (hv : p ∈ s.vis) : p ∈ openS s := by
  obtain ⟨-, h⟩ := (mem_openS (mv_cs w ho)).1 h
  refine (mem_openS w.hcs).2 ⟨hv, ?_⟩
  rcases h with h | ⟨q, hq, h⟩
  · exact Or.inl fun hk => h (mv_kn.2 (Or.inl hk))
  · exact Or.inr ⟨q, hq, fun hk => h (mv_vis.2 (Or.inl hk))⟩

/-- If `w : W ch D K s`, `ho : ∀ i ∈ K, o i = ch (s.pos i)`, `h : p ∈ openS (mv K s o)` and `hv : p ∉ s.vis`, then `p` is a newly visited child: some robot `i ∈ K` makes a depth-next move (`¬ transit s i`) with `act K s (o i) i = some q`, enters `p = q :: s.pos i`, and its starting node was open before the move, `s.pos i ∈ openS s`. -/
theorem open_new (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) {p : List ℕ}
    (h : p ∈ openS (mv K s o)) (hv : p ∉ s.vis) :
    ∃ i ∈ K, ∃ q, ¬ transit s i ∧ act K s (o i) i = some q ∧ p = q :: s.pos i ∧
      s.pos i ∈ openS s := by
  obtain ⟨h, -⟩ := (mem_openS (mv_cs w ho)).1 h
  obtain ⟨i, hi, q, ht, ha, rfl⟩ := new_node w h hv
  have := act_some ht ha
  rw [ho i hi] at this
  exact ⟨i, hi, q, ht, ha, rfl, (mem_openS w.hcs).2 ⟨w.hpos i hi, Or.inr ⟨q, this.1, this.2⟩⟩⟩

/-- **A node that a robot leaves upwards is closed.** -/
theorem closed_of_none (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) {i : ℕ} (hi : i ∈ K)
    (ht : ¬ transit s i) (ha : act K s (o i) i = none) : s.pos i ∉ openS (mv K s o) := by
  intro h
  obtain ⟨-, h⟩ := (mem_openS (mv_cs w ho)).1 h
  rcases h with h | ⟨q, hq, h⟩
  · exact h (mv_kn.2 (Or.inr ⟨i, hi, rfl⟩))
  · have hv : q :: s.pos i ∉ s.vis := fun hk => h (mv_vis.2 (Or.inl hk))
    obtain ⟨j, hj, -, hjp, hja⟩ := act_none ht ha (by rw [ho i hi]; exact hq) hv
    refine h (mv_vis.2 (Or.inr ⟨j, hj, ?_⟩))
    rw [ho j hj, hjp, ← ho i hi, hja]; rfl

/-- A robot does not leave the subtree of a node that stays open. -/
theorem stay_below (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) {i : ℕ} (hi : i ∈ K)
    {p : List ℕ} (hp : p ∈ openS (mv K s o)) (h : p <:+ s.pos i) :
    p <:+ npos (s.pos i) (act K s (o i) i) := by
  cases ha : act K s (o i) i with
  | some q => exact h.trans (List.suffix_cons _ _)
  | none =>
    have ht : ¬ transit s i := fun ht => by
      obtain ⟨q, h1, -⟩ := act_transit (K := K) (c := o i) ht
      rw [ha] at h1; cases h1
    refine suffix_tail h ?_
    rintro rfl
    exact closed_of_none w ho hi ht ha hp

open Classical in
/-- The robots that explore a new node in the round. -/
noncomputable def news (K : Finset ℕ) (s : St) (o : ℕ → Finset ℕ) : Finset ℕ :=
  K.filter fun i => ¬ transit s i ∧ act K s (o i) i ≠ none

/-- Under the invariant `w : W ch D K s` and `ho : ∀ i ∈ K, o i = ch (s.pos i)`, the move adds exactly one visited node per robot in `news K s o`: `(mv K s o).vis.card = s.vis.card + (news K s o).card`. Each such robot makes a depth-next move to a child not previously visited, and distinct robots enter distinct new nodes. -/
theorem card_vis_mv (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i)) :
    (mv K s o).vis.card = s.vis.card + (news K s o).card := by
  classical
  have hsplit : (mv K s o).vis =
      s.vis ∪ (news K s o).image fun i => npos (s.pos i) (act K s (o i) i) := by
    ext p
    rw [mv_vis, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · rcases npos_cases (o := o) w hi with h | ⟨q, ht, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, Finset.mem_filter.2 ⟨hi, ht, by simp [h]⟩, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, (Finset.mem_filter.1 hi).1, rfl⟩
  have key : ∀ i ∈ news K s o, ∃ q, i ∈ K ∧ ¬ transit s i ∧ act K s (o i) i = some q ∧
      q :: s.pos i ∉ s.vis := by
    intro i hi
    obtain ⟨hi, ht, ha⟩ := Finset.mem_filter.1 hi
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 ha
    exact ⟨q, hi, ht, hq, (act_some ht hq).2⟩
  rw [hsplit, Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro i hi j hj hij
    obtain ⟨q, hi, ht, ha, -⟩ := key i hi
    obtain ⟨r, hj, ht', ha', -⟩ := key j hj
    simp only [ha, ha', npos, List.cons.injEq] at hij
    obtain ⟨rfl, hp⟩ := hij
    rw [ho i hi] at ha
    rw [ho j hj, ← hp] at ha'
    exact act_inj hi hj ht ht' hp ha ha'
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp'
    obtain ⟨q, -, -, ha, hv⟩ := key i hi
    rw [ha] at hp
    exact hv hp

open Classical in
/-- For robot `i ∈ K` in a state satisfying the invariant `w : W ch D K s`, the account of the move is exact: `1 + (npos (s.pos i) (act K s (o i) i)).length + 2 * rem (mv K s o) i` equals `(s.pos i).length + 2 * rem s i` plus `1` when the robot goes up from the root (`act K s (o i) i = none` and `s.pos i = []`) plus `2` when it makes a depth-next move (`¬ transit s i` and `act K s (o i) i ≠ none`). Here `rem` counts the breadth-first moves still to make. -/
theorem rem_mv (i : ℕ) (w : W ch D K s) (hi : i ∈ K) :
    1 + (npos (s.pos i) (act K s (o i) i)).length + 2 * rem (mv K s o) i =
      (s.pos i).length + 2 * rem s i +
        (if act K s (o i) i = none ∧ s.pos i = [] then 1 else 0) +
        2 * (if ¬ transit s i ∧ act K s (o i) i ≠ none then 1 else 0) := by
  classical
  by_cases ht : transit s i
  · obtain ⟨q, h1, h2⟩ := act_transit (K := K) (c := o i) ht
    have hl := h2.length_le
    have e1 : rem (mv K s o) i = (s.anc i).length - ((s.pos i).length + 1) := by
      unfold rem
      rw [ite_eq_left (show (mv K s o).bf i from ht)]
      show (s.anc i).length - (npos (s.pos i) (act K s (o i) i)).length = _
      rw [h1]; rfl
    have e2 : rem s i = (s.anc i).length - (s.pos i).length := by
      unfold rem; rw [ite_eq_left ht.1]
    rw [e1, e2, h1]
    simp only [npos, List.length_cons] at hl ⊢
    simp [ht]
    omega
  · have e1 : rem (mv K s o) i = 0 := by
      unfold rem; rw [ite_eq_right (show ¬ (mv K s o).bf i from ht)]
    have e2 : rem s i = 0 := by
      unfold rem
      split_ifs with hb
      · rw [w.at_anchor hi hb ht]; simp
      · rfl
    rw [e1, e2]
    cases ha : act K s (o i) i with
    | some q => simp [npos, ht]; omega
    | none =>
      cases hp : s.pos i with
      | nil => simp [npos]
      | cons x l => simp [npos]; omega

/-- The invariant `W` is preserved by one move of all the robots (`mv K s o`).
`w` says `s` satisfies `W`; `ho` says every robot `i ∈ K` sees the true child
ports `ch (s.pos i)` of its current node `s.pos i`; `hr` says every robot at
the root `[]` is in breadth-first mode (`s.bf i`) with an open anchor
(`s.anc i ∈ openS s`). -/
theorem W.mv (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i))
    (hr : ∀ i ∈ K, s.pos i = [] → s.bf i ∧ s.anc i ∈ openS s) : W ch D K (mv K s o) := by
  classical
  have hidle : ∀ i ∈ K, act K s (o i) i = none → s.pos i = [] →
      [] ∈ openS s ∧ [] ∉ openS (Bfdn.mv K s o) := by
    intro i hi ha hp
    have ht : ¬ transit s i := fun ht => by
      obtain ⟨q, h1, -⟩ := act_transit (K := K) (c := o i) ht
      rw [ha] at h1; cases h1
    obtain ⟨hb, hanc⟩ := hr i hi hp
    have h1 := w.at_anchor hi hb ht
    have h2 := closed_of_none w ho hi ht ha
    rw [hp] at h1 h2
    rw [← h1] at hanc
    exact ⟨hanc, h2⟩
  have hpar : ∀ q p, q :: p ∈ (Bfdn.mv K s o).vis → p ∈ (Bfdn.mv K s o).kn := by
    intro q p h
    by_cases hv : q :: p ∈ s.vis
    · exact mv_kn.2 (Or.inl (w.par q p hv))
    · obtain ⟨i, hi, q', -, -, h⟩ := new_node w h hv
      simp only [List.cons.injEq] at h
      exact mv_kn.2 (Or.inr ⟨i, hi, h.2.symm⟩)
  refine ⟨mv_vis.2 (Or.inl w.root), ?_, ?_, mv_cs w ho, hpar, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hv : p ∈ s.vis
    · exact w.nd p hv
    · obtain ⟨i, hi, q, ht, ha, rfl⟩ := new_node w hp hv
      refine .child (w.nd _ (w.hpos i hi)) ?_
      rw [← ho i hi]; exact (act_some ht ha).1
  · intro p hp
    rcases mv_kn.1 hp with h | ⟨i, hi, rfl⟩
    · exact mv_vis.2 (Or.inl (w.knvis h))
    · exact mv_vis.2 (Or.inl (w.hpos i hi))
  · exact fun i hi => mv_vis.2 (Or.inr ⟨i, hi, rfl⟩)
  · exact fun i hi => mv_vis.2 (Or.inl (w.hanc i hi))
  · intro i hi ht
    obtain ⟨q, h1, h2⟩ := act_transit (K := K) (c := o i) ht
    show npos (s.pos i) (act K s (o i) i) <:+ _
    rw [h1]; exact h2
  · intro i hi ht hop
    have ht : ¬ transit s i := ht
    have hop' : s.anc i ∈ openS s := open_old w ho hop (w.hanc i hi)
    refine stay_below w ho hi hop ?_
    by_cases hb : s.bf i
    · rw [w.at_anchor hi hb ht]; exact List.suffix_rfl
    · exact w.nbf i hi hb hop'
  · intro p hp
    by_cases hv : p ∈ s.vis
    · obtain ⟨i, hi, h⟩ := w.occ p (open_old w ho hp hv)
      exact ⟨i, hi, stay_below w ho hi hp h⟩
    · obtain ⟨i, hi, q, -, ha, rfl, -⟩ := open_new w ho hp hv
      refine ⟨i, hi, ?_⟩
      show _ <:+ npos (s.pos i) (act K s (o i) i)
      rw [ha]; exact List.suffix_rfl
  · intro p hp hne
    by_cases hv : p ∈ s.vis
    · have hp' := open_old w ho hp hv
      set B := K.filter fun i => s.bf i ∧ ¬ transit s i ∧ s.anc i = p with hB
      have key : ∀ i ∈ B, i ∈ K ∧ ¬ transit s i ∧ s.pos i = p ∧
          ∃ q, act K s (o i) i = some q := by
        intro i hi
        obtain ⟨hi, hb, ht, he⟩ := Finset.mem_filter.1 hi
        have hpi := (w.at_anchor hi hb ht).trans he
        refine ⟨hi, ht, hpi, ?_⟩
        cases ha : act K s (o i) i with
        | some q => exact ⟨q, rfl⟩
        | none => exact absurd (hpi ▸ hp) (closed_of_none w ho hi ht ha)
      have h1 : (K.filter fun i => ¬ (Bfdn.mv K s o).bf i ∧ (Bfdn.mv K s o).anc i = p).card ≤
          (K.filter fun i => ¬ s.bf i ∧ s.anc i = p).card + B.card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro i hi
        obtain ⟨hi, ht, he⟩ := Finset.mem_filter.1 hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hb : s.bf i
        · exact Or.inr ⟨hi, hb, ht, he⟩
        · exact Or.inl ⟨hi, hb, he⟩
      have h2 : B.card ≤ ((ch p).filter fun q => q :: p ∉ s.vis ∧
          q :: p ∈ (Bfdn.mv K s o).vis).card := by
        apply Finset.card_le_card_of_injOn (fun i => (act K s (o i) i).getD 0)
        · intro i hi
          obtain ⟨hi, ht, hpi, q, ha⟩ := key i hi
          have := act_some ht ha
          rw [ho i hi, hpi] at this
          simp only [ha, Option.getD_some, Finset.coe_filter, Set.mem_ofPred_eq]
          refine ⟨this.1, this.2, mv_vis.2 (Or.inr ⟨i, hi, ?_⟩)⟩
          rw [ha, hpi]; rfl
        · intro i hi j hj hij
          obtain ⟨hi, ht, hpi, q, ha⟩ := key i hi
          obtain ⟨hj, ht', hpj, r, ha'⟩ := key j hj
          simp only [ha, ha', Option.getD_some] at hij
          subst hij
          rw [ho i hi, hpi] at ha
          rw [ho j hj, hpj] at ha'
          exact act_inj hi hj ht ht' (hpi.trans hpj.symm) ha ha'
      have h3 : ((ch p).filter fun q => q :: p ∈ s.vis).card +
          ((ch p).filter fun q => q :: p ∉ s.vis ∧ q :: p ∈ (Bfdn.mv K s o).vis).card ≤
          ((ch p).filter fun q => q :: p ∈ (Bfdn.mv K s o).vis).card := by
        rw [← Finset.card_union_of_disjoint]
        · apply Finset.card_le_card
          intro q hq
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hq
          rw [Finset.mem_filter]
          rcases hq with hq | hq
          · exact ⟨hq.1, mv_vis.2 (Or.inl hq.2)⟩
          · exact ⟨hq.1, hq.2.2⟩
        · rw [Finset.disjoint_left]
          intro q hq hq'
          exact (Finset.mem_filter.1 hq').2.1 (Finset.mem_filter.1 hq).2
      have := w.J p hp' hne
      omega
    · rw [Finset.card_eq_zero.2]
      · exact Nat.zero_le _
      · rw [Finset.filter_eq_empty_iff]
        rintro i hi ⟨-, rfl⟩
        exact hv (w.hanc i hi)
  · have h1 := Finset.sum_congr rfl fun i (hi : i ∈ K) => rem_mv (o := o) i w hi
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      at h1
    rw [← Finset.card_filter, ← Finset.card_filter] at h1
    have h2 := card_vis_mv w ho
    have h3 := w.acc
    unfold news at h2
    rw [h2]
    change K.card * (s.tm + 1) + ∑ i ∈ K, (npos (s.pos i) (act K s (o i) i)).length + _ + 2 =
      (s.idle + (K.filter fun i => act K s (o i) i = none ∧ s.pos i = []).card) + _ +
        2 * ∑ d ∈ Finset.range (D + 1), d * s.cnt d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  · intro h
    show s.idle + _ = 0
    rw [w.idl0 (open_old w ho h w.root), Finset.card_eq_zero.2, Nat.zero_add]
    rw [Finset.filter_eq_empty_iff]
    rintro i hi ⟨ha, hp⟩
    exact (hidle i hi ha hp).2 h
  · show s.idle + _ ≤ _
    by_cases he : (K.filter fun i => act K s (o i) i = none ∧ s.pos i = []) = ∅
    · rw [he]; simpa using w.idl
    · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 he
      obtain ⟨hi, ha, hp⟩ := Finset.mem_filter.1 hi
      rw [w.idl0 (hidle i hi ha hp).1, Nat.zero_add]
      exact Finset.card_filter_le _ _

/-! ## The number of anchor assignments at one depth

The urn game of [Cosson2023BFDN] Section 3, counted by the size of the set of open nodes. -/


open Classical in
/-- The number of robots outside `Q` anchored at `v`. -/
noncomputable def ld (K Q : Finset ℕ) (s : St) (v : List ℕ) : ℕ :=
  ((K \ Q).filter fun i => s.anc i = v).card

/-- The cost of closing `m` nodes: a node closed when `u` nodes are open holds at most
`min (k / u + 1) M` robots. -/
def g (k M m : ℕ) : ℕ := ∑ u ∈ Finset.range m, min (k / (u + 1) + 1) M

/-- **The state of the urn game at the working depth `d`**: `Q` is the set of the robots anchored
after every open node of depth `d` had `M` robots. -/
structure PB (K : Finset ℕ) (M d : ℕ) (s : St) (Q : Finset ℕ) : Prop where
  sub : Q ⊆ K
  bfQ : (U d s).Nonempty → ∀ i ∈ Q, s.bf i ∧ (s.anc i).length = d
  full : Q.Nonempty → ∀ v ∈ U d s, M ≤ ld K Q s v
  le : ∀ v ∈ U d s, ld K Q s v ≤ M
  bal : ∀ u ∈ U d s, ∀ v ∈ U d s, ld K Q s u ≤ ld K Q s v + 1
  fifo : ∀ i ∈ Q, ∀ j ∈ K \ Q, s.bf j → s.anc j ∈ U d s → rem s j ≤ rem s i
  cnt : s.cnt d + g K.card M (U d s).card ≤
    Q.card + ∑ v ∈ U d s, ld K Q s v + g K.card M K.card

/-- The depth `d` is not reached yet, or it is the least depth of an open node or past. -/
def Ph (K : Finset ℕ) (M d : ℕ) (s : St) : Prop :=
  ((∃ p ∈ openS s, p.length < d) ∧ s.cnt d = 0 ∧ ∀ i ∈ K, (s.anc i).length < d) ∨
    ((∀ p ∈ openS s, d ≤ p.length) ∧ ∃ Q, PB K M d s Q)


/-- The loads `ld K Q s v` for `v ∈ V` count disjoint sets of robots: `ld K Q s v`
is the number of robots in `K \ Q` anchored at `v`, and a robot has only one
anchor `s.anc i`. Hence the sum over `V` is at most the number of robots in
`K \ Q`, and therefore at most `K.card`. -/
theorem sum_ld_le (Q : Finset ℕ) (V : Finset (List ℕ)) : ∑ v ∈ V, ld K Q s v ≤ K.card := by
  classical
  have h : ((K \ Q).filter fun i => s.anc i ∈ V).card = ∑ v ∈ V, ld K Q s v := by
    have e := Finset.card_eq_sum_card_fiberwise (f := s.anc) (t := V)
      (s := (K \ Q).filter fun i => s.anc i ∈ V)
      (by intro i hi; exact (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
    rw [e]
    refine Finset.sum_congr rfl fun v hv => ?_
    unfold ld
    congr 1
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hv⟩, h2⟩
  rw [← h]
  exact (Finset.card_filter_le _ _).trans (Finset.card_le_card Finset.sdiff_subset)

/-- `g k M m` is a sum over `Finset.range m` of the non-negative terms
`min (k / (u + 1) + 1) M`, so it is monotone in `m`: if `a ≤ b`, then
`g k M a ≤ g k M b`, as `Finset.range a ⊆ Finset.range b`. -/
theorem g_mono (k M : ℕ) {a b : ℕ} (h : a ≤ b) : g k M a ≤ g k M b :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- **The cost of closing nodes** under balanced loads. -/
theorem close_sum (k M : ℕ) (f : List ℕ → ℕ) (V : Finset (List ℕ)) :
    ∀ (n : ℕ) (A : Finset (List ℕ)), A.card = n → V ⊆ A → (∀ u ∈ A, ∀ v ∈ A, f u ≤ f v + 1) →
      ∑ v ∈ A, f v ≤ k → (∀ v ∈ A, f v ≤ M) →
      ∑ v ∈ A, f v + g k M V.card ≤ ∑ v ∈ V, f v + g k M A.card := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA hV _ _ _
    have h1 : A = ∅ := Finset.card_eq_zero.1 hA
    subst h1
    rw [Finset.subset_empty.1 hV]
  | succ n ih =>
    intro A hA hV hbal hsum hM
    by_cases hVA : V = A
    · subst hVA; exact le_rfl
    · obtain ⟨v, hv, hvV⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hV, hVA⟩)
      have hc : (A.erase v).card = n := by rw [Finset.card_erase_of_mem hv, hA]; rfl
      have hs := Finset.add_sum_erase A f hv
      have hsub : ∀ {u}, u ∈ A.erase v → u ∈ A := fun h => Finset.mem_of_mem_erase h
      have h1 := ih (A.erase v) hc
        (fun u hu => Finset.mem_erase.2 ⟨fun h => hvV (h ▸ hu), hV hu⟩)
        (fun u hu w hw => hbal u (hsub hu) w (hsub hw)) (by omega) (fun u hu => hM u (hsub hu))
      have h2 : f v ≤ min (k / (n + 1) + 1) M := by
        refine le_min ?_ (hM v hv)
        have h3 : A.card • (f v - 1) ≤ ∑ u ∈ A, f u :=
          Finset.card_nsmul_le_sum _ _ _ fun u hu => by have := hbal v hv u hu; omega
        rw [hA, smul_eq_mul] at h3
        have h4 : f v - 1 ≤ k / (n + 1) := by
          rw [Nat.le_div_iff_mul_le (Nat.succ_pos n), mul_comm]; exact h3.trans hsum
        omega
      have h5 : g k M A.card = g k M (A.erase v).card + min (k / (n + 1) + 1) M := by
        rw [hA, hc]; exact Finset.sum_range_succ _ _
      omega

/-- At most `k` nodes of one depth are open: each has a robot in its subtree. -/
theorem card_U_le (w : W ch D K s) (d : ℕ) : (U d s).card ≤ K.card := by
  classical
  have h : ∀ p ∈ U d s, ∃ i, i ∈ K ∧ p <:+ s.pos i := fun p hp => by
    obtain ⟨i, hi, h⟩ := w.occ p (mem_U.1 hp).1
    exact ⟨i, hi, h⟩
  choose! f hf using h
  apply Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1)
  intro p hp r hr hpr
  refine suffix_unique (hf p hp).2 (hpr ▸ (hf r hr).2) ?_
  rw [(mem_U.1 hp).2, (mem_U.1 hr).2]

/-- With `Q = ∅`, the load `ld K ∅ s v` counts all robots in `K` anchored at
`v`, since `K \ ∅ = K`; this is exactly `load K s v`. -/
theorem ld_empty (v : List ℕ) : ld K ∅ s v = load K s v := by
  classical
  unfold ld load; rw [Finset.sdiff_empty]

/-- The depth property `Ph K M d` is preserved by reanchoring one robot:
`asg s i v` sets the anchor of `i` to `v` and puts `i` in breadth-first mode.
The hypotheses are that `h` holds for `s`, `w` gives the invariant `W`, `1 ≤ d`,
`i ∈ K`, `i` is at the root (`s.pos i = []`) and not in breadth-first mode
(`¬ s.bf i`), `v` is open (`v ∈ openS s`), `v` has least length among the open
nodes (`hmin`), and `v` has least load (`load K s v`) among the open nodes of
its length (`hload`) — the choice made by `exists_anchor`. -/
theorem Ph.asg {M d : ℕ} (h : Ph K M d s) (w : W ch D K s) (hd : 1 ≤ d) {i : ℕ}
    (hi : i ∈ K) (hp : s.pos i = []) (hb : ¬ s.bf i) {v : List ℕ} (hv : v ∈ openS s)
    (hmin : ∀ u ∈ openS s, v.length ≤ u.length)
    (hload : ∀ u ∈ openS s, u.length = v.length → load K s v ≤ load K s u) :
    Ph K M d (asg s i v) := by
  classical
  have hU : U d (Bfdn.asg s i v) = U d s := rfl
  rcases h with ⟨⟨p, hpo, hpl⟩, hc, ha⟩ | ⟨hge, Q, hQ⟩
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
      refine ⟨Q, hQ.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hU, hemp]; simp
      · rw [hU, hemp]; simp
      · rw [hU, hemp]; simp
      · rw [hU, hemp]; simp
      · rw [hU, hemp]; simp
      · have := hQ.cnt
        rw [hU]
        rw [hemp] at this ⊢
        simpa [Bfdn.asg, hlt.ne] using this
    · have hvU : v ∈ U d s := mem_U.2 ⟨hv, heq.symm⟩
      have hanc : s.anc i ∉ U d s := by
        intro h
        have h1 := w.nbf i hi hb (mem_U.1 h).1
        rw [hp, List.suffix_nil] at h1
        have := (mem_U.1 h).2
        rw [h1] at this
        simp at this; omega
      have hiQ : i ∉ Q := fun h => hb (hQ.bfQ ⟨v, hvU⟩ i h).1
      have hcnt : (Bfdn.asg s i v).cnt d = s.cnt d + 1 := by simp [Bfdn.asg, heq]
      have hanc_ne : ∀ j, j ≠ i → (Bfdn.asg s i v).anc j = s.anc j := fun j h => by
        simp [Bfdn.asg, h]
      have hanc_i : (Bfdn.asg s i v).anc i = v := by simp [Bfdn.asg]
      have hbf_ne : ∀ j, j ≠ i → (Bfdn.asg s i v).bf j = s.bf j := fun j h => by
        simp [Bfdn.asg, h]
      by_cases hfull : ∀ u ∈ U d s, M ≤ ld K Q s u
      · -- every open node has `M` robots: `i` joins `Q`
        have hld : ∀ u ∈ U d s, ld K (insert i Q) (Bfdn.asg s i v) u = ld K Q s u := by
          intro u hu
          unfold ld
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
          by_cases h : j = i
          · subst h
            constructor
            · rintro ⟨⟨-, h, -⟩, -⟩; exact absurd rfl h
            · rintro ⟨-, h⟩; exact absurd (h ▸ hu) hanc
          · rw [hanc_ne j h]; simp [h]
        refine ⟨insert i Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hi hQ.sub
        · intro _ j hj
          by_cases h : j = i
          · subst h; exact ⟨by simp [Bfdn.asg], by rw [hanc_i, heq]⟩
          · rw [hanc_ne j h, hbf_ne j h]
            exact hQ.bfQ ⟨v, hvU⟩ j ((Finset.mem_insert.1 hj).resolve_left h)
        · intro _ u hu; rw [hld u hu]; exact hfull u hu
        · intro u hu; rw [hld u hu]; exact hQ.le u hu
        · intro u hu u' hu'; rw [hld u hu, hld u' hu']; exact hQ.bal u hu u' hu'
        · intro j hj a ha hba haU
          obtain ⟨haK, haQ⟩ := Finset.mem_sdiff.1 ha
          rw [Finset.mem_insert, not_or] at haQ
          rw [hanc_ne a haQ.1] at haU
          rw [hbf_ne a haQ.1] at hba
          rw [rem_asg_ne v haQ.1]
          by_cases h : j = i
          · subst h
            rw [rem_asg_self v hp, ← heq, ← (mem_U.1 haU).2]
            unfold rem
            rw [ite_eq_left hba]
            exact Nat.sub_le _ _
          · rw [rem_asg_ne v h]
            exact hQ.fifo j ((Finset.mem_insert.1 hj).resolve_left h) a
              (Finset.mem_sdiff.2 ⟨haK, haQ.2⟩) hba haU
        · have e : ∑ u ∈ U d s, ld K (insert i Q) (Bfdn.asg s i v) u = ∑ u ∈ U d s, ld K Q s u :=
            Finset.sum_congr rfl hld
          rw [hU, hcnt, Finset.card_insert_of_notMem hiQ, e]
          have := hQ.cnt
          omega
      · -- some open node has fewer than `M` robots: `i` goes to a least loaded one
        have hQe : Q = ∅ := by
          by_contra h
          exact hfull (hQ.full (Finset.nonempty_iff_ne_empty.2 h))
        subst hQe
        push Not at hfull
        obtain ⟨u₀, hu₀, hlt₀⟩ := hfull
        have hvmin : ∀ u ∈ U d s, ld K ∅ s v ≤ ld K ∅ s u := by
          intro u hu
          rw [ld_empty, ld_empty]
          exact hload u (mem_U.1 hu).1 ((mem_U.1 hu).2.trans heq)
        have hld : ∀ u ∈ U d s, ld K ∅ (Bfdn.asg s i v) u =
            ld K ∅ s u + if u = v then 1 else 0 := by
          intro u hu
          unfold ld
          simp only [Finset.sdiff_empty]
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
        refine ⟨∅, by simp, by simp, by simp, ?_, ?_, by simp, ?_⟩
        · intro u hu
          rw [hld u hu]
          split_ifs with h
          · subst h; have := hvmin u₀ hu₀; omega
          · exact hQ.le u hu
        · intro u hu u' hu'
          rw [hld u hu, hld u' hu']
          have h1 := hQ.bal u hu u' hu'
          split_ifs with h h' <;> try omega
          subst h; have := hvmin u' hu'; omega
        · rw [hU, hcnt, Finset.sum_congr rfl hld, Finset.sum_add_distrib, Finset.sum_ite_eq']
          rw [ite_eq_left hvU]
          have := hQ.cnt
          omega

/-- No new open node of depth `d` is created by one move: under the invariant
`w` and the true child ports `ho`, if every open node of `s` has length at
least `d` (`hge`), then every open node of depth `d` in `mv K s o` was already
open in `s`, i.e. `U d (mv K s o) ⊆ U d s`. -/
theorem U_mv {d : ℕ} (w : W ch D K s) (ho : ∀ i ∈ K, o i = ch (s.pos i))
    (hge : ∀ p ∈ openS s, d ≤ p.length) : U d (mv K s o) ⊆ U d s := by
  intro p hp
  obtain ⟨hp, hl⟩ := mem_U.1 hp
  by_cases hv : p ∈ s.vis
  · exact mem_U.2 ⟨open_old w ho hp hv, hl⟩
  · obtain ⟨i, -, q, -, -, rfl, h⟩ := open_new w ho hp hv
    have := hge _ h
    simp at hl; omega

/-- The depth property `Ph K M d` is preserved by one move of all the robots.
`h` gives `Ph` for `s`, `w` the invariant `W` for `s`, `1 ≤ d`, the degree
bound `hM` (`(ch p).card ≤ M` for every node `p` with `Nd ch p`) and `1 ≤ M`,
the true child ports `ho`, and `w'` the invariant `W` for the resulting state
`mv K s o`. -/
theorem Ph.mv {M d : ℕ} (h : Ph K M d s) (w : W ch D K s) (hd : 1 ≤ d)
    (hM : ∀ p, Nd ch p → (ch p).card ≤ M) (hM1 : 1 ≤ M)
    (ho : ∀ i ∈ K, o i = ch (s.pos i)) (w' : W ch D K (mv K s o)) : Ph K M d (mv K s o) := by
  classical
  rcases h with ⟨-, hc, ha⟩ | ⟨hge, Q, hQ⟩
  · by_cases hex : ∃ p ∈ openS (Bfdn.mv K s o), p.length < d
    · exact Or.inl ⟨hex, hc, ha⟩
    · push Not at hex
      refine Or.inr ⟨hex, ∅, ?_⟩
      have hld : ∀ v ∈ U d (Bfdn.mv K s o), ld K ∅ (Bfdn.mv K s o) v = 0 := by
        intro v hv
        unfold ld
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi h
        have h1 := ha i (Finset.mem_sdiff.1 hi).1
        have h2 := (mem_U.1 hv).2
        rw [← h] at h2
        change (s.anc i).length = d at h2
        omega
      refine ⟨by simp, by simp, by simp, ?_, ?_, by simp, ?_⟩
      · intro v hv; rw [hld v hv]; exact Nat.zero_le _
      · intro u hu v hv; rw [hld u hu]; exact Nat.zero_le _
      · change s.cnt d + _ ≤ _
        rw [hc, Finset.sum_eq_zero hld]
        have := g_mono K.card M (card_U_le w' d)
        simpa using this
  · right
    have hsub := U_mv w ho hge
    have hge' : ∀ p ∈ openS (Bfdn.mv K s o), d ≤ p.length := by
      intro p hp
      by_cases hv : p ∈ s.vis
      · exact hge p (open_old w ho hp hv)
      · obtain ⟨i, -, q, -, -, rfl, h⟩ := open_new w ho hp hv
        have := hge _ h
        simp; omega
    have hld : ∀ v, ld K Q (Bfdn.mv K s o) v = ld K Q s v := fun _ => rfl
    have hcnt : s.cnt d + g K.card M (U d (Bfdn.mv K s o)).card ≤
        Q.card + ∑ v ∈ U d (Bfdn.mv K s o), ld K Q s v + g K.card M K.card := by
      have h1 := close_sum K.card M (ld K Q s) _ _ _ rfl hsub hQ.bal (sum_ld_le Q _) hQ.le
      have h2 := hQ.cnt
      omega
    -- a robot of `Q` that reaches its anchor ends the phase
    have hend : (U d (Bfdn.mv K s o)).Nonempty → ∀ i ∈ Q, transit s i := by
      rintro ⟨v, hv⟩ i hiQ
      by_contra ht
      have hvs := hsub hv
      obtain ⟨hbi, hai⟩ := hQ.bfQ ⟨v, hvs⟩ i hiQ
      have hri : rem s i = 0 := by
        unfold rem; rw [w.at_anchor (hQ.sub hiQ) hbi ht]; simp
      have h1 := hQ.full ⟨i, hiQ⟩ v hvs
      have h2 : ld K Q s v ≤ (K.filter fun j => ¬ (Bfdn.mv K s o).bf j ∧
          (Bfdn.mv K s o).anc j = v).card := by
        apply Finset.card_le_card
        intro j hj
        obtain ⟨hj, hja⟩ := Finset.mem_filter.1 hj
        refine Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hj).1, ?_, hja⟩
        intro htj
        have htj : transit s j := htj
        have h3 := hQ.fifo i hiQ j hj htj.1 (hja ▸ hvs)
        obtain ⟨q, hq⟩ := htj.2
        have h4 := hq.length_le
        rw [hri] at h3
        unfold rem at h3
        rw [ite_eq_left htj.1] at h3
        simp at h4; omega
      obtain ⟨hvo, hvl⟩ := mem_U.1 hv
      have h3 := w'.J v hvo (by rintro rfl; simp at hvl; omega)
      obtain ⟨hvv, h4⟩ := (mem_openS w'.hcs).1 hvo
      have h5 : ((ch v).filter fun q => q :: v ∈ (Bfdn.mv K s o).vis).card < M := by
        rcases h4 with h4 | ⟨q, hq, h4⟩
        · rw [Finset.card_eq_zero.2]
          · omega
          · rw [Finset.filter_eq_empty_iff]
            intro q _ hq
            exact h4 (w'.par q v hq)
        · refine lt_of_lt_of_le (Finset.card_lt_card ?_) (hM v (w'.nd v hvv))
          rw [Finset.filter_ssubset]
          exact ⟨q, hq, h4⟩
      omega
    refine ⟨hge', Q, hQ.sub, ?_, ?_, ?_, ?_, ?_, hcnt⟩
    · intro hne i hi
      exact ⟨hend hne i hi, (hQ.bfQ (hne.mono hsub) i hi).2⟩
    · intro hne v hv; rw [hld]; exact hQ.full hne v (hsub hv)
    · intro v hv; rw [hld]; exact hQ.le v (hsub hv)
    · intro u hu v hv; rw [hld, hld]; exact hQ.bal u (hsub hu) v (hsub hv)
    · intro i hi j hj htj hja
      have hti := hend ⟨_, hja⟩ i hi
      have htj : transit s j := htj
      have h1 := hQ.fifo i hi j hj htj.1 (hsub hja)
      have key : ∀ a, transit s a → rem (Bfdn.mv K s o) a = rem s a - 1 := by
        intro a ha
        obtain ⟨q, h1, h2⟩ := act_transit (K := K) (c := o a) ha
        unfold rem
        rw [ite_eq_left (show (Bfdn.mv K s o).bf a from ha), ite_eq_left ha.1]
        show (s.anc a).length - (npos (s.pos a) (act K s (o a) a)).length = _
        rw [h1]
        simp only [npos, List.length_cons]
        omega
      rw [key i hti, key j htj]
      omega

/-! ## The whole run -/

/-- The invariant of the run, with the urn game of every depth. -/
structure Inv (ch : List ℕ → Finset ℕ) (D M : ℕ) (K : Finset ℕ) (s : St) : Prop where
  w : W ch D K s
  ph : ∀ d, 1 ≤ d → Ph K M d s

/-- Reanchoring the robots of the list `l` one after another with `one K`
preserves `Inv`, and puts every robot of `l` in breadth-first mode with an open
anchor. `T` bounds the tree (`n` nodes, depth `D`, at most `M` child ports);
`l.Nodup` says the robots are distinct; every `i ∈ l` is in `K`, at the root
(`s.pos i = []`) and not in breadth-first mode (`¬ s.bf i`); `openS s` is
nonempty; and `Inv ch D M K s` holds initially. The result is threefold:
`Inv` holds for `l.foldl (one K) s`; each `i ∈ l` satisfies
`(l.foldl (one K) s).bf i` and `(l.foldl (one K) s).anc i ∈ openS s`; and
every `i ∉ l` keeps its `bf` and `anc` values from `s`. -/
theorem fold_inv {n M : ℕ} (T : Tree ch n D M) (l : List ℕ) : ∀ s : St, l.Nodup →
    (∀ i ∈ l, i ∈ K ∧ s.pos i = [] ∧ ¬ s.bf i) → (openS s).Nonempty → Inv ch D M K s →
    Inv ch D M K (l.foldl (one K) s) ∧ (∀ i ∈ l, (l.foldl (one K) s).bf i ∧
      (l.foldl (one K) s).anc i ∈ openS s) ∧
    (∀ i, i ∉ l → (l.foldl (one K) s).bf i = s.bf i ∧ (l.foldl (one K) s).anc i = s.anc i) := by
  induction l with
  | nil => intro s _ _ _ h; exact ⟨h, by simp, fun i _ => ⟨rfl, rfl⟩⟩
  | cons i l ih =>
    intro s hnd hl hne h
    obtain ⟨hil, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨hi, hp, hb⟩ := hl i List.mem_cons_self
    obtain ⟨v, hv, hmin, hload, he⟩ := one_eq (K := K) hne i
    have hne' : ∀ j, j ≠ i → (asg s i v).bf j = s.bf j ∧ (asg s i v).anc j = s.anc j :=
      fun j hj => by simp [asg, hj]
    have h1 : Inv ch D M K (asg s i v) :=
      ⟨h.w.asg T.depth hi hp hb hv, fun d hd => (h.ph d hd).asg h.w hd hi hp hb hv hmin hload⟩
    obtain ⟨a1, a2, a3⟩ := ih (asg s i v) hnd (fun j hj => by
      obtain ⟨b1, b2, b3⟩ := hl j (List.mem_cons_of_mem _ hj)
      refine ⟨b1, b2, ?_⟩
      rw [(hne' j (fun h => hil (h ▸ hj))).1]; exact b3) hne h1
    rw [List.foldl_cons, he]
    refine ⟨a1, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · rw [(a3 j hil).1, (a3 j hil).2]
        exact ⟨by simp [asg], by simpa [asg] using hv⟩
      · exact a2 j hj
    · intro j hj
      rw [List.mem_cons, not_or] at hj
      rw [(a3 j hj.2).1, (a3 j hj.2).2]
      exact hne' j hj.1

/-- Reanchoring with `one K`, applied along any list `l`, changes only the
anchors, breadth-first flags and assignment counts of the state: the positions
`pos`, the visited nodes `vis`, the round counter `tm` and the open nodes
`openS` are all unchanged. -/
theorem fold_frame (l : List ℕ) : ∀ s : St, (l.foldl (one K) s).pos = s.pos ∧
    (l.foldl (one K) s).vis = s.vis ∧ (l.foldl (one K) s).tm = s.tm ∧
    openS (l.foldl (one K) s) = openS s := by
  induction l with
  | nil => exact fun s => ⟨rfl, rfl, rfl, rfl⟩
  | cons i l ih =>
    intro s
    have : (one K s i).pos = s.pos ∧ (one K s i).vis = s.vis ∧ (one K s i).tm = s.tm ∧
        openS (one K s i) = openS s := by
      unfold one
      split_ifs
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨a, b, c, d⟩ := ih (one K s i)
    rw [List.foldl_cons]
    exact ⟨a.trans this.1, b.trans this.2.1, c.trans this.2.2.1, d.trans this.2.2.2⟩

/-- The reanchoring of all robots at the root, `rea K s`, preserves the frame
of the state: `pos`, `vis`, `tm` and `openS` are unchanged, since `rea` is a
fold of `one K` over the robots at `[]` (see `fold_frame`). -/
theorem rea_frame (K : Finset ℕ) (s : St) : (rea K s).pos = s.pos ∧ (rea K s).vis = s.vis ∧
    (rea K s).tm = s.tm ∧ openS (rea K s) = openS s := fold_frame _ s

open Classical in
/-- **One round of the algorithm**; nothing changes once no node is open. -/
noncomputable def step (K : Finset ℕ) (s : St) (o : ℕ → Finset ℕ) : St :=
  if openS s = ∅ then s else mv K (rea K s) o

/-- The invariant between two rounds. -/
def Good (ch : List ℕ → Finset ℕ) (D M : ℕ) (K : Finset ℕ) (s : St) : Prop :=
  Inv ch D M K s ∧ ∀ i ∈ K, s.bf i → s.pos i ≠ []

/-- The initial state `St.init` is `Good` (it satisfies `Inv`, and no robot in
breadth-first mode is at the root) whenever the team `K` is nonempty. -/
theorem Good.init {M : ℕ} (hK : K.Nonempty) : Good ch D M K St.init := by
  refine ⟨⟨W_init hK, fun d hd => Or.inl ⟨⟨[], ?_, by simp only [List.length_nil]; omega⟩, rfl, fun i _ => ?_⟩⟩, ?_⟩
  · simp [openS, St.init]
  · simp only [St.init, List.length_nil]; omega
  · intro i _ h; exact absurd h (by simp [St.init])

/-- `Good` is preserved by one round of the algorithm, `step K s o`: the
reanchoring `rea` followed by the move `mv`, or the state `s` itself when no
node is open. `T` bounds the tree, `h` says `s` is `Good`, and `ho` says every
robot `i ∈ K` sees the true child ports `ch (s.pos i)`. -/
theorem Good.step {n M : ℕ} (T : Tree ch n D M) (h : Good ch D M K s)
    (ho : ∀ i ∈ K, o i = ch (s.pos i)) : Good ch D M K (step K s o) := by
  classical
  unfold Bfdn.step
  split_ifs with he
  · exact h
  obtain ⟨h, hb⟩ := h
  obtain ⟨f1, f2, f3, f4⟩ := rea_frame K s
  obtain ⟨a1, a2, a3⟩ := fold_inv T (K.filter fun i => s.pos i = []).toList s
    (Finset.nodup_toList _) (fun i hi => by
      rw [Finset.mem_toList, Finset.mem_filter] at hi
      exact ⟨hi.1, hi.2, fun hbi => hb i hi.1 hbi hi.2⟩) (Finset.nonempty_iff_ne_empty.2 he) h
  have a1 : Inv ch D M K (rea K s) := a1
  have ho' : ∀ i ∈ K, o i = ch ((rea K s).pos i) := fun i hi => by rw [f1]; exact ho i hi
  have w' : W ch D K (mv K (rea K s) o) := by
    refine a1.w.mv ho' fun i hi hp => ?_
    rw [f1] at hp
    rw [f4]
    exact a2 i (by rw [Finset.mem_toList, Finset.mem_filter]; exact ⟨hi, hp⟩)
  refine ⟨⟨w', fun d hd => (a1.ph d hd).mv a1.w hd T.deg T.pos ho' w'⟩, ?_⟩
  intro i hi ht
  obtain ⟨q, h1, -⟩ := act_transit (K := K) (c := o i) (s := rea K s) (i := i) ht
  show npos _ (act K (rea K s) (o i) i) ≠ []
  rw [h1]; exact List.cons_ne_nil _ _

/-! ## The bound -/



/-- The double-counting inequality behind the cost bound: for every `k` and `M`, the sum over
`u < k` of `min (k / (u + 1)) M` does not exceed the sum over `l < M` of `k / (l + 1)`.
This is a pure arithmetic statement about natural-number division, with no instance or
tree hypothesis. -/
theorem min_sum_swap (k M : ℕ) :
    ∑ u ∈ Finset.range k, min (k / (u + 1)) M ≤ ∑ l ∈ Finset.range M, k / (l + 1) := by
  classical
  have h1 : ∀ a b : ℕ, min a b = ∑ l ∈ Finset.range b, if l + 1 ≤ a then 1 else 0 := by
    intro a b
    rw [← Finset.card_filter]
    have : (Finset.range b).filter (fun l => l + 1 ≤ a) = Finset.range (min a b) := by
      ext l; simp; omega
    rw [this, Finset.card_range]
  simp only [h1 _ M]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.card_filter]
  calc _ ≤ (Finset.range (k / (l + 1))).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        have h2 := (Nat.le_div_iff_mul_le (Nat.succ_pos u)).1 hu.2
        rw [Finset.mem_range, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le (Nat.succ_pos l)]
        rw [mul_comm]; exact h2
    _ = _ := Finset.card_range _

/-- The cost of closing at most `k` nodes. -/
theorem g_le (k M : ℕ) : g k M k ≤ k * (min (Nat.log2 M) (Nat.log2 k) + 3) := by
  have h1 : g k M k ≤ ∑ u ∈ Finset.range k, (min (k / (u + 1)) M + 1) :=
    Finset.sum_le_sum fun u _ => by omega
  rw [Finset.sum_add_distrib] at h1
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
  have h2 := (min_sum_swap k M).trans (harm_le k M)
  have h3 : ∑ u ∈ Finset.range k, min (k / (u + 1)) M ≤ k * (Nat.log2 k + 2) :=
    (Finset.sum_le_sum fun u _ => min_le_left _ _).trans (harm_le k k)
  rcases le_total (Nat.log2 M) (Nat.log2 k) with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

/-- **Lemma 2 of [Cosson2023BFDN]** (up to the constant): the number of anchor assignments at each
depth `d ≥ 1` is at most `k (min (log₂ M) (log₂ k) + 5)`. -/
theorem cnt_le {M d : ℕ} (h : Ph K M d s) :
    s.cnt d ≤ K.card * (min (Nat.log2 M) (Nat.log2 K.card) + 5) := by
  rcases h with ⟨-, h, -⟩ | ⟨-, Q, hQ⟩
  · rw [h]; exact Nat.zero_le _
  · have h1 := hQ.cnt
    have h2 := sum_ld_le (K := K) (s := s) Q (U d s)
    have h3 := Finset.card_le_card hQ.sub
    have h4 := g_le K.card M
    nlinarith

/-- **The bound on the number of rounds**, from the account of the robot-rounds. -/
theorem tm_le {n M : ℕ} (T : Tree ch n D M) (hK : K.Nonempty) (h : Inv ch D M K s) :
    s.tm ≤ 2 * ((n + K.card - 1) / K.card) +
      5 * (D ^ 2 * (min (Nat.log2 M) (Nat.log2 K.card) + 2)) + 1 := by
  set k := K.card with hk
  set L := min (Nat.log2 M) (Nat.log2 k) with hL
  set b := (n + k - 1) / k with hb
  have hk0 : 0 < k := Finset.card_pos.2 hK
  have h1 : s.vis.card ≤ n := T.card _ h.w.nd
  have h2 : 2 * ∑ d ∈ Finset.range (D + 1), d * s.cnt d ≤ 2 * D ^ 2 * (k * (L + 5)) := by
    have h3 : ∑ d ∈ Finset.range (D + 1), d * s.cnt d ≤
        (∑ d ∈ Finset.range (D + 1), d) * (k * (L + 5)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun d _ => ?_
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Nat.mul_le_mul_left _ (cnt_le (h.ph d hd))
    have h4 := Finset.sum_range_id_mul_two (D + 1)
    rw [Nat.add_sub_cancel] at h4
    have h5 : D ≤ D ^ 2 := Nat.le_self_pow (by norm_num) D
    have h6 : (∑ d ∈ Finset.range (D + 1), d) * 2 ≤ 2 * D ^ 2 := by rw [h4]; nlinarith
    calc _ ≤ 2 * ((∑ d ∈ Finset.range (D + 1), d) * (k * (L + 5))) := by omega
      _ = (∑ d ∈ Finset.range (D + 1), d) * 2 * (k * (L + 5)) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h6
  have h7 : n ≤ k * b := by
    have h8 := Nat.lt_mul_div_succ (n + k - 1) hk0
    rw [← hb] at h8
    have : k * (b + 1) = k * b + k := by ring
    omega
  have h9 := h.w.acc
  have h10 := h.w.idl
  rw [← hk] at h9 h10
  have h11 : k * s.tm ≤ k * (1 + 2 * b + 2 * D ^ 2 * (L + 5)) := by
    calc k * s.tm ≤ k + 2 * (k * b) + 2 * D ^ 2 * (k * (L + 5)) := by omega
      _ = _ := by ring
  have h12 := Nat.le_of_mul_le_mul_left h11 hk0
  nlinarith [Nat.zero_le (D ^ 2 * L)]
end

/-! ## The port tree of an instance -/

open MobilityMatters.Assemble.GraphAgents

section
variable {w : GraphAgentInstance} {r : Fin w.n}

/-- The degree of the node `v` in `w.G` does not exceed `maxDegree w`, the supremum over all
nodes of the degree in `w.H`. -/
theorem degree_le_maxDegree (v : Fin w.n) :
    w.G.degree v ≤ MobilityMatters.Assemble.CollaborativeExploration.maxDegree w := by
  classical
  unfold MobilityMatters.Assemble.CollaborativeExploration.maxDegree
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ v))
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_range (w.G.degree v)]
  apply Finset.card_le_card_of_injOn (nxt w v)
  · intro q hq
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
    exact nxt_adj w v (by simpa using hq)
  · intro q hq q' hq' h
    exact nxt_inj w v (by simpa using hq) (by simpa using hq') h

/-- **The port tree of a tree instance** has at most `n` nodes, the depth of the instance and at
most `max 2 Δ` child ports at a node. -/
theorem tree_chT (hT : w.H.IsTree) :
    Tree (chT w (w.start ⟨0, w.hteam⟩)) w.n
      (MobilityMatters.Assemble.CollaborativeExploration.depth w)
      (max 2 (MobilityMatters.Assemble.CollaborativeExploration.maxDegree w)) := by
  refine ⟨?_, ?_, ?_, by omega⟩
  · intro F hF
    have := Finset.card_le_card_of_injOn (s := F) (t := Finset.univ)
      (nodeOf w (w.start ⟨0, w.hteam⟩)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun p hp p' hp' h => nodeOf_inj hT (hF p hp) (hF p' hp') h)
    simpa using this
  · intro p hp
    rw [← dist_nodeOf hT hp]
    exact Finset.le_sup (f := fun v => w.H.dist (w.start ⟨0, w.hteam⟩) v) (Finset.mem_univ _)
  · intro p _
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_range]
    exact (degree_le_maxDegree _).trans (le_max_right _ _)

end

/-! ## The program -/

/-! The register, its code and the readings of a register are in `Lemmas/PortTree.lean`. -/

/-- **The state of the team after a history** (the last round first). -/
noncomputable def stOf : List Rnd → St
  | [] => St.init
  | R :: h => step (R.image Prod.fst) (stOf h) (obsOf R)

open Classical in
/-- The history grows until no node is open. -/
noncomputable def ext (h : List Rnd) (R : Rnd) : List Rnd := if openS (stOf h) = ∅ then h else R :: h

/-- The round of the history that the lights `m` (label, register) describe. -/
noncomputable def rndOf (m : Finset (ℕ × ℕ)) : Rnd := m.image fun x => (x.1, lastObs x.2)

open Classical in
/-- The history a robot knows, from its own register `n` and the lights `m` of the team. -/
noncomputable def histNow (n : ℕ) (m : Finset (ℕ × ℕ)) : List Rnd :=
  if n = 0 then [] else ext (histOf n) (rndOf m)

open Classical in
/-- **The rule of a robot** at a node of degree `deg` and arrival ports `ar`, with the label `l`
and the register `n`, that reads the lights `m` of the team: its new register and its port. -/
noncomputable def rule (deg : ℕ) (ar : ℕ → ℕ) (l n : ℕ) (m : Finset (ℕ × ℕ)) : ℕ × Option ℕ :=
  let h := histNow n m
  let c := chOf deg (upsOf n)
  let K := m.image Prod.fst
  if openS (stOf h) = ∅ then (enc (h, c, upsOf n), none)
  else match act K (rea K (stOf h)) c l with
    | some q => (enc (h, c, ar q :: upsOf n), some q)
    | none => (enc (h, c, (upsOf n).tail), (upsOf n).head?)

/-! ## The run of the team on an instance -/

section
variable (w : GraphAgentInstance)

/-- The history of the run. -/
noncomputable def hT : ℕ → List Rnd
  | 0 => []
  | t + 1 => ext (hT t)
      ((Kw w).image fun l => (l, chT w (rt w) ((stOf (hT t)).pos l)))

/-- The state of the team in round `t`. -/
noncomputable def sT (t : ℕ) : St := stOf (hT w t)

/-- The register of the robot `l` in round `t`. -/
noncomputable def regT (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => enc (hT w t, chT w (rt w) ((sT w t).pos l), upL w (rt w) ((sT w (t + 1)).pos l))

variable {w}

/-- When no node is open in the state `sT w t`, the history does not grow: `ext` leaves
`hT w t` unchanged, so `hT w (t + 1) = hT w t`. -/
theorem sT_closed {t : ℕ} (h : openS (sT w t) = ∅) : hT w (t + 1) = hT w t := by
  show ext _ _ = _
  unfold ext; exact ite_eq_left h

/-- The observations of the round `t`. -/
noncomputable def oT (w : GraphAgentInstance) (t : ℕ) : ℕ → Finset ℕ :=
  obsOf ((Kw w).image fun l => (l, chT w (rt w) ((sT w t).pos l)))

/-- The state of the run in round `t + 1` is one round of `step` applied to the state in
round `t`, with the team `Kw w` (the labels of the agents) and the observations `oT w t`.
This holds whether or not a node is open, since `step` leaves the state unchanged when
`openS (sT w t) = ∅`. -/
theorem sT_succ (t : ℕ) : sT w (t + 1) = step (Kw w) (sT w t) (oT w t) := by
  by_cases h : openS (sT w t) = ∅
  · have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed h]
    rw [this]; unfold step; rw [ite_eq_left h]
  · show stOf (ext _ _) = _
    unfold ext
    rw [ite_eq_right (show ¬ openS (stOf (hT w t)) = ∅ from h)]
    show step (Finset.image Prod.fst _) _ _ = _
    rw [image_fst_pair]; rfl

/-- For a robot `i` in the team `Kw w`, the observation `oT w t i` in round `t` is exactly
the set of child ports `chT w (rt w) ((sT w t).pos i)` at the current position of `i` in
the port tree rooted at `rt w`. -/
theorem oT_eq (t : ℕ) : ∀ i ∈ Kw w, oT w t i = chT w (rt w) ((sT w t).pos i) :=
  fun _ hi => obsOf_pair _ (fun l => chT w (rt w) ((sT w t).pos l)) hi

/-- If `w.H` is a tree, then for every round `t` the state `sT w t` is `Good` for the port
tree `chT w (rt w)`, the depth `depth w`, the port bound `max 2 (maxDegree w)` and the
team `Kw w`: it satisfies the invariant `Inv`, and no robot in breadth-first mode is
at the root. -/
theorem sT_good (hw : w.H.IsTree) (t : ℕ) :
    Good (chT w (rt w)) (MobilityMatters.Assemble.CollaborativeExploration.depth w)
      (max 2 (MobilityMatters.Assemble.CollaborativeExploration.maxDegree w)) (Kw w) (sT w t) := by
  induction t with
  | zero => exact Good.init Kw_nonempty
  | succ t ih => rw [sT_succ]; exact ih.step (tree_chT hw) (oT_eq t)

/-- If `openS s ≠ ∅`, so `step K s o` really reanchors and moves instead of returning `s`,
then the position of robot `i` after the round is `npos (s.pos i) (act K (rea K s) (o i) i)`:
the move from `i`'s old position, computed from the reanchored state `rea K s` and the
observation `o i`. -/
theorem step_pos {K : Finset ℕ} {s : St} {o : ℕ → Finset ℕ} (h : openS s ≠ ∅) (i : ℕ) :
    (step K s o).pos i = npos (s.pos i) (act K (rea K s) (o i) i) := by
  unfold step
  rw [ite_eq_right h]
  show npos ((rea K s).pos i) _ = _
  rw [(rea_frame K s).1]

/-- As long as a node is still open in `sT w t`, the round counter recorded in the state,
`(sT w t).tm`, equals the round `t` itself. -/
theorem sT_tm {t : ℕ} (h : openS (sT w t) ≠ ∅) : (sT w t).tm = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : openS (sT w t) ≠ ∅ := fun he => h (by unfold sT; rw [sT_closed he]; exact he)
    rw [sT_succ]
    unfold step
    rw [ite_eq_right h']
    show (rea _ _).tm + 1 = _
    rw [(rea_frame _ _).2.2.1, ih h']

/-- Every node address `p` visited in `sT w t` was actually occupied: for some round
`t' ≤ t` and some robot `l` in the team `Kw w`, `(sT w t').pos l = p`. -/
theorem sT_visited (t : ℕ) : ∀ p ∈ (sT w t).vis, ∃ t' ≤ t, ∃ l ∈ Kw w, (sT w t').pos l = p := by
  classical
  induction t with
  | zero =>
    intro p hp
    obtain ⟨l, hl⟩ := Kw_nonempty (w := w)
    have : p = [] := by simpa [sT, hT, stOf, St.init] using hp
    exact ⟨0, le_rfl, l, hl, this.symm⟩
  | succ t ih =>
    intro p hp
    have old : p ∈ (sT w t).vis → ∃ t' ≤ t + 1, ∃ l ∈ Kw w, (sT w t').pos l = p := fun h => by
      obtain ⟨t', ht, h⟩ := ih p h
      exact ⟨t', by omega, h⟩
    by_cases h : openS (sT w t) = ∅
    · refine old ?_
      have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed h]
      rwa [this] at hp
    · rw [sT_succ] at hp
      unfold step at hp
      rw [ite_eq_right h] at hp
      rcases mv_vis.1 hp with h' | ⟨l, hl, h'⟩
      · rw [(rea_frame _ _).2.1] at h'; exact old h'
      · refine ⟨t + 1, le_rfl, l, hl, ?_⟩
        rw [sT_succ, step_pos h, ← h', (rea_frame _ _).1]

/-- The bound on the number of rounds. -/
@[irreducible] noncomputable def bnd (w : GraphAgentInstance) : ℕ :=
  2 * ((w.n + w.team - 1) / w.team) +
    5 * ((MobilityMatters.Assemble.CollaborativeExploration.depth w) ^ 2 *
      (min (Nat.log2 (max 2 (MobilityMatters.Assemble.CollaborativeExploration.maxDegree w)))
        (Nat.log2 (max 2 w.team)) + 2)) + 2


/-- While a node is open, fewer than `bnd w` rounds have passed. -/
theorem lt_bnd (hw : w.H.IsTree) (hl : Function.Injective w.labels) {t : ℕ}
    (h : openS (sT w t) ≠ ∅) : t + 1 ≤ bnd w := by
  have h1 := tm_le (tree_chT hw) Kw_nonempty (sT_good hw t).1
  rw [sT_tm h] at h1
  have hK : (Kw w).card = w.team := by
    unfold Kw; rw [Finset.card_image_of_injective _ hl]; simp
  rw [hK] at h1
  have h2 := Nat.mul_le_mul_left ((MobilityMatters.Assemble.CollaborativeExploration.depth w) ^ 2)
    (Nat.add_le_add_right (min_le_min_left
      (Nat.log2 (max 2 (MobilityMatters.Assemble.CollaborativeExploration.maxDegree w)))
      (log2_le_log2 (le_max_right 2 w.team))) 2)
  unfold bnd
  omega

/-- **After `bnd w` rounds no node is open.** -/
theorem sT_done (hw : w.H.IsTree) (hl : Function.Injective w.labels) :
    openS (sT w (bnd w)) = ∅ := by
  by_contra h
  exact absurd (lt_bnd hw hl h) (Nat.not_succ_le_self _)

/-- After the round bound `bnd w`, the history is frozen: for every `j`,
`hT w (bnd w + j) = hT w (bnd w)`. The hypotheses that `w.H` is a tree and that the labels
`w.labels` are injective ensure that no node is open at round `bnd w`, so `sT_closed`
applies at every later round. -/
theorem hT_const (hw : w.H.IsTree) (hl : Function.Injective w.labels) (j : ℕ) :
    hT w (bnd w + j) = hT w (bnd w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : openS (sT w (bnd w + j)) = ∅ := by unfold sT; rw [ih]; exact sT_done hw hl
    exact (sT_closed h).trans ih

/-- The register of robot `l` at round `t` already occurs at some round `t' ≤ bnd w + 1`:
the registers stabilise once the history is frozen, under the same tree and injective-
labels hypotheses as `hT_const`. For `t ≤ bnd w + 1` one may take `t' = t`. -/
theorem regT_const (hw : w.H.IsTree) (hl : Function.Injective w.labels) (l t : ℕ) :
    ∃ t' ≤ bnd w + 1, regT w l t = regT w l t' := by
  by_cases h : t ≤ bnd w + 1
  · exact ⟨t, h, rfl⟩
  · refine ⟨bnd w + 1, le_rfl, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, t = bnd w + j + 1 := ⟨t - bnd w - 1, by omega⟩
    have h1 := hT_const hw hl j
    have h2 := hT_const hw hl (j + 1)
    have h3 := hT_const hw hl 1
    rw [← Nat.add_assoc] at h2
    simp only [regT, sT, h1, h2, h3]

/-- **The rule follows the run**: with the lights of the round `t`, the robot `l` computes its
register of the round `t + 1` and the port to its next node. -/
theorem rule_spec (hw : w.H.IsTree) (t : ℕ) {l : ℕ} (hl : l ∈ Kw w) (ar : ℕ → ℕ)
    (har : ∀ q, ar q = arr w (nodeOf w (rt w) ((sT w t).pos l)) q) :
    let x := nodeOf w (rt w) ((sT w t).pos l)
    let out := rule (w.G.degree x) ar l (regT w l t) ((Kw w).image fun j => (j, regT w j t))
    out.1 = regT w l (t + 1) ∧
      nodeOf w (rt w) ((sT w (t + 1)).pos l) = out.2.elim x (nxt w x) := by
  classical
  intro x out
  have hh : histNow (regT w l t) ((Kw w).image fun j => (j, regT w j t)) = hT w t := by
    cases t with
    | zero => simp [histNow, regT, hT]
    | succ t =>
      unfold histNow
      rw [ite_eq_right (by simp [regT, enc])]
      have h1 : histOf (regT w l (t + 1)) = hT w t := by simp [histOf, regT, dec_enc]
      have h2 : rndOf ((Kw w).image fun j => (j, regT w j (t + 1))) =
          (Kw w).image fun l => (l, chT w (rt w) ((stOf (hT w t)).pos l)) := by
        unfold rndOf
        rw [Finset.image_image]
        refine Finset.image_congr fun j _ => ?_
        simp [lastObs, regT, dec_enc, sT]
      rw [h1, h2]; rfl
  have hu : upsOf (regT w l t) = upL w (rt w) ((sT w t).pos l) := by
    cases t with
    | zero => simp [upsOf, regT, dec_zero, sT, hT, stOf, St.init, upL]
    | succ t => simp [upsOf, regT, dec_enc]
  have hK : ((Kw w).image fun j => (j, regT w j t)).image Prod.fst = Kw w := by
    rw [Finset.image_image]; exact Finset.image_id
  have hout : out = if openS (sT w t) = ∅ then
      (enc (hT w t, chT w (rt w) ((sT w t).pos l), upL w (rt w) ((sT w t).pos l)), none)
      else match act (Kw w) (rea (Kw w) (sT w t)) (chT w (rt w) ((sT w t).pos l)) l with
        | some q => (enc (hT w t, chT w (rt w) ((sT w t).pos l),
            ar q :: upL w (rt w) ((sT w t).pos l)), some q)
        | none => (enc (hT w t, chT w (rt w) ((sT w t).pos l),
            (upL w (rt w) ((sT w t).pos l)).tail), (upL w (rt w) ((sT w t).pos l)).head?) := by
    show rule _ _ _ _ _ = _
    unfold rule
    simp only [hh, hu, hK]
    rfl
  by_cases ho : openS (sT w t) = ∅
  · rw [hout, ite_eq_left ho]
    have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed ho]
    simp only [regT, this]
    exact ⟨trivial, rfl⟩
  · rw [hout, ite_eq_right ho]
    have hp : (sT w (t + 1)).pos l = npos ((sT w t).pos l)
        (act (Kw w) (rea (Kw w) (sT w t)) (chT w (rt w) ((sT w t).pos l)) l) := by
      rw [sT_succ, step_pos ho, oT_eq t l hl]
    simp only [regT, hp]
    cases ha : act (Kw w) (rea (Kw w) (sT w t)) (chT w (rt w) ((sT w t).pos l)) l with
    | some q => simp only [npos, upL, har]; exact ⟨trivial, rfl⟩
    | none =>
      have hnd := (sT_good hw t).1.w.nd _ ((sT_good hw t).1.w.hpos l hl)
      show enc _ = enc _ ∧ _
      cases hpp : (sT w t).pos l with
      | nil => simp [npos, upL, x, hpp]
      | cons q p =>
        rw [hpp] at hnd
        cases hnd with
        | child hp hq =>
          refine ⟨rfl, ?_⟩
          have := (nxt_arr w _ (mem_chT.1 hq).1).2
          simp only [npos, upL, List.tail_cons, List.head?_cons, Option.elim, x, hpp]
          exact this.symm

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

/-- **Every admitted run is the run of the team**: in round `t` each robot is at the node and has
the register that `sT` and `regT` say. -/
theorem engine_inv (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (bfdn.runProgram w.team).agents = w.team)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (bfdn.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) (t : ℕ) :
    ∀ i, (e.conf t i).1.1 = nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i))) ∧
      rd (lightE e t i) = (w.labels (Fin.cast h i), regT w (w.labels (Fin.cast h i)) t) := by
  have hnf : NoFaults (e.viewAs true) := hok.1
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  induction t with
  | zero =>
    intro i
    have h0i := congrFun h0 i
    have hr : parts_tree_global.initial.ok w.start := hw.2.2.2.2.1
    unfold lightE
    rw [h0i]
    exact ⟨hr _ _, rfl⟩
  | succ t ih =>
    intro i
    have ha : i ∈ e.sched t := by rw [show e.sched t = Set.univ from htime t]; trivial
    obtain ⟨s1, s2, -⟩ := engine_step t i (hnf t i) ha
    obtain ⟨p1, p2⟩ := ih i
    have hlights : (Finset.univ.image fun a => rd (lightE e t a)) =
        (Kw w).image fun j => (j, regT w j t) := by
      ext x
      simp only [Kw, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h a, ((ih a).2).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h.symm a, (ih _).2⟩
    have hl : w.labels (Fin.cast h i) ∈ Kw w := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    have hout : outV rule w.D (viewE e t i) =
        rule (w.G.degree (nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i)))))
          (arr w (nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i)))))
          (w.labels (Fin.cast h i)) (regT w (w.labels (Fin.cast h i)) t)
          ((Kw w).image fun j => (j, regT w j t)) := by
      unfold outV
      rw [lights_viewE, hlights, ← p1]
      have p2' : rd (viewE e t i).own = _ := p2
      rw [p2']
      rfl
    obtain ⟨r1, r2⟩ := rule_spec htree t hl _ (fun _ => rfl)
    rw [s1, s2, hout, p1, p2]
    exact ⟨r2.symm, by rw [r1]⟩

/-- **Every admitted run explores within `bnd w` rounds.** -/
theorem explores (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (bfdn.runProgram w.team).agents = w.team)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (bfdn.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e) (bnd w) := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  intro v
  obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
  have hv := (sT_good htree (bnd w)).1.w.complete (sT_done htree hw.2.1) hp
  obtain ⟨t, ht, l, hl, rfl⟩ := sT_visited (bnd w) p hv
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
  exact ⟨t, ht, Fin.cast h.symm a, (engine_inv hw h htime h0 hok t _).1⟩

end

/-- **The registers are bounded** on every instance: the history stops when the map is complete. -/
theorem regBounded {w : GraphAgentInstance}
    (hw : parts_tree_global.instanceOk axes_tree_global w) :
    parts_tree_global.RegBoundedOn axes_tree_global w (bfdn.runProgram w.team) := by
  refine ⟨(Finset.range (bnd w + 2) ×ˢ Kw w).sup fun x => Nat.size (regT w x.2 x.1), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  have h1 := congrArg Prod.snd (engine_inv hw h htime h0 hok t i).2
  obtain ⟨t', ht', h2⟩ := regT_const hw.2.2.2.2.2.1 hw.2.1 (w.labels (Fin.cast h i)) t
  have h3 : (rd (lightE e t i)).2 = regT w (w.labels (Fin.cast h i)) t' := h1.trans h2
  show Nat.size ((rd (lightE e t i)).2) ≤ _
  rw [h3]
  exact Finset.le_sup (f := fun x : ℕ × ℕ => Nat.size (regT w x.2 x.1))
    (b := (t', w.labels (Fin.cast h i)))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)

/-- The trivial one-node, one-robot instance `oneInst` satisfies the instance conditions
`parts_tree_global.instanceOk axes_tree_global oneInst` of the variant. -/
theorem oneInst_ok : parts_tree_global.instanceOk axes_tree_global oneInst :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.oneInst_instanceOk_tree_global

/-- **Row `obligation_Cosson2023BFDN_tree_global_1`** ([Cosson2023BFDN] Theorem 1, p. 4): a team of
`k` robots explores every tree with `n` nodes, depth `D` and maximum degree `Δ` in
`2 ⌈n / k⌉ + O(D² (min (log Δ) (log k) + 2))` rounds. -/
theorem obligation_Cosson2023BFDN_tree_global_1_at_model :
    Claims.collaborative_exploration.obligation_Cosson2023BFDN_tree_global_1_at_model := by
  let ua : parts_tree_global.UniformAlgo := ⟨bfdn, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨oneInst, (composeU_admits _ _ _ _ ua _).2 oneInst_ok⟩, 5, ?_⟩
  intro w hadm
  have hw : parts_tree_global.instanceOk axes_tree_global w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (bfdn.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB : parts_tree_global.TimeBound axes_tree_global (bfdn.runAlgorithm w.team) w hag
      (bnd w) := by
    intro e htime h0 hok
    exact ⟨bnd w, Nat.le_add_left _ _, explores hw hag htime h0 hok⟩
  refine ⟨⟨hag, ⟨fun h => absurd h (by decide), regBounded hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h e htime h0 hok => ⟨_, explores hw h htime h0 hok⟩⟩, ⟨hag, _, hTB⟩, ?_⟩
  refine (leastTime_le hag _ hTB).trans ?_
  show bnd w ≤ 2 * ((w.n + w.team - 1) / w.team) +
    5 * ((depth w) ^ 2 * (min (Nat.log2 (max 2 (maxDegree w))) (Nat.log2 (max 2 w.team)) + 2)) + 5
  unfold bnd
  omega

end MobilityMatters.Survey.CollaborativeExploration.Rows.Bfdn

