module

public import MobilityMatters.Assemble.CollaborativeExploration
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Infix
public import Mathlib.Logic.Encodable.Basic

@[expose] public section

/-!
# Port-tree facts and the shared-history program of collaborative exploration (hub task #6341)

One copy of the declarations that the row files `Rows/TreeGlobal/Bfdn`,
`Rows/TreeGlobal/Fraigniaud`, `Rows/TreeGlobal/Potential`, `Rows/TreeAsyncGlobal/Bfdn` and
`Lemmas/PolylogGame` repeated. The tree facts are those copied from
`Survey/Dispersion/TreeRootedLogN/Tree.lean` (not imported: it would take the closure over 60).
-/

namespace MobilityMatters.Survey.CollaborativeExploration.PortTree

open MobilityMatters.Assemble.GraphAgents

/-! ## The nodes of a port tree and the port tree of an instance -/

/-- **The nodes of a port tree**: a node is the list of the child ports on its path from the root
(last port first); `ch p` is the set of the child ports of the node `p`. -/
inductive Nd (ch : List ℕ → Finset ℕ) : List ℕ → Prop
  | root : Nd ch []
  | child {q : ℕ} {p : List ℕ} : Nd ch p → q ∈ ch p → Nd ch (q :: p)

/-- The bounds of the port tree: `n` nodes, depth `D`. -/
structure Tree (ch : List ℕ → Finset ℕ) (n D : ℕ) : Prop where
  card : ∀ F : Finset (List ℕ), (∀ p ∈ F, Nd ch p) → F.card ≤ n
  depth : ∀ p, Nd ch p → p.length ≤ D

/-- The node a robot at `x` reaches through the port `q`; it stays when `x` has no port `q`. -/
def nxt (w : GraphAgentInstance) (x : Fin w.n) (q : ℕ) : Fin w.n :=
  if h : q < w.D then (if q < w.G.degree x then w.G.nbr x ⟨q, h⟩ else x) else x

/-- The arrival port that a robot at `x` sees at the port `q`. -/
def arr (w : GraphAgentInstance) (x : Fin w.n) (q : ℕ) : ℕ :=
  if h : q < w.D then (if q < w.G.degree x then w.G.rev x ⟨q, h⟩ else ⟨q, h⟩ : Fin w.D).val else 0

/-- The node of the graph at the end of a port path from the root `r`. -/
def nodeOf (w : GraphAgentInstance) (r : Fin w.n) : List ℕ → Fin w.n
  | [] => r
  | q :: p => nxt w (nodeOf w r p) q

/-- The ports that lead back to the root along a port path, the last one first. -/
def upL (w : GraphAgentInstance) (r : Fin w.n) : List ℕ → List ℕ
  | [] => []
  | q :: p => arr w (nodeOf w r p) q :: upL w r p

/-- The child ports of a node: all its ports but the one towards the root. -/
def chOf (deg : ℕ) (ups : List ℕ) : Finset ℕ :=
  (Finset.range deg).filter fun q => ups.head? ≠ some q

/-- The child ports of the port tree of the instance. -/
def chT (w : GraphAgentInstance) (r : Fin w.n) (p : List ℕ) : Finset ℕ :=
  chOf (w.G.degree (nodeOf w r p)) (upL w r p)

/-- When `h : q < w.G.degree x`, the port `q` is a valid port at `x`, so `nxt w x q` is the neighbour `w.G.nbr x ⟨q, h.trans_le (w.G.degree_le x)⟩` through that port (viewed as a port in `Fin w.D`). -/
theorem nxt_eq (w : GraphAgentInstance) (x : Fin w.n) {q : ℕ} (h : q < w.G.degree x) :
    nxt w x q = w.G.nbr x ⟨q, h.trans_le (w.G.degree_le x)⟩ := by
  unfold nxt; rw [dite_eq_left (h.trans_le (w.G.degree_le x)), ite_eq_left h]

/-- When `h : q < w.G.degree x`, the port `q` is a valid port at `x`, so `arr w x q` is the value of the arrival port `w.G.rev x ⟨q, h.trans_le (w.G.degree_le x)⟩`, the port at the neighbour through which a robot arriving via `q` entered. -/
theorem arr_eq (w : GraphAgentInstance) (x : Fin w.n) {q : ℕ} (h : q < w.G.degree x) :
    arr w x q = (w.G.rev x ⟨q, h.trans_le (w.G.degree_le x)⟩).val := by
  unfold arr; rw [dite_eq_left (h.trans_le (w.G.degree_le x)), ite_eq_left h]

/-- When `h : q < w.G.degree x`, the port `q` is a valid port at `x`, so moving through it reaches an adjacent node: `x` and `nxt w x q` are adjacent in `w.H`. -/
theorem nxt_adj (w : GraphAgentInstance) (x : Fin w.n) {q : ℕ} (h : q < w.G.degree x) :
    w.H.Adj x (nxt w x q) :=
  (w.compat _ _).2 ⟨_, h, (nxt_eq w x h).symm⟩

/-- Distinct valid ports at `x` lead to distinct neighbours: if `h : q < w.G.degree x` and `h' : q' < w.G.degree x` and `nxt w x q = nxt w x q'`, then `q = q'`. -/
theorem nxt_inj (w : GraphAgentInstance) (x : Fin w.n) {q q' : ℕ} (h : q < w.G.degree x)
    (h' : q' < w.G.degree x) (he : nxt w x q = nxt w x q') : q = q' := by
  by_contra hne
  rw [nxt_eq w x h, nxt_eq w x h'] at he
  exact w.G.nbr_inj x _ _ h h' (fun e => hne (congrArg Fin.val e)) he

/-- The arrival port leads back. -/
theorem nxt_arr (w : GraphAgentInstance) (x : Fin w.n) {q : ℕ} (h : q < w.G.degree x) :
    arr w x q < w.G.degree (nxt w x q) ∧ nxt w (nxt w x q) (arr w x q) = x := by
  have h1 : arr w x q < w.G.degree (nxt w x q) := by
    rw [arr_eq w x h, nxt_eq w x h]; exact w.G.rev_valid x _ h
  refine ⟨h1, ?_⟩
  rw [nxt_eq w _ h1]
  have h2 := w.G.rev_spec x ⟨q, h.trans_le (w.G.degree_le x)⟩ h
  convert h2 using 2
  · exact nxt_eq w x h
  · exact Fin.ext (arr_eq w x h)

/-- `q` is a child port of the port-tree node `p` (from root `r` in instance `w`) exactly when `q < w.G.degree (nodeOf w r p)` — it is a port at the node reached by `p` — and `(upL w r p).head? ≠ some q`, i.e. `q` is not the first port of the path back towards the root. -/
theorem mem_chT {w : GraphAgentInstance} {r : Fin w.n} {p : List ℕ} {q : ℕ} :
    q ∈ chT w r p ↔ q < w.G.degree (nodeOf w r p) ∧ (upL w r p).head? ≠ some q := by
  simp [chT, chOf]

/-- In a tree a node has one neighbour closer to the root. -/
theorem closer_unique {V : Type} {H : SimpleGraph V} (hT : H.IsTree) {r u a b : V}
    (ha : H.Adj a u) (hb : H.Adj b u) (hda : H.dist r u = H.dist r a + 1)
    (hdb : H.dist r u = H.dist r b + 1) : a = b := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r a
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r b
  have h1 : (p.concat ha).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hp, hda])
  have h2 : (q.concat hb).IsPath :=
    SimpleGraph.Walk.isPath_of_length_eq_dist _ (by rw [SimpleGraph.Walk.length_concat, hq, hdb])
  have h3 := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r u).elim ⟨_, h1⟩ ⟨_, h2⟩)
  exact (SimpleGraph.Walk.concat_inj h3).1

section
variable {w : GraphAgentInstance} {r : Fin w.n}

/-- In a tree `hT : w.H.IsTree`, a node `p` of the port tree (`hp : Nd (chT w r) p`) lies at distance `p.length` from the root `r`; the second component records the same for the tail `p.tail`, the node one step back along the path. -/
theorem dist_nodeOf_aux (hT : w.H.IsTree) {p : List ℕ} (hp : Nd (chT w r) p) :
    w.H.dist r (nodeOf w r p) = p.length ∧ w.H.dist r (nodeOf w r p.tail) = p.tail.length := by
  induction hp with
  | root => simp [nodeOf]
  | @child q p hp hq ih =>
    obtain ⟨hq, hh⟩ := mem_chT.1 hq
    obtain ⟨ih, ih'⟩ := ih
    refine ⟨?_, ih⟩
    have hadj := nxt_adj w _ hq
    show w.H.dist r (nxt w (nodeOf w r p) q) = _
    rcases hT.dist_eq_dist_add_one_of_adj r hadj with h | h
    · exfalso
      cases hp with
      | root => simp [nodeOf] at h
      | @child q' p' hp' hq' =>
        obtain ⟨hq', -⟩ := mem_chT.1 hq'
        obtain ⟨h1, h2⟩ := nxt_arr w _ hq'
        have hadj' := nxt_adj w _ hq'
        rw [List.tail_cons] at ih'
        have h3 : w.H.dist r (nodeOf w r (q' :: p')) = w.H.dist r (nodeOf w r p') + 1 := by
          rw [ih, ih', List.length_cons]
        have h4 := closer_unique hT hadj.symm hadj' h h3
        apply hh
        show some (arr w (nodeOf w r p') q') = some q
        rw [nxt_inj w (nodeOf w r (q' :: p')) h1 hq (h2.trans h4.symm)]
    · rw [h, ih, List.length_cons]

/-- **Child ports lead away from the root**: a node of the port tree is as deep as its path. -/
theorem dist_nodeOf (hT : w.H.IsTree) {p : List ℕ} (hp : Nd (chT w r) p) :
    w.H.dist r (nodeOf w r p) = p.length := (dist_nodeOf_aux hT hp).1

/-- In a tree `hT : w.H.IsTree`, the port path determines the node: if `p` and `p'` are port-tree nodes (`hp` and `hp'`) and `nodeOf w r p = nodeOf w r p'`, then `p = p'`. -/
theorem nodeOf_inj (hT : w.H.IsTree) {p p' : List ℕ} (hp : Nd (chT w r) p)
    (hp' : Nd (chT w r) p') (h : nodeOf w r p = nodeOf w r p') : p = p' := by
  induction hp generalizing p' with
  | root =>
    have := dist_nodeOf hT hp'
    rw [← h] at this
    simp only [nodeOf, SimpleGraph.dist_self] at this
    exact (List.length_eq_zero_iff.1 this.symm).symm
  | @child q p hp hq ih =>
    have h1 := dist_nodeOf hT (Nd.child hp hq)
    have h2 := dist_nodeOf hT hp'
    have h3 := dist_nodeOf hT hp
    cases hp' with
    | root => rw [← h, h1] at h2; simp at h2
    | @child q' p' hp' hq' =>
      have h4 := dist_nodeOf hT hp'
      rw [← h, h1] at h2
      simp only [List.length_cons] at h1 h2
      have a1 := nxt_adj w _ (mem_chT.1 hq).1
      have a2 := nxt_adj w _ (mem_chT.1 hq').1
      have h5 : nodeOf w r p = nodeOf w r p' := by
        refine closer_unique (r := r) hT a1 ?_ ?_ ?_
        · change w.H.Adj _ (nodeOf w r (q :: p)); rw [h]; exact a2
        · change w.H.dist r (nodeOf w r (q :: p)) = _; omega
        · change w.H.dist r (nodeOf w r (q :: p)) = _; omega
      have h6 := ih hp' h5
      subst h6
      rw [nxt_inj w _ (mem_chT.1 hq).1 (mem_chT.1 hq').1 h]

/-- In a tree `hT : w.H.IsTree`, every node `v` is reached from the root `r` by some port-tree node `p`: there is `p` with `Nd (chT w r) p` and `nodeOf w r p = v`. -/
theorem nodeOf_surj (hT : w.H.IsTree) (v : Fin w.n) : ∃ p, Nd (chT w r) p ∧ nodeOf w r p = v := by
  obtain ⟨W⟩ := hT.connected r v
  have key : ∀ {a b : Fin w.n}, w.H.Walk a b → (∃ p, Nd (chT w r) p ∧ nodeOf w r p = a) →
      ∃ p, Nd (chT w r) p ∧ nodeOf w r p = b := by
    intro a b W
    induction W with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨p, hp, rfl⟩
      apply ih
      obtain ⟨q, hq, rfl⟩ := (w.compat _ _).1 h
      by_cases hh : (upL w r p).head? = some q.val
      · cases hp with
        | root => simp [upL] at hh
        | @child q' p' hp' hq' =>
          refine ⟨p', hp', ?_⟩
          simp only [upL, List.head?_cons, Option.some.injEq] at hh
          obtain ⟨-, h2⟩ := nxt_arr w _ (mem_chT.1 hq').1
          rw [hh] at h2
          rw [← nxt_eq w (nodeOf w r (q' :: p')) hq]
          exact h2.symm
      · exact ⟨q.val :: p, .child hp (mem_chT.2 ⟨hq, hh⟩), nxt_eq w _ hq⟩
  exact key W ⟨[], .root, rfl⟩

end

section
variable {w : GraphAgentInstance}

/-- **The port tree of a tree instance** has at most `n` nodes and the depth of the instance. -/
theorem tree_chT (hT : w.H.IsTree) :
    Tree (chT w (w.start ⟨0, w.hteam⟩)) w.n
      (MobilityMatters.Assemble.CollaborativeExploration.depth w) := by
  refine ⟨?_, ?_⟩
  · intro F hF
    have := Finset.card_le_card_of_injOn (s := F) (t := Finset.univ)
      (nodeOf w (w.start ⟨0, w.hteam⟩)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (fun p hp p' hp' h => nodeOf_inj hT (hF p hp) (hF p' hp') h)
    simpa using this
  · intro p hp
    rw [← dist_nodeOf hT hp]
    exact Finset.le_sup (f := fun v => w.H.dist (w.start ⟨0, w.hteam⟩) v) (Finset.mem_univ _)

end

/-! ## Tree and port facts copied from `Dispersion/TreeRootedLogN/Tree.lean` -/

/-- A shortest walk from `r` to `u` does not visit a node `v ≠ u` that is not closer to `r`. -/
theorem tree_not_mem_support {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r u v : V} (p : G.Walk r u)
    (hp : p.length = G.dist r u) (hv : v ≠ u) (hd : G.dist r u ≤ G.dist r v) :
    v ∉ p.support := by
  intro h
  have h1 := congrArg SimpleGraph.Walk.length (p.take_spec h)
  rw [SimpleGraph.Walk.length_append] at h1
  have h2 : (p.dropUntil v h).length ≠ 0 := fun h0 =>
    hv (SimpleGraph.Walk.eq_of_length_eq_zero h0)
  have h3 := SimpleGraph.dist_le (p.takeUntil v h)
  omega

/-- In a tree, a node has at most one neighbour one level closer to `r`. -/
theorem tree_parent_unique {V : Type*} [DecidableEq V] {G : SimpleGraph V} (ht : G.IsTree) {r v x y : V}
    (hx : G.Adj x v) (hy : G.Adj y v) (hdx : G.dist r x + 1 = G.dist r v)
    (hdy : G.dist r y + 1 = G.dist r v) : x = y := by
  obtain ⟨px, hpx, hlx⟩ := ht.connected.exists_path_of_dist r x
  obtain ⟨py, hpy, hly⟩ := ht.connected.exists_path_of_dist r y
  have nx : v ∉ px.support := tree_not_mem_support px hlx hx.ne.symm (by omega)
  have ny : v ∉ py.support := tree_not_mem_support py hly hy.ne.symm (by omega)
  have he := @Subsingleton.elim _ (ht.isAcyclic.subsingleton_path r v)
    ⟨px.concat hx, hpx.concat nx hx⟩ ⟨py.concat hy, hpy.concat ny hy⟩
  have he' := congrArg Subtype.val he
  obtain ⟨h, -⟩ := SimpleGraph.Walk.concat_inj he'
  exact h

/-- In a tree, adjacent nodes are on consecutive levels. -/
theorem tree_adj_dist {V : Type*} [DecidableEq V] {G : SimpleGraph V} (ht : G.IsTree) (r : V) {u v : V}
    (h : G.Adj u v) : G.dist r v = G.dist r u + 1 ∨ G.dist r u = G.dist r v + 1 := by
  have huv : G.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h
  have hvu : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
  have t1 : G.dist r v ≤ G.dist r u + G.dist u v := ht.connected.dist_triangle
  have t2 : G.dist r u ≤ G.dist r v + G.dist v u := ht.connected.dist_triangle
  by_cases heq : G.dist r u = G.dist r v
  · exfalso
    obtain ⟨pu, hpu, hlu⟩ := ht.connected.exists_path_of_dist r u
    obtain ⟨pv, hpv, hlv⟩ := ht.connected.exists_path_of_dist r v
    have nu : v ∉ pu.support := tree_not_mem_support pu hlu h.ne.symm (by omega)
    have he := @Subsingleton.elim _ (ht.isAcyclic.subsingleton_path r v)
      ⟨pu.concat h, hpu.concat nu h⟩ ⟨pv, hpv⟩
    have he' := congrArg (fun q => (Subtype.val q).length) he
    simp only [SimpleGraph.Walk.length_concat] at he'
    omega
  · omega

/-- The last step of a shortest walk from `v` down to a node `u ≠ v` of its subtree. -/
theorem tree_last_step {V : Type*} {G : SimpleGraph V} (hc : G.Connected) {r v u : V}
    (hu : G.dist r u = G.dist r v + G.dist v u) (hne : u ≠ v) :
    ∃ y, G.Adj y u ∧ G.dist r y + 1 = G.dist r u ∧ G.dist r y = G.dist r v + G.dist v y := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist u v
  cases w with
  | nil => exact absurd rfl hne
  | @cons _ y _ h w' =>
    refine ⟨y, h.symm, ?_⟩
    rw [SimpleGraph.Walk.length_cons] at hw
    have h1 := SimpleGraph.dist_le w'
    have h2 : G.dist r y ≤ G.dist r v + G.dist v y := hc.dist_triangle
    have h3 : G.dist r u ≤ G.dist r y + G.dist y u := hc.dist_triangle
    have h4 : G.dist y u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr h.symm
    have h5 : G.dist v y = G.dist y v := SimpleGraph.dist_comm
    have h6 : G.dist u v = G.dist v u := SimpleGraph.dist_comm
    omega

/-- The way back along a port: `rev` of the reverse port is the port. -/
theorem rev_rev (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : w.G.rev (w.G.nbr v p) (w.G.rev v p) = p := by
  have hq := w.G.rev_valid v p hp
  have hspec := w.G.rev_spec v p hp
  have h1 := w.G.rev_valid (w.G.nbr v p) (w.G.rev v p) hq
  have h2 := w.G.rev_spec (w.G.nbr v p) (w.G.rev v p) hq
  rw [hspec] at h1 h2
  by_contra hne
  exact w.G.nbr_inj v _ p h1 hp hne h2

/-- A valid port leads to an adjacent node. -/
theorem adj_nbr (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D)
    (hp : p.val < w.G.degree v) : w.H.Adj v (w.G.nbr v p) := by
  exact (w.compat v _).mpr ⟨p, hp, rfl⟩

/-- Only the root has depth `0`. -/
theorem dist_eq_zero_iff (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n) :
    w.H.dist root v = 0 ↔ v = root := by
  rw [htree.connected.dist_eq_zero_iff]
  exact eq_comm

/-- In a tree, the neighbours of `v` are one level above or one level below it. -/
theorem adj_dist (w : GraphAgentInstance) (htree : w.H.IsTree) (root u v : Fin w.n)
    (h : w.H.Adj u v) :
    w.H.dist root v = w.H.dist root u + 1 ∨ w.H.dist root u = w.H.dist root v + 1 := by
  exact tree_adj_dist htree root h

/-- A node other than the root has a parent port. -/
theorem exists_upPort (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (hv : v ≠ root) : ∃ p : Fin w.D, p.val < w.G.degree v ∧
      w.H.dist root (w.G.nbr v p) + 1 = w.H.dist root v := by
  have hs' : w.H.dist root v = w.H.dist root root + w.H.dist root v := by
    rw [SimpleGraph.dist_self, Nat.zero_add]
  obtain ⟨y, hy, hd, -⟩ := tree_last_step htree.connected hs' hv
  obtain ⟨p, hp, hpy⟩ := (w.compat v y).mp hy.symm
  exact ⟨p, hp, hpy ▸ hd⟩

/-- The parent port is unique. -/
theorem upPort_unique (w : GraphAgentInstance) (htree : w.H.IsTree) (root v : Fin w.n)
    (p q : Fin w.D) (hp : p.val < w.G.degree v) (hq : q.val < w.G.degree v)
    (hp' : w.H.dist root (w.G.nbr v p) + 1 = w.H.dist root v)
    (hq' : w.H.dist root (w.G.nbr v q) + 1 = w.H.dist root v) : p = q := by
  have he : w.G.nbr v p = w.G.nbr v q :=
    tree_parent_unique htree (adj_nbr w v p hp).symm (adj_nbr w v q hq).symm hp' hq'
  by_contra hne
  exact w.G.nbr_inj v p q hp hq hne he

/-! ## The shared history, the registers and their codes -/

/-- One round of the history: the pairs of a label and the child ports that robot saw. -/
abbrev Rnd := Finset (ℕ × Finset ℕ)

/-- The content of a register. -/
abbrev Pay := List Rnd × Finset ℕ × List ℕ

/-- The register contents `Pay` are countable, so there is an injective encoding `f : Pay → ℕ` of a register content as a natural number. -/
theorem exists_enc : ∃ f : Pay → ℕ, Function.Injective f := Countable.exists_injective_nat Pay


/-- The code of a register; `0` is the empty register. -/
noncomputable def enc (p : Pay) : ℕ := exists_enc.choose p + 1

open Classical in
/-- The content of a register. -/
noncomputable def dec (n : ℕ) : Option Pay := if h : ∃ p, enc p = n then some h.choose else none


/-- Decoding the code of a register content recovers it: `dec (enc p) = some p` for every `p : Pay`. -/
theorem dec_enc (p : Pay) : dec (enc p) = some p := by
  have h : ∃ p', enc p' = enc p := ⟨p, rfl⟩
  unfold dec
  rw [dite_eq_left h]
  exact congrArg some (exists_enc.choose_spec (Nat.succ_injective h.choose_spec))


/-- `0` is the code of no register content (`enc` is always a successor), so decoding it gives `none`. -/
theorem dec_zero : dec 0 = none := by
  unfold dec
  rw [dite_eq_right]
  rintro ⟨p, h⟩; simp [enc] at h

/-- What the register `n` says about the last round. -/
noncomputable def lastObs (n : ℕ) : Finset ℕ := (dec n).elim ∅ fun p => p.2.1

/-- The history in the register `n`. -/
noncomputable def histOf (n : ℕ) : List Rnd := (dec n).elim [] fun p => p.1

/-- The ports towards the root in the register `n`. -/
noncomputable def upsOf (n : ℕ) : List ℕ := (dec n).elim [] fun p => p.2.2

open Classical in
/-- The child ports robot `j` saw in a round of the history. -/
noncomputable def obsOf (R : Rnd) (j : ℕ) : Finset ℕ :=
  if h : ∃ o, (j, o) ∈ R then h.choose else ∅


/-- Taking first components of the pairs `(l, f l)` for `l ∈ K` recovers `K`: the image of the pair image under `Prod.fst` is `K`. -/
theorem image_fst_pair (K : Finset ℕ) (f : ℕ → Finset ℕ) :
    (K.image fun l => (l, f l)).image Prod.fst = K := by
  rw [Finset.image_image]; exact Finset.image_id


/-- Decoding a recorded round recovers the child ports of a label: for i in K, obsOf of the round K.image fun l => (l, f l) at i is f i. The round contains the pair (i, f i), so the choice in obsOf picks an observation for i, and the pair equality forces that observation to be f i. -/
theorem obsOf_pair (K : Finset ℕ) (f : ℕ → Finset ℕ) {i : ℕ} (hi : i ∈ K) :
    obsOf (K.image fun l => (l, f l)) i = f i := by
  have h : ∃ o, (i, o) ∈ K.image fun l => (l, f l) := ⟨f i, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
  unfold obsOf
  rw [dite_eq_left h]
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 h.choose_spec
  rw [Prod.mk.injEq] at hl
  rw [← hl.2, hl.1]

/-! ## The lights, the port graph of one node and the team -/

/-- The label and the register of a light. -/
def rd {D : ℕ} (m : GraphAgentMem 1 D (RegType true)) : ℕ × ℕ := (m.label.getD 0, m.reg)

open MobilityMatters.Graphs.AgentsRound in
/-- The action that leaves through the port `q`. -/
def toAct (D : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some q => if h : q < D then .leave ⟨q, h⟩ else .stay

open MobilityMatters.Graphs.AgentsRound in
/-- The port graph with one node and no ports. -/
def onePort : PortGraph (Fin 1) 0 where
  degree := fun _ => 0
  degree_le := fun _ => le_rfl
  nbr := fun v _ => v
  nbr_inj := fun _ _ _ hp => absurd hp (Nat.not_lt_zero _)
  rev := fun _ p => p
  rev_valid := fun _ _ hp => absurd hp (Nat.not_lt_zero _)
  rev_spec := fun _ _ hp => absurd hp (Nat.not_lt_zero _)

/-- One node and one robot: an instance of the variant. -/
def oneInst : GraphAgentInstance where
  n := 1
  D := 0
  G := onePort
  H := ⊥
  hAdj := fun _ _ => isFalse (by simp)
  compat := fun v w => by
    constructor
    · intro h; simp at h
    · rintro ⟨p, -, -⟩; exact p.elim0
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0
  labelsVisible := true

/-- The root of the instance. -/
def rt (w : GraphAgentInstance) : Fin w.n := w.start ⟨0, w.hteam⟩

/-- The labels of the team. -/
def Kw (w : GraphAgentInstance) : Finset ℕ := Finset.univ.image w.labels

/-- The label set Kw w of the team is nonempty: the label w.labels of the first agent, indexed by 0 with proof w.hteam : 1 <= w.team, belongs to Kw w, as the image of Finset.univ under w.labels. -/
theorem Kw_nonempty {w : GraphAgentInstance} : (Kw w).Nonempty :=
  ⟨w.labels ⟨0, w.hteam⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩

/-! ## Suffixes of node addresses -/

/-- A proper suffix can be lengthened by one element: if p is a suffix of a and p != a, then a has at least one more element before p, so some q satisfies (q :: p) <:+ a, with q the element immediately before the occurrence of p in a. -/
theorem suffix_strict {p a : List ℕ} (h : p <:+ a) (hne : p ≠ a) : ∃ q, (q :: p) <:+ a := by
  obtain ⟨l, rfl⟩ := h
  rcases List.eq_nil_or_concat l with rfl | ⟨l', q, rfl⟩
  · simp at hne
  · exact ⟨q, l', by simp⟩

/-- If `p` is a suffix of `a` (`h : p <:+ a`) and `p ≠ a`, then `p` is a suffix of `a.tail`, i.e. of `a` with its first element dropped. -/
theorem suffix_tail {p a : List ℕ} (h : p <:+ a) (hne : p ≠ a) : p <:+ a.tail := by
  cases a with
  | nil => simpa using h
  | cons x a =>
    rcases List.suffix_cons_iff.1 h with h | h
    · exact absurd h hne
    · exact h

/-- Suffixes of a of the same length are equal: if p and r are both suffixes of a and p.length = r.length, then p = r. -/
theorem suffix_unique {p r a : List ℕ} (h : p <:+ a) (h' : r <:+ a) (hl : p.length = r.length) :
    p = r :=
  (List.suffix_of_suffix_length_le h h' hl.le).eq_of_length hl

/-- A child address `e :: v` is not a suffix of the address `v` of its parent (any letter type). -/
theorem not_cons_suffix {α : Type*} (e : α) (v : List α) : ¬ e :: v <:+ v := fun h => by
  have := h.length_le
  simp at this

open MobilityMatters.Graphs.AgentsRound in
/-- The node an agent at `x` reaches with an action: the neighbour through a valid port, else `x`. -/
def mvNode (w : GraphAgentInstance) (x : Fin w.n) : AgentAct (Fin w.D) → Fin w.n
  | .leave q => if q.val < w.G.degree x then w.G.nbr x q else x
  | _ => x

end MobilityMatters.Survey.CollaborativeExploration.PortTree
