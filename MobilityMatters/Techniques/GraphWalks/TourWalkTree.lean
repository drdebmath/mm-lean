module

public import MobilityMatters.Techniques.GraphWalks.TourWalkRing

@[expose] public section

/-!
# The tour walker on a tree: every agent is settled after `2 k` rounds

An **arc** is a node with one of its ports.  In the tour rule a walker that entered `u` by the
port `r` leaves by `(r + 1) mod deg u`; the arc it takes next is a function of the arc it took
(`Succ`), and an injective one (`succ_inj`).

**No arc twice in `2 (n - 1)` steps** (`arcs_distinct`).  If a tour repeats an arc, it repeats its
first arc, after a least period `L`; the arcs of one period are closed under reversal (an arc
`v → u` of a tree is a bridge, so the tour, which comes back to `v` from `u`, crosses it back:
`rev_mem`), hence under "the next port" (`next_mem`), hence they hold every port of every node
they touch, and (connected graph) every arc (`orbit_all`).  There are `∑ deg = 2 (n - 1)` arcs
(`card_arcs`), so `L ≥ 2 (n - 1)`.

**The time** (`Run.all_settled_tree`).  A walker not settled at round `t = 2 k - 2` stood on the
nodes `S = {x 0, …, x (t - 1)}`, each holding another settled agent, so `|S| ≤ k - 1`
(`Run.card_passed_le`); its `t - 1` steps inside `S` take distinct arcs, so `S` has at least
`t - 1` ordered pairs of adjacent nodes, while a connected subset of a tree has at most
`2 (|S| - 1)` (`pairs_le_tree`): `2 k - 3 ≤ 2 k - 4`, impossible.
-/

namespace MobilityMatters.Survey.Dispersion.TourWalkTree

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.TourWalk

/-! ## Connected subsets of a tree -/

/-- **In an acyclic graph, a set of nodes connected within itself has at most `2 (|S| - 1)`
ordered pairs of adjacent nodes.** -/
theorem pairs_le_tree {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hacyc : H.IsAcyclic) (S : Finset V) (r : V) (hr : r ∈ S)
    (hconnS : ∀ v ∈ S, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ H.Adj x y) r v) :
    (Finset.univ.filter
      (fun x : V × V => x.1 ∈ S ∧ x.2 ∈ S ∧ H.Adj x.1 x.2)).card ≤ 2 * (S.card - 1) := by
  let G' := H.induce (S : Set V)
  have hreach : ∀ v, Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ H.Adj x y) r v →
      ∀ hv : v ∈ S, G'.Reachable ⟨r, hr⟩ ⟨v, hv⟩ := by
    intro v hrv
    induction hrv with
    | refl => intro _; exact SimpleGraph.Reachable.refl _
    | tail _ hbc ih =>
      intro hc
      obtain ⟨hb, -, hadj⟩ := hbc
      exact (ih hb).trans (SimpleGraph.Adj.reachable (G := G') (u := ⟨_, hb⟩) (v := ⟨_, hc⟩) hadj)
  have hconn : G'.Connected := by
    have : Nonempty (S : Set V) := ⟨⟨r, hr⟩⟩
    exact ⟨fun a b => (hreach a.1 (hconnS a.1 a.2) a.2).symm.trans
      (hreach b.1 (hconnS b.1 b.2) b.2)⟩
  have htree : G'.IsTree := ⟨hconn, hacyc.induce _⟩
  have h1 := htree.card_edgeFinset
  have h2 := G'.two_mul_card_edgeFinset
  have h3 : (Finset.univ.filter
      (fun x : V × V => x.1 ∈ S ∧ x.2 ∈ S ∧ H.Adj x.1 x.2)) =
      (Finset.univ.filter (fun x : ↥(S : Set V) × ↥(S : Set V) =>
        G'.Adj x.1 x.2)).image (fun x => (x.1.1, x.2.1)) := by
    ext ⟨a, b⟩
    constructor
    · intro h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact Finset.mem_image.2 ⟨(⟨a, h.1⟩, ⟨b, h.2.1⟩),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, h.2.2⟩, rfl⟩
    · intro h
      obtain ⟨⟨⟨a', ha⟩, ⟨b', hb⟩⟩, hx, he⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨ha, hb, hx⟩
  rw [h3]
  refine Finset.card_image_le.trans ?_
  have hS : Fintype.card (S : Set V) = S.card := by simp
  have : (Finset.univ.filter (fun x : ↥(S : Set V) × ↥(S : Set V) =>
      G'.Adj x.1 x.2)).card = 2 * G'.edgeFinset.card := by
    rw [h2]
  rw [this]
  have h1' : G'.edgeFinset.card + 1 = S.card := by rw [← hS]; convert h1
  omega

/-- A set of nodes closed under adjacency, in a connected graph, holds every node. -/
theorem all_of_closed {V : Type*} {H : SimpleGraph V} (hconn : H.Connected) (T : V → Prop)
    {v : V} (hv : T v) (hcl : ∀ y, T y → ∀ z, H.Adj y z → T z) (z : V) : T z := by
  obtain ⟨p⟩ := hconn.preconnected v z
  revert hv
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hv => ih (hcl _ hv _ h)

/-! ## Walks along a sequence -/

/-- The walk `x s, x (s + 1), …, x (s + len)` of a sequence of adjacent nodes. -/
def walkSeq {V : Type*} {H : SimpleGraph V} (x : ℕ → V) (hadj : ∀ s, H.Adj (x s) (x (s + 1))) :
    (s len : ℕ) → H.Walk (x s) (x (s + len))
  | _, 0 => SimpleGraph.Walk.nil
  | s, len + 1 => SimpleGraph.Walk.cons (hadj s)
      ((walkSeq x hadj (s + 1) len).copy rfl (by rw [Nat.add_right_comm, Nat.add_assoc]))

/-- Every edge of the walk `walkSeq x hadj s len` is an edge `s(x r, x (r + 1))` of the sequence with
`s ≤ r < s + len`.  Used in `rev_mem` to locate the crossing of a bridge inside one period. -/
theorem walkSeq_edges {V : Type*} {H : SimpleGraph V} (x : ℕ → V)
    (hadj : ∀ s, H.Adj (x s) (x (s + 1))) :
    ∀ len s e, e ∈ (walkSeq x hadj s len).edges →
      ∃ r, s ≤ r ∧ r < s + len ∧ e = s(x r, x (r + 1)) := by
  intro len
  induction len with
  | zero => intro s e he; simp [walkSeq] at he
  | succ len ih =>
    intro s e he
    simp only [walkSeq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_copy,
      List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨s, le_rfl, by omega, rfl⟩
    · obtain ⟨r, h1, h2, h3⟩ := ih (s + 1) e he
      exact ⟨r, by omega, by omega, h3⟩

/-! ## Arcs -/

section arcs

variable {n D : ℕ} (G : PortGraph (Fin n) D)

/-- Going back through the arrival port leads back through the port one came by. -/
theorem rev_rev (v : Fin n) (p : Fin D) (hp : p.val < G.degree v) :
    G.rev (G.nbr v p) (G.rev v p) = p := by
  by_contra hne
  have h1 := G.rev_valid v p hp
  have h2 := G.rev_valid (G.nbr v p) (G.rev v p) h1
  have h3 := G.rev_spec (G.nbr v p) (G.rev v p) h1
  rw [G.rev_spec v p hp] at h2 h3
  exact G.nbr_inj v _ _ h2 hp hne h3

/-- **The tour step on arcs**: the arc `b` follows the arc `a`. -/
def Succ (a b : Fin n × Fin D) : Prop :=
  a.2.val < G.degree a.1 ∧ b.2.val < G.degree b.1 ∧ b.1 = G.nbr a.1 a.2 ∧
    b.2.val = ((G.rev a.1 a.2).val + 1) % G.degree b.1

/-- The map `r ↦ (r + 1) mod d` is injective on `{0, …, d - 1}`: the next-port rule of the tour is
injective.  Used in `succ_inj`. -/
theorem succ_mod_inj {r r' d : ℕ} (hr : r < d) (hr' : r' < d) (h : (r + 1) % d = (r' + 1) % d) :
    r = r' := by
  by_cases h1 : r + 1 < d <;> by_cases h2 : r' + 1 < d
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, show r' + 1 = d by omega, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, show r + 1 = d by omega, Nat.mod_self] at h; omega
  · omega

/-- **The tour step is injective.** -/
theorem succ_inj {a a' b : Fin n × Fin D} (h : Succ G a b) (h' : Succ G a' b) : a = a' := by
  obtain ⟨ha, hb, hn, hp⟩ := h
  obtain ⟨ha', -, hn', hp'⟩ := h'
  have hr : (G.rev a.1 a.2).val < G.degree b.1 := by rw [hn]; exact G.rev_valid _ _ ha
  have hr' : (G.rev a'.1 a'.2).val < G.degree b.1 := by rw [hn']; exact G.rev_valid _ _ ha'
  have hrr : G.rev a.1 a.2 = G.rev a'.1 a'.2 :=
    Fin.ext (succ_mod_inj hr hr' (hp.symm.trans hp'))
  have h1 : a.1 = a'.1 := by
    rw [← G.rev_spec a.1 a.2 ha, ← G.rev_spec a'.1 a'.2 ha', ← hn, ← hn', hrr]
  have h2 : a.2 = a'.2 := by
    rw [← rev_rev G a.1 a.2 ha, ← rev_rev G a'.1 a'.2 ha', ← hn, ← hn', hrr]
  exact Prod.ext h1 h2

variable {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
  (hcompat : ∀ v u, H.Adj v u ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = u)

section orbit

variable (b : ℕ → Fin n × Fin D) (hb : ∀ s, Succ G (b s) (b (s + 1)))
  (L : ℕ) (hL : 0 < L) (hper : ∀ s, b (s + L) = b s)
  (hmin : ∀ r, 0 < r → r < L → b r ≠ b 0)

include hb in
/-- If two arcs of an orbit coincide after `j` further steps, they coincide already (the tour step
is injective, `succ_inj`).  Used in `orbit_norepeat`. -/
theorem orbit_back : ∀ j i i', b (i + j) = b (i' + j) → b i = b i' := by
  intro j
  induction j with
  | zero => exact fun i i' h => h
  | succ j ih =>
    intro i i' h
    apply ih
    have h1 := hb (i + j)
    have h2 := hb (i' + j)
    have h' : b (i + j + 1) = b (i' + j + 1) := h
    rw [← h'] at h2
    exact succ_inj G h1 h2

include hb hmin in
/-- Within one period `L`, an orbit takes no arc twice: for `s < r < s + L`, `b r ≠ b s`.  It follows
from minimality of the period (`hmin`) by `orbit_back`.  Used in `rev_mem`. -/
theorem orbit_norepeat : ∀ s r, s < r → r < s + L → b r ≠ b s := by
  intro s r h1 h2 h
  apply hmin (r - s) (by omega) (by omega)
  exact orbit_back G b hb s (r - s) 0 (by rw [show r - s + s = r by omega, Nat.zero_add]; exact h)

include hb hcompat in
/-- Consecutive arcs of an orbit start at adjacent nodes of `H` (the port graph is compatible with
`H`).  Used in `rev_mem` to turn the orbit into a walk of `H`. -/
theorem orbit_adj (s : ℕ) : H.Adj (b s).1 (b (s + 1)).1 :=
  (hcompat _ _).2 ⟨(b s).2, (hb s).1, ((hb s).2.2.1).symm⟩

include hb hper hmin hcompat hL in
/-- **The reverse of an arc of the orbit is in the orbit** (an arc of a tree is a bridge). -/
theorem rev_mem (hacyc : H.IsAcyclic) (s : ℕ) :
    ∃ r, b r = (G.nbr (b s).1 (b s).2, G.rev (b s).1 (b s).2) := by
  let x : ℕ → Fin n := fun r => (b r).1
  have hadj : ∀ r, H.Adj (x r) (x (r + 1)) := orbit_adj G hcompat b hb
  set v := x s
  set p := (b s).2
  have hp : p.val < G.degree v := (hb s).1
  set u := x (s + 1) with hu
  have hun : u = G.nbr v p := (hb s).2.2.1
  have hend : x (s + 1 + (L - 1)) = v := by
    show (b (s + 1 + (L - 1))).1 = (b s).1
    rw [show s + 1 + (L - 1) = s + L by omega, hper]
  let W : H.Walk u v := (walkSeq x hadj (s + 1) (L - 1)).copy rfl hend
  have hbr : H.IsBridge s(u, v) :=
    SimpleGraph.isAcyclic_iff_forall_isBridge.1 hacyc (by
      rw [SimpleGraph.mem_edgeSet]; exact (hadj s).symm)
  have hmem := SimpleGraph.isBridge_iff_forall_walk_mem_edges.1 hbr W
  simp only [W, SimpleGraph.Walk.edges_copy] at hmem
  obtain ⟨r, hr1, hr2, hre⟩ := walkSeq_edges x hadj (L - 1) (s + 1) _ hmem
  have hrv : (b r).2.val < G.degree (b r).1 := (hb r).1
  have hrn : (b (r + 1)).1 = G.nbr (b r).1 (b r).2 := (hb r).2.2.1
  rcases Sym2.eq_iff.1 hre with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `x r = u`, `x (r + 1) = v`: the arc `b r` is the reverse arc
    refine ⟨r, ?_⟩
    have hq : (b r).2 = G.rev v p := by
      by_contra hne
      have hrv' : (b r).1 = u := h1.symm
      have hrev : (G.rev v p).val < G.degree u := by rw [hun]; exact G.rev_valid _ _ hp
      rw [hrv'] at hrv
      apply G.nbr_inj u _ _ hrv hrev hne
      have e1 : G.nbr u (b r).2 = v := by rw [← hrv', ← hrn]; exact h2.symm
      have e2 : G.nbr u (G.rev v p) = v := by rw [hun]; exact G.rev_spec _ _ hp
      rw [e1, e2]
    exact Prod.ext (by rw [← hun]; exact h1.symm) hq
  · -- `x r = v`, `x (r + 1) = u`: the arc `b r` is `b s`, a repetition inside the period
    exfalso
    have hrv' : (b r).1 = v := h2.symm
    have hq : (b r).2 = p := by
      by_contra hne
      rw [hrv'] at hrv
      apply G.nbr_inj v _ _ hrv hp hne
      rw [← hun, ← hrv', ← hrn]; exact h1.symm
    exact orbit_norepeat G b hb L hmin s r (by omega) (by omega) (Prod.ext hrv' hq)

include hb hper hmin hcompat hL in
/-- The arc through the port after `p` at the same node is in the orbit. -/
theorem next_mem (hacyc : H.IsAcyclic) (s : ℕ) :
    ∃ r, (b r).1 = (b s).1 ∧ (b r).2.val = ((b s).2.val + 1) % G.degree (b s).1 := by
  obtain ⟨r, hr⟩ := rev_mem G hcompat b hb L hL hper hmin hacyc s
  obtain ⟨-, -, hn, hp⟩ := hb r
  have hs := (hb s).1
  refine ⟨r + 1, ?_, ?_⟩
  · rw [hn, hr]; exact G.rev_spec _ _ hs
  · rw [hp, hn, hr]
    simp only
    rw [rev_rev G _ _ hs, G.rev_spec _ _ hs]

include hb hper hmin hcompat hL in
/-- Every port of a node of the orbit is in the orbit. -/
theorem port_mem (hacyc : H.IsAcyclic) (s : ℕ) (q : Fin D) (hq : q.val < G.degree (b s).1) :
    ∃ r, b r = ((b s).1, q) := by
  have hs := (hb s).1
  have hj : ∀ j, ∃ r, (b r).1 = (b s).1 ∧
      (b r).2.val = ((b s).2.val + j) % G.degree (b s).1 := by
    intro j
    induction j with
    | zero => exact ⟨s, rfl, by rw [Nat.add_zero, Nat.mod_eq_of_lt hs]⟩
    | succ j ih =>
      obtain ⟨r, h1, h2⟩ := ih
      obtain ⟨r', h3, h4⟩ := next_mem G hcompat b hb L hL hper hmin hacyc r
      refine ⟨r', h3.trans h1, ?_⟩
      rw [h4, h2, h1, Nat.mod_add_mod, Nat.add_assoc]
  obtain ⟨r, h1, h2⟩ := hj (q.val + G.degree (b s).1 - (b s).2.val)
  refine ⟨r, Prod.ext h1 (Fin.ext ?_)⟩
  rw [h2, show (b s).2.val + (q.val + G.degree (b s).1 - (b s).2.val) =
    q.val + G.degree (b s).1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq]

include hb hper hmin hcompat hL in
/-- **The orbit holds every arc.** -/
theorem orbit_all (hacyc : H.IsAcyclic) (hconn : H.Connected) (v : Fin n) (q : Fin D)
    (hq : q.val < G.degree v) : ∃ r, b r = (v, q) := by
  have hT : ∀ z, ∃ s, (b s).1 = z := by
    refine all_of_closed hconn (fun z => ∃ s, (b s).1 = z) ⟨0, rfl⟩ ?_
    rintro y ⟨s, rfl⟩ z hz
    obtain ⟨p, hp, rfl⟩ := (hcompat _ _).1 hz
    obtain ⟨r, hr⟩ := port_mem G hcompat b hb L hL hper hmin hacyc s p hp
    obtain ⟨r', hr'⟩ := rev_mem G hcompat b hb L hL hper hmin hacyc r
    exact ⟨r', by rw [hr', hr]⟩
  obtain ⟨s, rfl⟩ := hT v
  exact port_mem G hcompat b hb L hL hper hmin hacyc s q hq

end orbit

/-- The valid arcs. -/
def arcs : Finset (Fin n × Fin D) :=
  Finset.univ.filter (fun a => a.2.val < G.degree a.1)

/-- **There are `∑ deg` arcs.** -/
theorem card_arcs : (arcs G).card = ∑ v, G.degree v := by
  unfold arcs
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [← Finset.card_filter]
  have := Fin.card_filter_val_lt (n := D) (m := G.degree v)
  rw [this]
  exact min_eq_right (G.degree_le v)

include hcompat in
/-- **On a tree there are `2 (n - 1)` arcs**, whenever the number of ports of a node is its
degree. -/
theorem card_arcs_tree (htree : H.IsTree) (hdeg : ∀ v, G.degree v = H.degree v) :
    (arcs G).card = 2 * (n - 1) := by
  rw [card_arcs, Finset.sum_congr rfl (fun v _ => hdeg v), H.sum_degrees_eq_twice_card_edges]
  have := htree.card_edgeFinset
  rw [Fintype.card_fin] at this
  omega

include hcompat in
/-- **A tour on a tree takes no arc twice in its first `2 (n - 1)` arcs.** -/
theorem arcs_distinct (htree : H.IsTree) (hdeg : ∀ v, G.degree v = H.degree v)
    (a : ℕ → Fin n × Fin D) (m : ℕ) (ha : ∀ s, s < m → Succ G (a s) (a (s + 1)))
    (hm : m < 2 * (n - 1)) : ∀ i j, i ≤ m → j ≤ m → a i = a j → i = j := by
  -- a repetition gives a return to the first arc
  have hback : ∀ d i j, i + d ≤ m → j + d ≤ m → a (i + d) = a (j + d) → a i = a j := by
    intro d
    induction d with
    | zero => intro i j _ _ h; exact h
    | succ d ih =>
      intro i j hi hj h
      apply ih i j (by omega) (by omega)
      have h1 := ha (i + d) (by omega)
      have h2 := ha (j + d) (by omega)
      have h' : a (i + d + 1) = a (j + d + 1) := h
      rw [← h'] at h2
      exact succ_inj G h1 h2
  have hret : ∀ i j, i < j → j ≤ m → a i = a j → ∃ L, 0 < L ∧ L ≤ m ∧ a L = a 0 := by
    intro i j hij hj h
    refine ⟨j - i, by omega, by omega, ?_⟩
    exact (hback i 0 (j - i) (by omega) (by omega)
      (by rw [Nat.zero_add, show j - i + i = j by omega]; exact h)).symm
  have hno : ¬ ∃ L, 0 < L ∧ L ≤ m ∧ a L = a 0 := by
    intro hex
    let L := Nat.find hex
    obtain ⟨hL0, hLm, haL⟩ : 0 < L ∧ L ≤ m ∧ a L = a 0 := Nat.find_spec hex
    have hLmin : ∀ r, r < L → ¬ (0 < r ∧ r ≤ m ∧ a r = a 0) := fun r hr => Nat.find_min hex hr
    let b : ℕ → Fin n × Fin D := fun s => a (s % L)
    have hb : ∀ s, Succ G (b s) (b (s + 1)) := by
      intro s
      have hs := Nat.mod_lt s hL0
      by_cases hc : s % L + 1 < L
      · have : (s + 1) % L = s % L + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hc]
        show Succ G (a (s % L)) (a ((s + 1) % L))
        rw [this]
        exact ha _ (by omega)
      · have h1 : s % L + 1 = L := by omega
        have : (s + 1) % L = 0 := by
          rw [← Nat.mod_add_mod, h1, Nat.mod_self]
        show Succ G (a (s % L)) (a ((s + 1) % L))
        rw [this, ← haL]
        have h3 : a L = a (s % L + 1) := by rw [h1]
        rw [h3]
        exact ha _ (by omega)
    have hper : ∀ s, b (s + L) = b s := fun s => by
      show a ((s + L) % L) = a (s % L)
      rw [Nat.add_mod_right]
    have hmin : ∀ r, 0 < r → r < L → b r ≠ b 0 := by
      intro r hr hrL h
      apply hLmin r hrL
      refine ⟨hr, by omega, ?_⟩
      have h' : a (r % L) = a (0 % L) := h
      rwa [Nat.mod_eq_of_lt hrL, Nat.zero_mod] at h'
    have hsub : arcs G ⊆ (Finset.range L).image b := by
      intro x hx
      simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨r, hr⟩ := orbit_all G hcompat b hb L hL0 hper hmin htree.isAcyclic htree.connected
        x.1 x.2 hx
      refine Finset.mem_image.2 ⟨r % L, Finset.mem_range.2 (Nat.mod_lt _ hL0), ?_⟩
      have hbr : b (r % L) = b r := by
        show a (r % L % L) = a (r % L)
        rw [Nat.mod_mod]
      rw [hbr, hr]
    have h1 := Finset.card_le_card hsub
    rw [card_arcs_tree G hcompat htree hdeg] at h1
    have h2 : ((Finset.range L).image b).card ≤ L := Finset.card_image_le.trans (by simp)
    omega
  intro i j hi hj hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hno (hret i j h hj hij)
  · exact hno (hret j i h hi hij.symm)

end arcs

/-! ## The time on a tree -/

/-- **On a tree, every agent is settled after `2 k` rounds** (`k ≤ n`). -/
theorem Run.all_settled_tree {n D k : ℕ} (R : Run n D k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hcompat : ∀ v u, H.Adj v u ↔ ∃ p : Fin D, p.val < R.G.degree v ∧ R.G.nbr v p = u)
    (htree : H.IsTree) (hdeg : ∀ v, R.G.degree v = H.degree v) (hkn : k ≤ n) :
    ∀ i, R.IsSet (2 * k) i := by
  intro i
  by_contra hw2
  have hk := i.pos
  set t := max 1 (2 * k - 2) with ht
  have hw : ¬ R.IsSet t i := R.walker_le hw2 (by omega)
  set S := (Finset.range t).image (fun s => R.pos s i) with hS
  have hcardS : S.card ≤ k - 1 := R.card_passed_le hw
  have hxS : ∀ s, s < t → R.pos s i ∈ S := fun s hs =>
    Finset.mem_image.2 ⟨s, Finset.mem_range.2 hs, rfl⟩
  have h0S : R.pos 0 i ∈ S := hxS 0 (by omega)
  have hk2 : 2 ≤ k := by
    have := Finset.card_pos.2 ⟨_, h0S⟩; omega
  have ht2 : t = 2 * k - 2 := by omega
  -- every node has a port
  have hdpos : ∀ v, 0 < R.G.degree v := by
    intro v
    obtain ⟨u, hu⟩ : ∃ u : Fin n, u ≠ v := by
      by_cases h : v.val = 0
      · exact ⟨⟨1, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h' => by rw [Fin.ext_iff] at h'; simp at h'; omega⟩
    obtain ⟨p⟩ := htree.connected.preconnected v u
    cases p with
    | nil => exact absurd rfl hu
    | cons h _ =>
      obtain ⟨q, hq, -⟩ := (hcompat _ _).1 h
      omega
  haveI : Nonempty (Fin D) := ⟨⟨0, lt_of_lt_of_le (hdpos (R.pos 0 i)) (R.G.degree_le _)⟩⟩
  have hmv : ∀ s, s < t → ∃ p : Fin D,
      p.val = nextIdx (R.G.degree (R.pos s i)) (ent (R.lt s i)) ∧
      p.val < R.G.degree (R.pos s i) ∧
      R.pos (s + 1) i = R.G.nbr (R.pos s i) p ∧
      ent (R.lt (s + 1) i) = some (R.G.rev (R.pos s i) p) :=
    fun s hs => R.moves (R.walker_le hw (by omega)) (hdpos _)
  choose! p hp using hmv
  let a : ℕ → Fin n × Fin D := fun s => (R.pos s i, p s)
  have ha : ∀ s, s < t - 2 → Succ R.G (a s) (a (s + 1)) := by
    intro s hs
    obtain ⟨-, h1, h2, h3⟩ := hp s (by omega)
    obtain ⟨h4, h5, -, -⟩ := hp (s + 1) (by omega)
    refine ⟨h1, h5, h2, ?_⟩
    show (p (s + 1)).val = ((R.G.rev (R.pos s i) (p s)).val + 1) % R.G.degree (R.pos (s + 1) i)
    rw [h4, h3]
    rfl
  have hdist := arcs_distinct R.G hcompat htree hdeg a (t - 2) ha (by omega)
  -- the ordered pairs of adjacent nodes of `S` taken by the walk
  let P := Finset.univ.filter
    (fun xy : Fin n × Fin n => xy.1 ∈ S ∧ xy.2 ∈ S ∧ H.Adj xy.1 xy.2)
  let f : ℕ → Fin n × Fin n := fun s => (R.pos s i, R.pos (s + 1) i)
  have hadj : ∀ s, s < t → H.Adj (R.pos s i) (R.pos (s + 1) i) := by
    intro s hs
    obtain ⟨-, h1, h2, -⟩ := hp s hs
    exact (hcompat _ _).2 ⟨p s, h1, h2.symm⟩
  have hsub : (Finset.range (t - 1)).image f ⊆ P := by
    intro xy hxy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hxy
    rw [Finset.mem_range] at hs
    simp only [P, f, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hxS s (by omega), hxS (s + 1) (by omega), hadj s (by omega)⟩
  have hinj : Set.InjOn f (Finset.range (t - 1) : Set ℕ) := by
    intro s hs r hr hsr
    simp only [Finset.coe_range, Set.mem_Iio] at hs hr
    simp only [f, Prod.mk.injEq] at hsr
    obtain ⟨h1, h2⟩ := hsr
    have hps : p s = p r := by
      by_contra hne
      obtain ⟨-, hs1, hs2, -⟩ := hp s (by omega)
      obtain ⟨-, hr1, hr2, -⟩ := hp r (by omega)
      rw [h1] at hs1 hs2
      exact R.G.nbr_inj _ _ _ hs1 hr1 hne (hs2.symm.trans (h2.trans hr2))
    exact hdist s r (by omega) (by omega) (Prod.ext h1 hps)
  have hcard1 : t - 1 ≤ P.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  have hconn' : ∀ s, s < t → Relation.ReflTransGen
      (fun x y => x ∈ S ∧ y ∈ S ∧ H.Adj x y) (R.pos 0 i) (R.pos s i) := by
    intro s
    induction s with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ s ih =>
      intro hs
      exact Relation.ReflTransGen.tail (ih (by omega))
        ⟨hxS s (by omega), hxS (s + 1) hs, hadj s (by omega)⟩
  have hconnS : ∀ v ∈ S, Relation.ReflTransGen
      (fun x y => x ∈ S ∧ y ∈ S ∧ H.Adj x y) (R.pos 0 i) v := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hv
    exact hconn' s (Finset.mem_range.1 hs)
  have hcard2 := pairs_le_tree H htree.isAcyclic S (R.pos 0 i) h0S hconnS
  have : P.card ≤ 2 * (S.card - 1) := hcard2
  omega

end MobilityMatters.Survey.Dispersion.TourWalkTree
