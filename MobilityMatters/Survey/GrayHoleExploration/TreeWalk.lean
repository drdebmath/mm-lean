module

public import MobilityMatters.Assemble.GrayHole
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Logic.Function.Iterate

@[expose] public section

/-!
# The depth-first walk on a port-numbered tree, with its path as memory (hub task #6271)

An agent on a tree keeps the ports of the path from a root to its node, and leaves each node through
the port after the one of its arrival.  A path that never turns back in a tree has no repeated node, so
the memory is at most `n - 1` pairs of ports.  A port of the root may be forbidden: this is the edge to
the hole.  The walk visits every node of the component of the root infinitely often.

## Table: source → Lean name → status

| Source | Lean name | Status |
|---|---|---|
| [Bhattacharya2025Perpetual] App. E p. 40: depth-first exploration of a tree with `O(n log Δ)` bits | `W`, `cover` | DEFINED, PROVED |
| a path that never turns back in a tree is simple | `nodes_nodup`, `length_lt`, `hole_not_mem` | PROVED |
-/

namespace MobilityMatters.Survey.GrayHoleExploration.TreeWalk

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GrayHole
open MobilityMatters.Papers.BlackHoleModel (NoLoops)

variable {n D : ℕ} {G : PortGraph (Fin n) D}

/-! ## Ports as numbers -/

/-- The neighbour through the port number `p`. -/
def nb (G : PortGraph (Fin n) D) (v : Fin n) (p : ℕ) : Fin n := (moveTo G v none (some p)).1

/-- The port of arrival after leaving `v` through `p`. -/
def rv (G : PortGraph (Fin n) D) (v : Fin n) (p : ℕ) : ℕ := ((moveTo G v none (some p)).2).getD 0

/-- Leaving `v` through the port `p`, for any arrival port `e`, moves to the neighbour
`nb G v p` and reports the arrival port `rv G v p`, provided `p` is a valid port of `v`. -/
theorem moveTo_eq {v : Fin n} {p : ℕ} (e : Option ℕ) (h : p < G.degree v) :
    moveTo G v e (some p) = (nb G v p, some (rv G v p)) := by
  simp [nb, rv, moveTo, h]

/-- The neighbour through port `p` is the port-indexed neighbour `G.nbr v` at `p`, provided
`p` is a valid port of `v`. -/
theorem nb_eq {v : Fin n} {p : ℕ} (h : p < G.degree v) :
    nb G v p = G.nbr v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩ := by simp [nb, moveTo, h]

/-- The arrival port after leaving `v` through `p` is the value of the return port `G.rev v`
at `p`, provided `p` is a valid port of `v`. -/
theorem rv_eq {v : Fin n} {p : ℕ} (h : p < G.degree v) :
    rv G v p = (G.rev v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩).val := by simp [rv, moveTo, h]

/-- The arrival port `rv G v p` is a valid port of the neighbour `nb G v p`, provided `p`
is a valid port of `v`. -/
theorem rv_lt {v : Fin n} {p : ℕ} (h : p < G.degree v) : rv G v p < G.degree (nb G v p) := by
  rw [rv_eq h, nb_eq h]; exact G.rev_valid v _ h

/-- Leaving `v` through `p` and then returning through the arrival port `rv G v p` brings
the walk back to `v`, provided `p` is a valid port of `v`. -/
theorem nb_rv {v : Fin n} {p : ℕ} (h : p < G.degree v) : nb G (nb G v p) (rv G v p) = v := by
  rw [nb_eq (rv_lt h)]
  have h2 := G.rev_spec v ⟨p, lt_of_lt_of_le h (G.degree_le v)⟩ h
  convert h2 using 2
  · exact nb_eq h
  · exact Fin.ext (rv_eq h)

/-- Distinct valid ports of `v` lead to distinct neighbours: if `p` and `q` are valid ports
of `v` and `nb G v p = nb G v q`, then `p = q`. -/
theorem nb_inj {v : Fin n} {p q : ℕ} (hp : p < G.degree v) (hq : q < G.degree v)
    (h : nb G v p = nb G v q) : p = q := by
  by_contra hne
  rw [nb_eq hp, nb_eq hq] at h
  exact G.nbr_inj v _ _ hp hq (fun h' => hne (congrArg Fin.val h')) h

/-- The return port of the arrival port `rv G v p` at the neighbour `nb G v p` is the
original port `p`, provided `p` is a valid port of `v`. -/
theorem rv_rv {v : Fin n} {p : ℕ} (h : p < G.degree v) : rv G (nb G v p) (rv G v p) = p := by
  have h1 := rv_lt h
  have h2 := rv_lt h1
  have h3 := nb_rv h1
  rw [nb_rv h] at h2 h3
  exact nb_inj h2 h h3

/-- `v` is adjacent to `w` in `G` exactly when some valid port `p` of `v` has
`nb G v p = w`. -/
theorem adj_iff {v w : Fin n} :
    Papers.BlackHoleModel.Adj G v w ↔ ∃ p, p < G.degree v ∧ nb G v p = w := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p.val, hp, by rw [nb_eq hp]; exact h⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, lt_of_lt_of_le hp (G.degree_le v)⟩, hp, by rw [← nb_eq hp]; exact h⟩

/-! ## The simple graph of a tree -/

/-- The simple graph. -/
def sg (G : PortGraph (Fin n) D) (hl : NoLoops G) : SimpleGraph (Fin n) where
  Adj v w := Papers.BlackHoleModel.Adj G v w
  symm := ⟨fun _ _ h => adj_symm h⟩
  loopless := ⟨fun v h => by obtain ⟨p, hp, h⟩ := h; exact hl v p hp h⟩

/-- Under no loops (`hl`), connectedness (`hc`), tree shape (`ht`) and `0 < n`, the simple
graph `sg G hl` underlying `G` is acyclic. -/
theorem sg_acyclic (hl : NoLoops G) (hc : PConnected G) (ht : TreeShaped G) (hn : 0 < n) :
    (sg G hl).IsAcyclic := by
  classical
  have hdeg : ∀ v, (sg G hl).degree v = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : (sg G hl).neighborFinset v = (Finset.range (G.degree v)).image (nb G v) := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨p, hp, h⟩ := adj_iff.1 h
        exact ⟨p, Finset.mem_range.2 hp, h⟩
      · rintro ⟨p, hp, h⟩
        exact adj_iff.2 ⟨p, Finset.mem_range.1 hp, h⟩
    rw [this, Finset.card_image_of_injOn, Finset.card_range]
    intro p hp q hq h
    exact nb_inj (by simpa using hp) (by simpa using hq) h
  have hsum := (sg G hl).sum_degrees_eq_twice_card_edges
  simp only [hdeg] at hsum
  rw [ht] at hsum
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hconn : (sg G hl).Connected := by
    refine ⟨fun x y => ?_⟩
    have := hc x y
    induction this with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans (SimpleGraph.Adj.reachable h)
  refine (SimpleGraph.isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩).isAcyclic
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Fintype.card_fin]
  omega

/-! ## Paths as lists of ports, the last edge first -/

/-- The end of the path. -/
def node (G : PortGraph (Fin n) D) (r : Fin n) : List (ℕ × ℕ) → Fin n
  | [] => r
  | x :: c => nb G (node G r c) x.1

/-- The nodes of the path. -/
def nodes (G : PortGraph (Fin n) D) (r : Fin n) : List (ℕ × ℕ) → List (Fin n)
  | [] => [r]
  | x :: c => node G r (x :: c) :: nodes G r c

/-- The port back: to the parent, or the forbidden port at the root. -/
def back (fb : Option ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => fb
  | x :: _ => some x.2

/-- A path that never turns back; the pairs hold the ports of departure and arrival. -/
def Valid (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) : List (ℕ × ℕ) → Prop
  | [] => True
  | x :: c => Valid G fb r c ∧ x.1 < G.degree (node G r c) ∧ x.2 = rv G (node G r c) x.1 ∧
      back fb c ≠ some x.1

/-- The list of nodes of the path `c` from `r` has one more entry than `c`: the endpoint
`node G r c` together with one node for each pair in `c`, counting the root. -/
theorem nodes_length (r : Fin n) (c : List (ℕ × ℕ)) : (nodes G r c).length = c.length + 1 := by
  induction c with
  | nil => rfl
  | cons x c ih => simp [nodes, ih]

/-- The endpoint `node G r c` of the path `c` from `r` occurs in the list of its nodes
`nodes G r c`. -/
theorem node_mem (r : Fin n) (c : List (ℕ × ℕ)) : node G r c ∈ nodes G r c := by
  cases c <;> simp [nodes, node]

/-- In a valid path `x :: c` from `r` with forbidden port `fb`, the second component `x.2`
(the arrival port at the end of the path) is a valid port of `node G r (x :: c)`. -/
theorem valid_snd_lt {fb : Option ℕ} {r : Fin n} {x : ℕ × ℕ} {c : List (ℕ × ℕ)}
    (h : Valid G fb r (x :: c)) : x.2 < G.degree (node G r (x :: c)) := by
  rw [h.2.2.1]; exact rv_lt h.2.1

/-- If `h` says `x :: c` is a valid path from `r` with forbidden port `fb`, then leaving
`node G r (x :: c)` through the arrival port `x.2` returns to `node G r c`: `x.2` is the
arrival port recorded by the last step, and `Valid` identifies it with the return port of `x.1`. -/
theorem nb_snd {fb : Option ℕ} {r : Fin n} {x : ℕ × ℕ} {c : List (ℕ × ℕ)}
    (h : Valid G fb r (x :: c)) : nb G (node G r (x :: c)) x.2 = node G r c := by
  rw [h.2.2.1]; exact nb_rv h.2.1

/-- If `h` says `x :: c` is a valid path from `r` with forbidden port `fb`, then the return
port of the arrival port `x.2` at `node G r (x :: c)` is the departure port `x.1` recorded in `x`. -/
theorem rv_snd {fb : Option ℕ} {r : Fin n} {x : ℕ × ℕ} {c : List (ℕ × ℕ)}
    (h : Valid G fb r (x :: c)) : rv G (node G r (x :: c)) x.2 = x.1 := by
  rw [h.2.2.1]; exact rv_rv h.2.1

/-- In a tree a path that never turns back has no repeated node. -/
theorem nodes_nodup (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {fb : Option ℕ} {r : Fin n}
    {c : List (ℕ × ℕ)} (h : Valid G fb r c) : (nodes G r c).Nodup := by
  have key : ∀ c, Valid G fb r c → ∃ p : (sg G hl).Walk (node G r c) r,
      p.support = nodes G r c ∧ List.IsChain (· ≠ ·) p.edges ∧
        ∀ x c', c = x :: c' → ∃ l, p.edges = s(node G r c, node G r c') :: l := by
    intro c
    induction c with
    | nil => exact fun _ => ⟨.nil, rfl, List.IsChain.nil, by simp⟩
    | cons x c ih =>
      intro h
      obtain ⟨p, h1, h2, h3⟩ := ih h.1
      have ha : (sg G hl).Adj (node G r (x :: c)) (node G r c) :=
        adj_iff.2 ⟨x.2, valid_snd_lt h, nb_snd h⟩
      refine ⟨.cons ha p, by simp [h1, nodes], ?_, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons]
        cases c with
        | nil =>
          have : p.support = [r] := h1
          have h0 : p.edges = [] := by
            have h4 := p.length_support
            rw [this] at h4
            rw [← List.length_eq_zero_iff, SimpleGraph.Walk.length_edges]
            simpa using h4.symm
          rw [h0]; simp
        | cons y c =>
          obtain ⟨l, h4⟩ := h3 y c rfl
          rw [h4] at h2 ⊢
          refine List.isChain_cons_cons.2 ⟨?_, h2⟩
          intro he
          have hne : node G r (x :: y :: c) ≠ node G r c := by
            intro he'
            rw [← nb_snd h.1] at he'
            have := nb_inj h.2.1 (valid_snd_lt h.1) he'
            exact h.2.2.2 (by simp [back, this])
          rcases Sym2.eq_iff.1 he with ⟨a, _⟩ | ⟨a, _⟩
          · exact ha.ne a
          · exact hne a
      · rintro y c' hc
        obtain ⟨rfl, rfl⟩ := List.cons.inj hc
        exact ⟨p.edges, by rw [SimpleGraph.Walk.edges_cons]⟩
  obtain ⟨p, h1, h2, -⟩ := key c h
  rw [← h1]
  exact ((hac.isPath_iff_isChain p).2 h2).support_nodup

/-- Under no loops (`hl`) and acyclicity (`hac`), a valid path `c` from `r` with forbidden
port `fb` has length strictly less than `n`: its `nodes` list is duplicate-free and has
`c.length + 1` entries, all among the `n` nodes. -/
theorem length_lt (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {fb : Option ℕ} {r : Fin n}
    {c : List (ℕ × ℕ)} (h : Valid G fb r c) : c.length < n := by
  have := (nodes_nodup hl hac h).length_le_card
  rw [nodes_length, Fintype.card_fin] at this
  omega

/-- A path that does not start through the port to `g` avoids `g`. -/
theorem hole_not_mem (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {p : ℕ} {r : Fin n}
    {c : List (ℕ × ℕ)} (hp : p < G.degree r) (h : Valid G (some p) r c) :
    nb G r p ∉ nodes G r c := by
  set g := nb G r p with hg
  set z : ℕ × ℕ := (rv G r p, p)
  have hr : nb G g z.1 = r := nb_rv hp
  have key : ∀ c, Valid G (some p) r c → node G g (c ++ [z]) = node G r c ∧
      nodes G g (c ++ [z]) = nodes G r c ++ [g] ∧ Valid G none g (c ++ [z]) ∧
      back none (c ++ [z]) = back (some p) c := by
    intro c
    induction c with
    | nil =>
      intro _
      refine ⟨hr, by simp [nodes, node, hr], ⟨trivial, rv_lt hp, (rv_rv hp).symm, by simp [back]⟩, rfl⟩
    | cons x c ih =>
      intro h
      obtain ⟨h1, h2, h3, h4⟩ := ih h.1
      refine ⟨by simp [node, h1], by simp [nodes, node, h1, h2], ?_, rfl⟩
      show Valid G none g (x :: (c ++ [z]))
      refine ⟨h3, ?_, ?_, ?_⟩
      · rw [h1]; exact h.2.1
      · rw [h1]; exact h.2.2.1
      · rw [h4]; exact h.2.2.2
  obtain ⟨-, h2, h3, -⟩ := key c h
  have := nodes_nodup hl hac h3
  rw [h2, List.nodup_append] at this
  intro hm
  exact this.2.2 _ hm _ (by simp) rfl

/-! ## The walk -/

/-- One step of the walk: leave through the port after the one of arrival, back on the path if this is
the port back.  At the root the forbidden port is skipped. -/
def W (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) (s : ℕ × List (ℕ × ℕ)) :
    ℕ × List (ℕ × ℕ) :=
  let q := (s.1 + 1) % G.degree (node G r s.2)
  if back fb s.2 = some q then
    match s.2 with
    | [] => (q, [])
    | x :: c => (x.1, c)
  else (rv G (node G r s.2) q, (q, rv G (node G r s.2) q) :: s.2)

/-- The states of the walk. -/
def Ok (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) (s : ℕ × List (ℕ × ℕ)) : Prop :=
  Valid G fb r s.2 ∧ s.1 < G.degree (node G r s.2)

variable {fb : Option ℕ} {r : Fin n}

/-- One step of the walk preserves `Ok`: if `h` says the state `s` has a valid path and an
arrival port below the degree of its endpoint, then `W G fb r s` also has a valid path and
such an arrival port. -/
theorem ok_W {s : ℕ × List (ℕ × ℕ)} (h : Ok G fb r s) : Ok G fb r (W G fb r s) := by
  obtain ⟨e, c⟩ := s
  obtain ⟨h1, h2⟩ := h
  have hq : (e + 1) % G.degree (node G r c) < G.degree (node G r c) :=
    Nat.mod_lt _ (by simp only at h2; omega)
  unfold W
  simp only
  split_ifs with hb
  · cases c with
    | nil => exact ⟨trivial, hq⟩
    | cons x c => exact ⟨h1.1, h1.2.1⟩
  · exact ⟨⟨h1, hq, rfl, hb⟩, rv_lt hq⟩

/-- Iterating the walk preserves `Ok`: if `h` says `s` is `Ok` for root `r` and forbidden
port `fb`, then every `t`-fold iterate `(W G fb r)^[t] s` is `Ok` as well. -/
theorem ok_iter {s : ℕ × List (ℕ × ℕ)} (h : Ok G fb r s) (t : ℕ) : Ok G fb r ((W G fb r)^[t] s) := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact ok_W ih

/-- `y` is reached from `x`. -/
def To (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) (x y : ℕ × List (ℕ × ℕ)) : Prop :=
  ∃ T, 1 ≤ T ∧ (W G fb r)^[T] x = y

/-- Reachability by the walk is transitive: if `h1` gives a positive number of `W G fb r`
steps from `x` to `y` and `h2` gives such a number from `y` to `z`, then the combined
number of steps reaches `z` from `x`. -/
theorem To.trans {x y z : ℕ × List (ℕ × ℕ)} (h1 : To G fb r x y) (h2 : To G fb r y z) :
    To G fb r x z := by
  obtain ⟨T, hT, rfl⟩ := h1
  obtain ⟨S, hS, rfl⟩ := h2
  exact ⟨S + T, by omega, Function.iterate_add_apply _ _ _ _⟩

/-- A single step is a reachability witness: `x` reaches `W G fb r x` in exactly one step. -/
theorem to_one (x : ℕ × List (ℕ × ℕ)) : To G fb r x (W G fb r x) := ⟨1, le_refl _, rfl⟩

/-- When the next port `(e + 1) % G.degree (node G r c)` is not the port back (`h` says it
differs from `back fb c`), the walk pushes a new pair onto `c`: the new state has arrival
port `rv G (node G r c) ((e + 1) % G.degree (node G r c))` and path headed by
`((e + 1) % G.degree (node G r c), rv G (node G r c) ((e + 1) % G.degree (node G r c)))`. -/
theorem W_push {e : ℕ} {c : List (ℕ × ℕ)}
    (h : back fb c ≠ some ((e + 1) % G.degree (node G r c))) :
    W G fb r (e, c) = (rv G (node G r c) ((e + 1) % G.degree (node G r c)),
      ((e + 1) % G.degree (node G r c), rv G (node G r c) ((e + 1) % G.degree (node G r c))) :: c) := by
  unfold W
  simp only
  rw [ite_eq_right h]

/-- When the next port `(e + 1) % G.degree (node G r (x :: c))` is the arrival port `x.2` of
the head pair `x`, the walk pops that pair: `W G fb r (e, x :: c)` is `(x.1, c)`, with `x.1`
as the new arrival port and the shorter path `c`. -/
theorem W_pop {e : ℕ} {x : ℕ × ℕ} {c : List (ℕ × ℕ)}
    (h : (e + 1) % G.degree (node G r (x :: c)) = x.2) : W G fb r (e, x :: c) = (x.1, c) :=
  ite_eq_left (congrArg some h.symm)

/-- At the root, when the next port `(e + 1) % G.degree r` is the forbidden port `fb` (`h`), the
walk stays at the root: `W G fb r (e, [])` is `((e + 1) % G.degree r, [])`, with the empty path. -/
theorem W_root {e : ℕ} (h : fb = some ((e + 1) % G.degree r)) :
    W G fb r (e, []) = ((e + 1) % G.degree r, []) :=
  ite_eq_left h

/-- After a visit of the subtree of a node the walk returns to the parent. -/
theorem ret (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) :
    ∀ (k : ℕ) (c : List (ℕ × ℕ)) (e : ℕ) (x : ℕ × ℕ), n ≤ c.length + 1 + k →
      Ok G fb r (e, x :: c) → To G fb r (e, x :: c) (x.1, c) := by
  intro k
  induction k with
  | zero =>
    intro c e x hk h
    have := length_lt hl hac h.1
    simp only [List.length_cons] at this
    omega
  | succ k ih =>
    intro c e x hk h
    have hx := valid_snd_lt h.1
    set d := G.degree (node G r (x :: c)) with hd
    have key : ∀ j e, e < d → (e + 1 + j) % d = x.2 → To G fb r (e, x :: c) (x.1, c) := by
      intro j
      induction j with
      | zero =>
        intro e he hj
        exact ⟨1, le_refl _, W_pop hj⟩
      | succ j ihj =>
        intro e he hj
        have hq : (e + 1) % d < d := Nat.mod_lt _ (by omega)
        by_cases hb : (e + 1) % d = x.2
        · exact ⟨1, le_refl _, W_pop hb⟩
        · have hb' : back fb (x :: c) ≠ some ((e + 1) % G.degree (node G r (x :: c))) := by
            rw [← hd]
            simp only [back, ne_eq, Option.some.injEq]
            exact fun h => hb h.symm
          have h1 := to_one (G := G) (fb := fb) (r := r) (e, x :: c)
          have hok : Ok G fb r (W G fb r (e, x :: c)) := ok_W ⟨h.1, he⟩
          rw [W_push hb'] at h1 hok
          have h2 := ih _ _ _ (by simp only [List.length_cons]; omega) hok
          refine (h1.trans h2).trans (ihj _ hq ?_)
          rw [← hd, ← hj, Nat.add_assoc, Nat.mod_add_mod]
          congr 1; omega
    refine key (x.2 + d - (e + 1)) e h.2 ?_
    have he : e < d := h.2
    have : e + 1 + (x.2 + d - (e + 1)) = x.2 + d := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- The walk turns to the next port of the same node. -/
theorem turn (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {c : List (ℕ × ℕ)} {e : ℕ}
    (h : Ok G fb r (e, c)) (hb : c = [] ∨ back fb c ≠ some ((e + 1) % G.degree (node G r c))) :
    To G fb r (e, c) ((e + 1) % G.degree (node G r c), c) := by
  have h1 := to_one (G := G) (fb := fb) (r := r) (e, c)
  by_cases hb' : back fb c = some ((e + 1) % G.degree (node G r c))
  · rcases hb with rfl | hb
    · exact ⟨1, le_refl _, W_root hb'⟩
    · exact absurd hb' hb
  · have hok := ok_W h
    rw [W_push hb'] at h1 hok
    exact h1.trans (ret hl hac n _ _ _ (by omega) hok)

/-- `x` occurs infinitely often on the walk from `s`. -/
def Recur (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) (s x : ℕ × List (ℕ × ℕ)) : Prop :=
  ∀ T, ∃ t, T ≤ t ∧ (W G fb r)^[t] s = x

/-- Recurrence transfers along reachability: if `h` says the state `x` occurs arbitrarily
late on the walk from `s`, and `h'` says `y` is reached from `x` in a positive number of
steps, then `y` also occurs arbitrarily late on the walk from `s`. -/
theorem Recur.to {s x y : ℕ × List (ℕ × ℕ)} (h : Recur G fb r s x) (h' : To G fb r x y) :
    Recur G fb r s y := by
  intro T
  obtain ⟨t, ht, rfl⟩ := h T
  obtain ⟨S, -, rfl⟩ := h'
  exact ⟨S + t, by omega, Function.iterate_add_apply _ _ _ _⟩

/-- Every port of arrival occurs infinitely often at the end of `c`. -/
def Full (G : PortGraph (Fin n) D) (fb : Option ℕ) (r : Fin n) (s : ℕ × List (ℕ × ℕ))
    (c : List (ℕ × ℕ)) : Prop :=
  Valid G fb r c ∧ ∀ e, e < G.degree (node G r c) → Recur G fb r s (e, c)

/-- Under no loops (`hl`) and acyclicity (`hac`), starting at the root with a valid arrival
port `e0` (`h0`) makes the empty path full: `[]` is valid, and every arrival port `e` below
`G.degree r` recurs at the root state `(e, [])` on the walk from `(e0, [])`. -/
theorem full_root (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {e0 : ℕ} (h0 : e0 < G.degree r) :
    Full G fb r (e0, []) [] := by
  refine ⟨trivial, fun e he => ?_⟩
  have he' : e < G.degree r := he
  have step : ∀ e, e < G.degree r → To G fb r (e, []) ((e + 1) % G.degree r, []) :=
    fun e he => turn hl hac ⟨trivial, he⟩ (.inl rfl)
  have many : ∀ j e, e < G.degree r → To G fb r (e, []) ((e + (j + 1)) % G.degree r, []) := by
    intro j
    induction j with
    | zero => exact step
    | succ j ih =>
      intro e he
      have := (ih e he).trans (step _ (Nat.mod_lt _ (by omega)))
      rwa [Nat.mod_add_mod] at this
  have loop : ∀ T, ∃ t, T ≤ t ∧ ∃ e, e < G.degree r ∧ (W G fb r)^[t] (e0, []) = (e, []) := by
    intro T
    induction T with
    | zero => exact ⟨0, le_refl _, e0, h0, rfl⟩
    | succ T ih =>
      obtain ⟨t, ht, e1, h1, h2⟩ := ih
      obtain ⟨S, hS, h3⟩ := step e1 h1
      exact ⟨S + t, by omega, _, Nat.mod_lt _ (by omega), by
        rw [Function.iterate_add_apply, h2, h3]⟩
  intro T
  obtain ⟨t, ht, e1, h1, h2⟩ := loop T
  obtain ⟨S, hS, h3⟩ := many (e + G.degree r - e1 - 1) e1 h1
  refine ⟨S + t, by omega, ?_⟩
  rw [Function.iterate_add_apply, h2, h3]
  have : e1 + (e + G.degree r - e1 - 1 + 1) = e + G.degree r := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt he']

theorem full_push (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {s : ℕ × List (ℕ × ℕ)}
    {c : List (ℕ × ℕ)} {q : ℕ} (h : Full G fb r s c) (hq : q < G.degree (node G r c))
    (hb : back fb c ≠ some q) : Full G fb r s ((q, rv G (node G r c) q) :: c) := by
  have hv : Valid G fb r ((q, rv G (node G r c) q) :: c) := ⟨h.1, hq, rfl, hb⟩
  refine ⟨hv, ?_⟩
  set d0 := G.degree (node G r c) with hd0
  have hmod : ((q + d0 - 1) % d0 + 1) % d0 = q := by
    rw [Nat.mod_add_mod]
    have : q + d0 - 1 + 1 = q + d0 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
  have h1 := (h.2 ((q + d0 - 1) % d0) (Nat.mod_lt _ (by omega))).to (to_one _)
  rw [W_push (by rw [← hd0, hmod]; exact hb)] at h1
  rw [← hd0, hmod] at h1
  set b := rv G (node G r c) q with hbd
  set d := G.degree (node G r ((q, b) :: c)) with hd
  have hbl : b < d := valid_snd_lt hv
  have many : ∀ j, j < d → Recur G fb r s ((b + j) % d, (q, b) :: c) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.add_zero, Nat.mod_eq_of_lt hbl]; exact h1
    | succ j ih =>
      intro hj
      have h2 := (ih (by omega)).to (turn hl hac ⟨hv, Nat.mod_lt _ (by omega)⟩ (.inr ?_))
      · rw [← hd, Nat.mod_add_mod] at h2
        exact h2
      · rw [← hd, Nat.mod_add_mod]
        simp only [back, ne_eq, Option.some.injEq]
        intro he
        rcases Nat.lt_or_ge (b + j + 1) d with h3 | h3
        · rw [Nat.mod_eq_of_lt h3] at he; omega
        · rw [Nat.mod_eq_sub_mod h3, Nat.mod_eq_of_lt (by omega)] at he; omega
  intro e he
  have he' : e < d := he
  rcases Nat.lt_or_ge e b with h3 | h3
  · have := many (e + d - b) (by omega)
    have h4 : b + (e + d - b) = e + d := by omega
    rwa [h4, Nat.add_mod_right, Nat.mod_eq_of_lt he'] at this
  · have := many (e - b) (by omega)
    have h4 : b + (e - b) = e := by omega
    rwa [h4, Nat.mod_eq_of_lt he'] at this

/-- **The walk visits every node of the component of the root infinitely often.** -/
theorem cover (hl : NoLoops G) (hac : (sg G hl).IsAcyclic) {e0 : ℕ} (h0 : e0 < G.degree r)
    {R : Fin n → Fin n → Prop}
    (hR : ∀ a b, R a b → Papers.BlackHoleModel.Adj G a b ∧ ∀ p, fb = some p → b ≠ nb G r p)
    {y : Fin n} (hy : Relation.ReflTransGen R r y) :
    ∀ T, ∃ t, T ≤ t ∧ node G r ((W G fb r)^[t] (e0, [])).2 = y := by
  have key : ∃ c, node G r c = y ∧ ∀ c', c' <:+ c → Full G fb r (e0, []) c' := by
    induction hy with
    | refl =>
      refine ⟨[], rfl, fun c' hc => ?_⟩
      rw [List.suffix_nil.1 hc]
      exact full_root hl hac h0
    | tail _ hab ih =>
      obtain ⟨c, rfl, hf⟩ := ih
      obtain ⟨ha, hne⟩ := hR _ _ hab
      obtain ⟨q, hq, rfl⟩ := adj_iff.1 ha
      by_cases hb : back fb c = some q
      · cases c with
        | nil => exact absurd rfl (hne q hb)
        | cons x c =>
          have hx : x.2 = q := by simpa [back] using hb
          refine ⟨c, ?_, fun c' hc => hf c' (hc.trans (List.suffix_cons _ _))⟩
          rw [← hx, nb_snd (hf _ List.suffix_rfl).1]
      · refine ⟨(q, rv G (node G r c) q) :: c, rfl, fun c' hc => ?_⟩
        rcases List.suffix_cons_iff.1 hc with rfl | hc
        · exact full_push hl hac (hf c List.suffix_rfl) hq hb
        · exact hf c' hc
  obtain ⟨c, rfl, hf⟩ := key
  have hF := hf c List.suffix_rfl
  have hpos : 0 < G.degree (node G r c) := by
    cases c with
    | nil => exact lt_of_le_of_lt (Nat.zero_le _) h0
    | cons x c => exact lt_of_le_of_lt (Nat.zero_le _) (valid_snd_lt hF.1)
  intro T
  obtain ⟨t, ht, h⟩ := hF.2 0 hpos T
  exact ⟨t, ht, by rw [h]⟩

end MobilityMatters.Survey.GrayHoleExploration.TreeWalk
