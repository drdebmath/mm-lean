module

public import MobilityMatters.Papers.ConnectedPartition
public import MobilityMatters.Papers.BlackHoleSodTwoAgents
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.List.GetD

@[expose] public section

/-!
# Two agents with a map locate the black hole with `O(n log n)` moves

[Dobrev2006Searching], §5, Algorithm 3 (*CompleteKnowledge*) with Algorithm 4
(*PartitionC*), in the asynchronous whiteboard model of `Papers/BlackHoleModel.lean`: two
agents that know the graph (a simple 2-connected port-labelled graph with a safe home base
`h`) locate the black hole `b ≠ h` in every fair execution, with at most
`2 (log₂ n + 2)(16 n + 16)` moves (`two_agents_solve_log_moves`).

## The protocol (`actF`)

The unexplored set is split in **balanced phases**.  A phase (`PD`) is an explored set `E`
(connected, containing `h`), two **parts** `part₀ ⊔ part₁ = V \ E`, each *good* for `E`
(every component of its induced graph has an edge to `E`: Dobrev's Lemma 5.2,
`ConnectedPartition.exists_partition`), a start node `s ∈ E`, and for each agent a closed
walk `routeᵢ` from `s` inside `E ∪ partᵢ` through every node of `partᵢ`, with at most `2n + 1`
nodes (a depth-first tour, `exists_tour`).  The phases are a function of a **history** of
events `(i, j)` ("agent `i` found the first unconfirmed new step `j` of the other agent's
route"): `pd [] = pd0`, `pd (H ++ [e]) = nextPD (pd H) e`.  `nextPD` keeps the explored set,
the finisher's part and the confirmed nodes of the other route, and splits the rest with
Lemma 5.2 at the edge `(R[j], R[j+1])`, the other agent's part getting `R[j+1]` (its possible
target in flight) and `⌊m/2⌋` nodes.  The map algorithm chooses partitions and tours
classically: the model does not charge local computation.

An agent walks its route; a **new** step (to a node of its part not yet on the route) is
cautious: go, come back, write a confirmation on the whiteboard, go again.  At the end of its
route it **chases** the other agent's route, passing new steps only when they are confirmed;
at the first unconfirmed one it writes the extended history there and starts the next phase.
The other agent **adopts** the event when it reads it at that node.  When the unexplored set
has one node left, it is the black hole, and the agent stops reporting the port to it.

## The proof

`InvH` (the balanced-phase invariant of `proof/black-hole-map-log-moves.md`): a global
history `HG`, its phases well formed and halving (`PhInv`), the boards (`BdOK`), the current
agents (`AgCur`) and a lagging agent (`AgLag`, whose possible target in flight stays in its
part of every later phase).  Every action preserves it (`step_inv`) and increases the measure
`mu` of the acting agent unless it terminates; a move is an action, so the moves are bounded
by the measure, which is at most `(log₂ n + 2) (16 n + 16)` per agent.
-/

namespace MobilityMatters.Papers.BlackHoleMapLogMoves

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.ConnectedPartition (Good ReachS StepIn AvoidReach exists_partition
  exists_cross)
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-! ## The graph -/

section Graph

variable (G : PortGraph V D)

/-- The simple graph under the ports. -/
def sg : SimpleGraph V := SimpleGraph.fromRel (Adj G)

variable {G}

lemma adj_symm {x y : V} (hxy : Adj G x y) : Adj G y x := by
  obtain ⟨p, hp, rfl⟩ := hxy
  exact ⟨G.rev x p, G.rev_valid x p hp, G.rev_spec x p hp⟩

lemma adj_ne (hG : NoLoops G) {x y : V} (hxy : Adj G x y) : x ≠ y := by
  obtain ⟨p, hp, rfl⟩ := hxy
  exact (hG x p hp).symm

lemma sg_adj (hG : NoLoops G) {x y : V} : (sg G).Adj x y ↔ Adj G x y := by
  simp only [sg, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact adj_symm h
  · intro h; exact ⟨adj_ne hG h, Or.inl h⟩

/-- **The bridge**: in a simple 2-connected graph, every node outside a set `S` containing
`h` reaches `S` while avoiding any other given node outside `S` (`AvoidReach`, the form of
2-connectivity used by Lemma 5.2). -/
lemma avoidReach_of (hG : NoLoops G) (h2 : TwoConnected G) {h : V} {S : Finset V}
    (hh : h ∈ S) : AvoidReach (sg G) S Sᶜ := by
  intro c hc x _ hxc
  have hhc : h ≠ c := by rintro rfl; exact (Finset.mem_compl.mp hc) hh
  refine ⟨h, hh, ?_⟩
  exact Relation.ReflTransGen.mono (fun a a' (hh : a ≠ c ∧ a' ≠ c ∧ Adj G a a') =>
    (⟨(sg_adj hG).2 hh.2.2, hh.2.1⟩ : (sg G).Adj a a' ∧ a' ≠ c)) _ _ (h2.2 c x h hxc hhc)

/-- `x` reaches `y` by a walk whose nodes after the first lie in `X`. -/
def Rch (G : PortGraph V D) (X : Finset V) (x y : V) : Prop :=
  Relation.ReflTransGen (fun a a' => Adj G a a' ∧ a' ∈ X) x y

lemma Rch.mono {X Y : Finset V} (hXY : X ⊆ Y) {x y : V} (hr : Rch G X x y) : Rch G Y x y :=
  Relation.ReflTransGen.mono (fun a b (hh : Adj G a b ∧ b ∈ X) =>
    (⟨hh.1, hXY hh.2⟩ : Adj G a b ∧ b ∈ Y)) _ _ hr

lemma Rch.trans {X : Finset V} {x y z : V} (h1 : Rch G X x y) (h2 : Rch G X y z) :
    Rch G X x z := Relation.ReflTransGen.trans h1 h2

lemma Rch.mem {X : Finset V} {x y : V} (hr : Rch G X x y) (hx : x ∈ X) : y ∈ X := by
  induction hr with
  | refl => exact hx
  | tail _ hcd _ => exact hcd.2

lemma Rch.symm {X : Finset V} {x y : V} (hr : Rch G X x y) (hx : x ∈ X) : Rch G X y x := by
  induction hr with
  | refl => exact .refl
  | @tail c d hxc hcd ih =>
    exact Relation.ReflTransGen.head ⟨adj_symm hcd.1, Rch.mem hxc hx⟩ ih

lemma Rch.single {X : Finset V} {x y : V} (hxy : Adj G x y) (hy : y ∈ X) : Rch G X x y :=
  Relation.ReflTransGen.single ⟨hxy, hy⟩

/-- A connected set: every node is reached from `h` inside it. -/
def Conn (G : PortGraph V D) (h : V) (X : Finset V) : Prop := ∀ x ∈ X, Rch G X h x

/-- A good set `W` of a connected set `E` makes `E ∪ W` connected. -/
lemma conn_union (hG : NoLoops G) {h : V} {E W : Finset V} (hE : Conn G h E)
    (hW : Good (sg G) E W) : Conn G h (E ∪ W) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (hE x hx).mono Finset.subset_union_left
  · obtain ⟨y, hxy, z, hz, hyz⟩ := hW x hx
    -- the walk from `x` to `y` inside `W`, reversed
    have hrev : ∀ a, Relation.ReflTransGen (StepIn (sg G) W) a y → a ∈ W →
        Rch G (E ∪ W) y a := by
      intro a ha
      induction ha using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | @head a a' haa' _ ih =>
        intro haW
        exact (ih haa'.2).trans (Rch.single (adj_symm ((sg_adj hG).1 haa'.1))
          (Finset.mem_union_right _ haW))
    have hyW : y ∈ W := by
      rcases hxy.cases_tail with h | ⟨_, -, h⟩
      · exact h ▸ hx
      · exact h.2
    exact ((hE z hz).mono Finset.subset_union_left).trans
      ((Rch.single (adj_symm ((sg_adj hG).1 hyz)) (Finset.mem_union_right _ hyW)).trans
        (hrev x hxy hx))

/-! ### Tours -/

/-- A **tour** of `X` from `s`: a closed walk from `s` inside `X` through every node of `X`,
with fewer than `2 |X|` nodes. -/
structure Tour (G : PortGraph V D) (X : Finset V) (s : V) (r : List V) : Prop where
  head : r.head? = some s
  last : r.getLast? = some s
  chain : r.IsChain (Adj G)
  sub : ∀ x ∈ r, x ∈ X
  cover : ∀ x ∈ X, x ∈ r
  len : r.length + 1 ≤ 2 * X.card

/-- A partial tour: a tour of `T ⊆ X`. -/
lemma tour_extend {X : Finset V} {s : V} (hc : ∀ x ∈ X, Rch G X s x) :
    ∀ m (T : Finset V), T ⊆ X → s ∈ T → (X \ T).card = m → ∀ r, Tour G T s r →
      ∃ r', Tour G X s r' := by
  intro m
  induction m with
  | zero =>
    intro T hTX _ hm r hr
    have : X ⊆ T := by
      intro x hx; by_contra hxT
      have : x ∈ X \ T := Finset.mem_sdiff.mpr ⟨hx, hxT⟩
      rw [Finset.card_eq_zero.mp hm] at this; simp at this
    rw [Finset.Subset.antisymm hTX this] at hr
    exact ⟨r, hr⟩
  | succ m ih =>
    intro T hTX hsT hm r hr
    obtain ⟨x, hx⟩ : (X \ T).Nonempty := by rw [← Finset.card_pos, hm]; omega
    obtain ⟨hxX, hxT⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨c, d, ⟨hcd, hdX⟩, hcT, hdT⟩ := exists_cross (P := (· ∈ T)) (hc x hxX) hsT hxT
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem (hr.cover c hcT)
    refine ih (insert d T) (Finset.insert_subset hdX hTX) (Finset.mem_insert_of_mem hsT)
      ?_ (l₁ ++ c :: d :: c :: l₂) ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Finset.sdiff_insert, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hdX, hdT⟩), hm]
      rfl
    · have := hr.head; simp only [List.head?_append, List.head?_cons] at this ⊢; exact this
    · have := hr.last
      simp only [List.getLast?_append, List.getLast?_cons, Option.getD_some] at this ⊢
      exact this
    · have := hr.chain
      rw [List.isChain_split] at this
      rw [List.isChain_append_cons_cons, List.isChain_cons_cons]
      exact ⟨this.1, hcd, adj_symm hcd, this.2⟩
    · intro y hy
      simp only [List.mem_append, List.mem_cons] at hy
      rcases hy with hy | rfl | rfl | rfl | hy
      · exact Finset.mem_insert_of_mem (hr.sub y (by simp [hy]))
      · exact Finset.mem_insert_of_mem hcT
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hcT
      · exact Finset.mem_insert_of_mem (hr.sub y (by simp [hy]))
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · have := hr.cover y hy
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    · have := hr.len
      rw [Finset.card_insert_of_notMem hdT]
      simp only [List.length_append, List.length_cons] at this ⊢
      omega

/-- **Every connected set has a tour** from each of its nodes. -/
lemma exists_tour {X : Finset V} {s : V} (hs : s ∈ X) (hc : ∀ x ∈ X, Rch G X s x) :
    ∃ r, Tour G X s r :=
  tour_extend hc _ {s} (Finset.singleton_subset_iff.mpr hs) (Finset.mem_singleton_self s) rfl
    [s] ⟨rfl, rfl, List.isChain_singleton _, by simp, by simp, by simp⟩

end Graph

/-! ## Routes and phases -/

section Phase

variable (G : PortGraph V D) (h : V)

/-- A **route** of a phase: a closed walk from `s` inside `X ∪ Pt` through every node of `Pt`,
read by positions (`r.getD t h`), with at most `2n + 1` nodes. -/
structure RouteOK (X Pt : Finset V) (s : V) (r : List V) : Prop where
  pos : 1 ≤ r.length
  first : r.getD 0 h = s
  last : r.getD (r.length - 1) h = s
  adj : ∀ t, t + 1 < r.length → Adj G (r.getD t h) (r.getD (t + 1) h)
  sub : ∀ t, t < r.length → r.getD t h ∈ X ∨ r.getD t h ∈ Pt
  cover : ∀ x ∈ Pt, ∃ t, t < r.length ∧ r.getD t h = x
  len : r.length ≤ 2 * Fintype.card V + 1

/-- The step `t` of the route `r` is **new**: it enters a node of the part `Pt` not yet on the
route. -/
def IsNew (r : List V) (Pt : Finset V) (t : ℕ) : Prop :=
  t + 1 < r.length ∧ r.getD (t + 1) h ∈ Pt ∧ r.getD (t + 1) h ∉ r.take (t + 1)

/-- A **phase**: the explored set, the two parts, the start node, the possible target in
flight of the previous phase, and the two routes. -/
structure PD (V : Type*) where
  /-- the explored set -/
  E : Finset V
  /-- the part of each agent -/
  part : Fin 2 → Finset V
  /-- the start node of the routes -/
  s : V
  /-- the node entered by the step at which the previous phase ended -/
  y : V
  /-- the route of each agent -/
  route : Fin 2 → List V

/-- The unexplored set of a phase. -/
def PD.U (P : PD V) : Finset V := P.part 0 ∪ P.part 1

/-- A phase is **well formed**. -/
structure PDOK (P : PD V) : Prop where
  hE : h ∈ P.E
  cover : ∀ x, x ∈ P.E ∨ x ∈ P.U
  dEU : Disjoint P.E P.U
  d01 : Disjoint (P.part 0) (P.part 1)
  conn : Conn G h P.E
  hs : P.s ∈ P.E
  good : ∀ i, Good (sg G) P.E (P.part i)
  route : ∀ i, RouteOK G h P.E (P.part i) P.s (P.route i)
  half : ∀ i, 2 * (P.part i).card ≤ P.U.card + 1

/-- The nodes of the other agent's route confirmed up to the position `j`. -/
def confSet (P : PD V) (e : Fin 2 × ℕ) : Finset V :=
  ((P.route (oth e.1)).take (e.2 + 1)).toFinset ∩ P.part (oth e.1)

/-- The explored set after the event `e`. -/
def nextE (P : PD V) (e : Fin 2 × ℕ) : Finset V := P.E ∪ P.part e.1 ∪ confSet P e

/-- The unexplored set after the event `e`. -/
def nextU (P : PD V) (e : Fin 2 × ℕ) : Finset V := P.part (oth e.1) \ confSet P e

/-- What the next phase must satisfy. -/
structure NextOK (E' U' : Finset V) (s' y' : V) (o : Fin 2) (Q : PD V) : Prop where
  hE : Q.E = E'
  hs : Q.s = s'
  hy : Q.y = y'
  hU : Q.U = U'
  big : 2 ≤ U'.card → PDOK G h Q ∧ y' ∈ Q.part o ∧ 1 < (Q.route o).length ∧
    (Q.route o).getD 0 h = s' ∧ (Q.route o).getD 1 h = y'

open Classical in
/-- **The next phase** (Algorithm 4, *PartitionC*): after the event `e = (i, j)`, the
explored set gains the part of `i` and the confirmed nodes of the other route `R`; the rest
is split by Lemma 5.2 at the edge `(R[j], R[j+1])`, the other agent keeping `R[j+1]`. -/
noncomputable def nextPD (P : PD V) (e : Fin 2 × ℕ) : PD V :=
  if hq : ∃ Q, NextOK G h (nextE P e) (nextU P e) ((P.route (oth e.1)).getD e.2 h)
      ((P.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) Q then Classical.choose hq
  else ⟨nextE P e, fun _ => ∅, h, h, fun _ => []⟩

/-- What the first phase must satisfy. -/
structure InitOK (Q : PD V) : Prop where
  hE : Q.E = {h}
  hs : Q.s = h
  ok : PDOK G h Q

open Classical in
/-- **The first phase**: `E = {h}`, the rest split by Lemma 5.2 at an edge of `h`. -/
noncomputable def pd0 : PD V :=
  if hq : ∃ Q, InitOK G h Q then Classical.choose hq else ⟨{h}, fun _ => ∅, h, h, fun _ => []⟩

/-- **The phase of a history.** -/
noncomputable def pd (H : List (Fin 2 × ℕ)) : PD V := H.foldl (nextPD G h) (pd0 G h)

lemma pd_snoc (H : List (Fin 2 × ℕ)) (e : Fin 2 × ℕ) :
    pd G h (H ++ [e]) = nextPD G h (pd G h H) e := by
  simp [pd, List.foldl_append]

variable {G h}

lemma U_oth (P : PD V) (o : Fin 2) : P.U = P.part o ∪ P.part (oth o) := by
  rcases fin2_cases o 0 with rfl | rfl
  · rfl
  · simp [PD.U, oth, Finset.union_comm]

lemma disj_oth {P : PD V} (hP : PDOK G h P) (o : Fin 2) : Disjoint (P.part o) (P.part (oth o)) := by
  rcases fin2_cases o 0 with rfl | rfl
  · exact hP.d01
  · exact hP.d01.symm

lemma getD_mem {r : List V} {t : ℕ} (ht : t < r.length) : r.getD t h ∈ r := by
  rw [List.getD_eq_getElem _ _ ht]; exact List.getElem_mem _

lemma mem_getD {r : List V} {x : V} (hx : x ∈ r) : ∃ t, t < r.length ∧ r.getD t h = x := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨t, ht, List.getD_eq_getElem _ _ ht⟩

lemma mem_take_getD {r : List V} {x : V} {j : ℕ} :
    x ∈ r.take (j + 1) ↔ ∃ t ≤ j, t < r.length ∧ r.getD t h = x := by
  rw [List.mem_take_iff_getElem]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by omega, by omega, List.getD_eq_getElem _ _ (by omega)⟩
  · rintro ⟨t, ht, htl, rfl⟩
    exact ⟨t, by omega, (List.getD_eq_getElem _ _ htl).symm⟩

/-- A route from a list. -/
lemma routeOK_of_list {X Pt : Finset V} {s : V} {r : List V} (hhd : r.head? = some s)
    (hlast : r.getLast? = some s) (hch : r.IsChain (Adj G)) (hsub : ∀ x ∈ r, x ∈ X ∨ x ∈ Pt)
    (hcov : ∀ x ∈ Pt, x ∈ r) (hlen : r.length ≤ 2 * Fintype.card V + 1) :
    RouteOK G h X Pt s r := by
  have hpos : 1 ≤ r.length := by
    rcases r with _ | ⟨a, r⟩
    · simp at hhd
    · simp
  refine ⟨hpos, ?_, ?_, ?_, ?_, ?_, hlen⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhd
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj hhd
  · rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
    rw [List.getD_eq_getElem _ _ (by omega)]; exact Option.some.inj hlast
  · intro t ht
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ ht]
    exact List.isChain_iff_getElem.mp hch t ht
  · intro t ht; exact hsub _ (getD_mem ht)
  · intro x hx; exact mem_getD (hcov x hx)

lemma card_le_n (X : Finset V) : X.card ≤ Fintype.card V := Finset.card_le_univ X

/-- A route from a tour from its start. -/
lemma routeOK_of_tour {X Pt : Finset V} {s : V} {r : List V} (ht : Tour G (X ∪ Pt) s r) :
    RouteOK G h X Pt s r :=
  routeOK_of_list ht.head ht.last ht.chain (fun x hx => Finset.mem_union.mp (ht.sub x hx))
    (fun x hx => ht.cover x (Finset.mem_union_right _ hx))
    (by have := ht.len; have := card_le_n (X ∪ Pt); omega)

/-- A route `s, y, …, y, s` from a tour from `y`. -/
lemma routeOK_of_tour' {X Pt : Finset V} {s y : V} {r : List V} (ht : Tour G (X ∪ Pt) y r)
    (hsy : Adj G s y) (hs : s ∈ X) :
    RouteOK G h X Pt s (s :: (r ++ [s])) ∧ 1 < (s :: (r ++ [s])).length ∧
      (s :: (r ++ [s])).getD 0 h = s ∧ (s :: (r ++ [s])).getD 1 h = y := by
  obtain ⟨r₀, rfl⟩ : ∃ r₀, r = y :: r₀ := by
    have hh := ht.head
    rcases r with _ | ⟨a, r₀⟩
    · simp at hh
    · simp at hh; exact ⟨r₀, by rw [hh]⟩
  refine ⟨routeOK_of_list (by simp) (by simp [List.getLast?_append, List.getLast?_cons]) ?_ ?_ ?_ ?_,
    by simp, rfl, by simp⟩
  · rw [List.cons_append, List.isChain_cons_cons]
    refine ⟨hsy, ?_⟩
    rw [show y :: (r₀ ++ [s]) = (y :: r₀) ++ [s] from rfl, List.isChain_append]
    refine ⟨ht.chain, List.isChain_singleton _, fun a ha c hc => ?_⟩
    have hl := ht.last
    rw [hl] at ha
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hc
    subst ha; subst hc
    exact adj_symm hsy
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inl hs
    rcases List.mem_append.mp hx with hx | hx
    · exact Finset.mem_union.mp (ht.sub x hx)
    · rw [List.mem_singleton.mp hx]; exact Or.inl hs
  · intro x hx
    have := ht.cover x (Finset.mem_union_right _ hx)
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  · have h1 := ht.len; have h2 := card_le_n (X ∪ Pt)
    simp only [List.length_cons, List.length_append, List.length_singleton,
      List.length_nil] at h1 ⊢
    omega

/-- Reaching every node of a connected set from any of its nodes. -/
lemma conn_from {X : Finset V} (hc : Conn G h X) (hh : h ∈ X) {s : V} (hs : s ∈ X) :
    ∀ x ∈ X, Rch G X s x :=
  fun x hx => ((hc s hs).symm hh).trans (hc x hx)

/-- **The split** (Lemma 5.2 and two tours): a connected explored set `E ∋ h`, an edge
`(s, y)` leaving it and at least two unexplored nodes give a well-formed phase in which the
agent `o` has `y`, `⌊m/2⌋` nodes, and a route starting `s, y`. -/
lemma split_exists (hG : NoLoops G) (h2 : TwoConnected G) {E : Finset V} (hhE : h ∈ E)
    (hc : Conn G h E) {s y : V} (hs : s ∈ E) (hy : y ∉ E) (hsy : Adj G s y)
    (hm : 2 ≤ Eᶜ.card) (o : Fin 2) :
    ∃ Q : PD V, Q.E = E ∧ Q.s = s ∧ Q.y = y ∧ Q.U = Eᶜ ∧ PDOK G h Q ∧ y ∈ Q.part o ∧
      1 < (Q.route o).length ∧ (Q.route o).getD 0 h = s ∧ (Q.route o).getD 1 h = y := by
  obtain ⟨A, hAE, hAk, hyA, hA, hB⟩ := exists_partition (avoidReach_of hG h2 hhE) hs hy
    ((sg_adj hG).2 (adj_symm hsy)) (Eᶜ.card / 2) (by omega) (Nat.div_le_self _ _)
  set B := Eᶜ \ A with hBdef
  have hAB : A ∪ B = Eᶜ := Finset.union_sdiff_of_subset hAE
  have hdAB : Disjoint A B := Finset.disjoint_sdiff
  have hBk : B.card = Eᶜ.card - Eᶜ.card / 2 := Finset.card_sdiff_of_subset hAE ▸ by rw [hAk]
  have hcA := conn_union hG hc hA
  have hcB := conn_union hG hc hB
  have hyEA : y ∈ E ∪ A := Finset.mem_union_right _ hyA
  obtain ⟨rA, hrA⟩ := exists_tour hyEA (conn_from hcA (Finset.mem_union_left _ hhE) hyEA)
  obtain ⟨rB, hrB⟩ := exists_tour (Finset.mem_union_left _ hs)
    (conn_from hcB (Finset.mem_union_left _ hhE) (Finset.mem_union_left _ hs))
  obtain ⟨hRA, hRA1, hRA0, hRAy⟩ := routeOK_of_tour' (h := h) hrA hsy hs
  have hRB := routeOK_of_tour (h := h) hrB
  refine ⟨⟨E, fun k => if k = o then A else B, s, y,
    fun k => if k = o then s :: (rA ++ [s]) else rB⟩, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [U_oth _ o]; simp [oth_ne o, hAB]
  · have hU : (⟨E, fun k => if k = o then A else B, s, y,
        fun k => if k = o then s :: (rA ++ [s]) else rB⟩ : PD V).U = Eᶜ := by
      rw [U_oth _ o]; simp [oth_ne o, hAB]
    have hpart : ∀ k : Fin 2, k = o ∨ k = oth o := fun k => fin2_cases k o
    refine ⟨hhE, fun x => ?_, ?_, ?_, hc, hs, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · rw [hU]; by_cases hx : x ∈ E
      · exact Or.inl hx
      · exact Or.inr (Finset.mem_compl.mpr hx)
    · rw [hU]; exact disjoint_compl_right
    · fin_cases o <;> simp [hdAB, hdAB.symm]
    · rcases hpart k with hk | hk <;> rw [hk]
      · simpa using hA
      · simpa [oth_ne o] using hB
    · rcases hpart k with hk | hk <;> rw [hk]
      · simpa using hRA
      · simpa [oth_ne o] using hRB
    · rw [hU]
      rcases hpart k with hk | hk <;> rw [hk]
      · simp only [ite_true, hAk]; omega
      · simp only [oth_ne o, ite_false, hBk]; omega
  · exact ⟨by simp [hyA], by simpa using hRA1, by simpa using hRA0, by simpa using hRAy⟩

end Phase

/-! ## The specifications of the phases -/

section Spec

variable {G : PortGraph V D} {h : V}

lemma U_eq_compl {P : PD V} (hP : PDOK G h P) : P.U = P.Eᶜ := by
  ext x
  rw [Finset.mem_compl]
  constructor
  · intro hx hE; exact Finset.disjoint_left.mp hP.dEU hE hx
  · intro hE; exact (hP.cover x).resolve_left hE

variable (hG : NoLoops G) (h2 : TwoConnected G)
include hG h2

/-- **The first phase is well formed**, with `E = {h}`. -/
lemma pd0_spec : InitOK G h (pd0 G h) := by
  suffices hq : ∃ Q, InitOK G h Q by
    rw [pd0]; rw [dif_pos hq]; exact Classical.choose_spec hq
  have hcard := h2.1
  obtain ⟨x, hxh⟩ := Fintype.exists_ne_of_one_lt_card (by omega) h
  obtain ⟨z, hz⟩ : ({x, h}ᶜ : Finset V).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl]
    have := Finset.card_le_two (a := x) (b := h); omega
  simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hr := h2.2 z x h (Ne.symm hz.1) (Ne.symm hz.2)
  obtain ⟨v, hhv, hvh⟩ : ∃ v, Adj G h v ∧ v ≠ h := by
    rcases hr.cases_tail with hh | ⟨a, -, ha⟩
    · exact absurd hh.symm hxh
    · exact ⟨a, adj_symm ha.2.2, adj_ne hG ha.2.2⟩
  have hm : 2 ≤ ({h}ᶜ : Finset V).card := by
    rw [Finset.card_compl, Finset.card_singleton]; omega
  obtain ⟨Q, hQE, hQs, -, -, hQ, -⟩ := split_exists hG h2 (Finset.mem_singleton_self h)
    (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact .refl) (Finset.mem_singleton_self h)
    (by simpa using hvh) hhv hm 0
  exact ⟨Q, hQE, hQs, hQ⟩

omit hG h2 in
lemma nextE_compl {P : PD V} (hP : PDOK G h P) (e : Fin 2 × ℕ) :
    (nextE P e)ᶜ = nextU P e := by
  have hU := U_oth P e.1
  have hd := disj_oth hP e.1
  ext x
  simp only [nextE, nextU, confSet, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
    Finset.mem_inter, not_or]
  constructor
  · rintro ⟨⟨hxE, hxi⟩, hxc⟩
    have := hP.cover x
    rw [hU, Finset.mem_union] at this
    rcases this with h1 | h1 | h1
    · exact absurd h1 hxE
    · exact absurd h1 hxi
    · exact ⟨h1, fun hh => hxc hh⟩
  · rintro ⟨hxo, hxc⟩
    refine ⟨⟨fun hE => ?_, fun hi => Finset.disjoint_left.mp hd hi hxo⟩, fun hh => hxc hh⟩
    exact Finset.disjoint_left.mp hP.dEU hE (by rw [hU]; exact Finset.mem_union_right _ hxo)

omit hG h2 in
/-- The positions `0..j` of the other route lie in the next explored set, and are reached
from `h` inside it. -/
lemma route_prefix {P : PD V} (hP : PDOK G h P) (e : Fin 2 × ℕ)
    (hj : e.2 + 1 < (P.route (oth e.1)).length) :
    ∀ t ≤ e.2, (P.route (oth e.1)).getD t h ∈ nextE P e ∧
      Rch G (nextE P e) h ((P.route (oth e.1)).getD t h) := by
  have hR := hP.route (oth e.1)
  have hin : ∀ t ≤ e.2, (P.route (oth e.1)).getD t h ∈ nextE P e := by
    intro t ht
    rcases hR.sub t (by omega) with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h1)
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨?_, h1⟩)
      exact List.mem_toFinset.mpr (mem_take_getD.mpr ⟨t, ht, by omega, rfl⟩)
  intro t ht
  refine ⟨hin t ht, ?_⟩
  induction t with
  | zero =>
    rw [hR.first]
    exact (hP.conn _ hP.hs).mono (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  | succ t ih =>
    exact (ih (by omega)).trans (Rch.single (hR.adj t (by omega)) (hin _ ht))

omit h2 in
lemma conn_nextE {P : PD V} (hP : PDOK G h P) (e : Fin 2 × ℕ)
    (hj : e.2 + 1 < (P.route (oth e.1)).length) : Conn G h (nextE P e) := by
  have hEi := conn_union hG hP.conn (hP.good e.1)
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · exact (hEi x hx).mono Finset.subset_union_left
  · obtain ⟨hxt, -⟩ := Finset.mem_inter.mp hx
    obtain ⟨t, ht, -, rfl⟩ := (mem_take_getD (h := h)).mp (List.mem_toFinset.mp hxt)
    exact (route_prefix hP e hj t ht).2

/-- **The next phase meets its specification** (after a valid event). -/
lemma next_spec {P : PD V} (hP : PDOK G h P) (e : Fin 2 × ℕ)
    (hnew : IsNew h (P.route (oth e.1)) (P.part (oth e.1)) e.2) :
    NextOK G h (nextE P e) (nextU P e) ((P.route (oth e.1)).getD e.2 h)
      ((P.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) (nextPD G h P e) := by
  suffices hq : ∃ Q, NextOK G h (nextE P e) (nextU P e) ((P.route (oth e.1)).getD e.2 h)
      ((P.route (oth e.1)).getD (e.2 + 1) h) (oth e.1) Q by
    rw [nextPD]; rw [dif_pos hq]; exact Classical.choose_spec hq
  by_cases hm : 2 ≤ (nextU P e).card
  · obtain ⟨hj, hyo, hyt⟩ := hnew
    have hpre := route_prefix hP e hj
    have hyE : (P.route (oth e.1)).getD (e.2 + 1) h ∉ nextE P e := by
      rw [← Finset.mem_compl, nextE_compl hP]
      refine Finset.mem_sdiff.mpr ⟨hyo, fun hc => hyt ?_⟩
      exact List.mem_toFinset.mp (Finset.mem_inter.mp hc).1
    obtain ⟨Q, hQE, hQs, hQy, hQU, hQ, hyQ, hl, h0, h1⟩ := split_exists (E := nextE P e) hG h2
      (Finset.mem_union_left _ (Finset.mem_union_left _ hP.hE)) (conn_nextE hG hP e hj)
      (hpre e.2 le_rfl).1 hyE ((hP.route (oth e.1)).adj e.2 hj)
      (by rwa [nextE_compl hP]) (oth e.1)
    exact ⟨Q, ⟨hQE, hQs, hQy, by rw [hQU, nextE_compl hP], fun _ => ⟨hQ, hyQ, hl, h0, h1⟩⟩⟩
  · refine ⟨⟨nextE P e, fun k => if k = oth e.1 then nextU P e else ∅,
      (P.route (oth e.1)).getD e.2 h, (P.route (oth e.1)).getD (e.2 + 1) h, fun _ => []⟩,
      ⟨rfl, rfl, rfl, ?_, fun hh => absurd hh hm⟩⟩
    rw [U_oth _ (oth e.1)]
    simp [oth_ne (oth e.1)]

end Spec

/-! ## The invariant of the phases -/

section PhaseInv

variable (G : PortGraph V D) (h b : V)

/-- The event at index `k` of a history. -/
def evAt (HG : List (Fin 2 × ℕ)) (k : ℕ) : Fin 2 × ℕ := HG.getD k (0, 0)

/-- The phase after the first `k` events of a history. -/
noncomputable def Pk (HG : List (Fin 2 × ℕ)) (k : ℕ) : PD V := pd G h (HG.take k)

/-- A **valid event** in the phase `P`: a new step of the other route, whose positions up to
it avoid the black hole, which lies in the other part. -/
structure EvOK (P : PD V) (e : Fin 2 × ℕ) : Prop where
  new : IsNew h (P.route (oth e.1)) (P.part (oth e.1)) e.2
  safe : ∀ t ≤ e.2, (P.route (oth e.1)).getD t h ≠ b
  bpart : b ∈ P.part (oth e.1)

/-- The facts about the phase after `k` events. -/
structure PhOK (P : PD V) (k : ℕ) : Prop where
  bU : b ∈ P.U
  halving : 2 ^ k * (P.U.card - 1) ≤ Fintype.card V - 2
  ok : 2 ≤ P.U.card → PDOK G h P
  sy : 1 ≤ k → P.y ∈ P.U ∧ Adj G P.s P.y

/-- **The invariant of the phases** of a history. -/
def PhInv (HG : List (Fin 2 × ℕ)) : Prop :=
  ∀ k ≤ HG.length, PhOK G h b (Pk G h HG k) k ∧
    (k < HG.length → 2 ≤ (Pk G h HG k).U.card ∧ EvOK h b (Pk G h HG k) (evAt HG k))

variable {G h b}

lemma Pk_length (HG : List (Fin 2 × ℕ)) : Pk G h HG HG.length = pd G h HG := by
  simp [Pk]

lemma Pk_append {HG : List (Fin 2 × ℕ)} {k : ℕ} (l : List (Fin 2 × ℕ)) (hk : k ≤ HG.length) :
    Pk G h (HG ++ l) k = Pk G h HG k := by
  simp [Pk, List.take_append_of_le_length hk]

lemma evAt_append {HG : List (Fin 2 × ℕ)} {k : ℕ} (l : List (Fin 2 × ℕ)) (hk : k < HG.length) :
    evAt (HG ++ l) k = evAt HG k := by
  simp [evAt, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma evAt_snoc (HG : List (Fin 2 × ℕ)) (e : Fin 2 × ℕ) : evAt (HG ++ [e]) HG.length = e := by
  simp [evAt, List.getD_eq_getElem?_getD]

lemma Pk_prefix {H HG : List (Fin 2 × ℕ)} (hp : H <+: HG) : Pk G h HG H.length = pd G h H := by
  obtain ⟨l, rfl⟩ := hp
  rw [Pk_append _ le_rfl, Pk_length]

variable (hG : NoLoops G) (h2 : TwoConnected G)
include hG h2

lemma phInv_nil (hb : b ≠ h) : PhInv G h b [] := by
  intro k hk
  simp only [List.length_nil, Nat.le_zero] at hk
  subst hk
  have hI := pd0_spec hG h2 (h := h)
  have hU : (Pk G h [] 0).U = {h}ᶜ := by
    simp only [Pk, List.take_nil, pd, List.foldl_nil]; rw [U_eq_compl hI.ok, hI.hE]
  have hcard := h2.1
  refine ⟨⟨by rw [hU]; simpa using hb, ?_, fun _ => ?_, fun hh => absurd hh (by omega)⟩,
    fun hh => absurd hh (by simp)⟩
  · rw [hU, Finset.card_compl, Finset.card_singleton]; simp; omega
  · simpa [Pk, pd] using hI.ok

/-- **A valid event preserves the invariant of the phases**: the next phase holds the black
hole, is well formed, and halves the unexplored set. -/
lemma phInv_snoc {HG : List (Fin 2 × ℕ)} (hI : PhInv G h b HG) {e : Fin 2 × ℕ}
    (hbig : 2 ≤ (pd G h HG).U.card) (he : EvOK h b (pd G h HG) e) :
    PhInv G h b (HG ++ [e]) := by
  intro k hk
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · obtain ⟨h1, h2'⟩ := hI k (by omega)
    rw [Pk_append _ (by omega)]
    refine ⟨h1, fun _ => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hk' | rfl
    · rw [evAt_append _ hk']; exact h2' hk'
    · rw [evAt_snoc, Pk_length]; exact ⟨hbig, he⟩
  · have hP : PDOK G h (pd G h HG) := by
      have := (hI _ le_rfl).1.ok; rw [Pk_length] at this; exact this hbig
    have hN := next_spec hG h2 hP e he.new
    have hPk : Pk G h (HG ++ [e]) (HG.length + 1) = nextPD G h (pd G h HG) e := by
      rw [← List.length_singleton (a := e), ← List.length_append, Pk_length, pd_snoc]
    have hbC : b ∉ confSet (pd G h HG) e := by
      intro hc
      obtain ⟨t, ht, -, hbt⟩ := mem_take_getD.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hc).1)
      exact he.safe t ht hbt
    have hsub : nextU (pd G h HG) e ⊆ (pd G h HG).part (oth e.1) := Finset.sdiff_subset
    have hy : ((pd G h HG).route (oth e.1)).getD (e.2 + 1) h ∈ nextU (pd G h HG) e := by
      refine Finset.mem_sdiff.mpr ⟨he.new.2.1, fun hc => he.new.2.2 ?_⟩
      exact List.mem_toFinset.mp (Finset.mem_inter.mp hc).1
    have hhalf := hP.half (oth e.1)
    have hcs := Finset.card_le_card hsub
    have hold := (hI _ le_rfl).1.halving
    rw [Pk_length] at hold
    rw [hPk]
    refine ⟨⟨?_, ?_, fun hh => (hN.big (by rwa [← hN.hU])).1, fun _ => ?_⟩, fun hh => by simp at hh⟩
    · rw [hN.hU]; exact Finset.mem_sdiff.mpr ⟨he.bpart, hbC⟩
    · rw [hN.hU, pow_succ]
      have : 2 * ((nextU (pd G h HG) e).card - 1) ≤ (pd G h HG).U.card - 1 := by omega
      calc 2 ^ HG.length * 2 * ((nextU (pd G h HG) e).card - 1)
          = 2 ^ HG.length * (2 * ((nextU (pd G h HG) e).card - 1)) := by ring
        _ ≤ 2 ^ HG.length * ((pd G h HG).U.card - 1) := Nat.mul_le_mul_left _ this
        _ ≤ _ := hold
    · rw [hN.hU, hN.hy, hN.hs]
      exact ⟨hy, (hP.route (oth e.1)).adj e.2 he.new.1⟩

omit hG h2 in
/-- **At most `log₂ n + 1` events.** -/
lemma length_le_log {HG : List (Fin 2 × ℕ)} (hI : PhInv G h b HG) :
    HG.length ≤ Nat.log2 (Fintype.card V) + 1 := by
  rcases Nat.eq_zero_or_pos HG.length with h0 | hpos
  · omega
  · obtain ⟨h1, h2'⟩ := hI (HG.length - 1) (by omega)
    have hb2 := (h2' (by omega)).1
    have := h1.halving
    have hp : 2 ^ (HG.length - 1) ≤ Fintype.card V := by
      have : 1 ≤ (Pk G h HG (HG.length - 1)).U.card - 1 := by omega
      calc 2 ^ (HG.length - 1) = 2 ^ (HG.length - 1) * 1 := by ring
        _ ≤ 2 ^ (HG.length - 1) * ((Pk G h HG (HG.length - 1)).U.card - 1) :=
          Nat.mul_le_mul_left _ this
        _ ≤ _ := by omega
    have hn : Fintype.card V ≠ 0 := by
      have := Nat.one_le_two_pow (n := HG.length - 1); omega
    have := (Nat.le_log2 hn).2 hp
    omega

end PhaseInv

/-! ## The protocol -/

/-- The mode of an agent: walking its own route, or chasing the other route. -/
inductive Mode where
  | walk
  | chase
  deriving DecidableEq

/-- The state of an agent: its identifier, its history, its mode, its position on the route
and the stage of a cautious step (`0`: before it, `1`: going, `2`: coming back). -/
structure St where
  id : Fin 2
  hist : List (Fin 2 × ℕ)
  mode : Mode
  pos : ℕ
  stg : ℕ
  deriving DecidableEq

/-- A whiteboard: the last history written there, and the confirmations
`(phase, agent, position)` of cautious steps. -/
structure Bd where
  hist : List (Fin 2 × ℕ)
  conf : List (ℕ × Fin 2 × ℕ)

section Protocol

variable (G : PortGraph V D) (h : V)

open Classical in
/-- The port from `x` to `y` (read off the map). -/
noncomputable def portTo (x y : V) : Option (Fin D) :=
  if hp : ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y then some (Classical.choose hp)
  else none

/-- Move from `x` to `y`. -/
noncomputable def goTo (x y : V) : Action D :=
  match portTo G x y with
  | some p => .go p
  | none => .wait

/-- The report of the last phase: the port from its start node to `y`. -/
noncomputable def outp (P : PD V) : List (Fin D) :=
  match portTo G P.s P.y with
  | some p => [p]
  | none => []

/-- The state after adopting an event. -/
def adoptSt (s : St) (e : Fin 2 × ℕ) : St := ⟨s.id, s.hist ++ [e], .walk, 0, 0⟩

open Classical in
/-- The action after adopting an event: stop if one unexplored node is left. -/
noncomputable def adoptAct (s : St) (e : Fin 2 × ℕ) : Action D :=
  if (pd G h (s.hist ++ [e])).U.card ≤ 1 then .stop (outp G (pd G h (s.hist ++ [e])))
  else .wait

open Classical in
/-- **One atomic action** (the whiteboard `w` of the agent's node; the node is known from the
state and the map). -/
noncomputable def actF (s : St) (w : Bd) : St × Bd × Action D :=
  match s.mode with
  | .walk =>
    if (s.stg = 0 ∨ s.stg = 2) ∧ w.hist[s.hist.length]? = some (oth s.id, s.pos) then
      (adoptSt s (oth s.id, s.pos), w, adoptAct G h s (oth s.id, s.pos))
    else if s.stg = 0 then
      if s.pos + 1 < ((pd G h s.hist).route s.id).length then
        if IsNew h ((pd G h s.hist).route s.id) ((pd G h s.hist).part s.id) s.pos then
          ({ s with stg := 1 }, w, goTo G (((pd G h s.hist).route s.id).getD s.pos h)
            (((pd G h s.hist).route s.id).getD (s.pos + 1) h))
        else ({ s with pos := s.pos + 1 }, w, goTo G (((pd G h s.hist).route s.id).getD s.pos h)
            (((pd G h s.hist).route s.id).getD (s.pos + 1) h))
      else ({ s with mode := .chase, pos := 0 }, w, .wait)
    else if s.stg = 1 then
      ({ s with stg := 2 }, w, goTo G (((pd G h s.hist).route s.id).getD (s.pos + 1) h)
        (((pd G h s.hist).route s.id).getD s.pos h))
    else ({ s with pos := s.pos + 1, stg := 0 },
      { w with conf := (s.hist.length, s.id, s.pos) :: w.conf },
      goTo G (((pd G h s.hist).route s.id).getD s.pos h)
        (((pd G h s.hist).route s.id).getD (s.pos + 1) h))
  | .chase =>
    if s.pos + 1 < ((pd G h s.hist).route (oth s.id)).length then
      if IsNew h ((pd G h s.hist).route (oth s.id)) ((pd G h s.hist).part (oth s.id)) s.pos ∧
          (s.hist.length, oth s.id, s.pos) ∉ w.conf then
        (adoptSt s (s.id, s.pos), { w with hist := s.hist ++ [(s.id, s.pos)] },
          adoptAct G h s (s.id, s.pos))
      else ({ s with pos := s.pos + 1 }, w,
        goTo G (((pd G h s.hist).route (oth s.id)).getD s.pos h)
          (((pd G h s.hist).route (oth s.id)).getD (s.pos + 1) h))
    else (s, w, .wait)

/-- **The protocol** (internal form). -/
noncomputable def logProto : Protocol St Bd D where
  init k := ⟨⟨k % 2, Nat.mod_lt _ (by norm_num)⟩, [], .walk, 0, 0⟩
  board0 := ⟨[], []⟩
  act s v := actF G h s v.board

end Protocol

/-! ## The invariant -/

/-- The configurations. -/
abbrev Cfg (V : Type*) (D : ℕ) := Config V St Bd D 2

section Inv

variable (G : PortGraph V D) (h b : V)

/-- The node of a walking agent at a node. -/
def wHere (R : List V) (p st : ℕ) : V := if st = 1 then R.getD (p + 1) h else R.getD p h

/-- The node a walking agent in transit has left. -/
def wSrc (R : List V) (p st : ℕ) : V :=
  if st = 0 then R.getD (p - 1) h else if st = 1 then R.getD p h else R.getD (p + 1) h

/-- **A walking agent** `i` in the phase `P` (number `k`), state `s`, status `st`, node `x`. -/
structure WOK (P : PD V) (i : Fin 2) (k : ℕ) (s : St) (st : Status D) (x : V) (bd : V → Bd) :
    Prop where
  stg : s.stg ≤ 2
  plen : s.pos < (P.route i).length
  stnew : s.stg ≠ 0 → IsNew h (P.route i) (P.part i) s.pos
  here : st = .here → x = wHere h (P.route i) s.pos s.stg
  tr : ∀ q, st = .transit q → x = wSrc h (P.route i) s.pos s.stg ∧
    portTo G x (wHere h (P.route i) s.pos s.stg) = some q ∧ (s.stg = 0 → 1 ≤ s.pos)
  dead : st = .dead → s.stg = 1 ∧ (P.route i).getD (s.pos + 1) h = b
  ndone : ∀ o, st ≠ .done o
  safe : ∀ t ≤ s.pos, (P.route i).getD t h ≠ b
  safe1 : s.stg = 2 ∨ (s.stg = 1 ∧ st = .here) → (P.route i).getD (s.pos + 1) h ≠ b
  conf : ∀ t < s.pos, IsNew h (P.route i) (P.part i) t →
    (k, i, t) ∈ (bd ((P.route i).getD t h)).conf

/-- **A chasing agent** `i` in the phase `P` (number `k`). -/
structure COK (P : PD V) (i : Fin 2) (k : ℕ) (s : St) (st : Status D) (x : V) (bd : V → Bd) :
    Prop where
  bpart : b ∈ P.part (oth i)
  here : st = .here → x = (P.route (oth i)).getD s.pos h
  tr : ∀ q, st = .transit q → 1 ≤ s.pos ∧ x = (P.route (oth i)).getD (s.pos - 1) h ∧
    portTo G x ((P.route (oth i)).getD s.pos h) = some q
  alive : st = .here ∨ ∃ q, st = .transit q
  safe : ∀ t ≤ s.pos, (P.route (oth i)).getD t h ≠ b
  conf : ∀ t < s.pos, IsNew h (P.route (oth i)) (P.part (oth i)) t →
    (k, oth i, t) ∈ (bd ((P.route (oth i)).getD t h)).conf

/-- **A current agent** (its history is the global one). -/
structure AgCur (HG : List (Fin 2 × ℕ)) (c : Cfg V D) (i : Fin 2) : Prop where
  done : ∀ o, c.status i = .done o →
    (pd G h HG).U.card ≤ 1 ∧ c.pos i = (pd G h HG).s ∧ o = outp G (pd G h HG) ∧
      (c.state i).mode = .walk ∧ (c.state i).pos = 0 ∧ (c.state i).stg = 0
  big : (∀ o, c.status i ≠ .done o) → 2 ≤ (pd G h HG).U.card
  walk : (c.state i).mode = .walk → (∀ o, c.status i ≠ .done o) →
    WOK G h b (pd G h HG) i HG.length (c.state i) (c.status i) (c.pos i) c.board
  chase : (c.state i).mode = .chase →
    COK G h b (pd G h HG) i HG.length (c.state i) (c.status i) (c.pos i) c.board

/-- **A lagging agent**: it walks in the phase of its (shorter) history; the global history
has, at its index, an event `(oth i, j)` of the other agent at its position `j`, and then
only events `(oth i, 0)`; its possible target in flight `R[j+1]` stays in its part. -/
structure AgLag (HG : List (Fin 2 × ℕ)) (c : Cfg V D) (i : Fin 2) : Prop where
  ev1 : (evAt HG (c.state i).hist.length).1 = oth i
  chain : ∀ k', (c.state i).hist.length < k' → k' < HG.length → evAt HG k' = (oth i, 0)
  walk : (c.state i).mode = .walk
  wok : WOK G h b (pd G h (c.state i).hist) i (c.state i).hist.length (c.state i)
    (c.status i) (c.pos i) c.board
  pj : (c.state i).pos ≤ (evAt HG (c.state i).hist.length).2
  pst : (c.state i).pos < (evAt HG (c.state i).hist.length).2 → (c.state i).stg = 0
  newc : ∀ t < (evAt HG (c.state i).hist.length).2,
    IsNew h ((pd G h (c.state i).hist).route i) ((pd G h (c.state i).hist).part i) t →
      t < (c.state i).pos
  board : (c.board (((pd G h (c.state i).hist).route i).getD
    (evAt HG (c.state i).hist.length).2 h)).hist = HG
  sy : ∀ k', (c.state i).hist.length < k' → k' ≤ HG.length →
    (Pk G h HG k').s = ((pd G h (c.state i).hist).route i).getD
      (evAt HG (c.state i).hist.length).2 h ∧
    (Pk G h HG k').y = ((pd G h (c.state i).hist).route i).getD
      ((evAt HG (c.state i).hist.length).2 + 1) h ∧
    (2 ≤ (Pk G h HG k').U.card →
      ((pd G h (c.state i).hist).route i).getD ((evAt HG (c.state i).hist.length).2 + 1) h ∈
        (Pk G h HG k').part i ∧ 1 < ((Pk G h HG k').route i).length ∧
      ((Pk G h HG k').route i).getD 0 h = ((pd G h (c.state i).hist).route i).getD
        (evAt HG (c.state i).hist.length).2 h ∧
      ((Pk G h HG k').route i).getD 1 h = ((pd G h (c.state i).hist).route i).getD
        ((evAt HG (c.state i).hist.length).2 + 1) h)

/-- **The whiteboards.** -/
structure BdOK (HG : List (Fin 2 × ℕ)) (c : Cfg V D) : Prop where
  pre : ∀ x, (c.board x).hist <+: HG
  conf : ∀ x k a t, (k, a, t) ∈ (c.board x).conf → k ≤ (c.state a).hist.length ∧
    ((Pk G h HG k).route a).getD (t + 1) h ≠ b ∧
    (k = (c.state a).hist.length → (c.state a).mode = .walk → t < (c.state a).pos)

/-- **The balanced-phase invariant**, for the global history `HG`. -/
structure InvH (HG : List (Fin 2 × ℕ)) (c : Cfg V D) : Prop where
  ph : PhInv G h b HG
  pre : ∀ i, (c.state i).hist <+: HG
  ids : ∀ i, (c.state i).id = i
  one : ∃ i, (c.state i).hist = HG
  cur : ∀ i, (c.state i).hist = HG → AgCur G h b HG c i
  lag : ∀ i, (c.state i).hist ≠ HG → AgLag G h b HG c i
  bd : BdOK G h b HG c

/-- The invariant. -/
def Inv (c : Cfg V D) : Prop := ∃ HG, InvH G h b HG c

/-! ### The measure -/

/-- The bound on the number of nodes of a route. -/
def Bmax (V : Type*) [Fintype V] : ℕ := 2 * Fintype.card V + 1

/-- The measure of one phase. -/
def Cc (V : Type*) [Fintype V] : ℕ := 8 * Bmax V + 8

/-- The measure inside a phase. -/
def loc (s : St) (st : Status D) : ℕ :=
  match s.mode, st with
  | .walk, .transit _ => 6 * s.pos + 2 * s.stg - 1
  | .walk, .dead => 6 * s.pos + 2 * s.stg - 1
  | .walk, _ => 6 * s.pos + 2 * s.stg
  | .chase, .transit _ => 6 * Bmax V + 5 + 2 * s.pos
  | .chase, _ => 6 * Bmax V + 6 + 2 * s.pos

/-- **The measure** of an agent. -/
def mu (s : St) (st : Status D) : ℕ := s.hist.length * Cc V + loc (V := V) s st

end Inv

/-! ## Moves along the map -/

section Moves

variable {G : PortGraph V D} {h b : V}

lemma portTo_spec {x y : V} {q : Fin D} (hq : portTo G x y = some q) :
    q.val < G.degree x ∧ G.nbr x q = y := by
  unfold portTo at hq
  split_ifs at hq with hp
  · cases hq; exact Classical.choose_spec hp

lemma portTo_some {x y : V} (hxy : Adj G x y) : ∃ q, portTo G x y = some q := by
  unfold portTo
  rw [dif_pos (show ∃ p : Fin D, p.val < G.degree x ∧ G.nbr x p = y from hxy)]
  exact ⟨_, rfl⟩

lemma goTo_spec {x y : V} (hxy : Adj G x y) :
    ∃ q, portTo G x y = some q ∧ goTo G x y = .go q ∧ q.val < G.degree x ∧ G.nbr x q = y := by
  obtain ⟨q, hq⟩ := portTo_some hxy
  exact ⟨q, hq, by simp [goTo, hq], portTo_spec hq⟩

lemma afterAct_go {x : V} {q : Fin D} (hq : q.val < G.degree x) :
    afterAct (net G) x (.go q) = .transit q := by
  simp [afterAct, net, hq]

lemma b_notin_E {P : PD V} (hP : PDOK G h P) (hb : b ∈ P.U) : b ∉ P.E :=
  fun hE => Finset.disjoint_left.mp hP.dEU hE hb

/-- **A step that is not new is safe**: it enters an explored node or a node already on the
route. -/
lemma safe_step {E Pt : Finset V} {s : V} {r : List V} (hr : RouteOK G h E Pt s r)
    (hbE : b ∉ E) {p : ℕ} (hsafe : ∀ t ≤ p, r.getD t h ≠ b) (hp : p + 1 < r.length)
    (hn : ¬ IsNew h r Pt p) : r.getD (p + 1) h ≠ b := by
  intro hb
  rcases hr.sub (p + 1) hp with h1 | h1
  · exact hbE (hb ▸ h1)
  · have : r.getD (p + 1) h ∈ r.take (p + 1) := by
      by_contra hc; exact hn ⟨hp, h1, hc⟩
    obtain ⟨t, ht, -, heq⟩ := (mem_take_getD (h := h)).mp this
    exact hsafe t ht (heq.trans hb)

/-- The black hole is on every route of the part that holds it, after its start. -/
lemma b_on_route {E Pt : Finset V} {s : V} {r : List V} (hr : RouteOK G h E Pt s r)
    (hbP : b ∈ Pt) : ∃ t, t < r.length ∧ r.getD t h = b := hr.cover b hbP

end Moves

/-! ## Walking and chasing agents -/

section Agents

variable {G : PortGraph V D} {h b : V}

lemma WOK.mono {P : PD V} {i : Fin 2} {k : ℕ} {s : St} {st : Status D} {x : V}
    {bd bd' : V → Bd} (hw : WOK G h b P i k s st x bd) (hbd : ∀ y, (bd y).conf ⊆ (bd' y).conf) :
    WOK G h b P i k s st x bd' :=
  { hw with conf := fun t ht hn => hbd _ (hw.conf t ht hn) }

lemma COK.mono {P : PD V} {i : Fin 2} {k : ℕ} {s : St} {st : Status D} {x : V}
    {bd bd' : V → Bd} (hw : COK G h b P i k s st x bd) (hbd : ∀ y, (bd y).conf ⊆ (bd' y).conf) :
    COK G h b P i k s st x bd' :=
  { hw with conf := fun t ht hn => hbd _ (hw.conf t ht hn) }

variable {P : PD V} (hP : PDOK G h P) (hbU : b ∈ P.U)
include hP hbU

lemma wHere_stg0 (R : List V) (p : ℕ) : wHere h R p 0 = R.getD p h := by simp [wHere]
lemma wHere_stg2 (R : List V) (p : ℕ) : wHere h R p 2 = R.getD p h := by simp [wHere]

omit hP hbU in
lemma wHere_stg1 (R : List V) (p : ℕ) : wHere h R p 1 = R.getD (p + 1) h := by simp [wHere]

/-- A new step at stage `0`. -/
lemma wok_new {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hw : WOK G h b P i k s .here x bd) (h0 : s.stg = 0) (hn : IsNew h (P.route i) (P.part i) s.pos) :
    ∃ q, goTo G x ((P.route i).getD (s.pos + 1) h) = .go q ∧ q.val < G.degree x ∧
      WOK G h b P i k { s with stg := 1 } (.transit q) x bd := by
  have hx : x = (P.route i).getD s.pos h := by rw [hw.here rfl, h0, wHere_stg0 hP hbU]
  obtain ⟨q, hq, hgo, hv, -⟩ := goTo_spec (hx ▸ (hP.route i).adj s.pos hn.1)
  refine ⟨q, hgo, hv, ⟨by simp, hw.plen, fun _ => hn, by simp, fun q' hq' => ?_, by simp,
    by simp, hw.safe, by simp, hw.conf⟩⟩
  cases hq'
  refine ⟨by simp [wSrc, hx], by rw [wHere_stg1]; exact hq, by simp⟩

/-- A step that is not new, at stage `0`. -/
lemma wok_old {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hw : WOK G h b P i k s .here x bd) (h0 : s.stg = 0)
    (hl : s.pos + 1 < (P.route i).length) (hn : ¬ IsNew h (P.route i) (P.part i) s.pos) :
    ∃ q, goTo G x ((P.route i).getD (s.pos + 1) h) = .go q ∧ q.val < G.degree x ∧
      WOK G h b P i k { s with pos := s.pos + 1 } (.transit q) x bd := by
  have hx : x = (P.route i).getD s.pos h := by rw [hw.here rfl, h0, wHere_stg0 hP hbU]
  obtain ⟨q, hq, hgo, hv, -⟩ := goTo_spec (hx ▸ (hP.route i).adj s.pos hl)
  have hsafe := safe_step (hP.route i) (b_notin_E hP hbU) hw.safe hl hn
  refine ⟨q, hgo, hv, ⟨by simp [h0], hl, fun hh => absurd h0 hh, by simp,
    fun q' hq' => ?_, by simp, by simp, fun t ht => ?_, fun hh => ?_, fun t ht hnt => ?_⟩⟩
  · cases hq'
    refine ⟨by simp [wSrc, h0, hx], ?_, fun _ => by simp⟩
    simp only [h0, wHere_stg0 hP hbU]; exact hq
  · dsimp only at ht ⊢
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact hw.safe t (by omega)
    · exact hsafe
  · simp [h0] at hh
  · dsimp only at ht ⊢
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht | rfl
    · exact hw.conf t ht hnt
    · exact absurd hnt hn

/-- Coming back, at stage `1`. -/
lemma wok_back {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hw : WOK G h b P i k s .here x bd) (h1 : s.stg = 1) :
    ∃ q, goTo G x ((P.route i).getD s.pos h) = .go q ∧ q.val < G.degree x ∧
      WOK G h b P i k { s with stg := 2 } (.transit q) x bd := by
  have hn := hw.stnew (by omega)
  have hx : x = (P.route i).getD (s.pos + 1) h := by rw [hw.here rfl, h1, wHere_stg1]
  obtain ⟨q, hq, hgo, hv, -⟩ := goTo_spec (hx ▸ adj_symm ((hP.route i).adj s.pos hn.1))
  refine ⟨q, hgo, hv, ⟨by simp, hw.plen, fun _ => hn, by simp, fun q' hq' => ?_, by simp,
    by simp, hw.safe, fun _ => hw.safe1 (Or.inr ⟨h1, rfl⟩), hw.conf⟩⟩
  cases hq'
  refine ⟨by simp [wSrc, hx], by rw [wHere_stg2 hP hbU]; exact hq, by simp⟩

/-- The confirmation, at stage `2`: the board of the node gains `(k, i, p)`. -/
lemma wok_conf {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hw : WOK G h b P i k s .here x bd) (h2 : s.stg = 2) :
    ∃ q, goTo G x ((P.route i).getD (s.pos + 1) h) = .go q ∧ q.val < G.degree x ∧
      x = (P.route i).getD s.pos h ∧
      WOK G h b P i k { s with pos := s.pos + 1, stg := 0 } (.transit q) x
        (Function.update bd x { bd x with conf := (k, i, s.pos) :: (bd x).conf }) := by
  have hn := hw.stnew (by omega)
  have hx : x = (P.route i).getD s.pos h := by rw [hw.here rfl, h2, wHere_stg2 hP hbU]
  obtain ⟨q, hq, hgo, hv, -⟩ := goTo_spec (hx ▸ (hP.route i).adj s.pos hn.1)
  have hs1 := hw.safe1 (Or.inl h2)
  refine ⟨q, hgo, hv, hx, ⟨by simp, hn.1, fun hh => absurd rfl hh, by simp,
    fun q' hq' => ?_, by simp, by simp, fun t ht => ?_, fun hh => ?_, fun t ht hnt => ?_⟩⟩
  · cases hq'
    refine ⟨by simp [wSrc, hx], ?_, fun _ => by simp⟩
    simp only [wHere_stg0 hP hbU]; exact hq
  · dsimp only at ht ⊢
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact hw.safe t (by omega)
    · exact hs1
  · simp at hh
  · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht | rfl
    · have := hw.conf t ht hnt
      by_cases hxt : (P.route i).getD t h = x
      · rw [hxt, Function.update_self]; exact List.mem_cons_of_mem _ (hxt ▸ this)
      · rw [Function.update_of_ne hxt]; exact this
    · rw [← hx, Function.update_self]; exact List.mem_cons_self

omit hP hbU in
/-- Arrival of a walking agent. -/
lemma wok_arrive {P : PD V} {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd} {q : Fin D}
    (hw : WOK G h b P i k s (.transit q) x bd) :
    G.nbr x q = wHere h (P.route i) s.pos s.stg ∧
    (G.nbr x q = b → s.stg = 1 ∧ (P.route i).getD (s.pos + 1) h = b) ∧
    (G.nbr x q ≠ b → WOK G h b P i k s .here (G.nbr x q) bd) ∧
    (G.nbr x q = b → WOK G h b P i k s .dead x bd) := by
  obtain ⟨hx, hq, hp1⟩ := hw.tr q rfl
  have hnb : G.nbr x q = wHere h (P.route i) s.pos s.stg := (portTo_spec hq).2
  have hst : G.nbr x q = b → s.stg = 1 ∧ (P.route i).getD (s.pos + 1) h = b := by
    intro hb
    rw [hnb] at hb
    unfold wHere at hb
    split_ifs at hb with h1
    · exact ⟨h1, hb⟩
    · exact absurd hb (hw.safe s.pos le_rfl)
  refine ⟨hnb, hst, fun hb => ⟨hw.stg, hw.plen, hw.stnew, fun _ => hnb, by simp, by simp,
    by simp, hw.safe, fun hh => ?_, hw.conf⟩, fun hb => ⟨hw.stg, hw.plen, hw.stnew, by simp,
    by simp, fun _ => hst hb, by simp, hw.safe, fun hh => ?_, hw.conf⟩⟩
  · rcases hh with hh | ⟨h1, -⟩
    · exact hw.safe1 (Or.inl hh)
    · rw [hnb, h1, wHere_stg1] at hb; exact hb
  · rcases hh with hh | ⟨-, hh⟩
    · exact hw.safe1 (Or.inl hh)
    · cases hh

/-- The chaser cannot reach the end of the route it chases. -/
lemma cok_plen {i : Fin 2} {k : ℕ} {s : St} {st : Status D} {x : V} {bd : V → Bd}
    (hc : COK G h b P i k s st x bd) : s.pos + 1 < (P.route (oth i)).length := by
  obtain ⟨t, ht, htb⟩ := b_on_route (hP.route (oth i)) hc.bpart
  by_contra hcon
  exact hc.safe t (by omega) htb

/-- A chasing move. -/
lemma cok_move {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hc : COK G h b P i k s .here x bd)
    (hsafe : (P.route (oth i)).getD (s.pos + 1) h ≠ b)
    (hcf : IsNew h (P.route (oth i)) (P.part (oth i)) s.pos →
      (k, oth i, s.pos) ∈ (bd x).conf) :
    ∃ q, goTo G x ((P.route (oth i)).getD (s.pos + 1) h) = .go q ∧ q.val < G.degree x ∧
      COK G h b P i k { s with pos := s.pos + 1 } (.transit q) x bd := by
  have hl := cok_plen hP hbU hc
  have hx := hc.here rfl
  obtain ⟨q, hq, hgo, hv, -⟩ := goTo_spec (hx ▸ (hP.route (oth i)).adj s.pos hl)
  refine ⟨q, hgo, hv, ⟨hc.bpart, by simp, fun q' hq' => ?_, Or.inr ⟨q, rfl⟩,
    fun t ht => ?_, fun t ht hnt => ?_⟩⟩
  · cases hq'; exact ⟨by simp, by simp [hx], hq⟩
  · dsimp only at ht ⊢
    rcases Nat.lt_or_eq_of_le ht with ht | rfl
    · exact hc.safe t (by omega)
    · exact hsafe
  · dsimp only at ht ⊢
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht | rfl
    · exact hc.conf t ht hnt
    · rw [← hx]; exact hcf hnt

omit hP hbU in
/-- Arrival of a chasing agent. -/
lemma cok_arrive {P : PD V} {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd} {q : Fin D}
    (hc : COK G h b P i k s (.transit q) x bd) :
    G.nbr x q = (P.route (oth i)).getD s.pos h ∧ G.nbr x q ≠ b ∧
      COK G h b P i k s .here (G.nbr x q) bd := by
  obtain ⟨-, -, hq⟩ := hc.tr q rfl
  have hnb := (portTo_spec hq).2
  refine ⟨hnb, hnb ▸ hc.safe s.pos le_rfl, ⟨hc.bpart, fun _ => hnb, by simp,
    Or.inl rfl, hc.safe, hc.conf⟩⟩

/-- **The end of the route**: the agent has visited its whole part, so the black hole is in
the other part, and it starts chasing from the start node. -/
lemma cok_start {i : Fin 2} {k : ℕ} {s : St} {x : V} {bd : V → Bd}
    (hw : WOK G h b P i k s .here x bd) (h0 : s.stg = 0)
    (hend : ¬ s.pos + 1 < (P.route i).length) :
    COK G h b P i k { s with mode := .chase, pos := 0 } .here x bd := by
  have hp : s.pos = (P.route i).length - 1 := by have := hw.plen; omega
  have hx : x = P.s := by
    rw [hw.here rfl, h0, wHere_stg0 hP hbU, hp, (hP.route i).last]
  have hbi : b ∉ P.part i := by
    intro hbi
    obtain ⟨t, ht, htb⟩ := b_on_route (hP.route i) hbi
    exact hw.safe t (by omega) htb
  have hbo : b ∈ P.part (oth i) := by
    have := hbU; rw [U_oth P i, Finset.mem_union] at this
    exact this.resolve_left hbi
  refine ⟨hbo, fun _ => by rw [hx]; exact (hP.route (oth i)).first.symm, by simp, Or.inl rfl,
    fun t ht => ?_, fun t ht => by simp at ht⟩
  simp only [Nat.le_zero] at ht
  subst ht
  rw [(hP.route (oth i)).first]
  exact fun hs => b_notin_E hP hbU (hs ▸ hP.hs)

end Agents

/-! ## Gluing one agent's action into the invariant -/

section Glue

variable {G : PortGraph V D} {h b : V}

lemma agCur_frame {HG : List (Fin 2 × ℕ)} {c c' : Cfg V D} {i : Fin 2}
    (hc : AgCur G h b HG c i) (hs : c'.state i = c.state i) (hst : c'.status i = c.status i)
    (hp : c'.pos i = c.pos i) (hbd : ∀ y, (c.board y).conf ⊆ (c'.board y).conf) :
    AgCur G h b HG c' i := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hst, hp, hs]; exact hc.done
  · rw [hst]; exact hc.big
  · rw [hs, hst, hp]; exact fun h1 h2 => (hc.walk h1 h2).mono hbd
  · rw [hs, hst, hp]; exact fun h1 => (hc.chase h1).mono hbd

lemma agLag_frame {HG : List (Fin 2 × ℕ)} {c c' : Cfg V D} {i : Fin 2}
    (hc : AgLag G h b HG c i) (hs : c'.state i = c.state i) (hst : c'.status i = c.status i)
    (hp : c'.pos i = c.pos i) (hbd : ∀ y, (c.board y).conf ⊆ (c'.board y).conf)
    (hbh : ∀ y, (c'.board y).hist = (c.board y).hist) : AgLag G h b HG c' i := by
  obtain ⟨e1, ch, wk, wok, pj, pst, nc, bdh, sy⟩ := hc
  exact ⟨by rw [hs]; exact e1, by rw [hs]; exact ch, by rw [hs]; exact wk,
    by rw [hs, hst, hp]; exact wok.mono hbd, by rw [hs]; exact pj, by rw [hs]; exact pst,
    by rw [hs]; exact nc, by rw [hs, hbh]; exact bdh, by rw [hs]; exact sy⟩

/-- **The glue** for an action that keeps the global history. -/
lemma glue_same {HG : List (Fin 2 × ℕ)} {c c' : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c'.state (oth j) = c.state (oth j)) (hst : c'.status (oth j) = c.status (oth j))
    (hp : c'.pos (oth j) = c.pos (oth j))
    (hbh : ∀ y, (c'.board y).hist = (c.board y).hist)
    (hbc : ∀ y, (c.board y).conf ⊆ (c'.board y).conf)
    (hnew : ∀ y k a t, (k, a, t) ∈ (c'.board y).conf → (k, a, t) ∉ (c.board y).conf →
      k ≤ (c'.state a).hist.length ∧ ((Pk G h HG k).route a).getD (t + 1) h ≠ b ∧
      (k = (c'.state a).hist.length → (c'.state a).mode = .walk → t < (c'.state a).pos))
    (hid : (c'.state j).id = j)
    (hhist : (c'.state j).hist = (c.state j).hist ∨ ((c.state j).hist ≠ HG ∧
      (c'.state j).hist <+: HG ∧ (c.state j).hist.length < (c'.state j).hist.length))
    (hmono : (c'.state j).hist = (c.state j).hist → (c'.state j).mode = .walk →
      (c.state j).mode = .walk ∧ (c.state j).pos ≤ (c'.state j).pos)
    (hcur : (c'.state j).hist = HG → AgCur G h b HG c' j)
    (hlag : (c'.state j).hist ≠ HG → AgLag G h b HG c' j) : InvH G h b HG c' := by
  have hcases : ∀ i : Fin 2, i = j ∨ i = oth j := fun i => fin2_cases i j
  refine ⟨hI.ph, fun i => ?_, fun i => ?_, ?_, fun i hi => ?_, fun i hi => ?_, ⟨fun y => ?_, ?_⟩⟩
  · rcases hcases i with rfl | rfl
    · rcases hhist with h1 | ⟨-, h1, -⟩
      · rw [h1]; exact hI.pre i
      · exact h1
    · rw [hs]; exact hI.pre _
  · rcases hcases i with rfl | rfl
    · exact hid
    · rw [hs]; exact hI.ids _
  · obtain ⟨i, hi⟩ := hI.one
    rcases hcases i with rfl | rfl
    · rcases hhist with h1 | ⟨h1, -⟩
      · exact ⟨i, by rw [h1, hi]⟩
      · exact absurd hi h1
    · exact ⟨oth j, by rw [hs, hi]⟩
  · rcases hcases i with rfl | rfl
    · exact hcur hi
    · exact agCur_frame (hI.cur _ (by rwa [hs] at hi)) hs hst hp hbc
  · rcases hcases i with rfl | rfl
    · exact hlag hi
    · exact agLag_frame (hI.lag _ (by rwa [hs] at hi)) hs hst hp hbc hbh
  · rw [hbh]; exact hI.bd.pre y
  · intro y k a t hm
    by_cases hold : (k, a, t) ∈ (c.board y).conf
    · obtain ⟨h1, h2, h3⟩ := hI.bd.conf y k a t hold
      rcases hcases a with rfl | rfl
      · refine ⟨?_, h2, fun hk hw => ?_⟩
        · rcases hhist with h4 | ⟨-, -, h4⟩
          · rw [h4]; exact h1
          · omega
        · rcases hhist with h4 | ⟨-, -, h4⟩
          · obtain ⟨h5, h6⟩ := hmono h4 hw
            exact lt_of_lt_of_le (h3 (by rw [hk, h4]) h5) h6
          · omega
      · rw [hs]; exact ⟨h1, h2, h3⟩
    · exact hnew y k a t hm hold

/-- The own invariant after an action of a walking agent that keeps its history. -/
lemma own_walk {HG : List (Fin 2 × ℕ)} {c c' : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hnd : ∀ o, c.status j ≠ .done o)
    (hs' : (c'.state j).hist = (c.state j).hist) (hm' : (c'.state j).mode = .walk)
    (hbh : ∀ y, (c'.board y).hist = (c.board y).hist)
    (hw' : WOK G h b (pd G h (c.state j).hist) j (c.state j).hist.length (c'.state j)
      (c'.status j) (c'.pos j) c'.board)
    (hlagc : (c.state j).hist ≠ HG →
      (c'.state j).pos ≤ (evAt HG (c.state j).hist.length).2 ∧
      ((c'.state j).pos < (evAt HG (c.state j).hist.length).2 → (c'.state j).stg = 0) ∧
      (∀ t < (evAt HG (c.state j).hist.length).2,
        IsNew h ((pd G h (c.state j).hist).route j) ((pd G h (c.state j).hist).part j) t →
          t < (c'.state j).pos)) :
    ((c'.state j).hist = HG → AgCur G h b HG c' j) ∧
    ((c'.state j).hist ≠ HG → AgLag G h b HG c' j) := by
  constructor
  · intro hH
    have hH0 : (c.state j).hist = HG := hs' ▸ hH
    have hc := hI.cur j hH0
    rw [hH0] at hw'
    exact ⟨fun o ho => absurd ho (hw'.ndone o), fun _ => hc.big hnd, fun _ _ => hw',
      fun hh => by rw [hm'] at hh; cases hh⟩
  · intro hH
    have hH0 : (c.state j).hist ≠ HG := hs' ▸ hH
    have hl := hI.lag j hH0
    obtain ⟨l1, l2, l3⟩ := hlagc hH0
    obtain ⟨e1, ch, -, -, -, -, -, bdh, sy⟩ := hl
    exact ⟨by rw [hs']; exact e1, by rw [hs']; exact ch, hm', by rw [hs']; exact hw',
      by rw [hs']; exact l1, by rw [hs']; exact l2, by rw [hs']; exact l3,
      by rw [hs', hbh]; exact bdh, by rw [hs']; exact sy⟩

/-- The walking agent's record in the old configuration. -/
lemma wok_of {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hm : (c.state j).mode = .walk) (hnd : ∀ o, c.status j ≠ .done o) :
    WOK G h b (pd G h (c.state j).hist) j (c.state j).hist.length (c.state j) (c.status j)
      (c.pos j) c.board := by
  by_cases hH : (c.state j).hist = HG
  · have := (hI.cur j hH).walk hm hnd; rw [hH]; exact this
  · exact (hI.lag j hH).wok

/-- The phase of an agent that is not done is well formed and holds the black hole. -/
lemma pdok_of {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hnd : ∀ o, c.status j ≠ .done o) :
    PDOK G h (pd G h (c.state j).hist) ∧ b ∈ (pd G h (c.state j).hist).U ∧
      2 ≤ (pd G h (c.state j).hist).U.card := by
  have hpre := hI.pre j
  have hlen := hpre.length_le
  obtain ⟨h1, h2⟩ := hI.ph _ hlen
  rw [Pk_prefix hpre] at h1 h2
  have hbig : 2 ≤ (pd G h (c.state j).hist).U.card := by
    by_cases hH : (c.state j).hist = HG
    · have := (hI.cur j hH).big hnd; rw [hH]; exact this
    · exact (h2 (lt_of_le_of_ne hlen (fun hh => hH (hpre.eq_of_length hh)))).1
  exact ⟨h1.ok hbig, h1.bU, hbig⟩

lemma evAt_getElem? {HG : List (Fin 2 × ℕ)} {k : ℕ} (hk : k < HG.length) :
    HG[k]? = some (evAt HG k) := by
  simp [evAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

/-- A current agent never adopts: the boards hold prefixes of the global history. -/
lemma cur_no_adopt {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) {j : Fin 2}
    (hH : (c.state j).hist = HG) (y : V) : (c.board y).hist[(c.state j).hist.length]? = none := by
  have := (hI.bd.pre y).length_le
  rw [List.getElem?_eq_none_iff]; rw [hH]; exact this

/-- A lagging agent at the event's position reads the event. -/
lemma lag_adopts {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) {j : Fin 2}
    (hH : (c.state j).hist ≠ HG) (hs : c.status j = .here)
    (hst : (c.state j).stg = 0 ∨ (c.state j).stg = 2)
    (hp : (c.state j).pos = (evAt HG (c.state j).hist.length).2) :
    (c.board (c.pos j)).hist[(c.state j).hist.length]? =
      some (oth (c.state j).id, (c.state j).pos) := by
  have hl := hI.lag j hH
  have hlt : (c.state j).hist.length < HG.length :=
    lt_of_le_of_ne (hI.pre j).length_le (fun hh => hH ((hI.pre j).eq_of_length hh))
  have hx : c.pos j = ((pd G h (c.state j).hist).route j).getD
      (evAt HG (c.state j).hist.length).2 h := by
    rw [hl.wok.here hs, ← hp]
    rcases hst with h0 | h0 <;> simp [wHere, h0]
  rw [hx, hl.board, evAt_getElem? hlt, hI.ids j, ← hl.ev1, hp]

end Glue

/-! ## One action -/

section Step

variable {G : PortGraph V D} {h b : V}

/-- The configuration after agent `j` dies. -/
def kill (c : Cfg V D) (j : Fin 2) : Cfg V D := { c with status := Function.update c.status j .dead }

/-- The configuration after agent `j` arrives at `x` through the port `en`. -/
def land (c : Cfg V D) (j : Fin 2) (x : V) (en : Fin D) : Cfg V D :=
  { c with pos := Function.update c.pos j x, entry := Function.update c.entry j (some en),
           status := Function.update c.status j .here }

/-- The configuration after agent `j` changes its state and its status. -/
def upd (c : Cfg V D) (j : Fin 2) (s' : St) (st' : Status D) : Cfg V D :=
  { c with state := Function.update c.state j s', status := Function.update c.status j st' }

variable (G h b) in
/-- What an action of agent `j` achieves: the invariant, and the measure of `j` grows unless
`j` dies on arrival. -/
def Good (c c' : Cfg V D) (j : Fin 2) : Prop :=
  (∃ HG', InvH G h b HG' c') ∧
  (mu (V := V) (c.state j) (c.status j) < mu (V := V) (c'.state j) (c'.status j) ∨
    (c'.status j = .dead ∧ c'.state j = c.state j ∧ ∃ q, c.status j = .transit q))

lemma actStep_eq (c : Cfg V D) (j : Fin 2) {s' : St} {w' : Bd} {a : Action D}
    (hr : actF G h (c.state j) (c.board (c.pos j)) = (s', w', a)) :
    actStep (net G) (logProto G h) c j =
      { c with state := Function.update c.state j s'
               board := Function.update c.board (c.pos j) w'
               status := Function.update c.status j (afterAct (net G) (c.pos j) a) } := by
  have : (logProto G h).act (c.state j) (viewOf (net G) c j) = (s', w', a) := hr
  simp only [actStep, this]
  congr
  exact Subsingleton.elim _ _

lemma prefix_getElem? {l₁ l₂ : List (Fin 2 × ℕ)} (hp : l₁ <+: l₂) {k : ℕ} {x : Fin 2 × ℕ}
    (hx : l₁[k]? = some x) : l₂[k]? = some x := by
  obtain ⟨t, rfl⟩ := hp
  have hk : k < l₁.length := (List.getElem?_eq_some_iff.mp hx).1
  rw [List.getElem?_append_left hk]; exact hx

lemma take_succ_evAt {HG : List (Fin 2 × ℕ)} {k : ℕ} (hk : k < HG.length) :
    HG.take (k + 1) = HG.take k ++ [evAt HG k] := by
  rw [List.take_add_one, evAt_getElem? hk]; rfl

lemma loc_walk_le {s : St} {st : Status D} (hm : s.mode = .walk) (hst : s.stg ≤ 2)
    (hp : s.pos + 1 ≤ 2 * Fintype.card V + 1) : loc (V := V) s st + 1 ≤ Cc V := by
  unfold loc Cc Bmax
  rw [hm]
  cases st <;> simp only <;> omega

lemma loc_chase_le {s : St} {st : Status D} (hm : s.mode = .chase)
    (hp : s.pos + 1 ≤ 2 * Fintype.card V + 1) : loc (V := V) s st + 1 ≤ Cc V := by
  unfold loc Cc Bmax
  rw [hm]
  cases st <;> simp only <;> omega

/-- The event of a lagging agent is valid in its phase. -/
lemma lag_ev {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) {j : Fin 2}
    (hH : (c.state j).hist ≠ HG) :
    (c.state j).hist.length < HG.length ∧
    EvOK h b (pd G h (c.state j).hist) (evAt HG (c.state j).hist.length) ∧
    oth (evAt HG (c.state j).hist.length).1 = j := by
  have hpre := hI.pre j
  have hlt : (c.state j).hist.length < HG.length :=
    lt_of_le_of_ne hpre.length_le (fun hh => hH (hpre.eq_of_length hh))
  have := ((hI.ph _ hpre.length_le).2 hlt).2
  rw [Pk_prefix hpre] at this
  exact ⟨hlt, this, by rw [(hI.lag j hH).ev1, oth_oth]⟩

/-- A walking action that moves and keeps the whiteboards. -/
lemma good_walk_go {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c.status j = .here) {s' : St} {q : Fin D}
    (hr : actF G h (c.state j) (c.board (c.pos j)) = (s', c.board (c.pos j), .go q))
    (hq : q.val < G.degree (c.pos j))
    (hhist : s'.hist = (c.state j).hist) (hid : s'.id = j) (hm : s'.mode = .walk)
    (hm0 : (c.state j).mode = .walk) (hpos : (c.state j).pos ≤ s'.pos)
    (hw : WOK G h b (pd G h (c.state j).hist) j (c.state j).hist.length s' (.transit q)
      (c.pos j) c.board)
    (hlagc : (c.state j).hist ≠ HG →
      s'.pos ≤ (evAt HG (c.state j).hist.length).2 ∧
      (s'.pos < (evAt HG (c.state j).hist.length).2 → s'.stg = 0) ∧
      (∀ t < (evAt HG (c.state j).hist.length).2,
        IsNew h ((pd G h (c.state j).hist).route j) ((pd G h (c.state j).hist).part j) t →
          t < s'.pos))
    (hmu : mu (V := V) (c.state j) (Status.here (D := D)) < mu (V := V) s' (Status.transit q)) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  rw [step_here _ _ _ c j hs, actStep_eq c j hr, afterAct_go hq, Function.update_eq_self]
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  show Good G h b c (upd c j s' (.transit q)) j
  set c' : Cfg V D := upd c j s' (.transit q) with hc'
  have hoj := oth_ne j
  have own := own_walk (c' := c') hI j hnd (by simp [c', upd, hhist]) (by simp [c', upd, hm])
    (fun _ => rfl) (by simpa [c', upd] using hw) (by simpa [c', upd] using hlagc)
  refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl (fun _ => rfl)
    (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2) (by simp [c', upd, hid])
    (Or.inl (by simp [c', upd, hhist])) (fun _ _ => by simp [c', upd, hm0, hpos]) own.1 own.2⟩,
    Or.inl (by simpa [c', upd, hs] using hmu)⟩

/-- **Adoption** by a lagging agent. -/
lemma good_adopt {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hmode : (c.state j).mode = .walk) (hs : c.status j = .here) (hH : (c.state j).hist ≠ HG)
    (hadopt : ((c.state j).stg = 0 ∨ (c.state j).stg = 2) ∧
      (c.board (c.pos j)).hist[(c.state j).hist.length]? =
        some (oth (c.state j).id, (c.state j).pos)) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  have hl := hI.lag j hH
  have hid := hI.ids j
  obtain ⟨hk, -, -⟩ := lag_ev hI hH
  -- the event read is the global one at index `(c.state j).hist.length`
  have hev : evAt HG (c.state j).hist.length = (oth j, (c.state j).pos) := by
    have := prefix_getElem? (hI.bd.pre (c.pos j)) hadopt.2
    rw [evAt_getElem? hk, hid] at this
    exact Option.some.inj this
  have hjj : (evAt HG (c.state j).hist.length).2 = (c.state j).pos := by rw [hev]
  have hH' : (c.state j).hist ++ [(oth j, (c.state j).pos)] = HG.take ((c.state j).hist.length + 1) := by
    rw [take_succ_evAt hk, hev, ← (List.prefix_iff_eq_take.mp (hI.pre j))]
  have hP' : pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)]) = Pk G h HG ((c.state j).hist.length + 1) := by
    rw [hH']; rfl
  set R := (pd G h (c.state j).hist).route j with hR
  have hx : c.pos j = R.getD (c.state j).pos h := by
    rw [hl.wok.here hs]; rcases hadopt.1 with h0 | h0 <;> simp [wHere, h0, hR]
  obtain ⟨hsy_s, -, hsy_big⟩ := hl.sy ((c.state j).hist.length + 1) (by omega) hk
  rw [hjj] at hsy_s hsy_big
  have hr : actF G h (c.state j) (c.board (c.pos j)) =
      (adoptSt (c.state j) (oth j, (c.state j).pos), c.board (c.pos j),
        adoptAct G h (c.state j) (oth j, (c.state j).pos)) := by
    simp only [actF, hmode, hadopt, and_self, if_true, hid]
  rw [step_here _ _ _ c j hs, actStep_eq c j hr, Function.update_eq_self]
  have hoj := oth_ne j
  have hloc := loc_walk_le (V := V) (st := Status.here (D := D)) hmode hl.wok.stg
    (by have := hl.wok.plen; have := ((pdok_of hI j hnd).1.route j).len; omega)
  have hmu : ∀ st' : Status D, mu (V := V) (c.state j) (Status.here (D := D)) <
      mu (V := V) (adoptSt (c.state j) (oth j, (c.state j).pos)) st' := by
    intro st'
    simp only [mu, adoptSt, List.length_append, List.length_singleton]
    have : 0 ≤ loc (V := V) (⟨(c.state j).id, (c.state j).hist ++ [(oth j, (c.state j).pos)], .walk, 0, 0⟩ : St) st' :=
      Nat.zero_le _
    nlinarith
  -- the new phase
  have hPh := (hI.ph ((c.state j).hist.length + 1) hk).1
  by_cases hfin : (pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)])).U.card ≤ 1
  · -- the last phase: stop
    have hk1 : (c.state j).hist.length + 1 = HG.length := by
      by_contra hne
      have := ((hI.ph ((c.state j).hist.length + 1) hk).2 (by omega)).1
      rw [← hP'] at this; omega
    have hHG : (c.state j).hist ++ [(oth j, (c.state j).pos)] = HG := by
      rw [hH', hk1, List.take_length]
    have ha : adoptAct G h (c.state j) (oth j, (c.state j).pos) =
        .stop (outp G (pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)]))) := by
      simp [adoptAct, hfin]
    rw [ha]
    show Good G h b c (upd c j (adoptSt (c.state j) (oth j, (c.state j).pos))
      (afterAct (net G) (c.pos j) (.stop (outp G (pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)])))))) j
    set c' : Cfg V D := upd c j (adoptSt (c.state j) (oth j, (c.state j).pos))
      (afterAct (net G) (c.pos j) (.stop (outp G (pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)]))))) with hc'
    refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl (fun _ => rfl)
      (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2) (by simp [c', upd, adoptSt, hid])
      (Or.inr ⟨hH, by simp [c', upd, adoptSt, hHG], by simp [c', upd, adoptSt]⟩)
      (fun hh => by simp [c', upd, adoptSt] at hh) (fun _ => ?_) (fun hh => ?_)⟩,
      Or.inl (by simp only [c', upd, Function.update_self, hs]; exact hmu _)⟩
    · have hd : c'.status j = .done (outp G (pd G h ((c.state j).hist ++ [(oth j, (c.state j).pos)]))) := by
        simp [c', upd, afterAct]
      refine ⟨fun o ho => ?_, fun hh => (hh _ hd).elim, fun _ hh => (hh _ hd).elim,
        fun hh => by simp [c', upd, adoptSt] at hh⟩
      simp only [c', upd, Function.update_self, afterAct, Status.done.injEq] at ho
      rw [← hHG]
      refine ⟨hfin, ?_, ho.symm, by simp [c', upd, adoptSt], by simp [c', upd, adoptSt],
        by simp [c', upd, adoptSt]⟩
      have := (hsy_s)
      rw [hk1, Pk_length, ← hHG] at this
      simp only [c', upd]; rw [hx, this]
    · simp [c', upd, adoptSt, hHG] at hh
  · -- a new phase begins at its start node
    have ha : adoptAct G h (c.state j) (oth j, (c.state j).pos) = .wait := by
      simp [adoptAct, hfin]
    rw [ha]
    have hbig : 2 ≤ (Pk G h HG ((c.state j).hist.length + 1)).U.card := by rw [← hP']; omega
    obtain ⟨hy1, hl1, hr0, hr1⟩ := hsy_big hbig
    have hPok := hPh.ok hbig
    show Good G h b c (upd c j (adoptSt (c.state j) (oth j, (c.state j).pos))
      (afterAct (net G) (c.pos j) .wait)) j
    set c' : Cfg V D := upd c j (adoptSt (c.state j) (oth j, (c.state j).pos))
      (afterAct (net G) (c.pos j) .wait) with hc'
    have hxs : c.pos j = ((Pk G h HG ((c.state j).hist.length + 1)).route j).getD 0 h := by rw [hx, hr0]
    -- the record of the new phase
    have hw : WOK G h b (Pk G h HG ((c.state j).hist.length + 1)) j ((c.state j).hist.length + 1)
        (adoptSt (c.state j) (oth j, (c.state j).pos)) .here (c.pos j) c.board := by
      refine ⟨(by simp [adoptSt]), (by simp [adoptSt]; exact (hPok.route j).pos),
        (by simp [adoptSt]), (fun _ => by simp [adoptSt, wHere, hxs]), (fun q hq => by cases hq),
        (fun hh => by cases hh), (fun o hh => by cases hh), (fun t ht => ?_),
        (fun hh => by simp [adoptSt] at hh), (fun t ht => by simp [adoptSt] at ht)⟩
      simp only [adoptSt, Nat.le_zero] at ht
      subst ht
      rw [(hPok.route j).first]
      exact fun hs' => b_notin_E hPok hPh.bU (hs' ▸ hPok.hs)
    refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl (fun _ => rfl)
      (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2) (by simp [c', upd, adoptSt, hid])
      (Or.inr ⟨hH, by simp [c', upd, adoptSt, hH']; exact List.take_prefix _ _,
        by simp [c', upd, adoptSt]⟩)
      (fun hh => by simp [c', upd, adoptSt] at hh) (fun hh => ?_) (fun hh => ?_)⟩,
      Or.inl (by simp only [c', upd, Function.update_self, hs]; exact hmu _)⟩
    · -- current again
      have hst : (c'.state j).hist = (c.state j).hist ++ [(oth j, (c.state j).pos)] := by simp [c', upd, adoptSt]
      have hk1 : (c.state j).hist.length + 1 = HG.length := by
        have := congrArg List.length hh; rw [hst] at this; simp at this; omega
      have hPHG : Pk G h HG ((c.state j).hist.length + 1) = pd G h HG := by rw [hk1, Pk_length]
      refine ⟨fun o ho => by simp [c', upd, afterAct] at ho, fun _ => by rw [← hPHG]; exact hbig,
        fun _ _ => ?_, fun hm => by simp [c', upd, adoptSt] at hm⟩
      rw [← hPHG, ← hk1]
      simpa [c', upd, afterAct] using hw
    · -- still lagging
      have hst : (c'.state j).hist = (c.state j).hist ++ [(oth j, (c.state j).pos)] := by simp [c', upd, adoptSt]
      have hlen : (c'.state j).hist.length = (c.state j).hist.length + 1 := by rw [hst]; simp
      have hk1 : (c.state j).hist.length + 1 < HG.length := by
        rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h1 | h1
        · exact h1
        · exfalso; apply hh
          have h1' : (c.state j).hist.length + 1 = HG.length := h1
          rw [hst, hH', h1', List.take_length]
      have hev1 : evAt HG ((c.state j).hist.length + 1) = (oth j, 0) := hl.chain ((c.state j).hist.length + 1) (by omega) hk1
      have hpd : pd G h (c'.state j).hist = Pk G h HG ((c.state j).hist.length + 1) := by rw [hst, hP']
      refine ⟨by rw [hlen, hev1], fun k' hk' hk'' => hl.chain k' (by omega) hk'',
        by simp [c', upd, adoptSt], by rw [hpd, hlen]; simpa [c', upd, afterAct] using hw,
        by simp [c', upd, adoptSt], fun hh' => by simp [c', upd, adoptSt], fun t ht => ?_, ?_, ?_⟩
      · rw [hlen, hev1] at ht; simp at ht
      · rw [hpd, hlen, hev1]; simp only [c', upd]; rw [hr0, ← hjj, hl.board]
      · intro k' hk' hk''
        rw [hlen] at hk'
        obtain ⟨a1, a2, a3⟩ := hl.sy k' (by omega) hk''
        rw [hpd, hlen, hev1]
        simp only [zero_add]
        rw [hr0, hr1, ← hjj]
        exact ⟨a1, a2, a3⟩

/-- The end of the route: start chasing. -/
lemma good_walk_end {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c.status j = .here) (hH : (c.state j).hist = HG) (hmode : (c.state j).mode = .walk)
    (h0 : (c.state j).stg = 0)
    (hr : actF G h (c.state j) (c.board (c.pos j)) =
      ({ c.state j with mode := .chase, pos := 0 }, c.board (c.pos j), .wait))
    (hcok : COK G h b (pd G h (c.state j).hist) j (c.state j).hist.length
      { c.state j with mode := .chase, pos := 0 } .here (c.pos j) c.board)
    (hp : (c.state j).pos + 1 ≤ Bmax V) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  rw [step_here _ _ _ c j hs, actStep_eq c j hr, Function.update_eq_self]
  show Good G h b c (upd c j { c.state j with mode := .chase, pos := 0 }
    (afterAct (net G) (c.pos j) .wait)) j
  set c' : Cfg V D := upd c j { c.state j with mode := .chase, pos := 0 }
    (afterAct (net G) (c.pos j) .wait) with hc'
  have hoj := oth_ne j
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl (fun _ => rfl)
    (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2)
    (by simp [c', upd, hI.ids j]) (Or.inl (by simp [c', upd]))
    (fun _ hm => by simp [c', upd] at hm) (fun _ => ?_) (fun hh => ?_)⟩, Or.inl ?_⟩
  · refine ⟨fun o ho => by simp [c', upd, afterAct] at ho, fun _ => (hI.cur j hH).big hnd,
      fun hm => by simp [c', upd] at hm, fun _ => ?_⟩
    rw [← hH]
    simpa [c', upd, afterAct] using hcok
  · exact absurd (by simp [c', upd, hH]) hh
  · simp only [c', upd, Function.update_self, hs, afterAct, mu, loc, hmode, h0]
    unfold Bmax at hp ⊢
    omega

/-- The confirmation of a cautious step (a current agent writes `(k, j, p)` and moves on). -/
lemma good_walk_conf {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c.status j = .here) (hH : (c.state j).hist = HG) (hmode : (c.state j).mode = .walk)
    (h2 : (c.state j).stg = 2) {q : Fin D}
    (hr : actF G h (c.state j) (c.board (c.pos j)) =
      ({ c.state j with pos := (c.state j).pos + 1, stg := 0 },
        { c.board (c.pos j) with conf := ((c.state j).hist.length, (c.state j).id, (c.state j).pos) ::
          (c.board (c.pos j)).conf }, .go q))
    (hq : q.val < G.degree (c.pos j))
    (hw : WOK G h b (pd G h (c.state j).hist) j (c.state j).hist.length
      { c.state j with pos := (c.state j).pos + 1, stg := 0 } (.transit q) (c.pos j)
      (Function.update c.board (c.pos j) { c.board (c.pos j) with
        conf := ((c.state j).hist.length, j, (c.state j).pos) :: (c.board (c.pos j)).conf }))
    (hsafe : ((pd G h (c.state j).hist).route j).getD ((c.state j).pos + 1) h ≠ b) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  have hid := hI.ids j
  rw [hid] at hr
  rw [step_here _ _ _ c j hs, actStep_eq c j hr, afterAct_go hq]
  set c' : Cfg V D := { upd c j { c.state j with pos := (c.state j).pos + 1, stg := 0 }
    (.transit q) with board := Function.update c.board (c.pos j) { c.board (c.pos j) with
      conf := ((c.state j).hist.length, j, (c.state j).pos) :: (c.board (c.pos j)).conf } }
    with hc'
  show Good G h b c c' j
  have hoj := oth_ne j
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  have hbh : ∀ y, (c'.board y).hist = (c.board y).hist := by
    intro y; by_cases hy : y = c.pos j
    · subst hy; simp [c']
    · simp [c', Function.update_of_ne hy]
  have hbc : ∀ y, (c.board y).conf ⊆ (c'.board y).conf := by
    intro y; by_cases hy : y = c.pos j
    · subst hy; simp [c']
    · simp [c', Function.update_of_ne hy]
  have own := own_walk (c' := c') hI j hnd (by simp [c', upd]) (by simp [c', upd, hmode]) hbh
    (by simpa [c', upd] using hw) (fun hh => absurd hH hh)
  refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl hbh hbc
    (fun y k a t h1 h2' => ?_) (by simp [c', upd, hid]) (Or.inl (by simp [c', upd]))
    (fun _ _ => by simp [c', upd, hmode]) own.1 own.2⟩, Or.inl ?_⟩
  · by_cases hy : y = c.pos j
    · subst hy
      simp only [c', Function.update_self, List.mem_cons] at h1
      rcases h1 with h1 | h1
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        refine ⟨by simp [c', upd], ?_, fun _ _ => by simp [c', upd]⟩
        rw [Pk_prefix (hI.pre a)]; exact hsafe
      · exact absurd h1 h2'
    · simp [c', Function.update_of_ne hy] at h1; exact absurd h1 h2'
  · simp only [c', upd, Function.update_self, hs, mu, loc, hmode, h2]
    omega

/-- **A walking agent at a node.** -/
lemma good_walk_here {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hmode : (c.state j).mode = .walk) (hs : c.status j = .here) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  obtain ⟨hP, hbU, -⟩ := pdok_of hI j hnd
  have hw := wok_of hI j hmode hnd
  rw [hs] at hw
  have hid := hI.ids j
  by_cases hadopt : ((c.state j).stg = 0 ∨ (c.state j).stg = 2) ∧
      (c.board (c.pos j)).hist[(c.state j).hist.length]? =
        some (oth (c.state j).id, (c.state j).pos)
  · have hH : (c.state j).hist ≠ HG := by
      intro hH; rw [cur_no_adopt hI hH (c.pos j)] at hadopt; simp at hadopt
    exact good_adopt hI j hmode hs hH hadopt
  -- the facts of a lagging agent
  have hlagfacts : (c.state j).hist ≠ HG →
      (c.state j).pos ≤ (evAt HG (c.state j).hist.length).2 ∧
      ((c.state j).pos < (evAt HG (c.state j).hist.length).2 → (c.state j).stg = 0) ∧
      (∀ t < (evAt HG (c.state j).hist.length).2,
        IsNew h ((pd G h (c.state j).hist).route j) ((pd G h (c.state j).hist).part j) t →
          t < (c.state j).pos) ∧
      (((c.state j).stg = 0 ∧ (c.state j).pos < (evAt HG (c.state j).hist.length).2) ∨
      ((c.state j).stg = 1 ∧ (c.state j).pos = (evAt HG (c.state j).hist.length).2)) := by
    intro hH
    have hl := hI.lag j hH
    refine ⟨hl.pj, hl.pst, hl.newc, ?_⟩
    rcases Nat.lt_or_eq_of_le hl.pj with hlt | heq
    · exact Or.inl ⟨hl.pst hlt, hlt⟩
    · right
      refine ⟨?_, heq⟩
      have := hw.stg
      by_contra h1
      exact hadopt ⟨by omega, lag_adopts hI hH hs (by omega) heq⟩
  have hlen := hP.route j
  by_cases h0 : (c.state j).stg = 0
  · by_cases hl : (c.state j).pos + 1 < ((pd G h (c.state j).hist).route j).length
    · by_cases hn : IsNew h ((pd G h (c.state j).hist).route j) ((pd G h (c.state j).hist).part j)
          (c.state j).pos
      · -- a new step: go, cautiously
        obtain ⟨q, hgo, hv, hw'⟩ := wok_new hP hbU hw h0 hn
        have hr : actF G h (c.state j) (c.board (c.pos j)) =
            ({ c.state j with stg := 1 }, c.board (c.pos j), .go q) := by
          simp only [actF, hmode]
          rw [if_neg hadopt]
          simp only [h0, hl, hn, ↓reduceIte, hid]
          rw [← hgo, hw.here rfl, h0, wHere_stg0 hP hbU]
        refine good_walk_go hI j hs hr hv rfl (by simp [hid]) (by simp [hmode]) hmode le_rfl hw'
          (fun hH => ?_) (by simp [mu, loc, hmode, h0])
        obtain ⟨l1, -, l3, l4⟩ := hlagfacts hH
        refine ⟨l1, fun hlt => absurd (l3 _ hlt hn) (lt_irrefl _), l3⟩
      · -- a step that is not new
        obtain ⟨q, hgo, hv, hw'⟩ := wok_old hP hbU hw h0 hl hn
        have hr : actF G h (c.state j) (c.board (c.pos j)) =
            ({ c.state j with pos := (c.state j).pos + 1 }, c.board (c.pos j), .go q) := by
          simp only [actF, hmode]
          rw [if_neg hadopt]
          simp only [h0, hl, hn, ↓reduceIte, hid]
          rw [← hgo, hw.here rfl, h0, wHere_stg0 hP hbU]
        refine good_walk_go hI j hs hr hv rfl (by simp [hid]) (by simp [hmode]) hmode
          (by simp) hw' (fun hH => ?_) (by simp [mu, loc, hmode, h0]; omega)
        obtain ⟨l1, -, l3, l4⟩ := hlagfacts hH
        rcases l4 with ⟨-, hlt⟩ | ⟨h1, -⟩
        · exact ⟨by simp; omega, fun _ => by simp [h0], fun t ht hnt => by
            simp; exact (l3 t ht hnt).le⟩
        · rw [h0] at h1; cases h1
    · -- the end of the route
      have hH : (c.state j).hist = HG := by
        by_contra hH
        obtain ⟨hk, hev, hoe⟩ := lag_ev hI hH
        have := hev.new.1
        rw [hoe] at this
        have := (hI.lag j hH).pj
        omega
      have hr : actF G h (c.state j) (c.board (c.pos j)) =
          ({ c.state j with mode := .chase, pos := 0 }, c.board (c.pos j), .wait) := by
        simp only [actF, hmode]
        rw [if_neg hadopt]
        simp only [h0, hl, ↓reduceIte, hid]
      have hcok := cok_start hP hbU hw h0 hl
      exact good_walk_end hI j hs hH hmode h0 hr hcok
        (by have := hw.plen; have := hlen.len; unfold Bmax; omega)
  · by_cases h1 : (c.state j).stg = 1
    · -- coming back
      obtain ⟨q, hgo, hv, hw'⟩ := wok_back hP hbU hw h1
      have hr : actF G h (c.state j) (c.board (c.pos j)) =
          ({ c.state j with stg := 2 }, c.board (c.pos j), .go q) := by
        simp only [actF, hmode]
        rw [if_neg hadopt]
        simp only [h1, hid, one_ne_zero, ↓reduceIte]
        rw [← hgo, hw.here rfl, h1, wHere_stg1]
      refine good_walk_go hI j hs hr hv rfl (by simp [hid]) (by simp [hmode]) hmode le_rfl hw'
        (fun hH => ?_) (by simp [mu, loc, hmode, h1])
      obtain ⟨l1, l2, l3, -⟩ := hlagfacts hH
      exact ⟨l1, fun hlt => by have := l2 hlt; omega, l3⟩
    · -- the confirmation
      have h2 : (c.state j).stg = 2 := by have := hw.stg; omega
      have hH : (c.state j).hist = HG := by
        by_contra hH
        obtain ⟨-, l2, -, l4⟩ := hlagfacts hH
        rcases l4 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> omega
      obtain ⟨q, hgo, hv, hx, hw'⟩ := wok_conf hP hbU hw h2
      have hr : actF G h (c.state j) (c.board (c.pos j)) =
          ({ c.state j with pos := (c.state j).pos + 1, stg := 0 },
            { c.board (c.pos j) with conf := ((c.state j).hist.length, (c.state j).id,
              (c.state j).pos) :: (c.board (c.pos j)).conf }, .go q) := by
        simp only [actF, hmode]
        rw [if_neg hadopt]
        simp only [h0, h1, ↓reduceIte]
        rw [← hgo, hx]
        simp only [hid]
      exact good_walk_conf hI j hs hH hmode h2 hr hv hw' (hw.safe1 (Or.inl h2))

/-- A chasing agent is current. -/
lemma chase_cur {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) {j : Fin 2}
    (hmode : (c.state j).mode = .chase) : (c.state j).hist = HG := by
  by_contra hH
  have := (hI.lag j hH).walk
  rw [hmode] at this; cases this

/-- A chasing move. -/
lemma good_chase_move {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c.status j = .here) (hH : (c.state j).hist = HG) (hmode : (c.state j).mode = .chase)
    {q : Fin D}
    (hr : actF G h (c.state j) (c.board (c.pos j)) =
      ({ c.state j with pos := (c.state j).pos + 1 }, c.board (c.pos j), .go q))
    (hq : q.val < G.degree (c.pos j))
    (hc : COK G h b (pd G h HG) j HG.length { c.state j with pos := (c.state j).pos + 1 }
      (.transit q) (c.pos j) c.board)
    (_hp : (c.state j).pos + 2 ≤ Bmax V) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  rw [step_here _ _ _ c j hs, actStep_eq c j hr, afterAct_go hq, Function.update_eq_self]
  show Good G h b c (upd c j { c.state j with pos := (c.state j).pos + 1 } (.transit q)) j
  set c' : Cfg V D := upd c j { c.state j with pos := (c.state j).pos + 1 } (.transit q) with hc'
  have hoj := oth_ne j
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  refine ⟨⟨HG, glue_same hI j (by simp [c', upd, hoj]) (by simp [c', upd, hoj]) rfl (fun _ => rfl)
    (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2)
    (by simp [c', upd, hI.ids j]) (Or.inl (by simp [c', upd]))
    (fun _ hm => by simp [c', upd, hmode] at hm) (fun _ => ?_) (fun hh => ?_)⟩, Or.inl ?_⟩
  · refine ⟨fun o ho => by simp [c', upd] at ho, fun _ => (hI.cur j hH).big hnd,
      fun hm => by simp [c', upd, hmode] at hm, fun _ => ?_⟩
    simpa [c', upd] using hc
  · exact absurd (by simp [c', upd, hH]) hh
  · simp only [c', upd, Function.update_self, hs, mu, loc, hmode]
    omega

variable (hG : NoLoops G) (h2 : TwoConnected G)
include hG h2

/-- **The event**: the chaser writes the extended history at the first unconfirmed new step
of the other route, and starts the next phase. -/
lemma good_event {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hs : c.status j = .here) (hH : (c.state j).hist = HG) (hmode : (c.state j).mode = .chase)
    (hc : COK G h b (pd G h HG) j HG.length (c.state j) .here (c.pos j) c.board)
    (hnew : IsNew h ((pd G h HG).route (oth j)) ((pd G h HG).part (oth j)) (c.state j).pos)
    (hnc : (HG.length, oth j, (c.state j).pos) ∉ (c.board (c.pos j)).conf) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  have hid := hI.ids j
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  obtain ⟨hP, hbU, hbig⟩ := pdok_of hI j hnd
  rw [hH] at hP hbU hbig
  have hoj := oth_ne j
  have hl0 := cok_plen hP hbU hc
  have hr : actF G h (c.state j) (c.board (c.pos j)) =
      (adoptSt (c.state j) (j, (c.state j).pos),
        { c.board (c.pos j) with hist := HG ++ [(j, (c.state j).pos)] },
        adoptAct G h (c.state j) (j, (c.state j).pos)) := by
    simp only [actF, hmode]
    rw [hH, hid, if_pos hl0, if_pos ⟨hnew, hnc⟩]
  set e : Fin 2 × ℕ := (j, (c.state j).pos) with hedef
  have hEv : EvOK h b (pd G h HG) e := ⟨hnew, hc.safe, hc.bpart⟩
  have hph := phInv_snoc hG h2 hI.ph hbig hEv
  have hN := next_spec hG h2 hP e hnew
  have hNs : (nextPD G h (pd G h HG) e).s = ((pd G h HG).route (oth j)).getD (c.state j).pos h :=
    hN.hs
  have hNy : (nextPD G h (pd G h HG) e).y =
      ((pd G h HG).route (oth j)).getD ((c.state j).pos + 1) h := hN.hy
  have hNbig : 2 ≤ (nextU (pd G h HG) e).card → PDOK G h (nextPD G h (pd G h HG) e) ∧
      ((pd G h HG).route (oth j)).getD ((c.state j).pos + 1) h ∈
        (nextPD G h (pd G h HG) e).part (oth j) ∧
      1 < ((nextPD G h (pd G h HG) e).route (oth j)).length ∧
      ((nextPD G h (pd G h HG) e).route (oth j)).getD 0 h =
        ((pd G h HG).route (oth j)).getD (c.state j).pos h ∧
      ((nextPD G h (pd G h HG) e).route (oth j)).getD 1 h =
        ((pd G h HG).route (oth j)).getD ((c.state j).pos + 1) h := hN.big
  have hP' : pd G h (HG ++ [e]) = nextPD G h (pd G h HG) e := pd_snoc G h HG e
  have hx : c.pos j = ((pd G h HG).route (oth j)).getD (c.state j).pos h := hc.here rfl
  have hPk' : Pk G h (HG ++ [e]) (HG.length + 1) = nextPD G h (pd G h HG) e := by
    rw [← List.length_singleton (a := e), ← List.length_append, Pk_length, hP']
  have hPk : ∀ k ≤ HG.length, Pk G h (HG ++ [e]) k = Pk G h HG k := fun k hk => Pk_append _ hk
  rw [step_here _ _ _ c j hs, actStep_eq c j hr]
  set st' : Status D := afterAct (net G) (c.pos j) (adoptAct G h (c.state j) e) with hst'
  set c' : Cfg V D := { upd c j (adoptSt (c.state j) e) st' with
    board := Function.update c.board (c.pos j) { c.board (c.pos j) with hist := HG ++ [e] } }
    with hc'
  show Good G h b c c' j
  have hsj : c'.state j = ⟨j, HG ++ [e], .walk, 0, 0⟩ := by
    simp [c', upd, adoptSt, hid, hH]
  have hso : c'.state (oth j) = c.state (oth j) := by simp [c', upd, hoj]
  have hsto : c'.status (oth j) = c.status (oth j) := by simp [c', upd, hoj]
  have hpo : c'.pos (oth j) = c.pos (oth j) := rfl
  have hpj : c'.pos j = c.pos j := rfl
  have hstj : c'.status j = st' := by simp [c', upd]
  have hbconf : ∀ y, (c'.board y).conf = (c.board y).conf := by
    intro y; by_cases hy : y = c.pos j
    · subst hy; simp [c']
    · simp [c', Function.update_of_ne hy]
  have hbhx : (c'.board (c.pos j)).hist = HG ++ [e] := by simp [c']
  have hbh : ∀ y, y ≠ c.pos j → (c'.board y).hist = (c.board y).hist := by
    intro y hy; simp [c', Function.update_of_ne hy]
  have hpre_o : (c.state (oth j)).hist <+: HG := hI.pre (oth j)
  have hcases : ∀ i : Fin 2, i = j ∨ i = oth j := fun i => fin2_cases i j
  have hU' : (nextPD G h (pd G h HG) e).U = nextU (pd G h HG) e := hN.hU
  -- the measure
  have hmu : mu (V := V) (c.state j) (c.status j) < mu (V := V) (c'.state j) (c'.status j) := by
    have hlen := (hP.route (oth j)).len
    have := loc_chase_le (V := V) (st := c.status j) hmode (by omega)
    rw [hsj]; simp only [mu, hH, List.length_append, List.length_singleton]
    nlinarith
  refine ⟨⟨HG ++ [e], ⟨hph, fun i => ?_, fun i => ?_, ⟨j, by rw [hsj]⟩, fun i hi => ?_,
    fun i hi => ?_, ⟨fun y => ?_, fun y k a t hm => ?_⟩⟩⟩, Or.inl hmu⟩
  · rcases hcases i with hij | hij <;> subst i
    · rw [hsj]
    · rw [hso]; exact hpre_o.trans (List.prefix_append _ _)
  · rcases hcases i with hij | hij <;> subst i
    · rw [hsj]
    · rw [hso]; exact hI.ids _
  · -- the chaser is current in the next phase
    rcases hcases i with hij | hij <;> subst i
    swap
    · rw [hso] at hi
      have := congrArg List.length hi; have := hpre_o.length_le; simp at *; omega
    by_cases hfin : (nextPD G h (pd G h HG) e).U.card ≤ 1
    · have hst : st' = .done (outp G (nextPD G h (pd G h HG) e)) := by
        simp [st', adoptAct, afterAct, hH, hP', hfin]
      refine ⟨fun o' ho' => ?_, fun hh => (hh _ (by rw [hstj, hst])).elim,
        fun _ hh => (hh _ (by rw [hstj, hst])).elim, fun hm => by rw [hsj] at hm; cases hm⟩
      rw [hstj, hst] at ho'
      cases ho'
      rw [hP']
      exact ⟨hfin, by rw [hpj, hx, hNs], rfl, by rw [hsj], by rw [hsj], by rw [hsj]⟩
    · have hst : st' = .here := by
        simp [st', adoptAct, afterAct, hH, hP', hfin]
      have hbig' : 2 ≤ (nextU (pd G h HG) e).card := by rw [← hU']; omega
      obtain ⟨hQ, -, -, -, -⟩ := hNbig hbig'
      refine ⟨(fun o' ho' => by rw [hstj, hst] at ho'; cases ho'), (fun _ => by rw [hP']; omega),
        (fun _ _ => ?_), (fun hm => by rw [hsj] at hm; cases hm)⟩
      rw [hsj, hstj, hst, hpj, hP']
      refine ⟨(by simp), (hQ.route j).pos, (by simp), (fun _ => ?_), (fun q hq => by cases hq),
        (fun hh => by cases hh), (fun o hh => by cases hh), (fun t ht => ?_),
        (fun hh => by simp at hh), (fun t ht => by simp at ht)⟩
      · simp only [wHere, if_neg (by decide : (0 : ℕ) ≠ 1)]
        rw [(hQ.route j).first, hNs, hx]
      · simp only [Nat.le_zero] at ht; subst ht
        rw [(hQ.route j).first]
        have hbU' := ((hph (HG.length + 1) (by simp)).1.bU)
        rw [hPk'] at hbU'
        exact fun hs' => b_notin_E hQ hbU' (hs' ▸ hQ.hs)
  · -- the other agent lags
    rcases hcases i with hij | hij
    · subst hij; exact absurd (by rw [hsj]) hi
    rw [hij] at hi ⊢
    have hlt : (c.state (oth j)).hist.length ≤ HG.length := hpre_o.length_le
    by_cases hHo : (c.state (oth j)).hist = HG
    · -- it was current: it now lags at the event
      have hco := hI.cur (oth j) hHo
      have hndo : ∀ o', c.status (oth j) ≠ .done o' := by
        intro o' ho'; have := (hco.done o' ho').1; omega
      have hwalk : (c.state (oth j)).mode = .walk := by
        cases hmo : (c.state (oth j)).mode
        · rfl
        · have h1 := (hco.chase hmo).bpart
          rw [oth_oth] at h1
          exact absurd (hc.bpart) (Finset.disjoint_left.mp (disj_oth hP j) h1)
      have hwo := hco.walk hwalk hndo
      have hk : (c.state (oth j)).hist.length = HG.length := by rw [hHo]
      have hevk : evAt (HG ++ [e]) (c.state (oth j)).hist.length = (j, (c.state j).pos) := by
        rw [hk, evAt_snoc]
      have hRo : (pd G h (c.state (oth j)).hist).route (oth j) = (pd G h HG).route (oth j) := by
        rw [hHo]
      refine ⟨by rw [hso, hevk, oth_oth], fun k' hk' hk'' => ?_, by rw [hso]; exact hwalk,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hso, hk] at hk'; simp at hk''; omega
      · rw [hso, hsto, hpo]; (try rw [hHo]); exact hwo.mono (fun y => by rw [hbconf])
      · rw [hso, hevk]
        by_contra hgt; push Not at hgt
        have := hwo.conf (c.state j).pos hgt hnew
        rw [← hx] at this
        exact hnc this
      · rw [hso, hevk]
        intro hlt' 
        by_contra hst0
        have hn' := hwo.stnew hst0
        have h1 := hc.conf _ hlt' hn'
        have h2' := (hI.bd.conf _ _ _ _ h1).2.2 (by rw [hHo]) hwalk
        omega
      · rw [hso, hevk, hHo]
        intro t ht hnt
        have h1 := hc.conf t ht hnt
        exact (hI.bd.conf _ _ _ _ h1).2.2 (by rw [hHo]) hwalk
      · rw [hso, hevk, hRo, ← hx]; exact hbhx
      · intro k' hk' hk''
        rw [hso, hk] at hk'
        simp only [List.length_append, List.length_singleton] at hk''
        have hk3 : k' = HG.length + 1 := by omega
        subst hk3
        rw [hso, hevk, hRo, hPk', hNs, hNy]
        refine ⟨rfl, rfl, fun hb2 => ?_⟩
        rw [hU'] at hb2
        obtain ⟨-, hy, hl, h0, h1⟩ := hNbig hb2
        exact ⟨hy, hl, h0, h1⟩
    · -- it was lagging: the event is at position `0`, at the same node
      have hlo := hI.lag (oth j) hHo
      have hk : (c.state (oth j)).hist.length < HG.length := lt_of_le_of_ne hlt
        (fun hh => hHo (hpre_o.eq_of_length hh))
      obtain ⟨sys, syy, sybig⟩ := hlo.sy HG.length hk le_rfl
      rw [Pk_length] at sys syy sybig
      obtain ⟨hy1, hl1, hr0, hr1⟩ := sybig hbig
      have hnew0 : IsNew h ((pd G h HG).route (oth j)) ((pd G h HG).part (oth j)) 0 := by
        refine ⟨hl1, (by show _ ∈ _; rw [zero_add, hr1]; exact hy1), ?_⟩
        intro hm
        obtain ⟨t, ht, -, heq⟩ := (mem_take_getD (h := h)).mp hm
        have ht0 : t = 0 := by omega
        subst ht0
        have hsE : ((pd G h HG).route (oth j)).getD 0 h ∈ (pd G h HG).E := by
          rw [(hP.route (oth j)).first]; exact hP.hs
        have hyU : ((pd G h HG).route (oth j)).getD (0 + 1) h ∈ (pd G h HG).U := by
          rw [U_oth _ (oth j)]
          exact Finset.mem_union_left _ (by rw [zero_add, hr1]; exact hy1)
        rw [← heq] at hyU
        exact Finset.disjoint_left.mp hP.dEU hsE hyU
      have hp0 : (c.state j).pos = 0 := by
        by_contra hp0
        have h1 := hc.conf 0 (by omega) hnew0
        have := (hI.bd.conf _ _ _ _ h1).1
        omega
      have hx0 : c.pos j = ((pd G h (c.state (oth j)).hist).route (oth j)).getD
          (evAt HG (c.state (oth j)).hist.length).2 h := by rw [hx, hp0, hr0]
      have hevk : evAt (HG ++ [e]) (c.state (oth j)).hist.length = evAt HG (c.state (oth j)).hist.length :=
        evAt_append _ hk
      refine ⟨by rw [hso, hevk]; exact hlo.ev1, fun k' hk' hk'' => ?_, by rw [hso]; exact hlo.walk,
        ?_, by rw [hso, hevk]; exact hlo.pj, by rw [hso, hevk]; exact hlo.pst,
        by rw [hso, hevk]; exact hlo.newc, by rw [hso, hevk, ← hx0]; exact hbhx, ?_⟩
      · rw [hso] at hk'
        simp only [List.length_append, List.length_singleton] at hk''
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk'') with hk3 | hk3
        · rw [evAt_append _ hk3]; exact hlo.chain k' hk' hk3
        · rw [hk3, evAt_snoc, hedef, hp0, oth_oth]
      · rw [hso, hsto, hpo]; exact hlo.wok.mono (fun y => by rw [hbconf])
      · intro k' hk' hk''
        rw [hso] at hk' ⊢
        rw [hevk]
        simp only [List.length_append, List.length_singleton] at hk''
        rcases Nat.lt_or_eq_of_le hk'' with hk3 | hk3
        · rw [hPk k' (by omega)]; exact hlo.sy k' hk' (by omega)
        · subst hk3
          rw [hPk', hNs, hNy, hU']
          refine ⟨by rw [hp0, hr0], by rw [hp0, hr1], fun hb2 => ?_⟩
          obtain ⟨-, hy, hl, h0, h1⟩ := hNbig hb2
          rw [hp0, zero_add, hr1] at hy h1
          rw [hp0, hr0] at h0
          exact ⟨hy, hl, h0, h1⟩
  · -- the whiteboards
    by_cases hy : y = c.pos j
    · subst hy; rw [hbhx]
    · rw [hbh y hy]; exact (hI.bd.pre y).trans (List.prefix_append _ _)
  · rw [hbconf] at hm
    obtain ⟨h1, h2', h3⟩ := hI.bd.conf y k a t hm
    have hka : k ≤ HG.length := h1.trans (hI.pre a).length_le
    rcases hcases a with hij | hij <;> subst a
    · refine ⟨by rw [hsj]; simp; omega, by rw [hPk k hka]; exact h2', fun hk' => ?_⟩
      rw [hsj] at hk'; simp at hk'; omega
    · rw [hso, hPk k hka]; exact ⟨h1, h2', h3⟩

omit hG h2 in
/-- **A chasing agent at a node.** -/
lemma good_chase_here {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hmode : (c.state j).mode = .chase) (hs : c.status j = .here)
    (hev : IsNew h ((pd G h HG).route (oth j)) ((pd G h HG).part (oth j)) (c.state j).pos →
      (HG.length, oth j, (c.state j).pos) ∉ (c.board (c.pos j)).conf →
      Good G h b c (step (net G) b (logProto G h) c (j, true)) j) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  have hH := chase_cur hI hmode
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  obtain ⟨hP, hbU, -⟩ := pdok_of hI j hnd
  rw [hH] at hP hbU
  have hc := (hI.cur j hH).chase hmode
  rw [hs] at hc
  have hid := hI.ids j
  have hl := cok_plen hP hbU hc
  by_cases hnew : IsNew h ((pd G h HG).route (oth j)) ((pd G h HG).part (oth j)) (c.state j).pos
  · by_cases hnc : (HG.length, oth j, (c.state j).pos) ∈ (c.board (c.pos j)).conf
    · have hsafe : ((pd G h HG).route (oth j)).getD ((c.state j).pos + 1) h ≠ b := by
        have := (hI.bd.conf _ _ _ _ hnc).2.1
        rwa [Pk_length] at this
      obtain ⟨q, hgo, hv, hc'⟩ := cok_move hP hbU hc hsafe (fun _ => hnc)
      have hr : actF G h (c.state j) (c.board (c.pos j)) =
          ({ c.state j with pos := (c.state j).pos + 1 }, c.board (c.pos j), .go q) := by
        simp only [actF, hmode]
        rw [hH, hid, if_pos hl, if_neg (fun hh => hh.2 hnc), ← hgo, hc.here rfl]
      exact good_chase_move hI j hs hH hmode hr hv hc'
        (by have := (hP.route (oth j)).len; unfold Bmax; omega)
    · exact hev hnew hnc
  · have hsafe := safe_step (hP.route (oth j)) (b_notin_E hP hbU) hc.safe hl hnew
    obtain ⟨q, hgo, hv, hc'⟩ := cok_move hP hbU hc hsafe (fun hh => absurd hh hnew)
    have hr : actF G h (c.state j) (c.board (c.pos j)) =
        ({ c.state j with pos := (c.state j).pos + 1 }, c.board (c.pos j), .go q) := by
      simp only [actF, hmode]
      rw [hH, hid, if_pos hl, if_neg (fun hh => hnew hh.1), ← hgo, hc.here rfl]
    exact good_chase_move hI j hs hH hmode hr hv hc'
      (by have := (hP.route (oth j)).len; unfold Bmax; omega)

omit hG h2 in
/-- **Arrival** at the end of a link (or death in the black hole). -/
lemma good_transit {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    {q : Fin D} (hs : c.status j = .transit q) :
    Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  rw [step_transit _ _ _ c j q hs]
  have hnd : ∀ o, c.status j ≠ .done o := by rw [hs]; intro o hh; cases hh
  have hoj := oth_ne j
  unfold arriveStep
  cases hmode : (c.state j).mode with
  | walk =>
    have hw := wok_of hI j hmode hnd
    rw [hs] at hw
    obtain ⟨hnb, -, hhere, hdeadw⟩ := wok_arrive hw
    have hlagc : (c.state j).hist ≠ HG →
        (c.state j).pos ≤ (evAt HG (c.state j).hist.length).2 ∧
        ((c.state j).pos < (evAt HG (c.state j).hist.length).2 → (c.state j).stg = 0) ∧
        (∀ t < (evAt HG (c.state j).hist.length).2,
          IsNew h ((pd G h (c.state j).hist).route j) ((pd G h (c.state j).hist).part j) t →
            t < (c.state j).pos) :=
      fun hH => ⟨(hI.lag j hH).pj, (hI.lag j hH).pst, (hI.lag j hH).newc⟩
    by_cases hb : (net G).nbr (c.pos j) q = b
    · rw [if_pos hb]
      have hb' : G.nbr (c.pos j) q = b := hb
      show Good G h b c (kill c j) j
      set c' : Cfg V D := kill c j with hc'
      have own := own_walk (c' := c') hI j hnd (by simp [c', kill, land]) (by simp [c', kill, land, hmode])
        (fun _ => rfl) (by simpa [c', kill, land] using hdeadw hb') (by simpa [c', kill, land] using hlagc)
      refine ⟨⟨HG, glue_same hI j (by simp [c', kill, land, hoj]) (by simp [c', kill, land, hoj]) rfl
        (fun _ => rfl) (fun _ => List.Subset.refl _) (fun y k a t h1 h2 => absurd h1 h2)
        (by simp [c', kill, land, hI.ids j]) (Or.inl (by simp [c', kill, land]))
        (fun _ _ => by simp [c', kill, land, hmode]) own.1 own.2⟩,
        Or.inr ⟨by simp [c', kill, land], by simp [c', kill, land], ⟨q, hs⟩⟩⟩
    · rw [if_neg hb]
      have hb' : G.nbr (c.pos j) q ≠ b := hb
      show Good G h b c (land c j (G.nbr (c.pos j) q) (G.rev (c.pos j) q)) j
      set c' : Cfg V D := land c j (G.nbr (c.pos j) q) (G.rev (c.pos j) q) with hc'
      have own := own_walk (c' := c') hI j hnd (by simp [c', kill, land]) (by simp [c', kill, land, hmode])
        (fun _ => rfl) (by simpa [c', kill, land] using hhere hb') (by simpa [c', kill, land] using hlagc)
      refine ⟨⟨HG, glue_same hI j (by simp [c', kill, land, hoj]) (by simp [c', kill, land, hoj])
        (by simp [c', land, hoj]) (fun _ => rfl) (fun _ => List.Subset.refl _)
        (fun y k a t h1 h2 => absurd h1 h2) (by simp [c', kill, land, hI.ids j])
        (Or.inl (by simp [c', kill, land])) (fun _ _ => by simp [c', kill, land, hmode]) own.1 own.2⟩,
        Or.inl ?_⟩
      have h1 := (hw.tr q rfl).2.2
      have h2 := hw.stg
      simp only [c', kill, land, Function.update_self, hs, mu, loc, hmode]
      by_cases h0 : (c.state j).stg = 0
      · have := h1 h0; omega
      · omega
  | chase =>
    have hH := chase_cur hI hmode
    have hc := (hI.cur j hH).chase hmode
    rw [hs] at hc
    obtain ⟨-, hb', hc'⟩ := cok_arrive hc
    rw [if_neg (show ¬ (net G).nbr (c.pos j) q = b from hb')]
    show Good G h b c (land c j (G.nbr (c.pos j) q) (G.rev (c.pos j) q)) j
    set c' : Cfg V D := land c j (G.nbr (c.pos j) q) (G.rev (c.pos j) q) with hcc
    refine ⟨⟨HG, glue_same hI j (by simp [c', kill, land, hoj]) (by simp [c', kill, land, hoj])
      (by simp [c', land, hoj]) (fun _ => rfl) (fun _ => List.Subset.refl _)
      (fun y k a t h1 h2 => absurd h1 h2) (by simp [c', kill, land, hI.ids j])
      (Or.inl (by simp [c', kill, land])) (fun _ hm => by simp [c', kill, land, hmode] at hm)
      (fun _ => ?_) (fun hh => absurd (by simp [c', kill, land, hH]) hh)⟩, Or.inl ?_⟩
    · refine ⟨fun o ho => by simp [c', kill, land] at ho, fun _ => (hI.cur j hH).big hnd,
        fun hm => by simp [c', kill, land, hmode] at hm, fun _ => ?_⟩
      simpa [c', kill, land] using hc'
    · have := (hc.tr q rfl).1
      simp only [c', kill, land, Function.update_self, hs, mu, loc, hmode]
      omega

/-- The agent has stopped or is dead. -/
def Term (st : Status D) : Prop := st = .dead ∨ ∃ o, st = .done o

/-- **Every action of an agent that has not terminated is good.** -/
lemma good_step {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (j : Fin 2)
    (hnt : ¬ Term (c.status j)) : Good G h b c (step (net G) b (logProto G h) c (j, true)) j := by
  cases hst : c.status j with
  | here =>
    cases hmode : (c.state j).mode with
    | walk => exact good_walk_here hI j hmode hst
    | chase =>
      refine good_chase_here hI j hmode hst (fun hn hnc => ?_)
      have hH := chase_cur hI hmode
      have hc := (hI.cur j hH).chase hmode
      rw [hst] at hc
      exact good_event hG h2 hI j hst hH hmode hc hn hnc
  | transit q => exact good_transit hI j hst
  | dead => exact absurd (Or.inl hst) hnt
  | done o => exact absurd (Or.inr ⟨o, hst⟩) hnt

/-- **The invariant is kept by every event of the schedule.** -/
lemma inv_step {c : Cfg V D} (hI : ∃ HG, InvH G h b HG c) (e : Fin 2 × Bool) :
    ∃ HG, InvH G h b HG (step (net G) b (logProto G h) c e) := by
  obtain ⟨HG, hI⟩ := hI
  obtain ⟨j, x⟩ := e
  cases x with
  | false => simpa using ⟨HG, hI⟩
  | true =>
    by_cases hnt : Term (c.status j)
    · rcases hnt with hd | ⟨o, ho⟩
      · rw [step_dead _ _ _ c j hd]; exact ⟨HG, hI⟩
      · rw [step_done _ _ _ c j o ho]; exact ⟨HG, hI⟩
    · exact (good_step hG h2 hI j hnt).1

/-- The size of the first unexplored set. -/
lemma U_pd_nil : (pd G h []).U.card = Fintype.card V - 1 := by
  have hI := pd0_spec hG h2 (h := h)
  simp only [pd, List.foldl_nil]
  rw [U_eq_compl hI.ok, hI.hE, Finset.card_compl, Finset.card_singleton]

/-- **The initial configuration.** -/
lemma inv_init (hb : b ≠ h) : InvH G h b [] (init (k := 2) (logProto G h) h) := by
  have hI0 := pd0_spec hG h2 (h := h)
  have hP : PDOK G h (pd G h []) := by simpa [pd] using hI0.ok
  have hs0 : (pd G h []).s = h := by simpa [pd] using hI0.hs
  have hcard := h2.1
  have hU := U_pd_nil hG h2 (h := h)
  have hid : ∀ i : Fin 2, (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i :=
    fun i => Fin.ext (Nat.mod_eq_of_lt i.isLt)
  refine ⟨phInv_nil hG h2 hb, fun i => by simp [init, logProto], fun i => by simp [init, logProto, hid],
    ⟨0, by simp [init, logProto]⟩, fun i _ => ?_, fun i hi => by simp [init, logProto] at hi,
    ⟨fun y => by simp [init, logProto], fun y k a t hm => by simp [init, logProto] at hm⟩⟩
  refine ⟨fun o ho => by simp [init] at ho, fun _ => by omega, fun _ _ => ?_,
    fun hm => by simp [init, logProto] at hm⟩
  simp only [init, logProto, hid, List.length_nil]
  refine ⟨(by simp), (hP.route i).pos, (by simp), (fun _ => ?_), (fun q hq => by cases hq),
    (fun hh => by cases hh), (fun o hh => by cases hh), (fun t ht => ?_),
    (fun hh => by simp at hh), (fun t ht => by simp at ht)⟩
  · simp only [wHere, if_neg (show (0 : ℕ) ≠ 1 by decide)]
    rw [(hP.route i).first, hs0]
  · simp only [Nat.le_zero] at ht; subst ht
    rw [(hP.route i).first, hs0]; exact hb.symm

/-- **The invariant holds along every execution.** -/
lemma inv_run (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, ∃ HG, InvH G h b HG (run (net G) b h (logProto G h) σ t)
  | 0 => ⟨[], inv_init hG h2 hb⟩
  | t + 1 => inv_step hG h2 (inv_run hb σ t) (σ t)

/-- **The final configuration is solved**: not both agents died, and every survivor stopped in
the last phase, where the only unexplored node is the black hole. -/
lemma solved_of {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c)
    (hT : ∀ i, Term (c.status i)) : Solved (net G) b c := by
  have hdead : ∀ i, c.status i = .dead →
      (c.state i).mode = .walk ∧ ∀ o, c.status i ≠ .done o := by
    intro i hi
    refine ⟨?_, by rw [hi]; intro o hh; cases hh⟩
    cases hm : (c.state i).mode
    · rfl
    · have := ((hI.cur i (chase_cur hI hm)).chase hm).alive
      rw [hi] at this; rcases this with h1 | ⟨q, h1⟩ <;> cases h1
  refine ⟨?_, fun i hi => ?_⟩
  · by_contra hall
    push Not at hall
    have hd : ∀ i, c.status i = .dead := fun i => by
      have := hall i; unfold Alive at this; push Not at this; exact this
    -- the target of a dead agent is in its part of the current phase
    obtain ⟨i, hi⟩ := hI.one
    have hdi := hdead i (hd i)
    have hdo := hdead (oth i) (hd (oth i))
    obtain ⟨hP, -, hbig⟩ := pdok_of hI i hdi.2
    rw [hi] at hP hbig
    have hwi := wok_of hI i hdi.1 hdi.2
    rw [hd i, hi] at hwi
    have hbi : b ∈ (pd G h HG).part i := by
      obtain ⟨h1, h2'⟩ := hwi.dead rfl
      have := (hwi.stnew (by omega)).2.1
      rwa [h2'] at this
    have hbo : b ∈ (pd G h HG).part (oth i) := by
      by_cases ho : (c.state (oth i)).hist = HG
      · have hwo := wok_of hI (oth i) hdo.1 hdo.2
        rw [hd (oth i), ho] at hwo
        obtain ⟨h1, h2'⟩ := hwo.dead rfl
        have := (hwo.stnew (by omega)).2.1
        rwa [h2'] at this
      · have hl := hI.lag (oth i) ho
        have hwo := hl.wok
        rw [hd (oth i)] at hwo
        obtain ⟨h1, h2'⟩ := hwo.dead rfl
        have hpj : (c.state (oth i)).pos = (evAt HG (c.state (oth i)).hist.length).2 := by
          rcases Nat.lt_or_eq_of_le hl.pj with hlt | heq
          · have := hl.pst hlt; omega
          · exact heq
        have hk : (c.state (oth i)).hist.length < HG.length :=
          lt_of_le_of_ne (hI.pre _).length_le (fun hh => ho ((hI.pre _).eq_of_length hh))
        obtain ⟨-, -, hsy⟩ := hl.sy HG.length hk le_rfl
        rw [Pk_length] at hsy
        have := (hsy hbig).1
        rw [← hpj, h2'] at this
        exact this
    exact Finset.disjoint_left.mp (disj_oth hP i) hbi hbo
  · rcases hT i with hd | ⟨o, ho⟩
    · exact absurd hd hi
    refine ⟨o, ho, ?_⟩
    by_cases hH : (c.state i).hist = HG
    · obtain ⟨hfin, hpos, hout, -⟩ := (hI.cur i hH).done o ho
      have hHG : 1 ≤ HG.length := by
        by_contra h0
        have : HG = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        rw [U_pd_nil hG h2] at hfin
        have := h2.1; omega
      obtain ⟨hph, -⟩ := hI.ph HG.length le_rfl
      rw [Pk_length] at hph
      obtain ⟨hyU, hsy⟩ := hph.sy hHG
      have hby : b = (pd G h HG).y := by
        by_contra hne
        have : ({b, (pd G h HG).y} : Finset V) ⊆ (pd G h HG).U := by
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact hph.bU
          · exact hyU
        have := Finset.card_le_card this
        rw [Finset.card_pair hne] at this; omega
      obtain ⟨q, hq⟩ := portTo_some hsy
      have hqs := portTo_spec hq
      rw [hpos, hout]
      simp only [outp, hq, follow]
      have hq' : q.val < (net G).degree (pd G h HG).s := hqs.1
      simp only [hq', if_true, follow]
      rw [hby]; exact congrArg some hqs.2
    · exact absurd ho ((hI.lag i hH).wok.ndone o)

end Step

/-! ## Liveness and the number of moves -/

section Live

variable {G : PortGraph V D} {h b : V} (hG : NoLoops G) (h2 : TwoConnected G) (hb : b ≠ h)
include hG h2 hb

/-- The measure of the configuration. -/
def Phi (c : Cfg V D) : ℕ := mu (V := V) (c.state 0) (c.status 0) + mu (V := V) (c.state 1) (c.status 1)

omit hG h2 hb in
lemma phi_split (c : Cfg V D) (j : Fin 2) :
    Phi c = mu (V := V) (c.state j) (c.status j) + mu (V := V) (c.state (oth j)) (c.status (oth j)) := by
  rcases fin2_cases j 0 with rfl | rfl
  · rfl
  · simp [Phi, oth]; ring

omit hb in
/-- Every event keeps the measure or increases it; an action of an agent that has not terminated
increases it, or kills the agent. -/
lemma phi_step {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (e : Fin 2 × Bool) :
    Phi c ≤ Phi (step (net G) b (logProto G h) c e) ∧
    (e.2 = true → ¬ Term (c.status e.1) →
      Phi c < Phi (step (net G) b (logProto G h) c e) ∨
      Term ((step (net G) b (logProto G h) c e).status e.1)) ∧
    (c.status e.1 = .here → (∃ p, (step (net G) b (logProto G h) c e).status e.1 = .transit p) →
      Phi c < Phi (step (net G) b (logProto G h) c e)) := by
  obtain ⟨j, x⟩ := e
  have hoth := step_other (net G) b (logProto G h) c (j, x) (oth j) (oth_ne j)
  rw [phi_split c j, phi_split (step (net G) b (logProto G h) c (j, x)) j, hoth.2.1, hoth.2.2.2]
  cases x with
  | false =>
    refine ⟨by simp, (fun h' => by cases h'), (fun hs ⟨p, hp⟩ => ?_)⟩
    simp only [step_false] at hp; rw [hs] at hp; cases hp
  | true =>
    by_cases hnt : Term (c.status j)
    · have hc : step (net G) b (logProto G h) c (j, true) = c := by
        rcases hnt with hd | ⟨o, ho⟩
        · exact step_dead _ _ _ c j hd
        · exact step_done _ _ _ c j o ho
      rw [hc]
      refine ⟨le_rfl, fun _ h' => absurd hnt h', fun hs _ => ?_⟩
      rcases hnt with hd | ⟨o, ho⟩ <;> simp_all
    · obtain ⟨-, hgood⟩ := good_step hG h2 hI j hnt
      rcases hgood with hlt | ⟨hd, hst, q, hq⟩
      · exact ⟨by omega, fun _ _ => Or.inl (by omega), fun _ _ => by omega⟩
      · have : mu (V := V) (c.state j) (c.status j) ≤
            mu (V := V) ((step (net G) b (logProto G h) c (j, true)).state j)
              ((step (net G) b (logProto G h) c (j, true)).status j) := by
          rw [hst, hd, hq]; simp only [mu, loc]
          cases (c.state j).mode <;> simp only <;> omega
        refine ⟨by omega, fun _ _ => Or.inr (Or.inl hd), fun hs _ => ?_⟩
        rw [hs] at hq; cases hq

omit hb in
/-- The measure of an agent is bounded. -/
lemma mu_le {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) (i : Fin 2) :
    mu (V := V) (c.state i) (c.status i) ≤ (Nat.log2 (Fintype.card V) + 2) * Cc V := by
  have hlen : (c.state i).hist.length ≤ Nat.log2 (Fintype.card V) + 1 :=
    (hI.pre i).length_le.trans (length_le_log hI.ph)
  have hloc : loc (V := V) (c.state i) (c.status i) + 1 ≤ Cc V := by
    by_cases hd : ∃ o, c.status i = .done o
    · obtain ⟨o, ho⟩ := hd
      have hH : (c.state i).hist = HG := by
        by_contra hH; exact (hI.lag i hH).wok.ndone o ho
      obtain ⟨-, -, -, hm, hp, hs⟩ := (hI.cur i hH).done o ho
      exact loc_walk_le hm (by omega) (by omega)
    · push Not at hd
      obtain ⟨hP, hbU, -⟩ := pdok_of hI i hd
      cases hm : (c.state i).mode
      · have hw := wok_of hI i hm hd
        have := (hP.route i).len
        exact loc_walk_le hm hw.stg (by have := hw.plen; omega)
      · have hH := chase_cur hI hm
        have hc := (hI.cur i hH).chase hm
        rw [← hH] at hc
        have := cok_plen hP hbU hc
        have := (hP.route (oth i)).len
        exact loc_chase_le hm (by omega)
  unfold mu
  nlinarith

omit hb in
lemma phi_le {HG : List (Fin 2 × ℕ)} {c : Cfg V D} (hI : InvH G h b HG c) :
    Phi c ≤ 2 * ((Nat.log2 (Fintype.card V) + 2) * Cc V) := by
  have := mu_le hG h2 hI 0; have := mu_le hG h2 hI 1; unfold Phi; omega

/-- **The moves are paid for by the measure.** -/
lemma moves_le_phi (σ : ℕ → Fin 2 × Bool) (T : ℕ) :
    Papers.BlackHoleSodTwoAgents.movesBefore (net G) b h (logProto G h) σ T +
        Phi (run (net G) b h (logProto G h) σ 0) ≤
      Phi (run (net G) b h (logProto G h) σ T) := by
  classical
  induction T with
  | zero => simp [Papers.BlackHoleSodTwoAgents.movesBefore]
  | succ T ih =>
    obtain ⟨HG, hI⟩ := inv_run hG h2 hb σ T
    have hps := phi_step hG h2 hI (σ T)
    have hst : run (net G) b h (logProto G h) σ (T + 1) =
        step (net G) b (logProto G h) (run (net G) b h (logProto G h) σ T) (σ T) := rfl
    unfold Papers.BlackHoleSodTwoAgents.movesBefore at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hmv
    · rw [Finset.card_insert_of_notMem (by simp)]
      obtain ⟨hh, p, hp⟩ := hmv
      have := hps.2.2 hh ⟨p, by rw [← hst]; exact hp⟩
      rw [← hst] at this
      omega
    · have := hps.1
      rw [← hst] at this
      omega

/-- **Every fair execution terminates.** -/
lemma terminates (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, ∀ i, Term ((run (net G) b h (logProto G h) σ T).status i) := by
  set R := run (net G) b h (logProto G h) σ with hRdef
  have hstep : ∀ t, R (t + 1) = step (net G) b (logProto G h) (R t) (σ t) := fun t => rfl
  have hI : ∀ t, ∃ HG, InvH G h b HG (R t) := inv_run hG h2 hb σ
  obtain ⟨T0, hT0⟩ := Papers.BlackHoleSodTwoAgents.eventually_const (fun t => Phi (R t))
    (fun t => by
      obtain ⟨HG, hIt⟩ := hI t
      rw [hstep]; exact (phi_step hG h2 hIt (σ t)).1) _
    (fun t => by obtain ⟨HG, hIt⟩ := hI t; exact phi_le hG h2 hIt)
  have hterm : ∀ t, T0 ≤ t → ∀ i, σ t = (i, true) → Term ((R (t + 1)).status i) := by
    intro t ht i hσt
    obtain ⟨HG, hIt⟩ := hI t
    by_cases hnt : Term ((R t).status i)
    · rw [hstep, hσt]
      rcases hnt with hd | ⟨o, ho⟩
      · rw [step_dead _ _ _ _ i hd]; exact Or.inl hd
      · rw [step_done _ _ _ _ i o ho]; exact Or.inr ⟨o, ho⟩
    · have := (phi_step hG h2 hIt (σ t)).2.1 (by rw [hσt]) (by rw [hσt]; exact hnt)
      rw [← hstep, hσt] at this
      rcases this with hlt | hT
      · have e1 := hT0 t ht
        have e2 := hT0 (t + 1) (by omega)
        omega
      · exact hT
  have hstay : ∀ t t', t ≤ t' → ∀ i, Term ((R t).status i) → Term ((R t').status i) := by
    intro t t' htt i hT
    rcases hT with hd | ⟨o, ho⟩
    · exact Or.inl (dead_stable (net G) b (logProto G h) h σ htt i hd)
    · exact Or.inr ⟨o, (done_stable (net G) b (logProto G h) h σ htt i o ho).1⟩
  obtain ⟨t₀, ht₀, hσ₀⟩ := hσ 0 T0
  obtain ⟨t₁, ht₁, hσ₁⟩ := hσ 1 T0
  refine ⟨max t₀ t₁ + 1, fun i => ?_⟩
  fin_cases i
  · exact hstay _ _ (by omega) 0 (hterm t₀ ht₀ 0 hσ₀)
  · exact hstay _ _ (by omega) 1 (hterm t₁ ht₁ 1 hσ₁)

/-- **Two agents with a map locate the black hole with `O(n log n)` moves** (internal form):
every fair execution reaches a solved configuration, and the moves made before it are at most
`2 (log₂ n + 2) (16 n + 16)`. -/
theorem solves_log_moves (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, Solved (net G) b (run (net G) b h (logProto G h) σ T) ∧
      Papers.BlackHoleSodTwoAgents.movesBefore (net G) b h (logProto G h) σ T ≤
        2 * ((Nat.log2 (Fintype.card V) + 2) * Cc V) := by
  obtain ⟨T, hT⟩ := terminates hG h2 hb σ hσ
  obtain ⟨HG, hI⟩ := inv_run hG h2 hb σ T
  refine ⟨T, solved_of hG h2 hI hT, ?_⟩
  have h1 := moves_le_phi hG h2 hb σ T
  have h3 := phi_le hG h2 hI
  omega

end Live

end MobilityMatters.Papers.BlackHoleMapLogMoves

namespace MobilityMatters.Papers.BlackHoleMapLogMoves

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingTwoAgents (codeProtocol codeConfig run_code solves_code)

/-! ## The coded protocol -/

/-- The code of a mode. -/
def modeNat : Mode → ℕ
  | .walk => 0
  | .chase => 1

/-- Decoding a mode. -/
def natMode : ℕ → Mode
  | 1 => .chase
  | _ => .walk

lemma natMode_modeNat (m : Mode) : natMode (modeNat m) = m := by cases m <;> rfl

/-- The code of a state. -/
def encS (s : St) : ℕ := Encodable.encode (s.id, s.hist, modeNat s.mode, s.pos, s.stg)

/-- Decoding a state. -/
def decS (k : ℕ) : St :=
  match Encodable.decode (α := Fin 2 × List (Fin 2 × ℕ) × ℕ × ℕ × ℕ) k with
  | some (i, H, m, p, st) => ⟨i, H, natMode m, p, st⟩
  | none => ⟨0, [], .walk, 0, 0⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  obtain ⟨i, H, m, p, st⟩ := s
  simp [encS, decS, Encodable.encodek, natMode_modeNat]

/-- The code of a whiteboard. -/
def encW (w : Bd) : ℕ := Encodable.encode (w.hist, w.conf)

/-- Decoding a whiteboard. -/
def decW (k : ℕ) : Bd :=
  match Encodable.decode (α := List (Fin 2 × ℕ) × List (ℕ × Fin 2 × ℕ)) k with
  | some (a, c) => ⟨a, c⟩
  | none => ⟨[], []⟩

lemma decW_encW (w : Bd) : decW (encW w) = w := by
  obtain ⟨a, c⟩ := w
  simp [encW, decW, Encodable.encodek]

/-- **The protocol of the map** `(G, h)`, with states and whiteboards coded by natural
numbers. -/
noncomputable def logProtocolCoded {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (h : V) : Protocol ℕ ℕ D :=
  codeProtocol (logProto G h) encS decS encW decW

/-- **Dobrev et al. 2006, Theorem 5.3 (upper bound), in the asynchronous whiteboard model.**
Two agents that know the map (a simple 2-connected port-labelled graph and the home base
`h`) locate the black hole `b ≠ h`: every fair execution of `logProtocolCoded G h` reaches a
solved configuration (some agent survives, every survivor has stopped reporting a port to the
black hole), and the number of moves before it is at most
`2 (log₂ n + 2)(16 n + 16)` — `O(n log n)`. -/
theorem two_agents_solve_log_moves {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (hG : NoLoops G) (h2 : TwoConnected G) (h b : V) (hb : b ≠ h)
    (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, Solved (net G) b (run (net G) b h (logProtocolCoded G h) σ T) ∧
      BlackHoleSodTwoAgents.movesBefore (net G) b h (logProtocolCoded G h) σ T ≤
        2 * ((Nat.log2 (Fintype.card V) + 2) * (16 * Fintype.card V + 16)) := by
  obtain ⟨T, hT, hm⟩ := solves_log_moves hG h2 hb σ hσ
  have hr : ∀ t, run (net G) b h (logProtocolCoded G h) σ t =
      codeConfig encS encW (run (net G) b h (logProto G h) σ t) :=
    fun t => run_code _ _ _ _ _ decS_encS decW_encW _ _ _ _ t
  refine ⟨T, by rw [hr]; exact hT, ?_⟩
  have heq : BlackHoleSodTwoAgents.movesBefore (net G) b h (logProtocolCoded G h) σ T =
      BlackHoleSodTwoAgents.movesBefore (net G) b h (logProto G h) σ T := by
    classical
    unfold BlackHoleSodTwoAgents.movesBefore
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [hr, hr]
    rfl
  rw [heq]
  have : Cc V = 16 * Fintype.card V + 16 := by unfold Cc Bmax; ring
  rw [← this]; exact hm

/-- **Two agents with a map solve every simple 2-connected graph** (the qualitative
statement). -/
theorem two_agents_solve_log {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (hG : NoLoops G) (h2 : TwoConnected G) (h b : V) (hb : b ≠ h) :
    Solves G h b (logProtocolCoded G h) 2 :=
  ⟨by norm_num, fun σ hσ => (two_agents_solve_log_moves G hG h2 h b hb σ hσ).imp fun _ h => h.1⟩

end MobilityMatters.Papers.BlackHoleMapLogMoves
