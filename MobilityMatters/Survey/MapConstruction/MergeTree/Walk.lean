module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Program
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# MERGE-TREE: walks with node names

Hub task 6809.  The lists of the agents with the names of the nodes (`GItem`), which the agents
never see (`proj` forgets them); walks (`Tour`); how often a list names a node, a homebase, a port.

| statement | Lean | status |
|---|---|---|
| the far end of a port leads back | `opp_opp` | PROVED |
| joining walks, replacing the entries of a walk by walks | `tour_append`, `tour_flatMap` | PROVED |
| node-count and agent-count are the numbers of nodes and homebases named | `nodeCount_proj`, `homeCount_proj` | PROVED |
| a walk without repetition has at most as many ports as its territory | `dl_le` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

variable {n k : ℕ}

/-! ## Edges seen from one end -/

/-- The far end of a port: the node and the port there (the port itself if it does not exist). -/
def opp (G : MapGraph n) (d : Fin n × ℕ) : Fin n × ℕ := (G.port d.1 d.2).getD d

theorem port_opp (G : MapGraph n) {d : Fin n × ℕ} (h : d.2 < G.deg d.1) :
    G.port d.1 d.2 = some (opp G d) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((G.exists_port _ _).2 h)
  simp [opp, hx]

theorem opp_of_port (G : MapGraph n) {d e : Fin n × ℕ} (h : G.port d.1 d.2 = some e) :
    opp G d = e := by simp [opp, h]

theorem port_back (G : MapGraph n) {d : Fin n × ℕ} (h : d.2 < G.deg d.1) :
    G.port (opp G d).1 (opp G d).2 = some d :=
  G.inv _ _ _ _ (port_opp G h)

theorem opp_valid (G : MapGraph n) {d : Fin n × ℕ} (h : d.2 < G.deg d.1) :
    (opp G d).2 < G.deg (opp G d).1 := by
  rw [← G.exists_port, port_back G h]; rfl

theorem opp_opp (G : MapGraph n) {d : Fin n × ℕ} (h : d.2 < G.deg d.1) : opp G (opp G d) = d :=
  opp_of_port G (port_back G h)

theorem opp_ne (G : MapGraph n) {d : Fin n × ℕ} (h : d.2 < G.deg d.1) : (opp G d).1 ≠ d.1 :=
  G.noLoop _ _ _ _ (port_opp G h)

/-- The ports of the graph: pairs of a node and a port. -/
abbrev Darts (G : MapGraph n) := Σ v : Fin n, Fin (G.deg v)

theorem card_darts (G : MapGraph n) : Fintype.card (Darts G) = ∑ v, G.deg v := by
  simp [Darts, Fintype.card_sigma]

/-! ## Walks with node names (never shown to the agents) -/

/-- What an entry of a list stands for. -/
inductive Key (n k : ℕ) where
  /-- a node -/
  | node (v : Fin n)
  /-- the homebase of an agent -/
  | hom (j : Fin k)
  /-- a port of a node -/
  | dart (d : Fin n × ℕ)
  deriving DecidableEq

/-- An entry with names; the flag says that a port is a tree edge (walked). -/
abbrev GItem (n k : ℕ) := Bool × Key n k

/-- The node of an entry. -/
def src (home : Fin k → Fin n) : Key n k → Fin n
  | .node v => v
  | .hom j => home j
  | .dart d => d.1

/-- The node after an entry. -/
def tgt (G : MapGraph n) (home : Fin k → Fin n) : GItem n k → Fin n
  | (true, .dart d) => (opp G d).1
  | (_, κ) => src home κ

/-- The entry without names. -/
def proj (G : MapGraph n) : GItem n k → Item
  | (_, .node _) => .node
  | (_, .hom _) => .home
  | (false, .dart d) => .out d.2 (opp G d).2
  | (true, .dart d) => .tree d.2 (opp G d).2

/-- The entry names a port that exists. -/
def VK (G : MapGraph n) : Key n k → Prop
  | .dart d => d.2 < G.deg d.1
  | _ => True

/-- The list is a walk from `s` to `e`. -/
def Tour (G : MapGraph n) (home : Fin k → Fin n) : Fin n → List (GItem n k) → Fin n → Prop
  | s, [], e => s = e
  | s, x :: l, e => src home x.2 = s ∧ Tour G home (tgt G home x) l e

theorem tour_append (G : MapGraph n) (home : Fin k → Fin n) {l₁ l₂ : List (GItem n k)}
    {s e : Fin n} : Tour G home s (l₁ ++ l₂) e ↔ ∃ m, Tour G home s l₁ m ∧ Tour G home m l₂ e := by
  induction l₁ generalizing s with
  | nil => simp [Tour]
  | cons x l ih => simp [Tour, ih, and_assoc]

theorem tour_flatMap (G : MapGraph n) (home : Fin k → Fin n) (f : GItem n k → List (GItem n k))
    {l : List (GItem n k)} (hf : ∀ x ∈ l, Tour G home (src home x.2) (f x) (tgt G home x))
    {s e : Fin n} (h : Tour G home s l e) : Tour G home s (l.flatMap f) e := by
  induction l generalizing s with
  | nil => simpa [Tour] using h
  | cons x l ih =>
    simp only [Tour] at h
    rw [List.flatMap_cons, tour_append]
    exact ⟨_, h.1 ▸ hf x (by simp), ih (fun y hy => hf y (by simp [hy])) h.2⟩

/-- After an entry comes the end of the walk or another entry. -/
theorem tour_next (G : MapGraph n) (home : Fin k → Fin n) {l : List (GItem n k)} {s e : Fin n}
    (h : Tour G home s l e) {x : GItem n k} (hx : x ∈ l) :
    tgt G home x = e ∨ ∃ y ∈ l, src home y.2 = tgt G home x := by
  induction l generalizing s with
  | nil => simp at hx
  | cons y l ih =>
    simp only [Tour] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · cases l with
      | nil => exact Or.inl h.2
      | cons z l => exact Or.inr ⟨z, by simp, h.2.1⟩
    · rcases ih h.2 hx with h' | ⟨z, hz, h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨z, by simp [hz], h'⟩

/-- The node of a node entry. -/
def Key.asNode : Key n k → Option (Fin n)
  | .node v => some v
  | _ => none

/-- The agent of a homebase entry. -/
def Key.asHom : Key n k → Option (Fin k)
  | .hom j => some j
  | _ => none

/-- The port of a port entry. -/
def Key.asDart : Key n k → Option (Fin n × ℕ)
  | .dart d => some d
  | _ => none

/-- The nodes listed. -/
def nodesOf (l : List (GItem n k)) : List (Fin n) := l.filterMap fun x => x.2.asNode

/-- The agents whose homebases are listed. -/
def homsOf (l : List (GItem n k)) : List (Fin k) := l.filterMap fun x => x.2.asHom

/-- The ports listed. -/
def dartsOf (l : List (GItem n k)) : List (Fin n × ℕ) := l.filterMap fun x => x.2.asDart

theorem mem_nodesOf {l : List (GItem n k)} {v : Fin n} :
    v ∈ nodesOf l ↔ Key.node v ∈ l.map Prod.snd := by
  simp only [nodesOf, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨b, κ⟩, h, h'⟩; cases κ <;> simp [Key.asNode] at h'; subst h'; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨b, κ⟩, h, rfl⟩; exact ⟨_, h, rfl⟩

theorem mem_homsOf {l : List (GItem n k)} {v : Fin k} :
    v ∈ homsOf l ↔ Key.hom v ∈ l.map Prod.snd := by
  simp only [homsOf, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨b, κ⟩, h, h'⟩; cases κ <;> simp [Key.asHom] at h'; subst h'; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨b, κ⟩, h, rfl⟩; exact ⟨_, h, rfl⟩

theorem mem_dartsOf {l : List (GItem n k)} {v : Fin n × ℕ} :
    v ∈ dartsOf l ↔ Key.dart v ∈ l.map Prod.snd := by
  simp only [dartsOf, List.mem_filterMap, List.mem_map]
  constructor
  · rintro ⟨⟨b, κ⟩, h, h'⟩; cases κ <;> simp [Key.asDart] at h'; subst h'; exact ⟨_, h, rfl⟩
  · rintro ⟨⟨b, κ⟩, h, rfl⟩; exact ⟨_, h, rfl⟩

theorem nodup_aux {β : Type*} (f : Key n k → Option β)
    (hf : ∀ a b c, f a = some c → f b = some c → a = b) {l : List (GItem n k)}
    (h : (l.map Prod.snd).Nodup) : (l.filterMap fun x => f x.2).Nodup := by
  have : (l.filterMap fun x => f x.2) = (l.map Prod.snd).filterMap f := by
    rw [List.filterMap_map]; rfl
  rw [this]
  exact h.filterMap (fun a b c h1 h2 => hf a b c h1 h2)

theorem nodup_nodesOf {l : List (GItem n k)} (h : (l.map Prod.snd).Nodup) : (nodesOf l).Nodup :=
  nodup_aux Key.asNode (by intro a b c; cases a <;> cases b <;> simp_all [Key.asNode]) h

theorem nodup_homsOf {l : List (GItem n k)} (h : (l.map Prod.snd).Nodup) : (homsOf l).Nodup :=
  nodup_aux Key.asHom (by intro a b c; cases a <;> cases b <;> simp_all [Key.asHom]) h

theorem nodup_dartsOf {l : List (GItem n k)} (h : (l.map Prod.snd).Nodup) : (dartsOf l).Nodup :=
  nodup_aux Key.asDart (by intro a b c; cases a <;> cases b <;> simp_all [Key.asDart]) h

@[simp] theorem nodesOf_append (l₁ l₂ : List (GItem n k)) :
    nodesOf (l₁ ++ l₂) = nodesOf l₁ ++ nodesOf l₂ := List.filterMap_append
@[simp] theorem homsOf_append (l₁ l₂ : List (GItem n k)) :
    homsOf (l₁ ++ l₂) = homsOf l₁ ++ homsOf l₂ := List.filterMap_append
@[simp] theorem dartsOf_append (l₁ l₂ : List (GItem n k)) :
    dartsOf (l₁ ++ l₂) = dartsOf l₁ ++ dartsOf l₂ := List.filterMap_append

/-- The number of ports listed: every move of a walk is counted by one. -/
def dl (l : List (GItem n k)) : ℕ := (dartsOf l).length

@[simp] theorem dl_append (l₁ l₂ : List (GItem n k)) : dl (l₁ ++ l₂) = dl l₁ + dl l₂ := by
  simp [dl]
@[simp] theorem dl_nil : dl ([] : List (GItem n k)) = 0 := rfl
@[simp] theorem dl_node (b : Bool) (v : Fin n) (l : List (GItem n k)) :
    dl ((b, Key.node v) :: l) = dl l := by simp [dl, dartsOf, Key.asDart]
@[simp] theorem dl_hom (b : Bool) (v : Fin k) (l : List (GItem n k)) :
    dl ((b, Key.hom v) :: l) = dl l := by simp [dl, dartsOf, Key.asDart]
@[simp] theorem dl_dart (b : Bool) (v : Fin n × ℕ) (l : List (GItem n k)) :
    dl ((b, Key.dart v) :: l) = dl l + 1 := by simp [dl, dartsOf, Key.asDart]

theorem nodeCount_proj (G : MapGraph n) (l : List (GItem n k)) :
    nodeCount (l.map (proj G)) = (nodesOf l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    unfold nodeCount nodesOf at *
    cases κ <;> cases b <;> simp [proj, ih, Key.asNode]

theorem homeCount_proj (G : MapGraph n) (l : List (GItem n k)) :
    homeCount (l.map (proj G)) = (homsOf l).length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, κ⟩ := x
    unfold homeCount homsOf at *
    cases κ <;> cases b <;> simp [proj, ih, Key.asHom]

/-- A duplicate-free list of ports is at most as long as the number of ports with its property. -/
theorem dl_le (G : MapGraph n) {l : List (GItem n k)} (h : (l.map Prod.snd).Nodup)
    (P : Fin n → Prop) [DecidablePred P]
    (hv : ∀ d, Key.dart d ∈ l.map Prod.snd → d.2 < G.deg d.1 ∧ P d.1) :
    dl l ≤ ((Finset.univ : Finset (Darts G)).filter fun d => P d.1).card := by
  classical
  have h1 := nodup_dartsOf h
  unfold dl
  rw [← List.toFinset_card_of_nodup h1]
  have : (dartsOf l).toFinset ⊆
      ((Finset.univ : Finset (Darts G)).filter fun d => P d.1).image
        fun d => ((d.1, d.2.val) : Fin n × ℕ) := by
    intro d hd
    rw [List.mem_toFinset, mem_dartsOf] at hd
    obtain ⟨h2, h3⟩ := hv d hd
    exact Finset.mem_image.2 ⟨⟨d.1, ⟨d.2, h2⟩⟩, by simp [h3], rfl⟩
  exact (Finset.card_le_card this).trans Finset.card_image_le

/-! ## Tree edges -/

/-- The entry is a tree edge. -/
def isT : GItem n k → Bool
  | (true, .dart _) => true
  | _ => false

/-- The number of moves of a walk. -/
def nt (l : List (GItem n k)) : ℕ := l.countP isT

@[simp] theorem nt_append (l₁ l₂ : List (GItem n k)) : nt (l₁ ++ l₂) = nt l₁ + nt l₂ :=
  List.countP_append

/-- With a tree edge the list has the same edge from its far end. -/
def SymT (G : MapGraph n) (l : List (GItem n k)) : Prop :=
  ∀ d, (true, Key.dart d) ∈ l → (true, Key.dart (opp G d)) ∈ l

/-- The tree edges of a list go both ways, and there are `2 (N - 1)` moves for `N` nodes. -/
def TreeOK (G : MapGraph n) (l : List (GItem n k)) : Prop :=
  SymT G l ∧ nt l + 2 = 2 * (nodesOf l).length

end MobilityMatters.Survey.MapConstruction.MergeTree
