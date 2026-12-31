module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# The graphs of the `Ω(n²)` lower bound ([Dobrev2006Searching], Theorem 3.6, as adapted)

`proof/bhs-time-lower-bound.md`, §4.  Two generic tools and one family of graphs.

* `ofLists`: a port-labelled graph given by the **ordered neighbour list** of every node (the
  label of a link at a node is its index in the list).  Simplicity, the degrees and the
  adjacency are read on the lists.
* `twoConnected_of_cycle`: a graph with a **Hamiltonian cycle** (a successor function that is a
  single cycle through every node, along links) on at least three nodes is 2-connected.
* `Nd M d`: the nodes of a **ring of fan cells**: the home base, the extra node `bh`, and, on each
  of the two sides (`false` = right, `true` = left), `M` cells of `d` nodes `cell s j o`
  (`o = 0, …, d - 1`, counted outwards).  In a cell, `o ≤ d - 3` are the nodes with a chord to the
  *hub* `o = d - 1`, and `o = d - 2` is the hub's spine neighbour.  The spine is a cycle through
  every node; `bh` sits in one *gap* of it.  `Cfg` says where: the far end (the final graph), or a
  closed boundary, with some chords of one open cell redirected to `bh` (the witness graph).
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## Port-labelled graphs from neighbour lists -/

section ListGraph

variable {V : Type*} [DecidableEq V] {D : ℕ}

/-- The neighbour through a port: the entry of the list, or the node itself off the list. -/
def lnbr (nb : V → List V) (x : V) (p : Fin D) : V :=
  if h : p.val < (nb x).length then (nb x)[p.val] else x

/-- **A port-labelled graph from ordered neighbour lists.** -/
def ofLists (nb : V → List V) (hD : 0 < D) (hnd : ∀ x, (nb x).Nodup)
    (hlen : ∀ x, (nb x).length ≤ D) (hsymm : ∀ x y, y ∈ nb x → x ∈ nb y) : PortGraph V D where
  degree x := (nb x).length
  degree_le := hlen
  nbr := lnbr nb
  nbr_inj := by
    intro v p q hp hq hpq
    simp only [lnbr, hp, hq, dite_true]
    intro h
    exact hpq (Fin.ext ((List.Nodup.getElem_inj_iff (hnd v)).mp h))
  rev x p := ⟨(nb (lnbr nb x p)).idxOf x % D, Nat.mod_lt _ hD⟩
  rev_valid := by
    intro v p hp
    have hm : v ∈ nb (lnbr nb v p) := by
      apply hsymm
      simp only [lnbr, hp, dite_true]
      exact List.getElem_mem hp
    have h1 := List.idxOf_lt_length_of_mem hm
    have h2 := hlen (lnbr nb v p)
    show (nb (lnbr nb v p)).idxOf v % D < (nb (lnbr nb v p)).length
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h1
  rev_spec := by
    intro v p hp
    have hm : v ∈ nb (lnbr nb v p) := by
      apply hsymm
      simp only [lnbr, hp]
      exact List.getElem_mem hp
    generalize lnbr nb v p = y at hm ⊢
    have h1 := List.idxOf_lt_length_of_mem hm
    have h2 := hlen y
    have hmod : (nb y).idxOf v % D = (nb y).idxOf v := Nat.mod_eq_of_lt (by omega)
    unfold lnbr
    have hv : (⟨(nb y).idxOf v % D, Nat.mod_lt _ hD⟩ : Fin D).val < (nb y).length := by
      simp only [hmod]; exact h1
    rw [dif_pos hv]
    simp only [hmod]
    exact List.getElem_idxOf h1

variable (nb : V → List V) (hD : 0 < D) (hnd : ∀ x, (nb x).Nodup)
  (hlen : ∀ x, (nb x).length ≤ D) (hsymm : ∀ x y, y ∈ nb x → x ∈ nb y)

lemma ofLists_degree (x : V) : (ofLists nb hD hnd hlen hsymm).degree x = (nb x).length := rfl

lemma ofLists_nbr (x : V) (p : Fin D) (hp : p.val < (nb x).length) :
    (ofLists nb hD hnd hlen hsymm).nbr x p = (nb x)[p.val] := by
  show lnbr nb x p = _
  simp [lnbr, hp]

lemma ofLists_rev (x : V) (p : Fin D) (hp : p.val < (nb x).length) :
    ((ofLists nb hD hnd hlen hsymm).rev x p).val = (nb ((nb x)[p.val])).idxOf x := by
  have hm : x ∈ nb ((nb x)[p.val]) := hsymm _ _ (List.getElem_mem hp)
  have h1 := List.idxOf_lt_length_of_mem hm
  have h2 := hlen ((nb x)[p.val])
  show (nb (lnbr nb x p)).idxOf x % D = _
  simp only [lnbr, hp, dite_true]
  exact Nat.mod_eq_of_lt (by omega)

/-- Adjacency in the graph of the lists is membership. -/
lemma ofLists_adj (x y : V) : Adj (ofLists nb hD hnd hlen hsymm) x y ↔ y ∈ nb x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [ofLists_nbr nb hD hnd hlen hsymm x p hp]
    exact List.getElem_mem hp
  · intro hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hiD : i < D := lt_of_lt_of_le hi (hlen x)
    refine ⟨⟨i, hiD⟩, hi, ?_⟩
    rw [ofLists_nbr nb hD hnd hlen hsymm x ⟨i, hiD⟩ hi]

/-- The graph of the lists is simple when no list contains its own node. -/
lemma ofLists_noLoops (hloop : ∀ x, x ∉ nb x) : NoLoops (ofLists nb hD hnd hlen hsymm) := by
  intro x p hp hc
  rw [ofLists_nbr nb hD hnd hlen hsymm x p hp] at hc
  have hmem := List.getElem_mem hp
  rw [hc] at hmem
  exact hloop x hmem

end ListGraph

/-! ## A Hamiltonian cycle gives 2-connectivity -/

section Cycle

variable {V : Type*} [Fintype V] {D : ℕ}

/-- **A graph with a Hamiltonian cycle is 2-connected**: `succ` moves along links, every node
reaches every node by iterating it, and there are at least three nodes. -/
theorem twoConnected_of_cycle (G : PortGraph V D) (succ : V → V)
    (hadj : ∀ x, Adj G x (succ x)) (hsymm : ∀ x y, Adj G x y → Adj G y x)
    (horbit : ∀ x y, ∃ m, succ^[m] x = y) (hcard : 3 ≤ Fintype.card V) :
    TwoConnected G := by
  classical
  refine ⟨hcard, ?_⟩
  -- `succ` is surjective, hence injective
  have hsurj : Function.Surjective succ := by
    intro y
    obtain ⟨x, hx⟩ : ∃ x, x ≠ y := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).trans (h b).symm
      omega
    obtain ⟨m, hm⟩ := horbit x y
    cases m with
    | zero => exact absurd hm hx
    | succ m => exact ⟨succ^[m] x, by rw [← hm, Function.iterate_succ_apply']⟩
  have hinj : Function.Injective succ := Finite.injective_iff_surjective.mpr hsurj
  -- every node other than `z` reaches the predecessor of `z` avoiding `z`
  intro z
  set R := fun a c => a ≠ z ∧ c ≠ z ∧ Adj G a c with hR
  have reach : ∀ x, x ≠ z → ∀ u, succ u = z → Relation.ReflTransGen R x u := by
    intro x hx u hu
    obtain ⟨m, hm⟩ := horbit x z
    -- the least such `m`
    classical
    let m₀ := Nat.find (⟨m, hm⟩ : ∃ m, succ^[m] x = z)
    have hm₀ : succ^[m₀] x = z := Nat.find_spec (⟨m, hm⟩ : ∃ m, succ^[m] x = z)
    have hlt : ∀ i < m₀, succ^[i] x ≠ z := fun i hi => Nat.find_min _ hi
    have hpos : 0 < m₀ := by
      rcases Nat.eq_zero_or_pos m₀ with h | h
      · rw [h] at hm₀; exact absurd hm₀ hx
      · exact h
    have hu' : succ^[m₀ - 1] x = u := by
      apply hinj
      rw [hu, ← Function.iterate_succ_apply' succ, show (m₀ - 1).succ = m₀ by omega, hm₀]
    rw [← hu']
    have : ∀ i, i ≤ m₀ - 1 → Relation.ReflTransGen R x (succ^[i] x) := by
      intro i hi
      induction i with
      | zero => exact Relation.ReflTransGen.refl
      | succ i ih =>
        refine (ih (by omega)).tail ⟨hlt i (by omega), hlt (i + 1) (by omega), ?_⟩
        rw [Function.iterate_succ_apply']
        exact hadj _
    exact this _ le_rfl
  intro x y hx hy
  obtain ⟨u, hu⟩ := hsurj z
  have h1 := reach x hx u hu
  have h2 := reach y hy u hu
  have hRs : ∀ a c, R a c → R c a := fun a c ⟨ha, hc, hac⟩ => ⟨hc, ha, hsymm _ _ hac⟩
  have hsymm' : ∀ a c, Relation.ReflTransGen R a c → Relation.ReflTransGen R c a := by
    intro a c h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact Relation.ReflTransGen.head (hRs _ _ hbc) ih
  exact h1.trans (hsymm' _ _ h2)

end Cycle

end MobilityMatters.Papers.Dobrev2006TimeLower

/-! ## The nodes of a ring of fan cells -/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-- The nodes: the home base, the extra node `bh`, and the cell nodes `cell s j o` (side `s`,
`false` = right, `true` = left; cell `j`; offset `o`, counted outwards). -/
inductive Nd (M d : ℕ) where
  | home
  | bh
  | cell (s : Bool) (j : Fin M) (o : Fin d)
  deriving DecidableEq, Fintype

variable {M d : ℕ}

/-- A cell node from natural indices (`home` out of range: never used there). -/
def nd (s : Bool) (j o : ℕ) : Nd M d :=
  if h : j < M ∧ o < d then .cell s ⟨j, h.1⟩ ⟨o, h.2⟩ else .home

lemma nd_eq (s : Bool) {j o : ℕ} (hj : j < M) (ho : o < d) :
    (nd s j o : Nd M d) = .cell s ⟨j, hj⟩ ⟨o, ho⟩ := by
  simp [nd, hj, ho]

lemma nd_val (s : Bool) (j : Fin M) (o : Fin d) : (nd s j.val o.val : Nd M d) = .cell s j o :=
  nd_eq s j.isLt o.isLt

lemma cell_eq_nd_iff {s s' : Bool} {j : Fin M} {o : Fin d} {j' o' : ℕ} (hj : j' < M) (ho : o' < d) :
    (Nd.cell s j o : Nd M d) = nd s' j' o' ↔ s = s' ∧ j.val = j' ∧ o.val = o' := by
  rw [nd_eq s' hj ho]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨rfl, h1, h2⟩
    congr
    · exact Fin.ext h1
    · exact Fin.ext h2

/-- The number of nodes. -/
lemma card_nd : Fintype.card (Nd M d) = 2 * (M * d) + 2 := by
  let e : Nd M d ≃ Option (Option (Bool × Fin M × Fin d)) :=
    { toFun := fun x => match x with
        | .home => none | .bh => some none | .cell s j o => some (some (s, j, o))
      invFun := fun y => match y with
        | none => .home | some none => .bh | some (some (s, j, o)) => .cell s j o
      left_inv := by intro x; cases x <;> rfl
      right_inv := by intro y; rcases y with _ | _ | ⟨s, j, o⟩ <;> rfl }
  rw [Fintype.card_congr e]
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_bool]

/-! ### The base cycle: home, the right cells outwards, the left cells inwards -/

/-- The successor on the base cycle (`bh` excluded). -/
def bsucc : Nd M d → Nd M d
  | .home => nd false 0 0
  | .bh => .bh
  | .cell false j o =>
    if h : o.val + 1 < d then .cell false j ⟨o.val + 1, h⟩
    else if h' : j.val + 1 < M then .cell false ⟨j.val + 1, h'⟩ ⟨0, by omega⟩
    else .cell true ⟨M - 1, by omega⟩ ⟨d - 1, by omega⟩
  | .cell true j o =>
    if h : 0 < o.val then .cell true j ⟨o.val - 1, by omega⟩
    else if h' : 0 < j.val then .cell true ⟨j.val - 1, by omega⟩ ⟨d - 1, by omega⟩ else .home

/-- The predecessor on the base cycle. -/
def bpred : Nd M d → Nd M d
  | .home => nd true 0 0
  | .bh => .bh
  | .cell true j o =>
    if h : o.val + 1 < d then .cell true j ⟨o.val + 1, h⟩
    else if h' : j.val + 1 < M then .cell true ⟨j.val + 1, h'⟩ ⟨0, by omega⟩
    else .cell false ⟨M - 1, by omega⟩ ⟨d - 1, by omega⟩
  | .cell false j o =>
    if h : 0 < o.val then .cell false j ⟨o.val - 1, by omega⟩
    else if h' : 0 < j.val then .cell false ⟨j.val - 1, by omega⟩ ⟨d - 1, by omega⟩ else .home

section Base

variable (hM : 1 ≤ M) (hd : 1 ≤ d)
include hM hd

lemma nd00 (s : Bool) : (nd s 0 0 : Nd M d) = .cell s ⟨0, by omega⟩ ⟨0, by omega⟩ :=
  nd_eq s (by omega) (by omega)

lemma bsucc_ne_bh (x : Nd M d) (hx : x ≠ .bh) : bsucc x ≠ .bh := by
  cases x with
  | home => simp [bsucc, nd, show 0 < M by omega, show 0 < d by omega]
  | bh => exact absurd rfl hx
  | cell s j o => cases s <;> simp only [bsucc] <;> split_ifs <;> simp

lemma bpred_ne_bh (x : Nd M d) (hx : x ≠ .bh) : bpred x ≠ .bh := by
  cases x with
  | home => simp [bpred, nd, show 0 < M by omega, show 0 < d by omega]
  | bh => exact absurd rfl hx
  | cell s j o => cases s <;> simp only [bpred] <;> split_ifs <;> simp

lemma bpred_bsucc (x : Nd M d) : bpred (bsucc x) = x := by
  cases x with
  | home => simp [bsucc, bpred, nd, show 0 < M by omega, show 0 < d by omega]
  | bh => rfl
  | cell s j o =>
    have hj := j.isLt; have ho := o.isLt
    cases s <;> simp only [bsucc] <;> split_ifs <;> simp only [bpred] <;> (try split_ifs) <;>
      simp_all [Fin.ext_iff, nd00 hM hd] <;> omega

lemma bsucc_bpred (x : Nd M d) : bsucc (bpred x) = x := by
  cases x with
  | home => simp [bsucc, bpred, nd, show 0 < M by omega, show 0 < d by omega]
  | bh => rfl
  | cell s j o =>
    have hj := j.isLt; have ho := o.isLt
    cases s <;> simp only [bpred] <;> split_ifs <;> simp only [bsucc] <;> (try split_ifs) <;>
      simp_all [Fin.ext_iff, nd00 hM hd] <;> omega

end Base

/-! ### No short cycles, and a rank along the base cycle -/

section Base2

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma bsucc_ne_self (x : Nd M d) (hx : x ≠ .bh) : bsucc x ≠ x := by
  cases x with
  | home => simp [bsucc, nd00 hM (by omega : 1 ≤ d)]
  | bh => exact absurd rfl hx
  | cell s j o =>
    have hj := j.isLt; have ho := o.isLt
    cases s <;> simp only [bsucc] <;> split_ifs <;> simp_all [Fin.ext_iff] <;> omega

lemma bsucc_bsucc_ne (x : Nd M d) (hx : x ≠ .bh) : bsucc (bsucc x) ≠ x := by
  cases x with
  | home =>
    simp only [bsucc, nd00 hM (by omega : 1 ≤ d)]
    split_ifs <;> simp
  | bh => exact absurd rfl hx
  | cell s j o =>
    have hj := j.isLt; have ho := o.isLt
    cases s <;> simp only [bsucc] <;> (try split_ifs) <;> simp only [bsucc] <;> (try split_ifs) <;>
      simp_all [Fin.ext_iff, nd00 hM (by omega : 1 ≤ d)] <;> omega

end Base2

/-- The rank of a node along the base cycle, from the home base. -/
def brank : Nd M d → ℕ
  | .home => 0
  | .bh => 0
  | .cell false j o => 1 + (j.val * d + o.val)
  | .cell true j o => 2 * (M * d) - (j.val * d + o.val)

lemma jd_lt {j o : ℕ} (hj : j < M) (ho : o < d) : j * d + o < M * d := by
  have : (j + 1) * d ≤ M * d := Nat.mul_le_mul_right d hj
  rw [Nat.add_mul, one_mul] at this
  omega

lemma jd_pred {j : ℕ} (hj : 0 < j) : (j - 1) * d + d = j * d := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [Nat.add_mul]

lemma brank_lt (x : Nd M d) : brank x ≤ 2 * (M * d) := by
  cases x with
  | home => simp [brank]
  | bh => simp [brank]
  | cell s j o =>
    have := jd_lt j.isLt o.isLt
    cases s <;> simp [brank] <;> omega

lemma brank_eq_zero (x : Nd M d) (hx : x ≠ .bh) (h : brank x = 0) : x = .home := by
  cases x with
  | home => rfl
  | bh => exact absurd rfl hx
  | cell s j o =>
    have := jd_lt j.isLt o.isLt
    cases s <;> simp [brank] at h <;> omega

section Rank

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

lemma brank_bpred (x : Nd M d) (hx : x ≠ .bh) (hh : x ≠ .home) :
    brank (bpred x) + 1 = brank x := by
  cases x with
  | home => exact absurd rfl hh
  | bh => exact absurd rfl hx
  | cell s j o =>
    have hj := j.isLt; have ho := o.isLt
    have h1 := jd_lt hj ho
    cases s
    · simp only [bpred]
      split_ifs with h2 h3
      · simp [brank]; omega
      · have := jd_pred (d := d) h3; simp [brank]; omega
      · simp [brank]; omega
    · simp only [bpred]
      split_ifs with h2 h3
      · simp [brank]; omega
      · have : (j.val + 1) * d = j.val * d + d := by ring
        simp [brank]; omega
      · have hjM : j.val = M - 1 := by omega
        have hoD : o.val = d - 1 := by omega
        have h4 : (M - 1) * d + d = M * d := jd_pred (by omega)
        simp only [brank, hjM, hoD]
        omega

lemma brank_bsucc (x : Nd M d) (hx : x ≠ .bh) (hl : brank x < 2 * (M * d)) :
    brank (bsucc x) = brank x + 1 := by
  have hb : bsucc x ≠ .bh := bsucc_ne_bh hM (by omega) x hx
  have hh : bsucc x ≠ .home := by
    intro h
    have hx' : x = bpred .home := by rw [← h, bpred_bsucc hM (by omega)]
    rw [hx'] at hl
    simp [bpred, nd00 hM (by omega : 1 ≤ d), brank] at hl
  have := brank_bpred hM hd (bsucc x) hb hh
  rw [bpred_bsucc hM (by omega)] at this
  omega

end Rank

/-! ### The configurations: where `bh` sits, and which chords go to it -/

/-- Where `bh` sits in the spine: between `gu` and `bsucc gu`; and the cell `red` whose chords
from the offsets `o < m` go to `bh` instead of the cell's hub. -/
structure Cfg (M d : ℕ) where
  gu : Nd M d
  red : Option (Bool × ℕ)
  m : ℕ

/-- The other end of the gap. -/
def Cfg.gv (c : Cfg M d) : Nd M d := bsucc c.gu

/-- The gap starts at a level boundary: the home base, a hub on the right, or the first node
of a cell on the left. -/
def GapStart (x : Nd M d) : Prop :=
  x = .home ∨ (∃ (j : Fin M) (o : Fin d), x = .cell false j o ∧ o.val + 1 = d) ∨
    (∃ (j : Fin M) (o : Fin d), x = .cell true j o ∧ o.val = 0)

/-- The conditions on a configuration. -/
structure Cfg.Ok (c : Cfg M d) : Prop where
  hM : 1 ≤ M
  hd : 4 ≤ d
  gap : GapStart c.gu
  hm : c.m + 2 ≤ d
  red_lt : ∀ s j, c.red = some (s, j) → j < M
  red_gap : ∀ (s : Bool) (j : Fin M) (o : Fin d), c.red = some (s, j.val) →
    c.gu ≠ .cell s j o ∧ c.gv ≠ .cell s j o

/-- The successor along the spine, through `bh` at the gap. -/
def succ (c : Cfg M d) (x : Nd M d) : Nd M d :=
  if x = c.gu then .bh else if x = .bh then c.gv else bsucc x

/-- The predecessor along the spine. -/
def pred (c : Cfg M d) (x : Nd M d) : Nd M d :=
  if x = c.gv then .bh else if x = .bh then c.gu else bpred x

/-- The chord of the cell node `(s, j, o)` goes to `bh`. -/
def redB (c : Cfg M d) (s : Bool) (j o : ℕ) : Bool :=
  (c.red == some (s, j)) && decide (o < c.m)

/-- The end of the chord of a cell node. -/
def chordT (c : Cfg M d) (s : Bool) (j o : ℕ) : Nd M d :=
  if redB c s j o then .bh else nd s j (d - 1)

/-- The chords into the hub of the cell `(s, j)`, in order. -/
def chordsInto (c : Cfg M d) (s : Bool) (j : ℕ) : List (Nd M d) :=
  ((List.range (d - 2)).filter (fun o' => !redB c s j o')).map (fun o' => nd s j o')

/-- The chords into `bh`. -/
def redList (c : Cfg M d) : List (Nd M d) :=
  match c.red with
  | none => []
  | some (s, j) => (List.range c.m).map (fun o' => nd s j o')

/-- The inward spine neighbour of a cell node of side `s`. -/
def inw (c : Cfg M d) (x : Nd M d) (s : Bool) : Nd M d := if s then succ c x else pred c x

/-- The outward spine neighbour. -/
def outw (c : Cfg M d) (x : Nd M d) (s : Bool) : Nd M d := if s then pred c x else succ c x

/-- **The ordered neighbour lists** (the label of a link is its index): the home base `[right,
left]`; `bh` `[gu, gv]` then its chords; a node with a chord `[in, chord, out]` or
`[in, out, chord]` by its hub bit; the hub's spine neighbour `[in, out]`; a hub `[in]`, its
chords by offset, `[out]`. -/
def nb (c : Cfg M d) (hub : Nd M d → Bool) : Nd M d → List (Nd M d)
  | .home => [succ c .home, pred c .home]
  | .bh => [c.gu, c.gv] ++ redList c
  | .cell s j o =>
    if o.val + 2 < d then
      inw c (.cell s j o) s :: (if hub (.cell s j o) then
        [outw c (.cell s j o) s, chordT c s j.val o.val]
        else [chordT c s j.val o.val, outw c (.cell s j o) s])
    else if o.val + 2 = d then [inw c (.cell s j o) s, outw c (.cell s j o) s]
    else inw c (.cell s j o) s :: (chordsInto c s j.val ++ [outw c (.cell s j o) s])

/-- A chord, from its cell node. -/
def Chord (c : Cfg M d) (x y : Nd M d) : Prop :=
  ∃ (s : Bool) (j : Fin M) (o : Fin d), x = .cell s j o ∧ o.val + 2 < d ∧ y = chordT c s j.val o.val

/-- The links of the ring. -/
def Edge (c : Cfg M d) (x y : Nd M d) : Prop :=
  y = succ c x ∨ x = succ c y ∨ Chord c x y ∨ Chord c y x

/-! ### The spine with the gap -/

section CfgLemmas

variable {c : Cfg M d} (hc : c.Ok)
include hc

lemma Cfg.Ok.gu_ne_bh : c.gu ≠ .bh := by
  rcases hc.gap with h | ⟨j, o, h, -⟩ | ⟨j, o, h, -⟩ <;> rw [h] <;> simp

lemma Cfg.Ok.gv_ne_bh : c.gv ≠ .bh := bsucc_ne_bh hc.hM (by have := hc.hd; omega) _ hc.gu_ne_bh

lemma Cfg.Ok.gv_ne_gu : c.gv ≠ c.gu := bsucc_ne_self hc.hM hc.hd _ hc.gu_ne_bh

lemma Cfg.Ok.succ_pred (x : Nd M d) : succ c (pred c x) = x := by
  have h1 := hc.gu_ne_bh; have h2 := hc.gv_ne_bh; have h3 := hc.gv_ne_gu
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  unfold succ pred
  by_cases hx : x = c.gv
  · subst hx; simp [h1.symm]
  · by_cases hb : x = .bh
    · subst hb; simp [hx]
    · have hp : bpred x ≠ .bh := bpred_ne_bh hc.hM hd1 x hb
      have hp2 : bpred x ≠ c.gu := by
        intro h; apply hx; rw [Cfg.gv, ← h, bsucc_bpred hc.hM hd1]
      simp [hx, hb, hp, hp2, bsucc_bpred hc.hM hd1]

lemma Cfg.Ok.pred_succ (x : Nd M d) : pred c (succ c x) = x := by
  have h1 := hc.gu_ne_bh; have h2 := hc.gv_ne_bh; have h3 := hc.gv_ne_gu
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  unfold succ pred
  by_cases hx : x = c.gu
  · subst hx; simp [h2.symm]
  · by_cases hb : x = .bh
    · subst hb; simp [hx]
    · have hp : bsucc x ≠ .bh := bsucc_ne_bh hc.hM hd1 x hb
      have hp2 : bsucc x ≠ c.gv := by
        intro h; apply hx
        rw [← bpred_bsucc hc.hM hd1 x, h, Cfg.gv, bpred_bsucc hc.hM hd1]
      simp [hx, hb, hp, hp2, bpred_bsucc hc.hM hd1]

lemma Cfg.Ok.pred_eq_iff (x y : Nd M d) : pred c x = y ↔ x = succ c y := by
  constructor
  · rintro rfl; exact (hc.succ_pred x).symm
  · rintro rfl; exact hc.pred_succ y

lemma Cfg.Ok.succ_succ_ne (x : Nd M d) : succ c (succ c x) ≠ x := by
  have h1 := hc.gu_ne_bh; have h2 := hc.gv_ne_bh; have h3 := hc.gv_ne_gu
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  unfold succ
  by_cases hx : x = c.gu
  · subst hx; simp [h1.symm, h3]
  · by_cases hb : x = .bh
    · subst hb
      simp only [h1.symm, if_false, if_true, h3, h2, if_false]
      exact bsucc_ne_bh hc.hM hd1 _ h2
    · have hp : bsucc x ≠ .bh := bsucc_ne_bh hc.hM hd1 x hb
      simp only [hx, hb, if_false, hp]
      split_ifs with h4
      · exact fun h => hb h.symm
      · exact bsucc_bsucc_ne hc.hM hc.hd x hb

lemma Cfg.Ok.succ_ne_pred (x : Nd M d) : succ c x ≠ pred c x := by
  intro h
  have := hc.succ_pred x
  rw [← h] at this
  exact hc.succ_succ_ne x this

lemma Cfg.Ok.succ_ne_self (x : Nd M d) : succ c x ≠ x := by
  have h1 := hc.gu_ne_bh; have h3 := hc.gv_ne_gu
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  unfold succ
  split_ifs with h4 h5
  · rw [h4]; exact h1.symm
  · rw [h5]; exact hc.gv_ne_bh
  · exact bsucc_ne_self hc.hM hc.hd x h5

lemma Cfg.Ok.pred_ne_self (x : Nd M d) : pred c x ≠ x := by
  intro h
  have := hc.succ_pred x
  rw [h] at this
  exact hc.succ_ne_self x this

lemma succ_cases (x : Nd M d) :
    (x = c.gu ∧ succ c x = .bh) ∨ (x ≠ c.gu ∧ x = .bh ∧ succ c x = c.gv) ∨
      (x ≠ c.gu ∧ x ≠ .bh ∧ succ c x = bsucc x) := by
  unfold succ; split_ifs <;> simp_all

lemma pred_cases (x : Nd M d) :
    (x = c.gv ∧ pred c x = .bh) ∨ (x ≠ c.gv ∧ x = .bh ∧ pred c x = c.gu) ∨
      (x ≠ c.gv ∧ x ≠ .bh ∧ pred c x = bpred x) := by
  unfold pred; split_ifs <;> simp_all

end CfgLemmas

/-! ### Membership in the lists is the link relation -/

lemma redB_true {c : Cfg M d} {s : Bool} {j o : ℕ} :
    redB c s j o = true ↔ c.red = some (s, j) ∧ o < c.m := by
  simp [redB]

lemma chordT_bh {c : Cfg M d} {s : Bool} {j o : ℕ} (hj : j < M) (hd : 1 ≤ d) :
    chordT c s j o = .bh ↔ redB c s j o = true := by
  unfold chordT
  split_ifs with h
  · simp [h]
  · simp only [h, Bool.false_eq_true, iff_false]
    rw [nd_eq s hj (by omega)]; simp

lemma mem_chordsInto {c : Cfg M d} {s : Bool} {j : ℕ} (hj : j < M) (y : Nd M d) :
    y ∈ chordsInto c s j ↔ ∃ o : Fin d, o.val + 2 < d ∧ redB c s j o.val = false ∧
      y = .cell s ⟨j, hj⟩ o := by
  unfold chordsInto
  simp only [List.mem_map, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨o, ⟨ho, hr⟩, rfl⟩
    exact ⟨⟨o, by omega⟩, by simp; omega, by simpa using hr, nd_eq s hj (by omega)⟩
  · rintro ⟨o, ho, hr, rfl⟩
    exact ⟨o.val, ⟨by omega, by simpa using hr⟩, nd_eq s hj o.isLt⟩

lemma mem_redList {c : Cfg M d} (hc : c.Ok) (y : Nd M d) :
    y ∈ redList c ↔ ∃ (s : Bool) (j : Fin M) (o : Fin d), y = .cell s j o ∧ o.val + 2 < d ∧
      redB c s j.val o.val = true := by
  unfold redList
  rcases hr : c.red with _ | ⟨s, j⟩
  · simp [redB, hr]
  · have hj := hc.red_lt s j hr
    have hm := hc.hm
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨o, ho, rfl⟩
      exact ⟨s, ⟨j, hj⟩, ⟨o, by omega⟩, nd_eq s hj (by omega), by simp; omega,
        by simp [redB, hr, ho]⟩
    · rintro ⟨s', j', o, rfl, ho, hr'⟩
      rw [redB_true, hr] at hr'
      obtain ⟨h1, h2⟩ := hr'
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨hs, h3⟩ := h1
      subst hs
      refine ⟨o.val, h2, ?_⟩
      rw [nd_eq _ hj o.isLt]
      congr 1; exact Fin.ext h3

lemma chord_from_cell {c : Cfg M d} {s : Bool} {j : Fin M} {o : Fin d} (y : Nd M d) :
    Chord c (.cell s j o) y ↔ o.val + 2 < d ∧ y = chordT c s j.val o.val := by
  constructor
  · rintro ⟨s', j', o', h, ho, rfl⟩
    cases h; exact ⟨ho, rfl⟩
  · rintro ⟨ho, rfl⟩; exact ⟨s, j, o, rfl, ho, rfl⟩

lemma chord_not_home {c : Cfg M d} (y : Nd M d) : ¬ Chord c .home y := by
  rintro ⟨s, j, o, h, -⟩; cases h

lemma chord_not_bh {c : Cfg M d} (y : Nd M d) : ¬ Chord c .bh y := by
  rintro ⟨s, j, o, h, -⟩; cases h

lemma chord_to_home {c : Cfg M d} (hd : 1 ≤ d) (y : Nd M d) : ¬ Chord c y .home := by
  rintro ⟨s, j, o, -, -, h⟩
  unfold chordT at h
  split_ifs at h
  rw [nd_eq s j.isLt (by omega)] at h
  cases h

lemma chord_to_bh {c : Cfg M d} (hc : c.Ok) (y : Nd M d) : Chord c y .bh ↔ y ∈ redList c := by
  rw [mem_redList hc]
  constructor
  · rintro ⟨s, j, o, rfl, ho, h⟩
    refine ⟨s, j, o, rfl, ho, ?_⟩
    exact (chordT_bh j.isLt (by have := hc.hd; omega)).mp h.symm
  · rintro ⟨s, j, o, rfl, ho, h⟩
    exact ⟨s, j, o, rfl, ho, ((chordT_bh j.isLt (by have := hc.hd; omega)).mpr h).symm⟩

lemma chord_to_cell {c : Cfg M d} (hd : 1 ≤ d) {s : Bool} {j : Fin M} {o : Fin d}
    (y : Nd M d) :
    Chord c y (.cell s j o) ↔ o.val + 1 = d ∧ y ∈ chordsInto c s j.val := by
  rw [mem_chordsInto j.isLt]
  constructor
  · rintro ⟨s', j', o', rfl, ho', h⟩
    unfold chordT at h
    split_ifs at h with hr
    rw [nd_eq s' j'.isLt (by omega)] at h
    simp only [Nd.cell.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only at hr ⊢
    exact ⟨by omega, o', ho', by simpa using hr, rfl⟩
  · rintro ⟨ho, o', ho', hr, rfl⟩
    refine ⟨s, j, o', rfl, ho', ?_⟩
    unfold chordT
    rw [if_neg (by simp [hr]), nd_eq s j.isLt (by omega)]
    congr 1; exact Fin.ext (by simp; omega)

/-! ### The lists: links, simplicity, degrees -/

/-- Within a cell, the spine neighbours of a node are at offsets `± 1`. -/
lemma bsucc_cell_ne (s : Bool) (j : Fin M) (o o' : Fin d) (h1 : o'.val ≠ o.val + 1)
    (h2 : o.val ≠ o'.val + 1) :
    bsucc (.cell s j o) ≠ (.cell s j o' : Nd M d) ∧ bpred (.cell s j o) ≠ (.cell s j o' : Nd M d) := by
  have := o.isLt; have := o'.isLt; have := j.isLt
  cases s <;> constructor <;> simp only [bsucc, bpred] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega

section Lists

variable {c : Cfg M d} (hc : c.Ok)
include hc

lemma Cfg.Ok.succ_bh : succ c .bh = c.gv := by simp [succ, hc.gu_ne_bh.symm]

lemma Cfg.Ok.pred_bh : pred c .bh = c.gu := by simp [pred, hc.gv_ne_bh.symm]

/-- The spine neighbours of a cell node are `bh` or its base neighbours. -/
lemma Cfg.Ok.succ_cell (s : Bool) (j : Fin M) (o : Fin d) :
    succ c (.cell s j o) = .bh ∨ succ c (.cell s j o) = bsucc (.cell s j o) := by
  rcases succ_cases hc (Nd.cell s j o) with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
  · exact Or.inl h
  · cases h
  · exact Or.inr h

lemma Cfg.Ok.pred_cell (s : Bool) (j : Fin M) (o : Fin d) :
    pred c (.cell s j o) = .bh ∨ pred c (.cell s j o) = bpred (.cell s j o) := by
  rcases pred_cases hc (Nd.cell s j o) with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
  · exact Or.inl h
  · cases h
  · exact Or.inr h

/-- A chord is not a spine link. -/
lemma Cfg.Ok.chordT_ne (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 2 < d) :
    chordT c s j.val o.val ≠ succ c (.cell s j o) ∧ chordT c s j.val o.val ≠ pred c (.cell s j o) := by
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  by_cases hr : redB c s j.val o.val = true
  · have ht : chordT c s j.val o.val = .bh := (chordT_bh j.isLt hd1).mpr hr
    rw [ht]
    obtain ⟨hgu, hgv⟩ := hc.red_gap s j o ((redB_true).mp hr).1
    constructor
    · intro h
      rcases succ_cases hc (Nd.cell s j o) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, h2⟩
      · exact hgu h1.symm
      · cases h1
      · rw [h2] at h; exact bsucc_ne_bh hc.hM hd1 _ (by simp) h.symm
    · intro h
      rcases pred_cases hc (Nd.cell s j o) with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, h2⟩
      · exact hgv h1.symm
      · cases h1
      · rw [h2] at h; exact bpred_ne_bh hc.hM hd1 _ (by simp) h.symm
  · have ht : chordT c s j.val o.val = .cell s j ⟨d - 1, by omega⟩ := by
      unfold chordT; rw [if_neg hr, nd_eq s j.isLt (by omega)]
    rw [ht]
    have hb := bsucc_cell_ne s j o ⟨d - 1, by omega⟩ (by simp; omega) (by simp; omega)
    constructor
    · intro h
      rcases hc.succ_cell s j o with h1 | h1 <;> rw [h1] at h
      · cases h
      · exact hb.1 h.symm
    · intro h
      rcases hc.pred_cell s j o with h1 | h1 <;> rw [h1] at h
      · cases h
      · exact hb.2 h.symm

/-- The chords into a hub are not its spine neighbours. -/
lemma Cfg.Ok.chordsInto_ne (s : Bool) (j : Fin M) (o : Fin d) (ho : o.val + 1 = d) (y : Nd M d)
    (hy : y ∈ chordsInto c s j.val) : y ≠ succ c (.cell s j o) ∧ y ≠ pred c (.cell s j o) := by
  obtain ⟨o', ho', -, rfl⟩ := (mem_chordsInto j.isLt y).mp hy
  have hb := bsucc_cell_ne s j o o' (by omega) (by omega)
  have hj : (⟨j.val, j.isLt⟩ : Fin M) = j := rfl
  rw [hj]
  constructor
  · intro h
    rcases hc.succ_cell s j o with h1 | h1 <;> rw [h1] at h
    · cases h
    · exact hb.1 h.symm
  · intro h
    rcases hc.pred_cell s j o with h1 | h1 <;> rw [h1] at h
    · cases h
    · exact hb.2 h.symm

lemma Cfg.Ok.redList_ne (y : Nd M d) (hy : y ∈ redList c) : y ≠ c.gu ∧ y ≠ c.gv := by
  obtain ⟨s, j, o, rfl, -, hr⟩ := (mem_redList hc y).mp hy
  obtain ⟨h1, h2⟩ := hc.red_gap s j o ((redB_true).mp hr).1
  exact ⟨fun h => h1 h.symm, fun h => h2 h.symm⟩

lemma Cfg.Ok.nodup_redList : (redList c).Nodup := by
  unfold redList
  rcases hr : c.red with _ | ⟨s, j⟩
  · simp
  · have hj := hc.red_lt s j hr
    have hm := hc.hm
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    rw [nd_eq s hj (by omega), nd_eq s hj (by omega)] at hab
    simp only [Nd.cell.injEq, Fin.mk.injEq, true_and] at hab
    exact hab

omit hc in
lemma nodup_chordsInto (s : Bool) {j : ℕ} (hj : j < M) : (chordsInto c s j).Nodup := by
  unfold chordsInto
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro a ha b hb hab
  simp only [List.mem_filter, List.mem_range] at ha hb
  rw [nd_eq s hj (by omega), nd_eq s hj (by omega)] at hab
  simp only [Nd.cell.injEq, Fin.mk.injEq, true_and] at hab
  exact hab

omit hc in
lemma length_chordsInto (s : Bool) (j : ℕ) : (chordsInto c s j).length ≤ d - 2 := by
  unfold chordsInto
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

omit hc in
lemma length_redList : (redList c).length ≤ c.m := by
  unfold redList
  rcases c.red with _ | ⟨s, j⟩ <;> simp

lemma Cfg.Ok.mem_nb (hub : Nd M d → Bool) (x y : Nd M d) : y ∈ nb c hub x ↔ Edge c x y := by
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  unfold Edge
  rw [show (x = succ c y) ↔ (y = pred c x) from
    ⟨fun h => by rw [h, hc.pred_succ], fun h => by rw [h, hc.succ_pred]⟩]
  cases x with
  | home =>
    simp only [nb, List.mem_cons, List.not_mem_nil, or_false]
    have h1 := chord_not_home (c := c) y
    have h2 := chord_to_home (c := c) hd1 y
    tauto
  | bh =>
    simp only [nb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hc.succ_bh,
      hc.pred_bh]
    have h1 := chord_not_bh (c := c) y
    have h2 := chord_to_bh hc y
    tauto
  | cell s j o =>
    rw [chord_from_cell, chord_to_cell hd1]
    simp only [nb]
    by_cases h1 : o.val + 2 < d
    · rw [if_pos h1]
      have h3 : ¬ (o.val + 1 = d) := by omega
      cases hub (.cell s j o) <;> cases s <;> simp [inw, outw, h1, h3] <;> tauto
    · rw [if_neg h1]
      by_cases h2 : o.val + 2 = d
      · rw [if_pos h2]
        have h3 : ¬ (o.val + 1 = d) := by omega
        cases s <;> simp [inw, outw, h1, h3] <;> tauto
      · rw [if_neg h2]
        have h3 : o.val + 1 = d := by omega
        cases s <;> simp [inw, outw, h1, h3] <;> tauto

omit hc in
lemma Edge.symm {x y : Nd M d} (h : Edge c x y) : Edge c y x := by
  unfold Edge at *; tauto

lemma Cfg.Ok.nodup (hub : Nd M d → Bool) (x : Nd M d) : (nb c hub x).Nodup := by
  cases x with
  | home =>
    simp only [nb, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_false_eq_true]
    exact hc.succ_ne_pred _
  | bh =>
    simp only [nb]
    refine List.nodup_append.mpr ⟨?_, hc.nodup_redList, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
        and_true, not_false_eq_true]
      exact hc.gv_ne_gu.symm
    · intro a ha b hb hab
      subst hab
      have := hc.redList_ne a hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact this.1 rfl
      · exact this.2 rfl
  | cell s j o =>
    have hsp := hc.succ_ne_pred (.cell s j o)
    simp only [nb]
    by_cases h1 : o.val + 2 < d
    · rw [if_pos h1]
      have hch := hc.chordT_ne s j o h1
      cases hub (.cell s j o) <;> cases s <;>
        simp [inw, outw, hsp, Ne.symm hsp, hch.1, hch.2, Ne.symm hch.1, Ne.symm hch.2]
    · rw [if_neg h1]
      by_cases h2 : o.val + 2 = d
      · rw [if_pos h2]
        cases s <;> simp [inw, outw, hsp, Ne.symm hsp]
      · rw [if_neg h2]
        have ho : o.val + 1 = d := by omega
        have hci := hc.chordsInto_ne s j o ho
        have hnd := nodup_chordsInto (c := c) s j.isLt
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd, by simp, ?_⟩⟩
        · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
          refine ⟨fun h => ?_, ?_⟩
          · have := hci _ h; cases s <;> simp only [inw] at this ⊢ <;> tauto
          · cases s <;> simp only [inw, outw] <;> first | exact hsp | exact hsp.symm
        · intro a ha b hb hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rw [hb] at hab
          have := hci a ha
          cases s <;> simp only [outw] at this hab <;> tauto

lemma Cfg.Ok.not_mem_self (hub : Nd M d → Bool) (x : Nd M d) : x ∉ nb c hub x := by
  rw [hc.mem_nb hub]
  unfold Edge
  have h1 := hc.succ_ne_self x
  rintro (h | h | h | h)
  · exact h1 h.symm
  · exact h1 h.symm
  · rcases x with _ | _ | ⟨s, j, o⟩
    · exact chord_not_home _ h
    · exact chord_not_bh _ h
    · obtain ⟨ho, h⟩ := (chord_from_cell _).mp h
      unfold chordT at h
      split_ifs at h
      rw [nd_eq s j.isLt (by omega)] at h
      simp only [Nd.cell.injEq, true_and] at h
      have := congrArg Fin.val h; simp at this; omega
  · rcases x with _ | _ | ⟨s, j, o⟩
    · exact chord_not_home _ h
    · exact chord_not_bh _ h
    · obtain ⟨ho, h⟩ := (chord_from_cell _).mp h
      unfold chordT at h
      split_ifs at h
      rw [nd_eq s j.isLt (by omega)] at h
      simp only [Nd.cell.injEq, true_and] at h
      have := congrArg Fin.val h; simp at this; omega

lemma Cfg.Ok.length_le (hub : Nd M d → Bool) (x : Nd M d) : (nb c hub x).length ≤ d := by
  have hd := hc.hd
  cases x with
  | home => simp [nb]; omega
  | bh => have := length_redList (c := c); have := hc.hm; simp [nb]; omega
  | cell s j o =>
    have := length_chordsInto (c := c) s j.val
    simp only [nb]
    by_cases h1 : o.val + 2 < d
    · rw [if_pos h1]; cases hub (.cell s j o) <;> simp <;> omega
    · rw [if_neg h1]
      by_cases h2 : o.val + 2 = d
      · rw [if_pos h2]; simp; omega
      · rw [if_neg h2]; simp; omega

end Lists

/-! ### The port-labelled ring and its class -/

/-- **The ring of fan cells** with the configuration `c` and the hub bits `hub`, as a
port-labelled graph with ports `Fin d`. -/
def ring (c : Cfg M d) (hub : Nd M d → Bool) (hc : c.Ok) : PortGraph (Nd M d) d :=
  ofLists (nb c hub) (by have := hc.hd; omega) (hc.nodup hub) (hc.length_le hub)
    (fun x y h => (hc.mem_nb hub y x).mpr ((hc.mem_nb hub x y).mp h).symm)

section Ring

variable {c : Cfg M d} (hc : c.Ok) (hub : Nd M d → Bool)
include hc

lemma ring_adj (x y : Nd M d) : Adj (ring c hub hc) x y ↔ Edge c x y := by
  unfold ring
  rw [ofLists_adj, hc.mem_nb]

lemma ring_noLoops : NoLoops (ring c hub hc) :=
  ofLists_noLoops _ _ _ _ _ (hc.not_mem_self hub)

lemma ring_maxDegree (x : Nd M d) : (ring c hub hc).degree x ≤ d := (ring c hub hc).degree_le x

omit hc in
lemma iter_add (x : Nd M d) (a b : ℕ) :
    (succ c)^[a + b] x = (succ c)^[b] ((succ c)^[a] x) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma Cfg.Ok.reach_bsucc (x : Nd M d) (hx : x ≠ .bh) : ∃ m, (succ c)^[m] x = bsucc x := by
  by_cases hg : x = c.gu
  · refine ⟨2, ?_⟩
    simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
    rw [show succ c x = .bh by simp [succ, hg], hc.succ_bh, Cfg.gv, hg]
  · exact ⟨1, by simp [succ, hg, hx]⟩

lemma Cfg.Ok.home_reach (x : Nd M d) (hx : x ≠ .bh) : ∃ m, (succ c)^[m] .home = x := by
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  suffices ∀ n, ∀ x : Nd M d, x ≠ .bh → brank x = n → ∃ m, (succ c)^[m] .home = x from
    this _ x hx rfl
  intro n
  induction n with
  | zero => intro x hx h; exact ⟨0, (brank_eq_zero x hx h).symm⟩
  | succ n ih =>
    intro x hx h
    have hh : x ≠ .home := by rintro rfl; simp [brank] at h
    have hp := brank_bpred hc.hM hc.hd x hx hh
    obtain ⟨m, hm⟩ := ih (bpred x) (bpred_ne_bh hc.hM hd1 x hx) (by omega)
    obtain ⟨m', hm'⟩ := hc.reach_bsucc (bpred x) (bpred_ne_bh hc.hM hd1 x hx)
    refine ⟨m + m', ?_⟩
    rw [iter_add, hm, hm', bsucc_bpred hc.hM hd1]

lemma Cfg.Ok.reach_home (x : Nd M d) (hx : x ≠ .bh) : ∃ m, (succ c)^[m] x = .home := by
  have hd1 : 1 ≤ d := by have := hc.hd; omega
  suffices ∀ n, ∀ x : Nd M d, x ≠ .bh → brank x + n = 2 * (M * d) →
      ∃ m, (succ c)^[m] x = .home from
    this (2 * (M * d) - brank x) x hx (by have := brank_lt x; omega)
  intro n
  induction n with
  | zero =>
    intro x hx h
    -- the last node of the base cycle is the first node of the left cells
    have hx' : bsucc x = .home := by
      cases x with
      | home =>
        have : 0 < M * d := Nat.mul_pos (by have := hc.hM; omega) (by have := hc.hd; omega)
        simp only [brank] at h; omega
      | bh => exact absurd rfl hx
      | cell s j o =>
        have := jd_lt j.isLt o.isLt
        cases s
        · simp only [brank] at h; omega
        · simp only [brank] at h
          have h0 : j.val * d + o.val = 0 := by omega
          have hj0 : j.val = 0 := by
            rcases Nat.eq_zero_or_pos j.val with h' | h'
            · exact h'
            · have : d ≤ j.val * d := Nat.le_mul_of_pos_left d h'; omega
          have ho0 : o.val = 0 := by omega
          simp [bsucc, hj0, ho0]
    obtain ⟨m, hm⟩ := hc.reach_bsucc x hx
    exact ⟨m, hm.trans hx'⟩
  | succ n ih =>
    intro x hx h
    have hb := brank_bsucc hc.hM hc.hd x hx (by omega)
    obtain ⟨m, hm⟩ := hc.reach_bsucc x hx
    obtain ⟨m', hm'⟩ := ih (bsucc x) (bsucc_ne_bh hc.hM hd1 x hx) (by omega)
    exact ⟨m + m', by rw [iter_add, hm, hm']⟩

lemma Cfg.Ok.orbit (x y : Nd M d) : ∃ m, (succ c)^[m] x = y := by
  have hreach_home : ∀ x : Nd M d, ∃ m, (succ c)^[m] x = .home := by
    intro x
    by_cases hx : x = .bh
    · subst hx
      obtain ⟨m, hm⟩ := hc.reach_home c.gv hc.gv_ne_bh
      exact ⟨1 + m, by rw [iter_add]; simp [hc.succ_bh, hm]⟩
    · exact hc.reach_home x hx
  have hfrom_home : ∀ y : Nd M d, ∃ m, (succ c)^[m] .home = y := by
    intro y
    by_cases hy : y = .bh
    · subst hy
      obtain ⟨m, hm⟩ := hc.home_reach c.gu hc.gu_ne_bh
      exact ⟨m + 1, by rw [iter_add, hm]; simp [succ]⟩
    · exact hc.home_reach y hy
  obtain ⟨m, hm⟩ := hreach_home x
  obtain ⟨m', hm'⟩ := hfrom_home y
  exact ⟨m + m', by rw [iter_add, hm, hm']⟩

lemma ring_twoConnected : TwoConnected (ring c hub hc) := by
  refine twoConnected_of_cycle _ (succ c) (fun x => (ring_adj hc hub _ _).mpr (Or.inl rfl))
    (fun x y h => (ring_adj hc hub _ _).mpr ((ring_adj hc hub _ _).mp h).symm) hc.orbit ?_
  rw [card_nd]
  have := hc.hM; have := hc.hd
  have : 1 ≤ M * d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

end Ring

end MobilityMatters.Papers.Dobrev2006TimeLower
