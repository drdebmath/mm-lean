module

public import MobilityMatters.Basic
public import MobilityMatters.Graphs.Dynamics

@[expose] public section

/-!
# Decontamination of hypercubes (variant `decontamination/hypercube`)

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), the paper's combinatorics and a contamination model of its own. Catalogue records `decontamination/hypercube/result/Flocchini2008Hypercubes` and `.../lower_bound/Flocchini2008Hypercubes`, rows `Claims.decontamination.obligation_Flocchini2008Hypercubes_hypercube_0` and `obligation_lb_Flocchini2008Hypercubes_hypercube_0`; both are STATED ONLY (`Survey/Decontamination/Proofs.lean`). Missing bridge: no strategy model and no pathwidth bound, and nothing relates `Hypercube d` to the generated model's instances.

Source paper: Flocchini, Huang and Luccio, 2008.  Survey lower bound: `Omega(n/sqrt(log n))` agents
for connected monotone strategies (pathwidth); Theorem 1 of the paper.

Paola Flocchini, Miao Jun Huang and Flaminia L. Luccio, *Decontamination of hypercubes
by mobile agents*, **Networks** 52(3):167–178, 2008 (a preliminary version appeared in
IPDPS 2005).  The PDF is `papers/Flocchini2008Hypercubes.pdf`.

This file formalises the paper's combinatorial model of the hypercube (§2: levels, the
most significant bit `m(x)`, the broadcast tree `T_d`, the types `T(k)`, small and big
neighbours), the combinatorial statements about it (Property 1, Lemma 1, Properties 2–4,
and the counting content of Lemma 3), and a model of contamination and
re-contamination (§1.1, §2) in which the "no re-contamination" half of Theorem 2 is
derived from the paper's Lemma 2.  The strategies themselves (Algorithm Clean in its four
versions) are **not** modelled: a run is any sequence of agent positions along edges,
with the paper's contamination rule; the agents' algorithm, asynchrony, face-to-face
communication, visibility and cloning are not.

## Status of the paper's statements

| paper statement (section) | Lean name | status |
|---|---|---|
| §2 hypercube, levels, `m(x)`, broadcast tree, type `T(k)` | `Hypercube`, `weight`, `msbPos`, `isChild`, `children`, `typeOf` | DEFINED |
| §2 small / big neighbours, `C_i` (§3.3.1) | `SmallNbr`, `BigNbr` (`C_i` is `msbPos x = i`) | DEFINED |
| §2 "a node of type `T(k)` has `k` children, of types `T(0..k-1)`" | `typeOf_eq`, `typeOf_child` | PROVED |
| §1.1/§2 contamination and re-contamination | `DState`, `occ`, `spread`, `DeconModel` | DEFINED (runs are arbitrary moves along edges; no algorithm) |
| Theorem 1 (§3.1, `Ω(n/√log n)` agents) | `Theorem1Statement` (a `Prop`, below) | STATED ONLY (the proof cites the pathwidth of the hypercube [7, 8] and node search = pathwidth + 1 [19], neither formalised) |
| Property 1.1 (`C(d,l)` nodes at level `l`) | `card_levelNodes` | PROVED |
| Property 1.2 (no leaf at level 0; `C(d-1,l-1)` leaves at level `l > 0`; `2^(d-1)` leaves) | `root_not_leaf`, `card_leaves`, `card_allLeaves` | PROVED (`d ≥ 1`) |
| Property 1.3 (one node of type `T(d)` at level 0; `C(d-k-1,l-1)` nodes of type `T(k)` at level `l > 0`) | `weight_eq_zero_iff`, `typeOf_root`, `card_level_type` (and `card_msbLevel`) | PROVED |
| Lemma 1 (`z ∈ N(y) \ N_T(y)` ⇒ `z ∈ N_T(x)` with `x̂ <_R ŷ`) | `lemma1` (order `LexLt`, via `lex_sort_insert`) | PROVED |
| Lemma 2 (in Algorithm Clean, a vacated node has all neighbours clean or guarded) | `VacatedSafe` (the conclusion, as a property of a run) | NOT STATED (Algorithm Clean not modelled) |
| Theorem 2, "all nodes are decontaminated" | — | NOT STATED (Algorithm Clean not modelled) |
| Theorem 2, "clean nodes cannot be re-contaminated" | `theorem2_no_recontamination` | PROVED (CONDITIONAL: `VacatedSafe`, i.e. the paper's Lemma 2; the paper's proof is "directly follows from Lemma 2") |
| Lemma 3 (`C(d,l+1) − C(d,l) + C(d-1,l-1)` extra agents) | `lemma3_count` | PARTIAL: the count `Σ_{x at level l} (k(x) − 1)⁺` of Step 2.1 is proved equal to it; the fetching itself is not modelled |
| Lemma 4, Theorem 3, Theorem 4 (agents and moves of Algorithm Clean) | — | NOT STATED |
| Property 2 (`|C_0| = 1`, `|C_i| = 2^(i-1)`) | `card_C0`, `card_C` | PROVED |
| Property 3 (small neighbours: one in `C_j`, `j < i`, the others in `C_i`; big neighbours in `C_k`, `k > i`) | `property3_small`, `property3_big` | PROVED |
| Property 4 (for `x ∈ C_i`, `i > 1`: a small neighbour `y ∈ C_i` with a small neighbour `z ∈ C_{i-1}`) | `property4_fails`, `property4_of_three_le` | FALSE at `i = 2` for the single node with `x̂ = ⟨1,2⟩` (`property4_fails`, `d ≥ 2`); PROVED for `i ≥ 3` (`property4_of_three_le`) |
| Theorems 5–12, Lemmas 5–6 (visibility, cloning, synchrony) | — | NOT STATED |

Genuinely proved statements of the paper: Property 1 (three parts), Lemma 1, Property 2,
Property 3, the §2 shape of the broadcast tree, and Property 4 for `i ≥ 3`.  One
conditional statement (Theorem 2, second half, on Lemma 2) and one partial (Lemma 3, the
count).  None of the paper's algorithmic results is formalised.

## Gaps and errors found in the paper

* **Property 4 is false for `i = 2`** (checked in the PDF page 173, both in the text
  layer and on the rendered page: "Let `x` be any node in `C_i` with `i > 1`"): for
  `x = (0…011)` (`m(x) = 2`) the small neighbours are `(0…010) ∈ C_2` and
  `(0…001) ∈ C_1`; the only candidate `y = (0…010)` has small neighbours `(0…011) ∈ C_2`
  and `(0…000) ∈ C_0`, none in `C_1`.  This is the only exception (the statement holds
  for `i ≥ 3`, and for `i = 2` at the other node `(0…010)`).  The paper takes the property
  from [13] and uses it in the proof of Theorem 7; whether the proof of Theorem 7 is
  affected is not examined here.

-/

namespace MobilityMatters.Variants.Decontamination.Hypercube

open Classical
open MobilityMatters.Graphs

variable {d : ℕ}

/-! ## The model of the paper (§2) -/

/-- The **nodes** of the `d`-dimensional hypercube `H_d`: the binary strings of length
`d` (§2: "In a `d`-dimensional hypercube `H_d` with `n = 2^d` nodes, each node
corresponds to a `d`-bit binary string"). -/
abbrev Node (d : ℕ) := Fin d → Bool

/-- The hypercube `H_d` of the paper (§2): two nodes are neighbours when their binary
strings differ in precisely one bit. -/
abbrev Hypercube (d : ℕ) : SimpleGraph (Node d) := hypercube d

/-- The **positions** of the `true` bits of a node. -/
def ones {d : ℕ} (x : Node d) : Finset (Fin d) := Finset.univ.filter (fun i => x i = true)

/-- The **weight** of a node: the number of its `true` bits. -/
def weight {d : ℕ} (x : Node d) : ℕ := (ones x).card

/-- The **level** of a node (§2): "level `i` consists of all the nodes whose binary
representation contains `i` ones". -/
def Level {d : ℕ} (x : Node d) (l : ℕ) : Prop := weight x = l

/-- The node whose `true` bits are exactly the positions of the finset `s`. -/
def nodeOf {d : ℕ} (s : Finset (Fin d)) : Node d := fun i => decide (i ∈ s)

/-- The `true` bits of `nodeOf s` are exactly the positions of `s`. -/
theorem ones_nodeOf {d : ℕ} (s : Finset (Fin d)) : ones (nodeOf s) = s := by
  ext i
  simp [ones, nodeOf]

/-- The weight of `nodeOf s` is the size of `s`. -/
theorem weight_nodeOf {d : ℕ} (s : Finset (Fin d)) : weight (nodeOf s) = s.card := by
  simp [weight, ones_nodeOf]

/-- The map from the nodes of level `l` to the `l`-element subsets of the `d` positions
(§2). -/
def levelTo {d : ℕ} (l : ℕ) (x : {x : Node d // weight x = l}) : {s : Finset (Fin d) // s.card = l} :=
  ⟨ones x.1, by simpa only [weight] using x.2⟩

/-- The map from the `l`-element subsets of the `d` positions to the nodes of level `l`
(§2). -/
def levelFrom {d : ℕ} (l : ℕ) (s : {s : Finset (Fin d) // s.card = l}) : {x : Node d // weight x = l} :=
  ⟨nodeOf s.1, by rw [weight_nodeOf]; exact s.2⟩

/-- The equivalence between the nodes of level `l` and the `l`-element subsets of the
`d` positions (§2). -/
def levelEquiv {d : ℕ} (l : ℕ) : {x : Node d // weight x = l} ≃ {s : Finset (Fin d) // s.card = l}
  where
  toFun := levelTo l
  invFun := levelFrom l
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases hi : x.1 i = true
    · have hmem : (i ∈ ones x.1) = true := by simp [ones, hi]
      simp [levelFrom, levelTo, nodeOf, hmem, hi]
    · have hmem : (i ∈ ones x.1) = false := by simp [ones, hi]
      simp [levelFrom, levelTo, nodeOf, hmem, hi]
  right_inv s := by
    apply Subtype.ext
    simp [levelTo, levelFrom, ones_nodeOf]

/-- **Property 1, part 1** (paper §3.2.1): "The number of nodes at level `l` is
`C(d, l)`". -/
theorem card_levelNodes {d : ℕ} (l : ℕ) :
    Fintype.card {x : Node d // weight x = l} = Nat.choose d l := by
  rw [Fintype.card_congr (levelEquiv l)]
  rw [Fintype.card_finset_len l]
  simp

/-! ### The most significant bit of a node -/

/-- The **position** (between `1` and `d`, the least significant bit being at the
position `1`) of the most significant `true` bit of a node; `0` when the node has no
`true` bit at all (the root `00…0`).

The paper writes `m(x)` for that position (§2: "Let `m(x)` denote the position of the
most significant bit of `x`"). -/
noncomputable def msbPos {d : ℕ} (x : Node d) : ℕ :=
  if h : (ones x).Nonempty then ((ones x).max' h).val + 1 else 0

/-- The position of the most significant `true` bit of a node is at most `d`. -/
theorem msbPos_le {d : ℕ} (x : Node d) : msbPos x ≤ d := by
  by_cases h : (ones x).Nonempty
  · simp only [msbPos, dite_eq_left h]
    have hmem : (ones x).max' h ∈ ones x := Finset.max'_mem _ _
    have hlt : ((ones x).max' h).val < d := by
      have h2 : (ones x).max' h ∈ (Finset.univ : Finset (Fin d)) := Finset.subset_univ _ hmem
      simpa using h2
    omega
  · simp [msbPos, h]

/-- **The characterisation of the most significant bit**: the position `p` (with
`1 ≤ p ≤ d`) is the position of the most significant `true` bit of `x` if and only if
the bit at the position `p` is `true` and every `true` bit of `x` is at a position at
most `p`. -/
theorem msbPos_eq_iff {d : ℕ} (x : Node d) {p : ℕ} (hp : 1 ≤ p) (hp' : p ≤ d) :
    msbPos x = p ↔
      (∃ i : Fin d, i.val + 1 = p ∧ i ∈ ones x) ∧ ∀ i ∈ ones x, i.val + 1 ≤ p := by
  constructor
  · intro h
    have hne : (ones x).Nonempty := by
      by_contra hcon
      have hz : msbPos x = 0 := by simp [msbPos, hcon]
      omega
    have hval : ((ones x).max' hne).val = p - 1 := by
      have hz : msbPos x = ((ones x).max' hne).val + 1 := by simp [msbPos, hne]
      omega
    have hmax : (ones x).max' hne = ⟨p - 1, by omega⟩ := by
      apply Fin.ext
      exact hval
    refine ⟨⟨⟨p - 1, by omega⟩, by omega, ?_⟩, ?_⟩
    · rw [← hmax]
      exact Finset.max'_mem _ _
    · intro i hi
      have h1 := Finset.le_max' (ones x) i hi
      rw [show (ones x).max' ⟨i, hi⟩ = (ones x).max' hne from rfl] at h1
      simp only [Fin.le_def] at h1
      omega
  · rintro ⟨⟨i, hi, himem⟩, hle⟩
    have hne : (ones x).Nonempty := ⟨i, himem⟩
    have hmax : (ones x).max' hne = i := by
      refine (Finset.max'_eq_iff (ones x) hne _).2 ⟨himem, ?_⟩
      intro b hb
      have h1 := hle b hb
      simp only [Fin.le_def] at h1 ⊢
      omega
    have hz : msbPos x = ((ones x).max' hne).val + 1 := by simp [msbPos, hne]
    have h1 : i.val + 1 = p := hi
    omega

/-- The `true` bits of a node are at positions at most its most significant bit. -/
theorem le_msbPos_of_mem {d : ℕ} (x : Node d) {i : Fin d} (hi : i ∈ ones x) :
    i.val + 1 ≤ msbPos x := by
  by_cases hne : (ones x).Nonempty
  · have hmax : ((ones x).max' hne).val + 1 = msbPos x := by
      simp [msbPos, hne]
    have h1 := Finset.le_max' (ones x) i hi
    rw [show (ones x).max' ⟨i, hi⟩ = (ones x).max' hne from rfl] at h1
    simp only [Fin.le_def] at h1
    omega
  · exfalso
    exact hne ⟨i, hi⟩

/-- The bit at a position above the most significant bit of `x` is `false`. -/
theorem not_mem_ones_of_lt {d : ℕ} (x : Node d) {i : Fin d} (h : msbPos x < i.val + 1) :
    i ∉ ones x := by
  intro hi
  have h1 := le_msbPos_of_mem x hi
  omega

/-- A bit is a `true` bit of `x` if and only if `x` says so. -/
theorem mem_ones_iff {d : ℕ} (x : Node d) (i : Fin d) : i ∈ ones x ↔ x i = true := by
  simp [ones]

/-! ### Flipping a bit -/

/-- The node obtained from `x` by flipping the bit at the index `i` (the index `i`
stands for the position `i + 1` of the paper). -/
def flipBit {d : ℕ} (x : Node d) (i : Fin d) : Node d :=
  fun j => if j = i then !x j else x j

/-- Flipping another bit leaves this one alone. -/
theorem flipBit_apply_ne {d : ℕ} (x : Node d) (i j : Fin d) (hne : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, hne]

/-- Flipping the bit at the index `i` complements it. -/
theorem flipBit_apply_eq {d : ℕ} (x : Node d) (i : Fin d) : flipBit x i i = !x i := by
  simp [flipBit]

/-- The `true` bits of `flipBit x i` are those of `x`, with the bit at the index `i`
flipped. -/
theorem mem_ones_flipBit {d : ℕ} (x : Node d) (i j : Fin d) :
    j ∈ ones (flipBit x i) ↔ (j = i ∧ x j = false) ∨ (j ≠ i ∧ x j = true) := by
  by_cases hji : j = i
  · subst hji
    simp [ones, flipBit]
  · simp [ones, flipBit, hji]

/-- **The `true` bits of a flipped node**: when the bit at the index `i` is `false`,
flipping it adds that bit and leaves the others alone. -/
theorem mem_ones_flipBit_of_false {d : ℕ} (x : Node d) (i : Fin d) (hfalse : x i = false)
    (j : Fin d) :
    j ∈ ones (flipBit x i) ↔ j = i ∨ j ∈ ones x := by
  rw [mem_ones_flipBit]
  by_cases hji : j = i
  · subst hji
    simp [hfalse, mem_ones_iff]
  · simp [hji, mem_ones_iff]

/-- **The `true` bits of a flipped node**: when the bit at the index `i` is `false`,
flipping it adds that bit. -/
theorem ones_flipBit_of_false {d : ℕ} (x : Node d) (i : Fin d) (hfalse : x i = false) :
    ones (flipBit x i) = insert i (ones x) := by
  ext j
  rw [mem_ones_flipBit_of_false x i hfalse j]
  simp [Finset.mem_insert, mem_ones_iff, hfalse]

/-- **The weight of a flipped node**: flipping a `false` bit adds a `true` bit. -/
theorem weight_flipBit_of_false {d : ℕ} (x : Node d) (i : Fin d) (hfalse : x i = false) :
    weight (flipBit x i) = weight x + 1 := by
  have hne : (i : Fin d) ∉ ones x := by simp [ones, hfalse]
  rw [weight, ones_flipBit_of_false x i hfalse, Finset.card_insert_of_notMem hne]
  simp [weight]

/-- **The most significant bit of a child**: flipping a bit above the most significant
bit of `x` makes that bit the most significant one. -/
theorem msbPos_flipBit {d : ℕ} (x : Node d) (i : Fin d) (habove : msbPos x < i.val + 1) :
    msbPos (flipBit x i) = i.val + 1 := by
  have hfalse : x i = false := by
    have h1 : (i : Fin d) ∉ ones x := not_mem_ones_of_lt x habove
    simpa [ones] using h1
  have hne : (i : Fin d) ∉ ones x := by simp [ones, hfalse]
  have hmem : (i : Fin d) ∈ ones (flipBit x i) := by
    rw [ones_flipBit_of_false x i hfalse]
    simp
  refine (msbPos_eq_iff (flipBit x i) (by omega) (by omega)).2 ⟨⟨i, rfl, hmem⟩, ?_⟩
  intro j hj
  rw [ones_flipBit_of_false x i hfalse] at hj
  simp only [Finset.mem_insert] at hj
  rcases hj with hj | hj
  · -- the flipped bit itself
    omega
  · have h1 := le_msbPos_of_mem x hj
    omega

/-! ### The broadcast tree `T_d` -/

/-- A node is a **child** of `x` in the broadcast tree `T_d` when it is at the next
level and differs from `x` in a position *above* the most significant bit of `x`
(§2: "there is an edge in the spanning tree between `x` and all the nodes in the next
level whose binary representation differs in a position higher than `m(x)`"). -/
def isChild {d : ℕ} (x y : Node d) : Prop :=
  ∃ i : Fin d, msbPos x ≤ i.val ∧ y = flipBit x i

/-- The **children** of a node in the broadcast tree. -/
noncomputable def children {d : ℕ} (x : Node d) : Finset (Node d) :=
  Finset.univ.filter (fun y => isChild x y)

/-- The **type** `T(k)` of a node (§2): a node is of type `T(k)` when it has `k`
children in the broadcast tree. -/
noncomputable def typeOf {d : ℕ} (x : Node d) : ℕ := (children x).card

/-- A node is a **leaf** of the broadcast tree when it has no child. -/
def isLeaf {d : ℕ} (x : Node d) : Prop := (children x) = ∅

/-- The equivalence between the indices below the position `m` and the first `m`
indices. -/
def belowEquiv {d : ℕ} (m : ℕ) (hm : m ≤ d) : {i : Fin d // i.val < m} ≃ Fin m where
  toFun i := ⟨i.1.val, by omega⟩
  invFun j := by
    refine ⟨⟨j.val, ?_⟩, ?_⟩
    · have hjlt : j.val < m := j.isLt
      omega
    · have hjlt : j.val < m := j.isLt
      omega
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    rfl
  right_inv j := by
    apply Fin.ext
    rfl

/-- **The number of indices at or above the position `m` is `d - m`**. -/
theorem card_above {d : ℕ} (m : ℕ) (hm : m ≤ d) :
    (Finset.univ.filter (fun i : Fin d => m ≤ i.val)).card = d - m := by
  have hbelow : (Finset.univ.filter (fun i : Fin d => i.val < m)).card = m := by
    have h1 : Fintype.card {i : Fin d // i.val < m} =
        (Finset.univ.filter (fun i : Fin d => i.val < m)).card :=
      Fintype.card_of_subtype _ (by simp)
    have h2 : Fintype.card {i : Fin d // i.val < m} = m := by
      rw [Fintype.card_congr (belowEquiv m hm)]
      simp
    exact h1.symm.trans h2
  have hunion : (Finset.univ.filter (fun i : Fin d => i.val < m)) ∪
      (Finset.univ.filter (fun i : Fin d => m ≤ i.val)) = (Finset.univ : Finset (Fin d)) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => Nat.lt_or_ge _ _⟩
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin d => i.val < m))
      (Finset.univ.filter (fun i : Fin d => m ≤ i.val)) :=
    Finset.disjoint_left.2 (fun i hi1 hi2 => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      omega)
  have hcard : (Finset.univ.filter (fun i : Fin d => i.val < m)).card +
      (Finset.univ.filter (fun i : Fin d => m ≤ i.val)).card = d := by
    have h1 : (Finset.univ.filter (fun i : Fin d => i.val < m)).card +
        (Finset.univ.filter (fun i : Fin d => m ≤ i.val)).card =
        ((Finset.univ.filter (fun i : Fin d => i.val < m)) ∪
          (Finset.univ.filter (fun i : Fin d => m ≤ i.val))).card :=
      (Finset.card_union_of_disjoint hdisj).symm
    rw [h1, hunion, Finset.card_univ]
    simp
  omega

/-- **The type of a node is `d - m(x)`**: a node whose most significant bit is at the
position `p` has exactly `d - p` children, one for each position above `p` (§2,
Property 1). -/
theorem typeOf_eq {d : ℕ} (x : Node d) : typeOf x = d - msbPos x := by
  have hm : msbPos x ≤ d := msbPos_le x
  have himage : children x =
      (Finset.univ.filter (fun i : Fin d => msbPos x ≤ i.val)).image (flipBit x) := by
    ext y
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨i, hi, hieq⟩
      exact ⟨i, hi, hieq.symm⟩
    · rintro ⟨i, hi, hieq⟩
      exact ⟨i, hi, hieq.symm⟩
  rw [typeOf, himage]
  have hinj : ∀ i ∈ (Finset.univ.filter (fun i : Fin d => msbPos x ≤ i.val)),
      ∀ j ∈ (Finset.univ.filter (fun i : Fin d => msbPos x ≤ i.val)),
      flipBit x i = flipBit x j → i = j := by
    intro i hi j hj hij
    by_cases h : i = j
    · exact h
    · exfalso
      have h1 : flipBit x i i = !x i := flipBit_apply_eq x i
      have h2 : flipBit x j i = x i := flipBit_apply_ne x j i h
      have h3 := congrFun hij i
      rw [h1, h2] at h3
      exact absurd h3 (by simp)
  have hcard : (Finset.image (flipBit x)
        (Finset.univ.filter (fun i : Fin d => msbPos x ≤ i.val))).card =
      (Finset.univ.filter (fun i : Fin d => msbPos x ≤ i.val)).card :=
    (Finset.card_image_iff).2 hinj
  rw [hcard]
  exact card_above (msbPos x) hm

/-- **A child is a neighbour of its parent**, and it is at the next level. -/
theorem isChild_adj {d : ℕ} {x y : Node d} (h : isChild x y) : (Hypercube d).Adj x y := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, ?_, ?_⟩
  · simp [flipBit]
  · intro j hj
    simp [flipBit, hj]

/-- **A child is at the next level**. -/
theorem isChild_level {d : ℕ} {x y : Node d} (h : isChild x y) :
    weight y = weight x + 1 := by
  obtain ⟨i, hi, rfl⟩ := h
  have hfalse : x i = false := by
    have h1 : (i : Fin d) ∉ ones x := not_mem_ones_of_lt x (by omega)
    simpa [ones] using h1
  exact weight_flipBit_of_false x i hfalse


/-! ### Property 1, parts 2 and 3: the leaves and the types of a level -/

/-- The **indices below** the index `m`. -/
def belowIdx {d : ℕ} (m : Fin d) : Finset (Fin d) := Finset.univ.filter (fun j : Fin d => j.val < m.val)

/-- **A node is determined by its `true` bits**. -/
theorem nodeOf_eq {d : ℕ} (s : Finset (Fin d)) (x : Node d)
    (h : ∀ j, j ∈ s ↔ x j = true) : nodeOf s = x := by
  funext j
  have h2 := h j
  by_cases hj : j ∈ s
  · have hx : x j = true := h2.mp hj
    simp [nodeOf, hj, hx]
  · have hx : x j = false := by
      have : ¬ (x j = true) := fun hcon => hj (h2.mpr hcon)
      simpa using this
    simp [nodeOf, hj, hx]

/-- **The indices below the index `m`** are the ones whose index is smaller. -/
theorem mem_belowIdx {d : ℕ} (m j : Fin d) : j ∈ belowIdx m ↔ j.val < m.val := by
  simp [belowIdx]

/-- The equivalence between the indices below the index `m` and the first `m.val`
indices. -/
def belowIdxEquiv {d : ℕ} (m : Fin d) : {i : Fin d // i.val < m.val} ≃ Fin m.val where
  toFun i := ⟨i.1.val, by omega⟩
  invFun j := by
    refine ⟨⟨j.val, ?_⟩, ?_⟩
    · have hjlt : j.val < m.val := j.isLt
      have hm : m.val < d := m.isLt
      omega
    · have hjlt : j.val < m.val := j.isLt
      omega
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    rfl
  right_inv j := by
    apply Fin.ext
    rfl

/-- **The number of indices below the index `m` is `m.val`**. -/
theorem card_belowIdx {d : ℕ} (m : Fin d) : (belowIdx m).card = m.val := by
  have h1 : Fintype.card {i : Fin d // i.val < m.val} = (belowIdx m).card :=
    Fintype.card_of_subtype _ (by simp [belowIdx])
  have h2 : Fintype.card {i : Fin d // i.val < m.val} = m.val := by
    rw [Fintype.card_congr (belowIdxEquiv m)]
    simp
  exact h1.symm.trans h2

/-- **The most significant bit is a `true` bit**. -/
theorem mem_ones_msb {d : ℕ} {x : Node d} {m : Fin d} (hmsb : msbPos x = m.val + 1) :
    m ∈ ones x := by
  obtain ⟨⟨i, hi, himem⟩, _⟩ := (msbPos_eq_iff x (by omega) (by omega)).mp hmsb
  have hieq : i = m := by
    apply Fin.ext
    omega
  simpa [hieq] using himem

/-- **The `true` bits of a node whose most significant bit is at the index `m`**: they
are the bit at `m` and some bits below it. -/
theorem ones_eq_insert_below {d : ℕ} (x : Node d) (m : Fin d) (hmsb : msbPos x = m.val + 1) :
    ones x = insert m ((ones x) ∩ belowIdx m) := by
  ext j
  constructor
  · intro hj
    by_cases hje : j = m
    · exact Finset.mem_insert.mpr (Or.inl hje)
    · have hjle := le_msbPos_of_mem x hj
      have hjlt : j.val < m.val := by
        have hmsb' : msbPos x = m.val + 1 := by
          simpa [Fin.val_mk] using (show msbPos x = (⟨m.val, by omega⟩ : Fin d).val + 1 from
            (by omega))
        omega
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
        ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩⟩))
  · intro hj
    simp only [Finset.mem_insert] at hj
    rcases hj with hj | hj
    · subst hj
      exact mem_ones_msb hmsb
    · exact (Finset.mem_inter.mp hj).1

/-- **The membership form of `ones_eq_insert_below`**. -/
theorem mem_ones_eq_insert_below {d : ℕ} (x : Node d) (m : Fin d)
    (hmsb : msbPos x = m.val + 1) (j : Fin d) :
    j ∈ ones x ↔ (j = m ∨ (j.val < m.val ∧ j ∈ ones x)) := by
  constructor
  · intro hj
    by_cases hje : j = m
    · exact Or.inl hje
    · have hjle := le_msbPos_of_mem x hj
      have hjlt : j.val < m.val := by
        omega
      exact Or.inr ⟨hjlt, hj⟩
  · rintro (rfl | ⟨hjlt, hj⟩)
    · exact mem_ones_msb hmsb
    · exact hj

/-- The map from the nodes of level `l` whose most significant bit is at the index `m` to
the `(l-1)`-element subsets of the indices below `m`. -/
def msbLevelTo {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (m : Fin d)
    (x : {x : Node d // weight x = l ∧ msbPos x = m.val + 1}) :
    {t : Finset (Fin d) // t.card = l - 1 ∧ t ⊆ belowIdx m} := by
  refine ⟨(ones x.1) ∩ belowIdx m, ?_⟩
  have hset := ones_eq_insert_below x.1 m x.2.2
  have hmem : (m : Fin d) ∉ (ones x.1) ∩ belowIdx m := by
    intro hm
    have h2 := Finset.mem_inter.mp hm
    have h3 := mem_belowIdx m m |>.mp h2.2
    exact absurd h3 (by omega)
  have hcard : ((ones x.1) ∩ belowIdx m).card = l - 1 := by
    have h1 : (insert m ((ones x.1) ∩ belowIdx m)).card =
        ((ones x.1) ∩ belowIdx m).card + 1 := Finset.card_insert_of_notMem hmem
    rw [← hset] at h1
    have h2 : (ones x.1).card = l := by simpa [weight] using x.2.1
    omega
  refine And.intro hcard ?_
  intro j hj
  exact (Finset.mem_inter.mp hj).2

/-- The map from the `(l-1)`-element subsets of the indices below `m` to the nodes of
level `l` whose most significant bit is at the index `m`. -/
def msbLevelFrom {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (m : Fin d)
    (t : {t : Finset (Fin d) // t.card = l - 1 ∧ t ⊆ belowIdx m}) :
    {x : Node d // weight x = l ∧ msbPos x = m.val + 1} := by
  refine ⟨nodeOf (insert m t.1), ?_⟩
  have hmnot : (m : Fin d) ∉ t.1 := by
    intro hm
    have h2 := t.2.2 hm
    have h3 := mem_belowIdx m m |>.mp h2
    exact absurd h3 (by omega)
  have hcard : (insert m t.1).card = l := by
    rw [Finset.card_insert_of_notMem hmnot]
    have h2 := t.2.1
    omega
  rw [weight_nodeOf, hcard]
  constructor
  · rfl
  · apply (msbPos_eq_iff _ (by omega) (by omega)).2
    refine ⟨⟨m, rfl, ?_⟩, ?_⟩
    · simp [ones_nodeOf]
    · intro j hj
      rw [ones_nodeOf] at hj
      simp only [Finset.mem_insert] at hj
      rcases hj with hj | hj
      · omega
      · have hjlt := t.2.2 hj
        have hjlt' := mem_belowIdx m j |>.mp hjlt
        omega

/-- The equivalence between the nodes of level `l` whose most significant bit is at the
index `m` and the `(l-1)`-element subsets of the indices below `m`. -/
def msbLevelEquiv {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (m : Fin d) :
    {x : Node d // weight x = l ∧ msbPos x = m.val + 1} ≃
      {t : Finset (Fin d) // t.card = l - 1 ∧ t ⊆ belowIdx m} where
  toFun := msbLevelTo l hl m
  invFun := msbLevelFrom l hl m
  left_inv x := by
    apply Subtype.ext
    refine nodeOf_eq _ _ ?_
    intro j
    constructor
    · intro hj
      have hj' : j = m ∨ (j ∈ ones x.1 ∧ j.val < m.val) := by
        rcases Finset.mem_insert.mp hj with hj | hj
        · exact Or.inl hj
        · have h1 := Finset.mem_inter.mp hj
          exact Or.inr ⟨h1.1, (mem_belowIdx m j).mp h1.2⟩
      rcases hj' with hj' | ⟨hj', hjlt⟩
      · have hmem' : j ∈ ones x.1 := by
          rw [hj']
          exact mem_ones_msb x.2.2
        exact (mem_ones_iff x.1 j).mp hmem'
      · exact (mem_ones_iff x.1 j).mp hj'
    · intro hj
      have hjmem : j ∈ ones x.1 := (mem_ones_iff x.1 j).mpr hj
      by_cases hje : j = m
      · exact Finset.mem_insert.mpr (Or.inl hje)
      · have hjle := le_msbPos_of_mem x.1 hjmem
        have hjlt : j.val < m.val := by
          omega
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr
          ⟨hjmem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjlt⟩⟩))
  right_inv t := by
    apply Subtype.ext
    ext j
    change j ∈ (ones (msbLevelFrom l hl m t).1) ∩ belowIdx m ↔ j ∈ t.1
    rw [msbLevelFrom, ones_nodeOf, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hjmem, hjbelow⟩
      rcases hjmem with hjmem | hjmem
      · exfalso
        rw [mem_belowIdx] at hjbelow
        omega
      · exact hjmem
    · intro hj
      refine ⟨Or.inr hj, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (mem_belowIdx m j).mp (t.2.2 hj)


/-- **Property 1, part 3** (paper §3.2.1): the number of nodes of level `l` whose most
significant bit is at the index `m` is `C(m, l-1)`.  In the paper's formulation: "at
level `l > 0` there are `C(d-k-1, l-1)` nodes of type `T(k)` with `0 ≤ k ≤ d-l`" (the
node of type `T(k)` is the one whose most significant bit is at the position `d-k`,
that is at the index `d-k-1`). -/
theorem card_msbLevel {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (m : Fin d) :
    Fintype.card {x : Node d // weight x = l ∧ msbPos x = m.val + 1} = Nat.choose m.val (l - 1) := by
  rw [Fintype.card_congr (msbLevelEquiv l hl m)]
  have h1 : Fintype.card {t : Finset (Fin d) // t.card = l - 1 ∧ t ⊆ belowIdx m} =
      ((belowIdx m).powersetCard (l - 1)).card := by
    refine Fintype.card_of_subtype _ ?_
    intro t
    rw [Finset.mem_powersetCard]
    exact and_comm
  rw [h1, Finset.card_powersetCard, card_belowIdx]

/-- **A node is a leaf of the broadcast tree exactly when its most significant bit is
at the last index**. -/
theorem isLeaf_iff {d : ℕ} (x : Node d) : isLeaf x ↔ msbPos x = d := by
  have h1 : isLeaf x ↔ typeOf x = 0 := by
    simp [typeOf, isLeaf]
  rw [h1, typeOf_eq]
  have h2 : msbPos x ≤ d := msbPos_le x
  omega


/-- **Property 1, part 2** (paper §3.2.1): "level `l > 0` has `C(d-1, l-1)` leaves"
(the leaves of the broadcast tree at the level `l`). -/
theorem card_leaves {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (hd : 0 < d) :
    Fintype.card {x : Node d // weight x = l ∧ isLeaf x} = Nat.choose (d - 1) (l - 1) := by
  have hiff : ∀ x : Node d, (weight x = l ∧ isLeaf x) ↔
      (weight x = l ∧ msbPos x = (⟨d - 1, by omega⟩ : Fin d).val + 1) := by
    intro x
    rw [isLeaf_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp only; omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by simp only at h2; omega⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), card_msbLevel l hl ⟨d - 1, by omega⟩]

/-! ### Basic facts on the root, on flipping a `true` bit, and on the most significant bit -/

/-- The root `00…0` of the broadcast tree. -/
def root (d : ℕ) : Node d := fun _ => false

/-- A node with no `true` bit at a position above `p` has its most significant bit at a
position at most `p`. -/
theorem msbPos_le_of {d : ℕ} {x : Node d} {p : ℕ} (h : ∀ i ∈ ones x, i.val + 1 ≤ p) :
    msbPos x ≤ p := by
  unfold msbPos
  split_ifs with hne
  · exact h _ (Finset.max'_mem _ _)
  · exact Nat.zero_le _

/-- **The nodes of level 0**: only the root. -/
theorem weight_eq_zero_iff {d : ℕ} (x : Node d) : weight x = 0 ↔ x = root d := by
  constructor
  · intro h
    have h0 : ones x = ∅ := Finset.card_eq_zero.mp h
    funext i
    have : i ∉ ones x := by rw [h0]; simp
    simpa [root, mem_ones_iff] using this
  · rintro rfl
    simp [weight, ones, root]

/-- The root has no `true` bit. -/
theorem msbPos_root {d : ℕ} : msbPos (root d) = 0 := by
  have h : ¬ (ones (root d)).Nonempty := by simp [ones, root]
  simp [msbPos, h]

/-- **Property 1, part 3, level 0** (paper §3.2.1): "at level 0 there is a unique node
of type `T(d)`": the root is the only node of level 0 (`weight_eq_zero_iff`), and it is
of type `T(d)`. -/
theorem typeOf_root {d : ℕ} : typeOf (root d) = d := by
  rw [typeOf_eq, msbPos_root]; rfl

/-- **Property 1, part 2, level 0** (paper §3.2.1): "level 0 has no leaves". -/
theorem root_not_leaf {d : ℕ} (hd : 0 < d) : ¬ isLeaf (root d) := by
  rw [isLeaf_iff, msbPos_root]; omega

/-- Flipping a bit twice gives the node back. -/
theorem flipBit_flipBit {d : ℕ} (x : Node d) (i : Fin d) : flipBit (flipBit x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flipBit]
  · simp [flipBit, h]

/-- **The `true` bits of a flipped node**: flipping a `true` bit removes it. -/
theorem ones_flipBit_of_true {d : ℕ} (x : Node d) (i : Fin d) (htrue : x i = true) :
    ones (flipBit x i) = (ones x).erase i := by
  ext j
  rw [mem_ones_flipBit, Finset.mem_erase, mem_ones_iff]
  by_cases hji : j = i
  · subst hji; simp [htrue]
  · simp [hji]

/-- **Neighbours are flips**: two nodes are adjacent in `H_d` exactly when one is
obtained from the other by flipping one bit. -/
theorem adj_iff_flipBit {d : ℕ} (x y : Node d) :
    (Hypercube d).Adj x y ↔ ∃ j, y = flipBit x j := by
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      cases hx : x j <;> cases hy : y j <;> simp_all [flipBit]
    · simp [flipBit, hj, h j hj]
  · rintro ⟨j, rfl⟩
    refine ⟨j, by simp [flipBit], fun i' hi' => by simp [flipBit, hi']⟩

/-- The index of the most significant bit of a node other than the root. -/
theorem exists_msb {d : ℕ} (x : Node d) (h : 0 < msbPos x) :
    ∃ m : Fin d, msbPos x = m.val + 1 := by
  by_cases hne : (ones x).Nonempty
  · exact ⟨(ones x).max' hne, by simp [msbPos, hne]⟩
  · simp [msbPos, hne] at h

/-- **Flipping the most significant bit** lowers the most significant bit. -/
theorem msbPos_flip_msb {d : ℕ} (x : Node d) (m : Fin d) (hm : msbPos x = m.val + 1) :
    msbPos (flipBit x m) ≤ m.val := by
  have hmt : x m = true := (mem_ones_iff x m).mp (mem_ones_msb hm)
  apply msbPos_le_of
  intro j hj
  rw [ones_flipBit_of_true x m hmt, Finset.mem_erase] at hj
  have h1 := le_msbPos_of_mem x hj.2
  have h2 : j.val ≠ m.val := fun h => hj.1 (Fin.ext h)
  omega

/-- **Flipping a bit below the most significant bit** keeps the most significant bit. -/
theorem msbPos_flip_below {d : ℕ} (x : Node d) (m j : Fin d) (hm : msbPos x = m.val + 1)
    (hj : j.val < m.val) : msbPos (flipBit x j) = msbPos x := by
  rw [hm]
  have hjm : m ≠ j := fun h => by rw [h] at hj; omega
  refine (msbPos_eq_iff _ (by omega) (by omega)).2 ⟨⟨m, rfl, ?_⟩, ?_⟩
  · rw [mem_ones_iff, flipBit_apply_ne x j m hjm]
    exact (mem_ones_iff x m).mp (mem_ones_msb hm)
  · intro i hi
    rcases (mem_ones_flipBit x j i).mp hi with ⟨rfl, _⟩ | ⟨_, hit⟩
    · omega
    · have := le_msbPos_of_mem x ((mem_ones_iff x i).mpr hit)
      omega

/-- **The children of a node of type `T(k)` are of types `T(0), …, T(k-1)`** (§2): the
child through the index `i` is of type `T(d - (i+1))`. -/
theorem typeOf_child {d : ℕ} (x : Node d) (i : Fin d) (hi : msbPos x ≤ i.val) :
    typeOf (flipBit x i) = d - (i.val + 1) := by
  rw [typeOf_eq, msbPos_flipBit x i (by omega)]

/-! ### Property 2: the sets `C_i` -/

/-- The map from the nodes whose most significant bit is at the index `m` to the subsets
of the indices below `m`. -/
def msbTo {d : ℕ} (m : Fin d) (x : {x : Node d // msbPos x = m.val + 1}) :
    {t : Finset (Fin d) // t ⊆ belowIdx m} :=
  ⟨(ones x.1) ∩ belowIdx m, fun _ hj => (Finset.mem_inter.mp hj).2⟩

/-- The inverse map: add the bit at the index `m`. -/
def msbFrom {d : ℕ} (m : Fin d) (t : {t : Finset (Fin d) // t ⊆ belowIdx m}) :
    {x : Node d // msbPos x = m.val + 1} := by
  refine ⟨nodeOf (insert m t.1), ?_⟩
  apply (msbPos_eq_iff _ (by omega) (by omega)).2
  refine ⟨⟨m, rfl, ?_⟩, ?_⟩
  · simp [ones_nodeOf]
  · intro j hj
    rw [ones_nodeOf, Finset.mem_insert] at hj
    rcases hj with hj | hj
    · rw [hj]
    · have := (mem_belowIdx m j).mp (t.2 hj)
      omega

/-- The nodes whose most significant bit is at the index `m` correspond to the subsets of
the indices below `m`. -/
def msbEquiv {d : ℕ} (m : Fin d) :
    {x : Node d // msbPos x = m.val + 1} ≃ {t : Finset (Fin d) // t ⊆ belowIdx m} where
  toFun := msbTo m
  invFun := msbFrom m
  left_inv x := by
    apply Subtype.ext
    refine nodeOf_eq _ _ ?_
    intro j
    change j ∈ insert m ((ones x.1) ∩ belowIdx m) ↔ x.1 j = true
    rw [← mem_ones_iff, Finset.mem_insert, Finset.mem_inter, mem_belowIdx]
    constructor
    · rintro (rfl | ⟨h, _⟩)
      · exact mem_ones_msb x.2
      · exact h
    · intro hj
      by_cases hje : j = m
      · exact Or.inl hje
      · have h1 := le_msbPos_of_mem x.1 hj
        have h2 : j.val ≠ m.val := fun h => hje (Fin.ext h)
        have h3 := x.2
        exact Or.inr ⟨hj, by omega⟩
  right_inv t := by
    apply Subtype.ext
    ext j
    change j ∈ (ones (nodeOf (insert m t.1))) ∩ belowIdx m ↔ j ∈ t.1
    rw [ones_nodeOf, Finset.mem_inter, Finset.mem_insert, mem_belowIdx]
    constructor
    · rintro ⟨rfl | h, hb⟩
      · omega
      · exact h
    · intro h
      exact ⟨Or.inr h, (mem_belowIdx m j).mp (t.2 h)⟩

/-- **Property 2, first half** (paper §3.3.1): "`C_0` contains exactly one node". -/
theorem card_C0 {d : ℕ} : Fintype.card {x : Node d // msbPos x = 0} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨root d, msbPos_root⟩, ?_⟩
  rintro ⟨x, hx⟩
  apply Subtype.ext
  funext i
  change x i = false
  by_contra h
  have := le_msbPos_of_mem x ((mem_ones_iff x i).mpr (by simpa using h))
  omega

/-- **Property 2, second half** (paper §3.3.1): "`C_i`, for `0 < i ≤ d`, contains
`2^(i-1)` nodes" (here `i = m + 1` for the index `m`). -/
theorem card_C {d : ℕ} (m : Fin d) :
    Fintype.card {x : Node d // msbPos x = m.val + 1} = 2 ^ m.val := by
  rw [Fintype.card_congr (msbEquiv m)]
  have h1 : Fintype.card {t : Finset (Fin d) // t ⊆ belowIdx m} = (belowIdx m).powerset.card :=
    Fintype.card_of_subtype _ (fun t => Finset.mem_powerset)
  rw [h1, Finset.card_powerset, card_belowIdx]

/-- **Property 1, part 2, the total** (paper §3.2.1): "the total number of leaves is
`2^(d-1)`". -/
theorem card_allLeaves {d : ℕ} (hd : 0 < d) :
    Fintype.card {x : Node d // isLeaf x} = 2 ^ (d - 1) := by
  have hiff : ∀ x : Node d, isLeaf x ↔ msbPos x = (⟨d - 1, by omega⟩ : Fin d).val + 1 := by
    intro x
    rw [isLeaf_iff]
    simp only
    omega
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), card_C]

/-- **Property 1, part 3** (paper §3.2.1), in the paper's words: "at level `l > 0` there
are `C(d-k-1, l-1)` nodes of type `T(k)`" (for `k < d`; the count is `0` when
`k > d - l`). -/
theorem card_level_type {d : ℕ} (l k : ℕ) (hl : 1 ≤ l) (hk : k < d) :
    Fintype.card {x : Node d // weight x = l ∧ typeOf x = k} = Nat.choose (d - k - 1) (l - 1) := by
  have hiff : ∀ x : Node d, (weight x = l ∧ typeOf x = k) ↔
      (weight x = l ∧ msbPos x = (⟨d - k - 1, by omega⟩ : Fin d).val + 1) := by
    intro x
    rw [typeOf_eq]
    have := msbPos_le x
    simp only
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), card_msbLevel l hl]

/-! ### Property 3 and Property 4: small and big neighbours -/

/-- `y` is a **small neighbour** of `x` (§2): the label `λ_x(x, y)` of the edge, the
position of the differing bit, is at most `m(x)`. -/
def SmallNbr {d : ℕ} (x y : Node d) : Prop := ∃ j : Fin d, j.val + 1 ≤ msbPos x ∧ y = flipBit x j

/-- `y` is a **big neighbour** of `x` (§2): the label of the edge is above `m(x)`. -/
def BigNbr {d : ℕ} (x y : Node d) : Prop := ∃ j : Fin d, msbPos x < j.val + 1 ∧ y = flipBit x j

/-- Every neighbour is small or big. -/
theorem adj_small_or_big {d : ℕ} {x y : Node d} (h : (Hypercube d).Adj x y) :
    SmallNbr x y ∨ BigNbr x y := by
  obtain ⟨j, rfl⟩ := (adj_iff_flipBit x y).mp h
  by_cases hj : j.val + 1 ≤ msbPos x
  · exact Or.inl ⟨j, hj, rfl⟩
  · exact Or.inr ⟨j, by omega, rfl⟩

/-- **Property 3, small neighbours** (paper §3.3.1): for `x ∈ C_i` with `i > 0`, one
small neighbour of `x` is in some `C_j` with `j < i`, and every other small neighbour is
in `C_i`. -/
theorem property3_small {d : ℕ} (x : Node d) (hx : 0 < msbPos x) :
    ∃ y, SmallNbr x y ∧ msbPos y < msbPos x ∧
      ∀ y', SmallNbr x y' → y' ≠ y → msbPos y' = msbPos x := by
  obtain ⟨m, hm⟩ := exists_msb x hx
  refine ⟨flipBit x m, ⟨m, by omega, rfl⟩, by have := msbPos_flip_msb x m hm; omega, ?_⟩
  rintro y' ⟨j, hj, rfl⟩ hne
  have hjm : j ≠ m := fun h => hne (by rw [h])
  have hjm' : j.val ≠ m.val := fun h => hjm (Fin.ext h)
  exact msbPos_flip_below x m j hm (by omega)

/-- **Property 3, big neighbours** (paper §3.3.1): the big neighbours of `x ∈ C_i` are
in some `C_k` with `k > i`. -/
theorem property3_big {d : ℕ} (x y : Node d) (h : BigNbr x y) : msbPos x < msbPos y := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [msbPos_flipBit x j hj]
  exact hj

/-- **Property 4, for `i ≥ 3`** (paper §3.3.1): for `x ∈ C_i` with `i ≥ 3` there is a
small neighbour `y ∈ C_i` of `x` and a small neighbour `z ∈ C_{i-1}` of `y`. -/
theorem property4_of_three_le {d : ℕ} (x : Node d) (hx : 3 ≤ msbPos x) :
    ∃ y z, SmallNbr x y ∧ msbPos y = msbPos x ∧ SmallNbr y z ∧ msbPos z = msbPos x - 1 := by
  obtain ⟨m, hm⟩ := exists_msb x (by omega)
  have hmd : m.val < d := m.isLt
  let p : Fin d := ⟨m.val - 1, by omega⟩
  let q : Fin d := ⟨0, by omega⟩
  -- flip `p` when it is `false`, and the lowest bit otherwise: either way `y p = true`
  let j : Fin d := if x p = false then p else q
  have hjm : j.val < m.val := by
    by_cases h : x p = false <;> simp only [j, h, p, q] <;> simp <;> omega
  have hyp : flipBit x j p = true := by
    by_cases h : x p = false
    · have hj : j = p := by simp [j, h]
      rw [hj, flipBit_apply_eq, h]; rfl
    · have hpq : p ≠ q := fun h' => by
        have := congrArg Fin.val h'; simp [p, q] at this; omega
      have hj : j = q := by simp [j, h]
      rw [hj, flipBit_apply_ne x q p hpq]
      simpa using h
  set y := flipBit x j with hy
  have hmy : msbPos y = m.val + 1 := by rw [msbPos_flip_below x m j hm hjm, hm]
  refine ⟨y, flipBit y m, ⟨j, by omega, rfl⟩, by rw [hmy, hm], ⟨m, by omega, rfl⟩, ?_⟩
  have hmt : y m = true := (mem_ones_iff y m).mp (mem_ones_msb hmy)
  rw [hm]
  refine (msbPos_eq_iff _ (by omega) (by omega)).2 ⟨⟨p, by simp [p]; omega, ?_⟩, ?_⟩
  · rw [ones_flipBit_of_true y m hmt, Finset.mem_erase, mem_ones_iff]
    refine ⟨fun h => ?_, hyp⟩
    have := congrArg Fin.val h; simp [p] at this; omega
  · intro i hi
    rw [ones_flipBit_of_true y m hmt, Finset.mem_erase] at hi
    have h1 := le_msbPos_of_mem y hi.2
    have h2 : i.val ≠ m.val := fun h => hi.1 (Fin.ext h)
    omega

/-- **Property 4 fails for `i = 2`** (paper §3.3.1, "`i > 1`"): the node `x = (0…011)`,
whose `true` bits are at the indices `0` and `1`, is in `C_2`, but no small neighbour
`y ∈ C_2` of `x` has a small neighbour in `C_1`. -/
theorem property4_fails {d : ℕ} (hd : 2 ≤ d) :
    let i0 : Fin d := ⟨0, by omega⟩
    let i1 : Fin d := ⟨1, by omega⟩
    let x := nodeOf {i0, i1}
    msbPos x = 2 ∧
      ¬ ∃ y z, SmallNbr x y ∧ msbPos y = 2 ∧ SmallNbr y z ∧ msbPos z = 1 := by
  intro i0 i1 x
  have h01 : i0 ≠ i1 := fun h => by simpa [i0, i1] using congrArg Fin.val h
  have hones : ones x = {i0, i1} := ones_nodeOf _
  have hmx : msbPos x = i1.val + 1 := by
    refine (msbPos_eq_iff _ (by simp [i1]) (by simp [i1]; omega)).2 ⟨⟨i1, rfl, by simp [hones]⟩, ?_⟩
    intro j hj
    rw [hones] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [i0, i1]
  refine ⟨by rw [hmx], ?_⟩
  rintro ⟨y, z, ⟨j, hj, rfl⟩, hy, ⟨j', hj', rfl⟩, hz⟩
  rw [hmx] at hj
  -- `j` is `i0` or `i1`
  have hj01 : j = i0 ∨ j = i1 := by
    rcases Nat.lt_or_ge j.val 1 with h | h
    · exact Or.inl (Fin.ext (by simp [i0]; omega))
    · exact Or.inr (Fin.ext (by simp [i1] at hj ⊢; omega))
  rcases hj01 with rfl | rfl
  · -- `y = (0…010)`, in `C_2`
    have hx0 : x i0 = true := (mem_ones_iff x i0).mp (by simp [hones])
    have hyones : ones (flipBit x i0) = {i1} := by
      rw [ones_flipBit_of_true x i0 hx0, hones, Finset.erase_insert (by simpa using h01)]
    rw [hy] at hj'
    have hj'01 : j' = i0 ∨ j' = i1 := by
      rcases Nat.lt_or_ge j'.val 1 with h | h
      · exact Or.inl (Fin.ext (by simp [i0]; omega))
      · exact Or.inr (Fin.ext (by simp [i1]; omega))
    rcases hj'01 with rfl | rfl
    · -- `z = (0…011)`, in `C_2`
      have hmy : msbPos (flipBit x i0) = i1.val + 1 := by rw [hy]
      have := msbPos_flip_below (flipBit x i0) i1 i0 hmy (by simp [i0, i1])
      rw [this, hy] at hz
      omega
    · -- `z = (0…000)`, in `C_0`
      have hy1 : flipBit x i0 i1 = true :=
        (mem_ones_iff _ i1).mp (by rw [hyones]; simp)
      have hzones : ones (flipBit (flipBit x i0) i1) = ∅ := by
        rw [ones_flipBit_of_true _ i1 hy1, hyones]; simp
      have : msbPos (flipBit (flipBit x i0) i1) = 0 := by
        have hne : ¬ (ones (flipBit (flipBit x i0) i1)).Nonempty := by
          rw [hzones]; simp
        simp [msbPos, hne]
      omega
  · -- `y = (0…001)`, in `C_1`
    have := msbPos_flip_msb x i1 hmx
    rw [hy] at this
    simp [i1] at this

/-! ### Lemma 1: the lexicographic order of the broadcast tree -/

/-- The paper's **alternative label** `x̂` of a node (§3.2.1): the increasing list of the
positions of its `true` bits (here as indices `0..d-1`, which have the same order as the
paper's positions `1..d`). -/
noncomputable def hat {d : ℕ} (x : Node d) : List (Fin d) := (ones x).sort (· ≤ ·)

/-- The paper's **lexicographic order** `x̂ <_R ŷ` (§3.2.1). -/
def LexLt {d : ℕ} (x y : Node d) : Prop := List.Lex (· < ·) (hat x) (hat y)

/-- The increasing list of a nonempty set starts with its minimum. -/
theorem sort_eq_min'_cons {d : ℕ} (T : Finset (Fin d)) (h : T.Nonempty) :
    T.sort (· ≤ ·) = T.min' h :: (T.erase (T.min' h)).sort (· ≤ ·) := by
  conv_lhs => rw [← Finset.insert_erase (T.min'_mem h)]
  exact Finset.sort_insert (· ≤ ·) (fun b hb => T.min'_le b (Finset.mem_of_mem_erase hb))
    (Finset.notMem_erase _ _)

/-- **Exchanging one element for a larger one increases the lexicographic order**: for
`a < b` outside `S`, the increasing list of `S ∪ {a}` is lexicographically smaller than
that of `S ∪ {b}`. -/
theorem lex_sort_insert {d : ℕ} (n : ℕ) : ∀ (S : Finset (Fin d)), S.card = n →
    ∀ a b : Fin d, a < b → a ∉ S → b ∉ S →
      List.Lex (· < ·) ((insert a S).sort (· ≤ ·)) ((insert b S).sort (· ≤ ·)) := by
  induction n with
  | zero =>
    intro S hS a b hab _ _
    rw [Finset.card_eq_zero.mp hS]
    simp only [insert_empty_eq, Finset.sort_singleton]
    exact List.Lex.rel hab
  | succ n ih =>
    intro S hS a b hab ha hb
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨s, hsS, hsmin⟩ : ∃ s ∈ S, ∀ y ∈ S, s ≤ y :=
      ⟨S.min' hne, S.min'_mem hne, fun y hy => S.min'_le y hy⟩
    have hsa : s ≠ a := fun h => ha (h ▸ hsS)
    rcases lt_or_gt_of_ne hsa with hlt | hgt
    · -- `s < a < b`: both lists start with `s`
      have hR : (S.erase s).card = n := by rw [Finset.card_erase_of_mem hsS]; omega
      have key : ∀ c, s < c → c ∉ S →
          (insert c S).sort (· ≤ ·) = s :: (insert c (S.erase s)).sort (· ≤ ·) := by
        intro c hc hcS
        have : insert c S = insert s (insert c (S.erase s)) := by
          rw [Finset.insert_comm, Finset.insert_erase hsS]
        rw [this]
        apply Finset.sort_insert
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact hc.le
          · exact hsmin y (Finset.mem_of_mem_erase hy)
        · intro hm
          rcases Finset.mem_insert.mp hm with h | h
          · exact (ne_of_lt hc) h
          · exact Finset.notMem_erase s S h
      rw [key a hlt ha, key b (hlt.trans hab) hb]
      exact List.Lex.cons (ih _ hR a b hab (fun h => ha (Finset.mem_of_mem_erase h))
        (fun h => hb (Finset.mem_of_mem_erase h)))
    · -- `a < s`: the first list starts with `a`, the second with something larger
      have hA : (insert a S).sort (· ≤ ·) = a :: S.sort (· ≤ ·) :=
        Finset.sort_insert (· ≤ ·) (fun y hy => (hgt.trans_le (hsmin y hy)).le) ha
      have hBne : (insert b S).Nonempty := Finset.insert_nonempty b S
      rw [hA, sort_eq_min'_cons _ hBne]
      apply List.Lex.rel
      rcases Finset.mem_insert.mp ((insert b S).min'_mem hBne) with h | h
      · rw [h]; exact hab
      · exact hgt.trans_le (hsmin _ h)

/-- `z ∈ N(y)` (§3.2.3): `z` is a neighbour of `y` at the next level. -/
def NUp {d : ℕ} (y z : Node d) : Prop := (Hypercube d).Adj y z ∧ weight z = weight y + 1

/-- **Lemma 1** (paper §3.2.3): "If `z ∈ N(y) \ N_T(y)` then `z ∈ N_T(x)` for some `x`
such that `x̂ <_R ŷ`." -/
theorem lemma1 {d : ℕ} (y z : Node d) (hz : NUp y z) (hnot : ¬ isChild y z) :
    ∃ x, isChild x z ∧ LexLt x y := by
  obtain ⟨hadj, hw⟩ := hz
  obtain ⟨i, rfl⟩ := (adj_iff_flipBit y z).mp hadj
  have hyi : y i = false := by
    cases h : y i
    · rfl
    · exfalso
      have h1 : weight (flipBit y i) + 1 = weight y := by
        rw [weight, ones_flipBit_of_true y i h, weight,
          Finset.card_erase_add_one ((mem_ones_iff y i).mpr h)]
      omega
  have hbelow : i.val < msbPos y := by
    by_contra h
    exact hnot ⟨i, by omega, rfl⟩
  obtain ⟨m, hm⟩ := exists_msb y (by omega)
  have hym : y m = true := (mem_ones_iff y m).mp (mem_ones_msb hm)
  have him : i ≠ m := fun h => by rw [h, hym] at hyi; exact Bool.noConfusion hyi
  have him' : i.val < m.val := by
    have : i.val ≠ m.val := fun h => him (Fin.ext h)
    omega
  have hzm : flipBit y i m = true := by rw [flipBit_apply_ne y i m him.symm]; exact hym
  set S := (ones y).erase m with hS
  have hmS : m ∉ S := Finset.notMem_erase m _
  have hiS : i ∉ S := fun h => by
    have := (mem_ones_iff y i).mp (Finset.mem_of_mem_erase h); rw [hyi] at this; simp at this
  have hy : ones y = insert m S := (Finset.insert_erase (mem_ones_msb hm)).symm
  have hx : ones (flipBit (flipBit y i) m) = insert i S := by
    rw [ones_flipBit_of_true _ m hzm, ones_flipBit_of_false y i hyi, hy,
      Finset.erase_insert_of_ne him, Finset.erase_insert hmS]
  refine ⟨flipBit (flipBit y i) m, ⟨m, ?_, (flipBit_flipBit _ m).symm⟩, ?_⟩
  · apply msbPos_le_of
    intro j hj
    rw [hx, Finset.mem_insert] at hj
    rcases hj with rfl | hj
    · omega
    · have h1 := le_msbPos_of_mem y (Finset.mem_of_mem_erase hj)
      have h2 : j.val ≠ m.val := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
      omega
  · unfold LexLt hat
    rw [hx, hy]
    exact lex_sort_insert S.card S rfl i m (Fin.lt_def.mpr him') hiS hmS

/-! ### The counting content of Lemma 3 -/

/-- The nodes of level `l`. -/
noncomputable def levelSet {d : ℕ} (l : ℕ) : Finset (Node d) :=
  Finset.univ.filter (fun x => weight x = l)

/-- The parent of a child is determined: it is the child with its most significant bit
flipped. -/
theorem isChild_unique {d : ℕ} {x x' y : Node d} (h : isChild x y) (h' : isChild x' y) :
    x = x' := by
  obtain ⟨i, hi, rfl⟩ := h
  obtain ⟨i', hi', hy⟩ := h'
  have h1 := msbPos_flipBit x i (by omega)
  have h2 := msbPos_flipBit x' i' (by omega)
  rw [hy] at h1
  have hii : i = i' := Fin.ext (by omega)
  subst hii
  rw [← flipBit_flipBit x i, hy, flipBit_flipBit]

/-- Every node of level `l + 1` has a parent at level `l`. -/
theorem exists_parent {d : ℕ} (y : Node d) (hy : 0 < weight y) :
    ∃ x, weight x + 1 = weight y ∧ isChild x y := by
  have hne : (ones y).Nonempty := Finset.card_pos.mp hy
  obtain ⟨m, hm⟩ := exists_msb y (by simp [msbPos, hne])
  have hym : y m = true := (mem_ones_iff y m).mp (mem_ones_msb hm)
  refine ⟨flipBit y m, ?_, m, ?_, (flipBit_flipBit y m).symm⟩
  · rw [weight, ones_flipBit_of_true y m hym, weight,
      Finset.card_erase_add_one (mem_ones_msb hm)]
  · have := msbPos_flip_msb y m hm; omega

/-- The level `l + 1` is the disjoint union of the sets of children of the nodes of level
`l`. -/
theorem levelSet_succ {d : ℕ} (l : ℕ) :
    (levelSet (l + 1) : Finset (Node d)) = (levelSet l).biUnion children := by
  ext y
  simp only [levelSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    children]
  constructor
  · intro hy
    obtain ⟨x, hx, hc⟩ := exists_parent y (by omega)
    exact ⟨x, by omega, hc⟩
  · rintro ⟨x, rfl, hc⟩
    exact isChild_level hc

/-- **The children of level `l` are the nodes of level `l + 1`**:
`Σ_{x at level l} k(x) = C(d, l+1)`. -/
theorem sum_typeOf_level {d : ℕ} (l : ℕ) :
    ∑ x ∈ (levelSet l : Finset (Node d)), typeOf x = Nat.choose d (l + 1) := by
  have hcard : ∀ l', (levelSet l' : Finset (Node d)).card = Nat.choose d l' := by
    intro l'
    rw [levelSet, ← Fintype.card_subtype]
    exact card_levelNodes l'
  rw [← hcard (l + 1), levelSet_succ, Finset.card_biUnion]
  · rfl
  · intro x _ x' _ hxx'
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy'
    exact hxx' (isChild_unique hy hy')

/-- **Lemma 3, the count** (paper §3.2.3): Step 2.1 of Algorithm Clean sends `k - 1`
extra agents to every node of type `T(k)` with `k > 1` of level `l` (none to the nodes of
type `T(1)` and `T(0)`, which is what the truncated subtraction `k - 1` gives).  The
total is `C(d, l+1) − C(d, l) + C(d-1, l-1)` for `l ≥ 1`, stated here without
subtraction:

`Σ_{x at level l} (k(x) − 1) + C(d, l) = C(d, l+1) + C(d-1, l-1)`.

The paper's proof goes through Property 1, part 3 and a binomial identity; this proof
counts the children of the level instead.  Only the count is formalised: Algorithm
Clean, and that it fetches exactly these agents, are not. -/
theorem lemma3_count {d : ℕ} (l : ℕ) (hl : 1 ≤ l) (hd : 0 < d) :
    ∑ x ∈ (levelSet l : Finset (Node d)), (typeOf x - 1) + Nat.choose d l =
      Nat.choose d (l + 1) + Nat.choose (d - 1) (l - 1) := by
  have hcard : (levelSet l : Finset (Node d)).card = Nat.choose d l := by
    rw [levelSet, ← Fintype.card_subtype]
    exact card_levelNodes l
  have hleaves : ((levelSet l : Finset (Node d)).filter (fun x => typeOf x = 0)).card =
      Nat.choose (d - 1) (l - 1) := by
    rw [← card_leaves l hl hd, Fintype.card_subtype, levelSet, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp [isLeaf, typeOf, Finset.card_eq_zero]
  rw [← hcard, ← sum_typeOf_level, ← hleaves, Finset.card_eq_sum_ones, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with h <;> omega

/-! ### Contamination and re-contamination (§1.1, §2) -/

/-- The **state** of a decontamination after a step: the node of every agent and the
**contaminated** nodes.  The clean nodes are the others. -/
structure DState (V : Type*) (k : ℕ) where
  /-- the node of every agent -/
  pos : Fin k → V
  /-- the contaminated nodes -/
  contam : Set V

/-- The **guarded** nodes: the nodes the agents stand on. -/
def occ {V : Type*} {k : ℕ} (s : DState V k) : Set V := {v | ∃ a, s.pos a = v}

/-- **Re-contamination** (§1.1: "a decontaminated node that is not occupied by an agent
is re-contaminated if it has a contaminated neighbor"): after the agents take the
positions guarding `O`, the contaminated nodes are the unguarded nodes joined, through
unguarded nodes, to a node that was contaminated and is not guarded now.  (An agent
arriving at a node decontaminates it, since a guarded node is never in this set.) -/
def spread {V : Type*} (G : SimpleGraph V) (O C : Set V) : Set V :=
  {v | ∃ u ∈ C, u ∉ O ∧ Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∉ O ∧ b ∉ O) u v}

/-- A **run** of a decontamination: one state per step. -/
abbrev DRun (V : Type*) (k : ℕ) := ℕ → DState V k

/-- **The model of a decontamination** on the graph `G` (§1.1, §2): all the agents start
at the homebase `h`, every other node is contaminated, the agents move along the edges,
and after every step the contamination spreads to the unguarded nodes as `spread` says.
A step may move several agents; a move from `x` to `y` guards `y` in the same step in
which it leaves `x`, as in the paper's Lemma 2 ("when agents leave unguarded a node `x`,
all the neighbours of `x` are either clean or guarded"). -/
structure DeconModel {V : Type*} {k : ℕ} (G : SimpleGraph V) (h : V) (c : DRun V k) : Prop where
  /-- the agents start at the homebase -/
  start_pos : ∀ a, (c 0).pos a = h
  /-- every node is contaminated at the start, except the homebase, which the agents
  guard -/
  start_contam : (c 0).contam = (occ (c 0))ᶜ
  /-- the agents move along the edges of the graph -/
  move : ∀ t a, (c (t + 1)).pos a = (c t).pos a ∨ G.Adj ((c t).pos a) ((c (t + 1)).pos a)
  /-- the contamination spreads to the unguarded nodes -/
  step : ∀ t, (c (t + 1)).contam = spread G (occ (c (t + 1))) (c t).contam

/-- **The conclusion of the paper's Lemma 2, as a property of a run**: when the agents
leave a node unguarded, each of its neighbours was clean, or is guarded after the step. -/
def VacatedSafe {V : Type*} {k : ℕ} (G : SimpleGraph V) (c : DRun V k) : Prop :=
  ∀ t v, v ∈ occ (c t) → v ∉ occ (c (t + 1)) →
    ∀ w, G.Adj v w → w ∈ occ (c (t + 1)) ∨ w ∉ (c t).contam

/-- **The contaminated nodes are unguarded**, and **closed under unguarded neighbours**:
the invariant of the model. -/
theorem contam_invariant {V : Type*} {k : ℕ} {G : SimpleGraph V} {h : V} {c : DRun V k}
    (hm : DeconModel G h c) (t : ℕ) :
    (∀ v ∈ (c t).contam, v ∉ occ (c t)) ∧
      (∀ a ∈ (c t).contam, ∀ b, G.Adj a b → b ∉ occ (c t) → b ∈ (c t).contam) := by
  cases t with
  | zero =>
    rw [hm.start_contam]
    exact ⟨fun v hv => hv, fun _ _ b _ hb => hb⟩
  | succ t =>
    rw [hm.step t]
    refine ⟨fun v ⟨u, _, hu, hpath⟩ => ?_, fun a ⟨u, hu, huo, hpath⟩ b hab hb => ?_⟩
    · rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨b, _, hb⟩
      · exact hu
      · exact hb.2.2
    · refine ⟨u, hu, huo, hpath.tail ⟨hab, ?_, hb⟩⟩
      rcases Relation.ReflTransGen.cases_tail hpath with rfl | ⟨b, _, hb⟩
      · exact huo
      · exact hb.2.2

/-- **Theorem 2, second half** (paper §3.2.3): "during the execution clean nodes cannot
be re-contaminated", derived as in the paper ("directly follows from Lemma 2").

CONDITIONAL: the hypothesis `VacatedSafe` is the conclusion of the paper's Lemma 2 for
Algorithm Clean, which is not modelled here; it carries the algorithmic part of the
argument.  What is proved is that, in the paper's contamination model, Lemma 2 implies
that the contaminated set never grows. -/
theorem theorem2_no_recontamination {V : Type*} {k : ℕ} {G : SimpleGraph V} {h : V}
    {c : DRun V k} (hm : DeconModel G h c) (hv : VacatedSafe G c) (t : ℕ) :
    (c (t + 1)).contam ⊆ (c t).contam := by
  intro v hvc
  rw [hm.step t] at hvc
  obtain ⟨u, hu, _, hpath⟩ := hvc
  obtain ⟨hdisj, hclosed⟩ := contam_invariant hm t
  induction hpath with
  | refl => exact hu
  | tail _ hab ih =>
    rename_i a b _
    obtain ⟨hadj, haO, hbO⟩ := hab
    by_contra hbc
    by_cases hbt : b ∈ occ (c t)
    · -- `b` was guarded and is vacated: by Lemma 2 its neighbour `a` was clean or is guarded
      rcases hv t b hbt hbO a hadj.symm with ha | ha
      · exact haO ha
      · exact ha ih
    · exact hbc (hclosed a ih b hadj hbt)



/-! ### The main lower bound of the survey (Theorem 1), statement only -/

/-- A run is **monotone** when no clean node is ever re-contaminated, and **connected** when
the clean nodes always form a connected subgraph (§1.1, the survey's "connected monotone
strategies"). -/
def MonotoneConnected {V : Type*} {k : ℕ} (G : SimpleGraph V) (c : DRun V k) : Prop :=
  (∀ t, (c (t + 1)).contam ⊆ (c t).contam) ∧
    ∀ t, (G.induce ((c t).contam)ᶜ).Connected

/-- **Theorem 1 (statement)** (Flocchini-Huang-Luccio 2008, §3.1; survey lower bound
`Omega(n / sqrt(log n))`): there is a constant `C > 0` such that for every dimension `d` and
every number `k` of agents, if some run of `k` agents on `H_d` obeys `DeconModel`, is
monotone and connected, and ends with no contaminated node, then
`C * 2^d <= k * sqrt d` (here `n = 2^d`, `log n = d`).

STATED ONLY: the paper's proof uses the pathwidth of the hypercube (Harper-type
vertex-isoperimetric bounds [7, 8]) and the equality node-search number = pathwidth + 1
[19]; neither is formalised here. -/
def Theorem1Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ) (c : DRun (Node d) k),
    DeconModel (Hypercube d) (fun _ => false) c → MonotoneConnected (Hypercube d) c →
    (∃ t, (c t).contam = ∅) → C * (2 : ℝ) ^ d ≤ (k : ℝ) * Real.sqrt d

end MobilityMatters.Variants.Decontamination.Hypercube
