module

public import MobilityMatters.Assemble.GraphAgents.NodeLabelledView
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local symmetry breaking with early stopping: colour reduction, MIS and list colouring

Parts L1 and L2 of the proof of [Bourreau2026Optimal] Corollary 1.2 (contract of #6842).
The file is about graphs with node labels only; no agent and no model occurs in it.

**What the source uses.** [Bourreau2026Optimal] section 2.3, Lemma 2.1 (p.10) cites [Lin92]: a maximal
independent set and a (degree+1)-list colouring are computed in `O(log* n)` rounds of LOCAL on graphs
of constant maximum degree `Δ`. Section 2.2 (p.9) reads a `T`-round algorithm as a function of the
`T`-hop neighbourhood, and lets a node stop early, after a time that depends on its own label
(ES-LOCAL). Algorithm 3 (p.15) gets early stopping by treating the nodes with `log* ℓ(v) = i` as one
class and the classes in increasing order.

**What is proved here.** One local subroutine with that guarantee, for every graph (finite or not) with
degrees at most `Δ` and labels that differ on neighbours. It is not claimed to be Linial's algorithm.

1. *Colour reduction* (`recolour`). The new colour of `v` is the set of pairs (position, own bit) over
   the first bit positions at which the colour of `v` differs from the colour of a neighbour. The
   new colours differ on neighbours, and colours below `2^s` become colours below `(2s+1)^(3^Δ)`.
   After `log* N` steps at most `palette Δ` colours remain.
2. *Order* (`rank`). The reduction runs inside each class `log* ℓ = i` for `i` steps; the rank puts the
   classes in increasing order and, in a class, the colours in increasing order. Neighbours have
   different ranks, and `rank v = O(log* ℓ(v))`.
3. *Greedy choice in the order of the ranks* (`mis`, `listColour`).

**Locality.** `LocalMap G G' ℓ ℓ' i e P` says that `e` carries the part of `(G, ℓ)` seen from `P` to
`(G', ℓ')`, where `P k v` reads "at least `k` more hops around `v` are seen", and only neighbours of
class at most `i` count. The output at `v` is the same on both sides as soon as
`localConst Δ * log* ℓ(v)` hops are seen (`log*` read as at least 1). So it does not depend on nodes
of a larger class at all. The map `e` covers shifts and reflections of the line.

## Sources and status

| Source | Lean name | Status |
|---|---|---|
| contract #6842 L1, one step of colour reduction | `recolour_ne`, `recolour_lt` | PROVED |
| contract #6842 L1, `O(log* N)` steps to a constant palette | `reduce_proper`, `reduce_lt_palette` | PROVED |
| [Bourreau2026Optimal] Lemma 2.1 p.10, MIS | `mis_independent`, `mis_dominating` | PROVED |
| [Bourreau2026Optimal] Lemma 2.1 p.10, (degree+1)-list colouring | `listColour_mem`, `listColour_ne` | PROVED |
| Lemma 2.1, the round bound, with early stopping (p.9) | `mis_local`, `listColour_local` | PROVED |
| the same, output a function of the labels in a ball | `mis_ball`, `listColour_ball`, `mis_ball_of_le`, `listColour_ball_of_le` | PROVED |
| invariance under graph isomorphisms | `mis_iso`, `listColour_iso` | PROVED |
| graphs `G^R[S]` on the integer line (Alg. 2 and 3, p.13-15) | `linePower`, `mis_line`, `listColour_line` | DEFINED / PROVED |
| Lemmas 3.4 and 3.5 (ruling sets, 17 colours) | none | NOT STATED here (#6856) |

The rounds of the LOCAL model are not formalised as message passing: a round bound is stated as
dependence on a ball, which is the source's own reading (p.9).
-/

namespace MobilityMatters.Survey.Rendezvous.NodeLabels.LocalColouring

open MobilityMatters.Assemble.GraphAgents.NodeLabelledView

noncomputable section

variable {V V' : Type*}

/-! ## Bits and codes -/

/-- The first bit position at which `a` and `b` differ (`0` if they are equal). -/
def firstDiff (a b : ℕ) : ℕ := sInf {i | a.testBit i ≠ b.testBit i}

/-- Two different numbers differ at position `firstDiff`. -/
theorem firstDiff_spec {a b : ℕ} (h : a ≠ b) :
    a.testBit (firstDiff a b) ≠ b.testBit (firstDiff a b) := by
  have hne : {i | a.testBit i ≠ b.testBit i}.Nonempty := by
    by_contra hc
    refine h (Nat.eq_of_testBit_eq fun i => ?_)
    by_contra hi
    exact hc ⟨i, hi⟩
  exact Nat.sInf_mem hne

/-- Two different numbers below `2^s` differ at a position below `s`. -/
theorem firstDiff_lt {a b s : ℕ} (h : a ≠ b) (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    firstDiff a b < s := by
  by_contra hs
  have hle : 2 ^ s ≤ 2 ^ firstDiff a b := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hs)
  exact firstDiff_spec h (by
    rw [Nat.testBit_lt_two_pow (ha.trans_le hle), Nat.testBit_lt_two_pow (hb.trans_le hle)])

/-- The first position at which `a` differs from `b`, together with the bit of `a` there. -/
def mark (a b : ℕ) : ℕ := 2 * firstDiff a b + (a.testBit (firstDiff a b)).toNat

/-- The mark of two different numbers below `2^s` is below `2s`. -/
theorem mark_lt {a b s : ℕ} (h : a ≠ b) (ha : a < 2 ^ s) (hb : b < 2 ^ s) : mark a b < 2 * s := by
  have h1 := firstDiff_lt h ha hb
  have h2 := Bool.toNat_le (a.testBit (firstDiff a b))
  unfold mark
  omega

/-- A mark that `a` has against `b` is no mark of `b`. -/
theorem mark_ne {a b c : ℕ} (h : a ≠ b) : mark b c ≠ mark a b := by
  intro he
  have h1 := Bool.toNat_le (a.testBit (firstDiff a b))
  have h2 := Bool.toNat_le (b.testBit (firstDiff b c))
  unfold mark at he
  have hd : firstDiff b c = firstDiff a b := by omega
  rw [hd] at he
  refine firstDiff_spec h ?_
  revert he
  cases a.testBit (firstDiff a b) <;> cases b.testBit (firstDiff a b) <;> simp

/-- A code of lists of numbers. -/
def encList : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (encList l) + 1

/-- The code of lists is injective. -/
theorem encList_injective : ∀ {l m : List ℕ}, encList l = encList m → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encList] at h
  | _ :: _, [], h => by simp [encList] at h
  | a :: l, b :: m, h => by
    simp only [encList, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    rw [h.1, encList_injective h.2]

/-- The code of a list of at most `k` numbers up to `m` is polynomial in `m`. -/
theorem encList_lt {m : ℕ} : ∀ (k : ℕ) (l : List ℕ), l.length ≤ k → (∀ a ∈ l, a ≤ m) →
    encList l < (m + 2) ^ 3 ^ k
  | _, [], _, _ => by simp [encList]
  | 0, _ :: _, h, _ => by simp at h
  | k + 1, a :: l, h, hm => by
    have ih := encList_lt k l (by simpa using h) fun x hx => hm x (List.mem_cons_of_mem _ hx)
    have ha : a ≤ m := hm a List.mem_cons_self
    have hB : m + 2 ≤ (m + 2) ^ 3 ^ k := Nat.le_self_pow (by positivity) _
    have hp := Nat.pair_lt_max_add_one_sq a (encList l)
    have hx : max a (encList l) + 1 ≤ (m + 2) ^ 3 ^ k := by
      have := max_lt (show a < (m + 2) ^ 3 ^ k by omega) ih
      omega
    have hs := Nat.pow_le_pow_left hx 2
    have he : (m + 2) ^ 3 ^ (k + 1) = ((m + 2) ^ 3 ^ k) ^ 2 * (m + 2) ^ 3 ^ k := by
      rw [pow_succ 3 k, pow_mul]; ring
    have h2 : ((m + 2) ^ 3 ^ k) ^ 2 * 2 ≤ ((m + 2) ^ 3 ^ k) ^ 2 * (m + 2) ^ 3 ^ k :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [encList]
    omega

open scoped Classical in
/-- A code of finite sets of numbers: the code of the increasing list of the elements. -/
def encSet (s : Set ℕ) : ℕ :=
  if h : s.Finite then encList (h.toFinset.sort (· ≤ ·)) else 0

/-- The code of finite sets is injective. -/
theorem encSet_injective {s t : Set ℕ} (hs : s.Finite) (ht : t.Finite) (h : encSet s = encSet t) :
    s = t := by
  rw [encSet, encSet, dite_eq_left hs, dite_eq_left ht] at h
  have hl := encList_injective h
  ext x
  rw [← hs.mem_toFinset, ← ht.mem_toFinset, ← Finset.mem_sort (· ≤ ·), hl, Finset.mem_sort]

/-- The code of a set of at most `k` numbers below `m` is below `(m+1)^(3^k)`. -/
theorem encSet_lt {s : Set ℕ} {k m : ℕ} (hk : s.encard ≤ k) (hm : ∀ a ∈ s, a < m) :
    encSet s < (m + 1) ^ 3 ^ k := by
  have hs : s.Finite := Set.finite_of_encard_le_coe hk
  rw [encSet, dite_eq_left hs]
  have hc : (hs.toFinset.sort (· ≤ ·)).length ≤ k := by
    rw [Finset.length_sort]
    rw [hs.encard_eq_coe_toFinset_card] at hk
    exact_mod_cast hk
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have he : hs.toFinset.sort (· ≤ ·) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro a ha
      exact absurd (hm a (by simpa using ha)) (by omega)
    rw [he]
    simp [encList]
  · have := encList_lt (m := m - 1) k _ hc fun a ha => by
      have := hm a (by simpa using ha)
      omega
    rwa [show m - 1 + 2 = m + 1 by omega] at this

/-! ## L1: colour reduction -/

/-- The marks of the colour of `v` against the colours of its neighbours. -/
def marks (G : SimpleGraph V) (c : V → ℕ) (v : V) : Set ℕ :=
  {j | ∃ w, G.Adj v w ∧ mark (c v) (c w) = j}

/-- **One step of colour reduction**: the new colour is the code of the set of marks. It reads the
colours of the node and of its neighbours only. -/
def recolour (G : SimpleGraph V) (c : V → ℕ) (v : V) : ℕ := encSet (marks G c v)

/-- A node has at most as many marks as neighbours. -/
theorem marks_encard_le (G : SimpleGraph V) (c : V → ℕ) (v : V) :
    (marks G c v).encard ≤ (G.neighborSet v).encard := by
  have h : marks G c v = (fun w => mark (c v) (c w)) '' G.neighborSet v := rfl
  rw [h]
  exact Set.encard_image_le _ _

/-- One step keeps the colours of neighbours different. -/
theorem recolour_ne {G : SimpleGraph V} (hfin : ∀ v, (G.neighborSet v).Finite) {c : V → ℕ}
    (hc : ∀ u w, G.Adj u w → c u ≠ c w) {u w : V} (h : G.Adj u w) :
    recolour G c u ≠ recolour G c w := by
  have hf : ∀ v, (marks G c v).Finite := fun v => (hfin v).image fun w => mark (c v) (c w)
  intro he
  have hm : mark (c u) (c w) ∈ marks G c w := encSet_injective (hf u) (hf w) he ▸ ⟨w, h, rfl⟩
  obtain ⟨x, -, hx⟩ := hm
  exact mark_ne (hc u w h) hx

/-- One step at a node of degree at most `Δ` brings colours below `2^s` to colours below
`(2s+1)^(3^Δ)`. -/
theorem recolour_lt {G : SimpleGraph V} {Δ s : ℕ} {c : V → ℕ} {v : V}
    (hdeg : (G.neighborSet v).encard ≤ Δ) (hc : ∀ w, G.Adj v w → c v ≠ c w)
    (hv : c v < 2 ^ s) (hw : ∀ w, G.Adj v w → c w < 2 ^ s) :
    recolour G c v < (2 * s + 1) ^ 3 ^ Δ := by
  refine encSet_lt ((marks_encard_le G c v).trans hdeg) ?_
  rintro _ ⟨w, h, rfl⟩
  exact mark_lt (hc w h) hv (hw w h)

/-- `t` steps of colour reduction, starting from the labels. -/
def reduce (G : SimpleGraph V) (ℓ : V → ℕ) : ℕ → V → ℕ
  | 0 => ℓ
  | t + 1 => recolour G (reduce G ℓ t)

/-- **L1, proper**: after any number of steps neighbours have different colours. -/
theorem reduce_proper {G : SimpleGraph V} (hfin : ∀ v, (G.neighborSet v).Finite) {ℓ : V → ℕ}
    (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w) : ∀ (t : ℕ) (u w : V), G.Adj u w →
    reduce G ℓ t u ≠ reduce G ℓ t w
  | 0 => hℓ
  | t + 1 => fun _ _ h => recolour_ne hfin (reduce_proper hfin hℓ t) h

/-- The tower of twos: `2, 4, 16, …`. -/
def tower : ℕ → ℕ
  | 0 => 2
  | i + 1 => 2 ^ tower i

/-- A number with `log* n ≤ i` is below `tower i`. -/
theorem lt_tower_of_logStar_le : ∀ (i n : ℕ), logStar n ≤ i → n < tower i
  | 0, n, h => by
    by_contra hn
    have := one_le_logStar (n := n) (not_lt.mp hn)
    omega
  | i + 1, n, h => by
    rcases Nat.lt_or_ge 1 n with hn | hn
    · rw [logStar_of_one_lt hn] at h
      have := lt_tower_of_logStar_le i (Nat.log 2 n) (by omega)
      exact Nat.lt_pow_of_log_lt (by norm_num) this
    · have h1 : 1 ≤ tower i := by cases i <;> simp [tower, Nat.one_le_two_pow]
      have : 2 ^ 1 ≤ 2 ^ tower i := Nat.pow_le_pow_right (by norm_num) h1
      simp only [tower]
      omega

/-- The number of colours left at degree at most `Δ`: a constant that depends on `Δ` only. -/
def palette (Δ : ℕ) : ℕ := 2 ^ (4 * (3 ^ Δ) ^ 2 + 3 ^ Δ * 2)

/-- There is at least one colour. -/
theorem palette_pos (Δ : ℕ) : 0 < palette Δ := by unfold palette; positivity

/-- The arithmetic of one step: a level of the tower is lost, the additive constant stays. -/
theorem step_bound {E x : ℕ} (hE : 1 ≤ E) :
    (2 * (4 * E ^ 2 + E * 2 ^ x) + 1) ^ E ≤ 2 ^ (4 * E ^ 2 + E * x) := by
  have h1 : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have h2 : (E + 1) ^ 4 ≤ 2 ^ (4 * E) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 4
  have h3 : 8 * E ^ 2 + 2 * E + 1 ≤ (E + 1) ^ 4 := by
    have : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE (by norm_num)
    have e : (E + 1) ^ 4 = E ^ 4 + 4 * E ^ 3 + 6 * E ^ 2 + 4 * E + 1 := by ring
    have : 0 ≤ E ^ 4 := Nat.zero_le _
    omega
  have h4 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
  have h5 : 2 * (4 * E ^ 2 + E * 2 ^ x) + 1 ≤ 2 ^ (4 * E + x) := by
    calc 2 * (4 * E ^ 2 + E * 2 ^ x) + 1 ≤ (8 * E ^ 2 + 2 * E + 1) * 2 ^ x := by nlinarith
      _ ≤ 2 ^ (4 * E) * 2 ^ x := Nat.mul_le_mul_right _ (h3.trans h2)
      _ = _ := (pow_add _ _ _).symm
  calc _ ≤ (2 ^ (4 * E + x)) ^ E := Nat.pow_le_pow_left h5 E
    _ = _ := by rw [← pow_mul]; ring_nf

/-- **L1, few colours**: let `A` be closed under neighbours, with degrees at most `Δ` and
`log* ℓ ≤ i` on `A`. After `i` steps the colours on `A` are below `palette Δ`. -/
theorem reduce_lt_palette {G : SimpleGraph V} {Δ i : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ Δ) {ℓ : V → ℕ}
    (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w) {A : Set V} (hA : ∀ v ∈ A, ∀ w, G.Adj v w → w ∈ A)
    (hi : ∀ v ∈ A, logStar (ℓ v) ≤ i) {v : V} (hv : v ∈ A) :
    reduce G ℓ i v < palette Δ := by
  have hfin : ∀ v, (G.neighborSet v).Finite := fun v => Set.finite_of_encard_le_coe (hdeg v)
  have key : ∀ t j, t + j = i → ∀ v ∈ A,
      reduce G ℓ t v < 2 ^ (4 * (3 ^ Δ) ^ 2 + 3 ^ Δ * tower j) := by
    intro t
    induction t with
    | zero =>
      intro j hj v hv
      have h1 := lt_tower_of_logStar_le j (ℓ v) (by have := hi v hv; omega)
      have h2 : tower j ≤ 3 ^ Δ * tower j := Nat.le_mul_of_pos_left _ (by positivity)
      have h3 : 4 * (3 ^ Δ) ^ 2 + 3 ^ Δ * tower j < 2 ^ (4 * (3 ^ Δ) ^ 2 + 3 ^ Δ * tower j) :=
        Nat.lt_two_pow_self
      simp only [reduce]
      omega
    | succ t ih =>
      intro j hj v hv
      have h := ih (j + 1) (by omega)
      exact (recolour_lt (hdeg v) (reduce_proper hfin hℓ t v) (h v hv)
        fun w hw => h w (hA v hv w hw)).trans_le (step_bound (Nat.one_le_pow _ _ (by norm_num)))
  exact key i 0 (by omega) v hv

/-- **L1 for labels up to `N`**: `log* N` steps give a proper colouring with `palette Δ` colours. -/
theorem reduce_logStar {G : SimpleGraph V} {Δ N : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ Δ) {ℓ : V → ℕ}
    (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w) (hN : ∀ v, ℓ v ≤ N) :
    (∀ v, reduce G ℓ (logStar N) v < palette Δ) ∧
      ∀ u w, G.Adj u w → reduce G ℓ (logStar N) u ≠ reduce G ℓ (logStar N) w :=
  ⟨fun _ => reduce_lt_palette hdeg hℓ (A := Set.univ) (fun _ _ _ _ => trivial)
    (fun v _ => logStar_mono (hN v)) trivial,
   reduce_proper (fun v => Set.finite_of_encard_le_coe (hdeg v)) hℓ _⟩

/-! ## The order of the nodes -/

/-- The edges inside the classes `log* ℓ = i`. -/
def classGraph (G : SimpleGraph V) (ℓ : V → ℕ) : SimpleGraph V where
  Adj u w := G.Adj u w ∧ logStar (ℓ u) = logStar (ℓ w)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **The rank of a node**: first by class `log* ℓ`, then by the reduced colour in the class. (The
remainder changes nothing when the degrees are at most `Δ`.) -/
def rank (Δ : ℕ) (G : SimpleGraph V) (ℓ : V → ℕ) (v : V) : ℕ :=
  palette Δ * logStar (ℓ v) +
    reduce (classGraph G ℓ) ℓ (logStar (ℓ v)) v % palette Δ

/-- The class is read off the rank. -/
theorem rank_div (Δ : ℕ) (G : SimpleGraph V) (ℓ : V → ℕ) (v : V) :
    rank Δ G ℓ v / palette Δ = logStar (ℓ v) := by
  rw [rank, Nat.mul_add_div (palette_pos Δ), Nat.div_eq_of_lt (Nat.mod_lt _ (palette_pos Δ)),
    add_zero]

/-- A node of smaller rank has no larger class. -/
theorem logStar_le_of_rank_le {Δ : ℕ} {G : SimpleGraph V} {ℓ : V → ℕ} {v w : V}
    (h : rank Δ G ℓ w ≤ rank Δ G ℓ v) : logStar (ℓ w) ≤ logStar (ℓ v) := by
  rw [← rank_div Δ G ℓ w, ← rank_div Δ G ℓ v]
  exact Nat.div_le_div_right h

/-- Neighbours have different ranks. -/
theorem rank_ne {Δ : ℕ} {G : SimpleGraph V} {ℓ : V → ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ Δ) (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w)
    {u w : V} (h : G.Adj u w) : rank Δ G ℓ u ≠ rank Δ G ℓ w := by
  intro he
  have hcl : logStar (ℓ u) = logStar (ℓ w) := by
    rw [← rank_div Δ G ℓ u, ← rank_div Δ G ℓ w, he]
  have hdeg' : ∀ v, ((classGraph G ℓ).neighborSet v).encard ≤ Δ := fun v =>
    (Set.encard_le_encard fun _ hx => hx.1).trans (hdeg v)
  have hℓ' : ∀ u w, (classGraph G ℓ).Adj u w → ℓ u ≠ ℓ w := fun u w h => hℓ u w h.1
  have hlt : ∀ v, logStar (ℓ v) = logStar (ℓ w) →
      reduce (classGraph G ℓ) ℓ (logStar (ℓ w)) v < palette Δ := fun v hv =>
    reduce_lt_palette hdeg' hℓ' (A := {v | logStar (ℓ v) = logStar (ℓ w)})
      (fun a ha b hab => hab.2.symm.trans ha) (fun a ha => le_of_eq ha) hv
  unfold rank at he
  rw [hcl, Nat.mod_eq_of_lt (hlt u hcl), Nat.mod_eq_of_lt (hlt w rfl)] at he
  exact reduce_proper (fun v => Set.finite_of_encard_le_coe (hdeg' v)) hℓ' _ u w ⟨h, hcl⟩
    (Nat.add_left_cancel he)

/-! ## L2: greedy choice in the order of a rank -/

/-- **Greedy independent set**: a node joins iff no neighbour of smaller rank has joined. -/
def greedySet (G : SimpleGraph V) (r : V → ℕ) (v : V) : Prop :=
  ∀ w, (_ : G.Adj v w ∧ r w < r v) → ¬ greedySet G r w
termination_by r v

/-- **Greedy list colouring**: the least colour of the list that no neighbour of smaller rank has. -/
def greedyColour (G : SimpleGraph V) (r : V → ℕ) (ψ : V → Finset ℕ) (v : V) : ℕ :=
  sInf {x | x ∈ ψ v ∧ ∀ w, (_ : G.Adj v w ∧ r w < r v) → greedyColour G r ψ w ≠ x}
termination_by r v

/-- The greedy set is independent if neighbours have different ranks. -/
theorem greedySet_independent {G : SimpleGraph V} {r : V → ℕ} (hr : ∀ u w, G.Adj u w → r u ≠ r w)
    {u w : V} (hu : greedySet G r u) (hw : greedySet G r w) : ¬ G.Adj u w := by
  intro h
  rcases Nat.lt_or_gt_of_ne (hr u w h) with hlt | hlt
  · rw [greedySet] at hw
    exact hw u ⟨h.symm, hlt⟩ hu
  · rw [greedySet] at hu
    exact hu w ⟨h, hlt⟩ hw

/-- A node outside the greedy set has a neighbour in it, of smaller rank. -/
theorem greedySet_dominating {G : SimpleGraph V} {r : V → ℕ} {v : V} (hv : ¬ greedySet G r v) :
    ∃ w, G.Adj v w ∧ r w < r v ∧ greedySet G r w := by
  rw [greedySet] at hv
  push Not at hv
  obtain ⟨w, h, hw⟩ := hv
  exact ⟨w, h.1, h.2, hw⟩

/-- With a list longer than the degree, the greedy colour is in the list and differs from the
colours of the neighbours of smaller rank. -/
theorem greedyColour_spec {G : SimpleGraph V} {r : V → ℕ} {ψ : V → Finset ℕ} {v : V}
    (hψ : (G.neighborSet v).encard < (ψ v).card) :
    greedyColour G r ψ v ∈ ψ v ∧
      ∀ w, G.Adj v w → r w < r v → greedyColour G r ψ w ≠ greedyColour G r ψ v := by
  have hne : {x | x ∈ ψ v ∧ ∀ w, (_ : G.Adj v w ∧ r w < r v) → greedyColour G r ψ w ≠ x}.Nonempty := by
    by_contra hc
    have hsub : (ψ v : Set ℕ) ⊆ greedyColour G r ψ '' G.neighborSet v := by
      intro x hx
      by_contra hn
      exact hc ⟨x, hx, fun w hw he => hn ⟨w, hw.1, he⟩⟩
    have := (Set.encard_le_encard hsub).trans (Set.encard_image_le _ _)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact absurd hψ (not_lt.mpr this)
  have hm := Nat.sInf_mem hne
  rw [← greedyColour] at hm
  exact ⟨hm.1, fun w h hr => hm.2 w ⟨h, hr⟩⟩

/-! ## Lemma 2.1: the two outputs -/

/-- **The maximal independent set** computed at degree at most `Δ`. -/
def mis (Δ : ℕ) (G : SimpleGraph V) (ℓ : V → ℕ) : Set V := {v | greedySet G (rank Δ G ℓ) v}

/-- **The list colouring** computed at degree at most `Δ` from the lists `ψ`. -/
def listColour (Δ : ℕ) (G : SimpleGraph V) (ℓ : V → ℕ) (ψ : V → Finset ℕ) : V → ℕ :=
  greedyColour G (rank Δ G ℓ) ψ

section Correct

variable {Δ : ℕ} {G : SimpleGraph V} {ℓ : V → ℕ}

/-- **Lemma 2.1, MIS**: no two nodes of `mis` are neighbours. -/
theorem mis_independent (hdeg : ∀ v, (G.neighborSet v).encard ≤ Δ)
    (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w) {u w : V} (hu : u ∈ mis Δ G ℓ) (hw : w ∈ mis Δ G ℓ) :
    ¬ G.Adj u w :=
  greedySet_independent (fun _ _ h => rank_ne hdeg hℓ h) hu hw

/-- **Lemma 2.1, MIS**: a node outside `mis` has a neighbour in `mis`, of no larger class. -/
theorem mis_dominating {v : V} (hv : v ∉ mis Δ G ℓ) :
    ∃ w ∈ mis Δ G ℓ, G.Adj v w ∧ logStar (ℓ w) ≤ logStar (ℓ v) := by
  obtain ⟨w, h, hr, hw⟩ := greedySet_dominating hv
  exact ⟨w, hw, h, logStar_le_of_rank_le hr.le⟩

/-- **Lemma 2.1, list colouring**: the colour is taken from the list. -/
theorem listColour_mem {ψ : V → Finset ℕ} {v : V} (hψ : (G.neighborSet v).encard < (ψ v).card) :
    listColour Δ G ℓ ψ v ∈ ψ v :=
  (greedyColour_spec hψ).1

/-- **Lemma 2.1, list colouring**: neighbours get different colours. -/
theorem listColour_ne (hdeg : ∀ v, (G.neighborSet v).encard ≤ Δ)
    (hℓ : ∀ u w, G.Adj u w → ℓ u ≠ ℓ w) {ψ : V → Finset ℕ}
    (hψ : ∀ v, (G.neighborSet v).encard < (ψ v).card) {u w : V} (h : G.Adj u w) :
    listColour Δ G ℓ ψ u ≠ listColour Δ G ℓ ψ w := by
  rcases Nat.lt_or_gt_of_ne (rank_ne hdeg hℓ h) with hlt | hlt
  · exact (greedyColour_spec (hψ w)).2 u h.symm hlt
  · exact ((greedyColour_spec (hψ u)).2 w h hlt).symm

end Correct

/-! ## Locality with early stopping -/

/-- **Partial map between labelled graphs.** `P k v` reads "at least `k` more hops around `v` are
seen". On the seen part `e` keeps the labels, and at a node with a hop left it carries the
neighbours of class at most `i` onto the neighbours of class at most `i`. -/
structure LocalMap (G : SimpleGraph V) (G' : SimpleGraph V') (ℓ : V → ℕ) (ℓ' : V' → ℕ) (i : ℕ)
    (e : V → V') (P : ℕ → V → Prop) : Prop where
  /-- Seeing `k + 1` hops includes seeing `k` hops. -/
  mono : ∀ k v, P (k + 1) v → P k v
  /-- One hop uses up one hop. -/
  hop : ∀ k v w, P (k + 1) v → G.Adj v w → logStar (ℓ w) ≤ i → P k w
  /-- Seen labels are kept. -/
  label : ∀ k v, P k v → ℓ' (e v) = ℓ v
  /-- Neighbours go to neighbours. -/
  adj : ∀ k v w, P (k + 1) v → G.Adj v w → logStar (ℓ w) ≤ i → G'.Adj (e v) (e w)
  /-- Every neighbour of the image comes from a neighbour. -/
  lift : ∀ k v w', P (k + 1) v → G'.Adj (e v) w' → logStar (ℓ' w') ≤ i →
    ∃ w, G.Adj v w ∧ logStar (ℓ w) ≤ i ∧ e w = w'

namespace LocalMap

variable {G : SimpleGraph V} {G' : SimpleGraph V'} {ℓ : V → ℕ} {ℓ' : V' → ℕ} {i : ℕ}
  {e : V → V'} {P : ℕ → V → Prop}

/-- Seeing more hops includes seeing fewer. -/
theorem mono_le (h : LocalMap G G' ℓ ℓ' i e P) {k m : ℕ} (hkm : k ≤ m) {v : V} (hv : P m v) :
    P k v := by
  induction m, hkm using Nat.le_induction with
  | base => exact hv
  | succ m _ ih => exact ih (h.mono m v hv)

/-- `t` steps of colour reduction in a class see `t` hops. -/
theorem reduce_eq (h : LocalMap G G' ℓ ℓ' i e P) : ∀ (t : ℕ) (v : V), P t v → logStar (ℓ v) ≤ i →
    reduce (classGraph G' ℓ') ℓ' t (e v) = reduce (classGraph G ℓ) ℓ t v
  | 0, v, hv, _ => h.label 0 v hv
  | t + 1, v, hv, hi => by
    have ih := h.reduce_eq t
    have h0 := ih v (h.mono t v hv) hi
    have hl := h.label _ v hv
    simp only [reduce, recolour]
    congr 1
    ext j
    constructor
    · rintro ⟨w', ⟨ha, hc⟩, rfl⟩
      rw [hl] at hc
      obtain ⟨w, hw, hwi, rfl⟩ := h.lift t v w' hv ha (hc ▸ hi)
      have hP := h.hop t v w hv hw hwi
      rw [h.label t w hP] at hc
      exact ⟨w, ⟨hw, hc⟩, by rw [h0, ih w hP hwi]⟩
    · rintro ⟨w, ⟨hw, hc⟩, rfl⟩
      have hwi : logStar (ℓ w) ≤ i := hc ▸ hi
      have hP := h.hop t v w hv hw hwi
      exact ⟨e w, ⟨h.adj t v w hv hw hwi, by rw [hl, h.label t w hP, hc]⟩, by
        rw [h0, ih w hP hwi]⟩

/-- The rank of a node of class at most `i` sees `i` hops. -/
theorem rank_eq (h : LocalMap G G' ℓ ℓ' i e P) (Δ : ℕ) {v : V} (hv : P i v)
    (hi : logStar (ℓ v) ≤ i) : rank Δ G' ℓ' (e v) = rank Δ G ℓ v := by
  rw [rank, rank, h.label i v hv, h.reduce_eq _ v (h.mono_le hi hv) hi]

/-- The neighbours of smaller rank correspond, and see one hop less. -/
theorem lower_iff (h : LocalMap G G' ℓ ℓ' i e P) (Δ : ℕ) {k : ℕ} {v : V} (hv : P (i + k + 1) v)
    (hi : logStar (ℓ v) ≤ i) (w' : V') :
    (G'.Adj (e v) w' ∧ rank Δ G' ℓ' w' < rank Δ G' ℓ' (e v)) ↔
      ∃ w, (G.Adj v w ∧ rank Δ G ℓ w < rank Δ G ℓ v) ∧ P (i + k) w ∧ logStar (ℓ w) ≤ i ∧
        e w = w' := by
  have hrv := h.rank_eq Δ (h.mono_le (by omega) hv) hi
  constructor
  · rintro ⟨ha, hr⟩
    have hc := logStar_le_of_rank_le hr.le
    rw [h.label _ v hv] at hc
    obtain ⟨w, hw, hwi, rfl⟩ := h.lift _ v w' hv ha (hc.trans hi)
    have hP := h.hop _ v w hv hw hwi
    rw [hrv, h.rank_eq Δ (h.mono_le (by omega) hP) hwi] at hr
    exact ⟨w, ⟨hw, hr⟩, hP, hwi, rfl⟩
  · rintro ⟨w, ⟨hw, hr⟩, hP, hwi, rfl⟩
    refine ⟨h.adj _ v w hv hw hwi, ?_⟩
    rwa [hrv, h.rank_eq Δ (h.mono_le (by omega) hP) hwi]

/-- The greedy set at `v` sees `i + rank v` hops. -/
theorem greedySet_iff (h : LocalMap G G' ℓ ℓ' i e P) (Δ : ℕ) : ∀ (k : ℕ) (v : V),
    rank Δ G ℓ v ≤ k → P (i + k) v → logStar (ℓ v) ≤ i →
    (greedySet G' (rank Δ G' ℓ') (e v) ↔ greedySet G (rank Δ G ℓ) v) := by
  intro k
  induction k with
  | zero =>
    intro v hk hv hi
    have hrv := h.rank_eq Δ (h.mono_le (by omega) hv) hi
    rw [greedySet, greedySet]
    exact ⟨fun _ w hw => absurd hw.2 (by omega), fun _ w hw => absurd hw.2 (by omega)⟩
  | succ k ih =>
    intro v hk hv hi
    rw [greedySet, greedySet]
    constructor
    · intro H w hw
      have hwi := (logStar_le_of_rank_le hw.2.le).trans hi
      have hP := h.hop _ v w hv hw.1 hwi
      rw [← ih w (by have := hw.2; omega) hP hwi]
      exact H (e w) ((h.lower_iff Δ hv hi _).2 ⟨w, hw, hP, hwi, rfl⟩)
    · intro H w' hw'
      obtain ⟨w, hw, hP, hwi, rfl⟩ := (h.lower_iff Δ hv hi w').1 hw'
      rw [ih w (by have := hw.2; omega) hP hwi]
      exact H w hw

/-- The greedy colour at `v` sees `i + rank v` hops. -/
theorem greedyColour_eq (h : LocalMap G G' ℓ ℓ' i e P) (Δ : ℕ) {ψ : V → Finset ℕ}
    {ψ' : V' → Finset ℕ} (hψ : ∀ k v, P k v → logStar (ℓ v) ≤ i → ψ' (e v) = ψ v) :
    ∀ (k : ℕ) (v : V), rank Δ G ℓ v ≤ k → P (i + k) v → logStar (ℓ v) ≤ i →
    greedyColour G' (rank Δ G' ℓ') ψ' (e v) = greedyColour G (rank Δ G ℓ) ψ v := by
  intro k
  induction k with
  | zero =>
    intro v hk hv hi
    have hrv := h.rank_eq Δ (h.mono_le (by omega) hv) hi
    rw [greedyColour, greedyColour, hψ _ v hv hi]
    congr 1
    ext x
    exact and_congr_right fun _ =>
      ⟨fun _ w hw => absurd hw.2 (by omega), fun _ w hw => absurd hw.2 (by omega)⟩
  | succ k ih =>
    intro v hk hv hi
    rw [greedyColour, greedyColour, hψ _ v hv hi]
    congr 1
    ext x
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro H w hw
      have hwi := (logStar_le_of_rank_le hw.2.le).trans hi
      have hP := h.hop _ v w hv hw.1 hwi
      rw [← ih w (by have := hw.2; omega) hP hwi]
      exact H (e w) ((h.lower_iff Δ hv hi _).2 ⟨w, hw, hP, hwi, rfl⟩)
    · intro H w' hw'
      obtain ⟨w, hw, hP, hwi, rfl⟩ := (h.lower_iff Δ hv hi w').1 hw'
      rw [ih w (by have := hw.2; omega) hP hwi]
      exact H w hw

end LocalMap

/-- The constant of the round bound: it depends on `Δ` only. -/
def localConst (Δ : ℕ) : ℕ := 2 * palette Δ + 1

/-- Class and rank together are at most `localConst Δ · log* ℓ(v)`. -/
theorem logStar_add_rank_le (Δ : ℕ) (G : SimpleGraph V) (ℓ : V → ℕ) (v : V) :
    logStar (ℓ v) + rank Δ G ℓ v ≤ localConst Δ * logStar1 (ℓ v) := by
  have h1 := logStar_le_logStar1 (ℓ v)
  have h2 := one_le_logStar1 (ℓ v)
  have h3 := Nat.mod_lt (reduce (classGraph G ℓ) ℓ (logStar (ℓ v)) v) (palette_pos Δ)
  have h4 : palette Δ * logStar (ℓ v) ≤ palette Δ * logStar1 (ℓ v) := Nat.mul_le_mul_left _ h1
  have h5 : palette Δ * 1 ≤ palette Δ * logStar1 (ℓ v) := Nat.mul_le_mul_left _ h2
  have h6 : localConst Δ * logStar1 (ℓ v) =
    2 * (palette Δ * logStar1 (ℓ v)) + logStar1 (ℓ v) := by unfold localConst; ring
  unfold rank
  omega

section Local

variable {G : SimpleGraph V} {G' : SimpleGraph V'} {ℓ : V → ℕ} {ℓ' : V' → ℕ}
  {e : V → V'} {P : ℕ → V → Prop} {v : V}

/-- **Lemma 2.1, round bound for the MIS, with early stopping**: membership of `v` is a function of
what is seen in `localConst Δ · log* ℓ(v)` hops through nodes of class at most that of `v`. -/
theorem mis_local (Δ : ℕ) (h : LocalMap G G' ℓ ℓ' (logStar (ℓ v)) e P)
    (hv : P (localConst Δ * logStar1 (ℓ v)) v) : e v ∈ mis Δ G' ℓ' ↔ v ∈ mis Δ G ℓ :=
  h.greedySet_iff Δ _ v le_rfl (h.mono_le (logStar_add_rank_le Δ G ℓ v) hv) le_rfl

/-- **Lemma 2.1, round bound for the list colouring, with early stopping.** -/
theorem listColour_local (Δ : ℕ) (h : LocalMap G G' ℓ ℓ' (logStar (ℓ v)) e P)
    {ψ : V → Finset ℕ} {ψ' : V' → Finset ℕ}
    (hψ : ∀ k w, P k w → logStar (ℓ w) ≤ logStar (ℓ v) → ψ' (e w) = ψ w)
    (hv : P (localConst Δ * logStar1 (ℓ v)) v) :
    listColour Δ G' ℓ' ψ' (e v) = listColour Δ G ℓ ψ v :=
  h.greedyColour_eq Δ hψ _ v le_rfl (h.mono_le (logStar_add_rank_le Δ G ℓ v) hv) le_rfl

end Local

/-! ## Balls and isomorphisms -/

/-- Two labelled graphs on the same nodes that agree in the ball of radius `r` around `v`. -/
theorem localMap_ball {G G' : SimpleGraph V} {ℓ ℓ' : V → ℕ} {v : V} {r : ℕ} (i : ℕ)
    (hℓ : ∀ w, G.edist v w ≤ r → ℓ' w = ℓ w)
    (hG : ∀ w x, G.edist v w < r → (G'.Adj w x ↔ G.Adj w x)) :
    LocalMap G G' ℓ ℓ' i id fun k w => G.edist v w + k ≤ r := by
  have hlt : ∀ (k : ℕ) w, G.edist v w + (k + 1 : ℕ) ≤ r → G.edist v w < r := by
    intro k w h
    have hne : G.edist v w ≠ ⊤ := by
      rintro ht
      rw [ht, top_add] at h
      exact absurd h (by simp)
    lift G.edist v w to ℕ using hne with d
    norm_cast at h ⊢
    omega
  have hop : ∀ (k : ℕ) w x, G.edist v w + (k + 1 : ℕ) ≤ r → G.Adj w x → G.edist v x + k ≤ r := by
    intro k w x h ha
    have h1 : G.edist v x ≤ G.edist v w + 1 :=
      SimpleGraph.edist_triangle.trans (by rw [SimpleGraph.edist_eq_one_iff_adj.2 ha])
    calc G.edist v x + k ≤ G.edist v w + 1 + k := by gcongr
      _ = G.edist v w + (k + 1 : ℕ) := by push_cast; ring
      _ ≤ r := h
  refine ⟨fun k w h => le_trans (by gcongr; omega) h, fun k w x h ha _ => hop k w x h ha,
    fun k w h => hℓ w (le_self_add.trans h), fun k w x h ha _ => (hG w x (hlt k w h)).2 ha,
    fun k w x h ha hx => ?_⟩
  have ha' := (hG w x (hlt k w h)).1 ha
  exact ⟨x, ha', by rwa [← hℓ x (le_self_add.trans (hop k w x h ha'))], rfl⟩

section Ball

variable {G G' : SimpleGraph V} {ℓ ℓ' : V → ℕ} {v : V} (Δ : ℕ)

/-- **The MIS at `v` depends only on the ball of radius `localConst Δ · log* ℓ(v)` around `v`.** -/
theorem mis_ball
    (hℓ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 (ℓ v) : ℕ) → ℓ' w = ℓ w)
    (hG : ∀ w x, G.edist v w < (localConst Δ * logStar1 (ℓ v) : ℕ) → (G'.Adj w x ↔ G.Adj w x)) :
    v ∈ mis Δ G' ℓ' ↔ v ∈ mis Δ G ℓ :=
  mis_local (e := id) Δ (localMap_ball _ hℓ hG) (by simp)

/-- **The list colour at `v` depends only on the ball of radius `localConst Δ · log* ℓ(v)`.** -/
theorem listColour_ball {ψ ψ' : V → Finset ℕ}
    (hℓ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 (ℓ v) : ℕ) → ℓ' w = ℓ w)
    (hG : ∀ w x, G.edist v w < (localConst Δ * logStar1 (ℓ v) : ℕ) → (G'.Adj w x ↔ G.Adj w x))
    (hψ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 (ℓ v) : ℕ) → ψ' w = ψ w) :
    listColour Δ G' ℓ' ψ' v = listColour Δ G ℓ ψ v :=
  listColour_local (e := id) Δ (localMap_ball _ hℓ hG)
    (fun _ w hw _ => hψ w (le_self_add.trans hw)) (by simp)

/-- **Lemma 2.1 as stated, MIS**: for a label `ℓ(v) ≤ N` the radius `O(log* N)` is enough. -/
theorem mis_ball_of_le {N : ℕ} (hN : ℓ v ≤ N)
    (hℓ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 N : ℕ) → ℓ' w = ℓ w)
    (hG : ∀ w x, G.edist v w < (localConst Δ * logStar1 N : ℕ) → (G'.Adj w x ↔ G.Adj w x)) :
    v ∈ mis Δ G' ℓ' ↔ v ∈ mis Δ G ℓ := by
  have h : ((localConst Δ * logStar1 (ℓ v) : ℕ) : ℕ∞) ≤ (localConst Δ * logStar1 N : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (logStar1_mono hN)
  exact mis_ball Δ (fun w hw => hℓ w (hw.trans h)) fun w x hw => hG w x (hw.trans_le h)

/-- **Lemma 2.1 as stated, list colouring**: for `ℓ(v) ≤ N` the radius `O(log* N)` is enough. -/
theorem listColour_ball_of_le {N : ℕ} (hN : ℓ v ≤ N) {ψ ψ' : V → Finset ℕ}
    (hℓ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 N : ℕ) → ℓ' w = ℓ w)
    (hG : ∀ w x, G.edist v w < (localConst Δ * logStar1 N : ℕ) → (G'.Adj w x ↔ G.Adj w x))
    (hψ : ∀ w, G.edist v w ≤ (localConst Δ * logStar1 N : ℕ) → ψ' w = ψ w) :
    listColour Δ G' ℓ' ψ' v = listColour Δ G ℓ ψ v := by
  have h : ((localConst Δ * logStar1 (ℓ v) : ℕ) : ℕ∞) ≤ (localConst Δ * logStar1 N : ℕ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (logStar1_mono hN)
  exact listColour_ball Δ (fun w hw => hℓ w (hw.trans h)) (fun w x hw => hG w x (hw.trans_le h))
    fun w hw => hψ w (hw.trans h)

end Ball

section Iso

variable {G : SimpleGraph V} {G' : SimpleGraph V'} {ℓ : V → ℕ} {ℓ' : V' → ℕ}

/-- An isomorphism that keeps the labels sees everything. -/
theorem localMap_iso (φ : G ≃g G') (hℓ : ∀ v, ℓ' (φ v) = ℓ v) (i : ℕ) :
    LocalMap G G' ℓ ℓ' i φ fun _ _ => True :=
  ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial, fun _ v _ => hℓ v,
    fun _ _ _ _ h _ => φ.map_adj_iff.2 h, fun _ v w' _ h hw => ⟨φ.symm w', by
      rw [← φ.map_adj_iff, φ.apply_symm_apply]; exact h, by
      rw [← hℓ, φ.apply_symm_apply]; exact hw, φ.apply_symm_apply w'⟩⟩

/-- The MIS is invariant under isomorphisms. -/
theorem mis_iso (Δ : ℕ) (φ : G ≃g G') (hℓ : ∀ v, ℓ' (φ v) = ℓ v) (v : V) :
    φ v ∈ mis Δ G' ℓ' ↔ v ∈ mis Δ G ℓ :=
  mis_local Δ (localMap_iso φ hℓ _) trivial

/-- The list colouring is invariant under isomorphisms. -/
theorem listColour_iso (Δ : ℕ) (φ : G ≃g G') (hℓ : ∀ v, ℓ' (φ v) = ℓ v) {ψ : V → Finset ℕ}
    {ψ' : V' → Finset ℕ} (hψ : ∀ v, ψ' (φ v) = ψ v) (v : V) :
    listColour Δ G' ℓ' ψ' (φ v) = listColour Δ G ℓ ψ v :=
  listColour_local Δ (localMap_iso φ hℓ _) (fun _ w _ _ => hψ w) trivial

end Iso

/-! ## The integer line -/

/-- The graph `G^R[S]` of the integer line: two nodes of `S` at distance between `1` and `R` are
neighbours. Nodes outside `S` have no neighbours. -/
def linePower (R : ℕ) (S : Set ℤ) : SimpleGraph ℤ where
  Adj x y := x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ |x - y| ≤ R
  symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.1.symm, by rw [abs_sub_comm]; exact h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.2.2.1 rfl⟩

/-- Two labelled lines that agree, up to the shift or reflection `e`, within distance `R · r` of `v`:
the labels, and the sets `S`, `S'` at the nodes of class at most `i`. -/
theorem localMap_line {R : ℕ} {S S' : Set ℤ} {ℓ ℓ' : ℤ → ℕ} (e : ℤ ≃ ℤ)
    (he : ∀ x y, |e x - e y| = |x - y|) {v : ℤ} {r i : ℕ}
    (hℓ : ∀ x, |x - v| ≤ R * r → ℓ' (e x) = ℓ x)
    (hS : ∀ x, |x - v| ≤ R * r → logStar (ℓ x) ≤ i → (e x ∈ S' ↔ x ∈ S)) :
    LocalMap (linePower R S) (linePower R S') ℓ ℓ' i e
      fun k x => |x - v| + R * k ≤ R * r ∧ logStar (ℓ x) ≤ i := by
  have h0 : ∀ (k : ℕ) x, |x - v| + (R : ℤ) * k ≤ R * r → |x - v| ≤ R * r := by
    intro k x h
    have : (0 : ℤ) ≤ R * k := by positivity
    linarith
  have hop : ∀ (k : ℕ) x y, |x - v| + (R : ℤ) * (k + 1 : ℕ) ≤ R * r → |x - y| ≤ R →
      |y - v| + (R : ℤ) * k ≤ R * r := by
    intro k x y h hxy
    have h1 : |y - v| ≤ |y - x| + |x - v| := abs_sub_le y x v
    rw [abs_sub_comm y x] at h1
    push_cast at h
    linarith
  refine ⟨fun k x h => ⟨?_, h.2⟩, fun k x y h ha hy => ⟨hop k x y h.1 ha.2.2.2, hy⟩,
    fun k x h => hℓ x (h0 k x h.1), fun k x y h ha hy => ?_, fun k x y' h ha hy => ?_⟩
  · have h1 := h.1
    have : (0 : ℤ) ≤ R := by positivity
    push_cast at h1
    linarith
  · have hy0 := h0 k y (hop k x y h.1 ha.2.2.2)
    exact ⟨(hS x (h0 _ x h.1) h.2).2 ha.1, (hS y hy0 hy).2 ha.2.1, e.injective.ne ha.2.2.1, by
      rw [he]; exact ha.2.2.2⟩
  · obtain ⟨y, rfl⟩ := e.surjective y'
    have hd : |x - y| ≤ R := by rw [← he]; exact ha.2.2.2
    have hy0 := h0 k y (hop k x y h.1 hd)
    rw [hℓ y hy0] at hy
    exact ⟨y, ⟨(hS x (h0 _ x h.1) h.2).1 ha.1, (hS y hy0 hy).1 ha.2.1,
      fun hxy => ha.2.2.1 (congrArg e hxy), hd⟩, hy, rfl⟩

section Line

variable {R : ℕ} {S S' : Set ℤ} {ℓ ℓ' : ℤ → ℕ} (Δ : ℕ) (e : ℤ ≃ ℤ) {v : ℤ}

/-- **MIS of `G^R[S]` on the line**: membership of `v` depends only on the labels within distance
`R · localConst Δ · log* ℓ(v)`, and on `S` at the nodes there of class at most that of `v`; it is
invariant under shifts and reflections. -/
theorem mis_line (he : ∀ x y, |e x - e y| = |x - y|)
    (hℓ : ∀ x, |x - v| ≤ R * (localConst Δ * logStar1 (ℓ v) : ℕ) → ℓ' (e x) = ℓ x)
    (hS : ∀ x, |x - v| ≤ R * (localConst Δ * logStar1 (ℓ v) : ℕ) →
      logStar (ℓ x) ≤ logStar (ℓ v) → (e x ∈ S' ↔ x ∈ S)) :
    e v ∈ mis Δ (linePower R S') ℓ' ↔ v ∈ mis Δ (linePower R S) ℓ :=
  mis_local Δ (localMap_line e he hℓ hS) (by simp)

/-- **List colouring of `G^R[S]` on the line**, with the same dependence. -/
theorem listColour_line (he : ∀ x y, |e x - e y| = |x - y|) {ψ ψ' : ℤ → Finset ℕ}
    (hℓ : ∀ x, |x - v| ≤ R * (localConst Δ * logStar1 (ℓ v) : ℕ) → ℓ' (e x) = ℓ x)
    (hS : ∀ x, |x - v| ≤ R * (localConst Δ * logStar1 (ℓ v) : ℕ) →
      logStar (ℓ x) ≤ logStar (ℓ v) → (e x ∈ S' ↔ x ∈ S))
    (hψ : ∀ x, |x - v| ≤ R * (localConst Δ * logStar1 (ℓ v) : ℕ) →
      logStar (ℓ x) ≤ logStar (ℓ v) → ψ' (e x) = ψ x) :
    listColour Δ (linePower R S') ℓ' ψ' (e v) = listColour Δ (linePower R S) ℓ ψ v :=
  listColour_local Δ (localMap_line e he hℓ hS)
    (fun k x hx hi => hψ x (by
      have h1 := hx.1
      have : (0 : ℤ) ≤ R * k := by positivity
      linarith) hi) (by simp)

end Line

end

end MobilityMatters.Survey.Rendezvous.NodeLabels.LocalColouring
