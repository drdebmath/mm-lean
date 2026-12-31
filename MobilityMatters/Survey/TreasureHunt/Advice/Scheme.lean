module

public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-!
# Treasure hunt with advice: the advice string, the sectors and two graph facts (hub task #2977, R1)

The scheme half of `Advice/GraphCore.lean` ([Miller2015Tradeoffs] Thm 3.1, p.11, with the
fixed-width scheme of the FINDING note of #2977, 7 Dec 2026), in three parts.

* **The advice string** (`AdviceEncoding`): the width `b` in unary (`b` ones and a zero), then one
  block per level, a flag bit and `b` bits of a number below `2 ^ b` (least significant first);
  the decoder reads `b` (`advB`), the number of blocks (`advL`) and block `i` (`advBlock`).
* **Sectors** (`AdviceSector`): the ports `0, …, d - 1` of a node of degree `d` fall into `2 ^ b`
  sectors of `width b d = ⌈d / 2 ^ b⌉` consecutive ports; `sector b a d` lists sector `a` (the
  last one may list ports `≥ d`, which the walker skips).  `cost_le` and `bits_le` are the two
  inequalities of the scheme with `b = Nat.log 2 (D e / C) + 5`.
* **Graph facts** (`AdviceGraphFacts`): the port degrees sum to `2 e` (the port degree is the
  degree in `H` by `compat` and `nbr_inj`; then the handshake lemma), and a shortest path with its
  ports, `path i` at distance `i`.

One file for the three keeps the closure of `GraphCore.lean` small (check_closure.py).

| Source | Lean | Status |
|---|---|---|
| the advice string and its decoder | `bitsOf`, `bitsVal`, `encode`, `advB`, `advL`, `advBlock` | DEFINED |
| `bitsOf` has `k` bits and stands for `a mod 2^k`; the blocks after the width | `bitsOf_length`, `bitsVal_bitsOf`, `flatMap_length`, `flatMap_block`, `drop_encode` | PROVED |
| length `(b + 1)(L + 1)`; decoding the encoding | `encode_length`, `advB_encode`, `advL_encode`, `advBlock_encode` | PROVED |
| sector of a port | `width`, `sector`, `sector_length`, `mem_sector`, `sector_index_lt` | PROVED |
| `Σ ⌈deg v / 2^b⌉ ≤ 2 Σ deg v / 2^b` over the nodes of degree `≥ 2^b` | `width_mul_le`, `sum_width_le` | PROVED |
| cost `2 D max(1, 4e/2^b) - D ≤ C`; bits `(b+1)(D+1) ≤ 14 (D log(De/C) + log log e) + 14` | `cost_le`, `bits_le` | PROVED |
| `Σ_v deg v = 2 e`; a shortest path with its ports | `degree_sum`, `shortest_ports` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceEncoding

/-- The `k` low bits of `a`, least significant first. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, a => (a % 2 == 1) :: bitsOf k (a / 2)

/-- The number a word of bits stands for, least significant first. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | x :: l => (if x then 1 else 0) + 2 * bitsVal l

/-- The advice: `b` in unary, then a flag bit and `b` bits per block. -/
def encode (b : ℕ) (blocks : List (Bool × ℕ)) : List Bool :=
  List.replicate b true ++ false :: blocks.flatMap (fun x => x.1 :: bitsOf b x.2)

/-- The width `b` read off the advice. -/
def advB (s : List Bool) : ℕ := (s.takeWhile id).length

/-- The number of blocks read off the advice. -/
def advL (s : List Bool) : ℕ := (s.drop (advB s + 1)).length / (advB s + 1)

/-- Block `i` read off the advice: its flag and its number. -/
def advBlock (s : List Bool) (i : ℕ) : Bool × ℕ :=
  ((((s.drop (advB s + 1)).drop (i * (advB s + 1))).take (advB s + 1)).headD false,
    bitsVal (((s.drop (advB s + 1)).drop (i * (advB s + 1))).take (advB s + 1)).tail)

/-- `bitsOf k a` has `k` bits. -/
theorem bitsOf_length (k a : ℕ) : (bitsOf k a).length = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp [bitsOf, ih]

/-- `bitsOf k a` stands for `a mod 2 ^ k`. -/
theorem bitsVal_bitsOf (k a : ℕ) : bitsVal (bitsOf k a) = a % 2 ^ k := by
  induction k generalizing a with
  | zero => simp [bitsOf, bitsVal, Nat.mod_one]
  | succ k ih =>
    simp only [bitsOf, bitsVal, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one a with h | h <;> simp [h]

/-- The blocks after the unary width. -/
theorem flatMap_length (b : ℕ) (blocks : List (Bool × ℕ)) :
    (blocks.flatMap (fun x => x.1 :: bitsOf b x.2)).length = (b + 1) * blocks.length := by
  induction blocks with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, bitsOf_length]; ring

/-- Block `i` of the block part. -/
theorem flatMap_block (b : ℕ) (blocks : List (Bool × ℕ)) (i : ℕ) (hi : i < blocks.length) :
    (((blocks.flatMap (fun x => x.1 :: bitsOf b x.2)).drop (i * (b + 1))).take (b + 1)) =
      blocks[i].1 :: bitsOf b blocks[i].2 := by
  induction blocks generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    have hlen : (x.1 :: bitsOf b x.2).length = b + 1 := by simp [bitsOf_length]
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [hlen])]
      rw [List.take_of_length_le (by rw [hlen])]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      have : (i + 1) * (b + 1) = (x.1 :: bitsOf b x.2).length + i * (b + 1) := by
        rw [hlen]; ring
      rw [this, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, ih i hi']
      simp

/-- The advice has `(b + 1)(L + 1)` bits. -/
theorem encode_length (b : ℕ) (blocks : List (Bool × ℕ)) :
    (encode b blocks).length = (b + 1) * (blocks.length + 1) := by
  simp only [encode, List.length_append, List.length_replicate, List.length_cons, flatMap_length]
  ring

/-- The decoder reads the width. -/
theorem advB_encode (b : ℕ) (blocks : List (Bool × ℕ)) : advB (encode b blocks) = b := by
  unfold advB encode
  suffices hs : ∀ l : List Bool, (List.replicate b true ++ false :: l).takeWhile id = List.replicate b true by
    rw [hs, List.length_replicate]
  intro l
  induction b with
  | zero => simp
  | succ b ih => simp [List.replicate_succ, ih]

theorem drop_encode (b : ℕ) (blocks : List (Bool × ℕ)) :
    (encode b blocks).drop (b + 1) = blocks.flatMap (fun x => x.1 :: bitsOf b x.2) := by
  have : b + 1 = (List.replicate b true ++ [false]).length := by simp
  rw [this, encode, show List.replicate b true ++ false :: blocks.flatMap (fun x => x.1 :: bitsOf b x.2)
    = (List.replicate b true ++ [false]) ++ blocks.flatMap (fun x => x.1 :: bitsOf b x.2) by simp,
    List.drop_left]

/-- The decoder reads the number of blocks. -/
theorem advL_encode (b : ℕ) (blocks : List (Bool × ℕ)) :
    advL (encode b blocks) = blocks.length := by
  unfold advL
  rw [advB_encode, drop_encode, flatMap_length, Nat.mul_div_cancel_left _ (Nat.succ_pos b)]

/-- The decoder reads every block whose number is below `2 ^ b`. -/
theorem advBlock_encode (b : ℕ) (blocks : List (Bool × ℕ)) (h : ∀ x ∈ blocks, x.2 < 2 ^ b)
    (i : ℕ) (hi : i < blocks.length) : advBlock (encode b blocks) i = blocks[i] := by
  unfold advBlock
  rw [advB_encode, drop_encode, flatMap_block b blocks i hi]
  simp only [List.headD_cons, List.tail_cons, bitsVal_bitsOf]
  rw [Nat.mod_eq_of_lt (h _ (List.getElem_mem hi))]

end MobilityMatters.Survey.TreasureHunt.AdviceEncoding

namespace MobilityMatters.Survey.TreasureHunt.AdviceSector

/-- The width `⌈d / 2 ^ b⌉` of a sector. -/
def width (b d : ℕ) : ℕ := (d + 2 ^ b - 1) / 2 ^ b

/-- The ports of sector `a`: `a * width, …, a * width + width - 1`. -/
def sector (b a d : ℕ) : List ℕ := (List.range (width b d)).map (fun j => a * width b d + j)

/-- A sector has `width b d` ports. -/
theorem sector_length (b a d : ℕ) : (sector b a d).length = width b d := by
  simp [sector]

/-- A node with a port has a sector of positive width. -/
theorem width_pos {b d : ℕ} (hd : 0 < d) : 0 < width b d := by
  unfold width
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  exact Nat.div_pos (by omega) hP

/-- The sectors cover the ports. -/
theorem le_width_mul (b d : ℕ) : d ≤ 2 ^ b * width b d := by
  unfold width
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1 := Nat.div_add_mod (d + 2 ^ b - 1) (2 ^ b)
  have h2 := Nat.mod_lt (d + 2 ^ b - 1) hP
  omega

/-- A port lies in the sector of its index. -/
theorem mem_sector {b p d : ℕ} (hp : p < d) : p ∈ sector b (p / width b d) d := by
  have hw := width_pos (b := b) (show 0 < d by omega)
  simp only [sector, List.mem_map, List.mem_range]
  exact ⟨p % width b d, Nat.mod_lt _ hw, Nat.div_add_mod' p (width b d)⟩

/-- The index of the sector of a port is below `2 ^ b`. -/
theorem sector_index_lt {b p d : ℕ} (hp : p < d) : p / width b d < 2 ^ b := by
  have hw := width_pos (b := b) (show 0 < d by omega)
  rw [Nat.div_lt_iff_lt_mul hw]
  have := le_width_mul b d
  omega

/-- On a node of degree at least `2 ^ b`, a sector has at most `2 d / 2 ^ b` ports. -/
theorem width_mul_le {b d : ℕ} (hd : 2 ^ b ≤ d) : width b d * 2 ^ b ≤ 2 * d := by
  unfold width
  have := Nat.div_mul_le_self (d + 2 ^ b - 1) (2 ^ b)
  omega

/-- The sectors of the nodes of degree at least `2 ^ b`, one per node, have at most
`2 Σ deg / 2 ^ b` ports in all. -/
theorem sum_width_le {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (b : ℕ) :
    ∑ v ∈ s, (if 2 ^ b ≤ deg v then width b (deg v) else 0) ≤ 2 * (∑ v ∈ s, deg v) / 2 ^ b := by
  rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos b), Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  split_ifs with h
  · exact width_mul_le h
  · simp

/-- **The cost of the scheme** is at most `C`. -/
theorem cost_le (D e C : ℕ) (hD : 3 ≤ D) (hDC : D ≤ C) (hCe : C ≤ e) :
    2 * D * max 1 (4 * e / 2 ^ (Nat.log 2 (D * e / C) + 5)) - D ≤ C := by
  have hC : 0 < C := by omega
  set x := D * e / C with hxdef
  have hx : D ≤ x := (Nat.le_div_iff_mul_le hC).2 (Nat.mul_le_mul_left D hCe)
  have hxe : D * e < x * C + C := Nat.lt_div_mul_add hC
  have hP : 16 * x < 2 ^ (Nat.log 2 x + 5) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    rw [Nat.succ_eq_add_one] at this
    rw [show Nat.log 2 x + 5 = (Nat.log 2 x + 1) + 4 by ring, pow_add]
    norm_num
    omega
  set P := 2 ^ (Nat.log 2 x + 5) with hPdef
  set q := 4 * e / P with hqdef
  have hq : q * P ≤ 4 * e := Nat.div_mul_le_self _ _
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · rw [h0]; simp; omega
  · rw [max_eq_right hpos]
    have hlt : 2 * D * q < C := by
      by_contra hcon
      push Not at hcon
      have h1 : C * P ≤ 2 * D * q * P := Nat.mul_le_mul_right P hcon
      have h2 : 2 * D * q * P ≤ 8 * (D * e) := by
        calc 2 * D * q * P = 2 * D * (q * P) := by ring
          _ ≤ 2 * D * (4 * e) := Nat.mul_le_mul_left _ hq
          _ = 8 * (D * e) := by ring
      have h3 : 8 * (D * e) < 8 * (x * C + C) := by omega
      have h4 : 8 * (x * C + C) ≤ 16 * x * C := by nlinarith
      have h5 : 16 * x * C < P * C := Nat.mul_lt_mul_of_pos_right hP hC
      have : C * P < C * P := by
        calc C * P ≤ 2 * D * q * P := h1
          _ < P * C := by omega
          _ = C * P := Nat.mul_comm _ _
      exact lt_irrefl _ this
    omega

/-- **The length of the advice** is at most `14 (D log₂(De/C) + log₂ log₂ e) + 14`. -/
theorem bits_le (D e C : ℕ) (hD : 3 ≤ D) (hDC : D ≤ C) (hCe : C ≤ e) :
    (Nat.log 2 (D * e / C) + 5 + 1) * (D + 1) ≤
      14 * (D * Nat.log 2 (D * e / C) + Nat.log 2 (Nat.log 2 e)) + 14 := by
  have hC : 0 < C := by omega
  have hx : D ≤ D * e / C := (Nat.le_div_iff_mul_le hC).2 (Nat.mul_le_mul_left D hCe)
  have hl : 0 < Nat.log 2 (D * e / C) := Nat.log_pos (by norm_num) (by omega)
  set l := Nat.log 2 (D * e / C)
  nlinarith

end MobilityMatters.Survey.TreasureHunt.AdviceSector

namespace MobilityMatters.Survey.TreasureHunt.AdviceGraphFacts

open MobilityMatters.Assemble.GraphAgents

/-- The port degrees sum to twice the number of edges. -/
theorem degree_sum (w : GraphAgentInstance) : ∑ v, w.G.degree v = 2 * instanceEdges w := by
  let _ := w.hAdj
  have hdeg : ∀ v, w.G.degree v = w.H.degree v := by
    intro v
    have hle := w.G.degree_le v
    have himg : w.H.neighborFinset v =
        (Finset.univ : Finset (Fin (w.G.degree v))).image (fun i => w.G.nbr v (Fin.castLE hle i)) := by
      ext u
      rw [SimpleGraph.mem_neighborFinset, w.compat, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p.val, hp⟩, Finset.mem_univ _, rfl⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨Fin.castLE hle i, i.isLt, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, himg, Finset.card_image_of_injective,
      Finset.card_univ, Fintype.card_fin]
    intro i j hij
    by_contra hne
    exact w.G.nbr_inj v _ _ i.isLt j.isLt (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hij
  simp only [hdeg]
  exact SimpleGraph.sum_degrees_eq_twice_card_edges w.H

/-- A shortest path from `u` to a reachable `v ≠ u`, by its nodes and its ports. -/
theorem shortest_ports (w : GraphAgentInstance) (u v : Fin w.n) (h : w.H.Reachable u v)
    (hd : 0 < w.H.dist u v) :
    ∃ (path : ℕ → Fin w.n) (port : ℕ → Fin w.D), path 0 = u ∧ path (w.H.dist u v) = v ∧
      (∀ i ≤ w.H.dist u v, w.H.dist u (path i) = i) ∧
      ∀ i < w.H.dist u v, (port i).val < w.G.degree (path i) ∧
        w.G.nbr (path i) (port i) = path (i + 1) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have hex : ∀ i, ∃ q : Fin w.D, i < w.H.dist u v →
      q.val < w.G.degree (p.getVert i) ∧ w.G.nbr (p.getVert i) q = p.getVert (i + 1) := by
    intro i
    by_cases hi : i < w.H.dist u v
    · obtain ⟨q, hq⟩ := (w.compat _ _).1 (p.adj_getVert_succ (i := i) (by omega))
      exact ⟨q, fun _ => hq⟩
    · obtain ⟨q, _⟩ := (w.compat _ _).1 (p.adj_getVert_succ (i := 0) (by omega))
      exact ⟨q, fun h' => absurd h' hi⟩
  choose port hport using hex
  refine ⟨p.getVert, port, p.getVert_zero, ?_, ?_, fun i hi => hport i hi⟩
  · rw [← hp]; exact p.getVert_length
  · intro i hi
    apply le_antisymm
    · calc w.H.dist u (p.getVert i) ≤ (p.take i).length := SimpleGraph.dist_le _
        _ ≤ i := by rw [SimpleGraph.Walk.take_length]; exact min_le_left _ _
    · by_contra hcon
      push Not at hcon
      have hr : w.H.Reachable u (p.getVert i) := ⟨p.take i⟩
      obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      have := SimpleGraph.dist_le (q.append (p.drop i))
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.drop_length, hq] at this
      omega

end MobilityMatters.Survey.TreasureHunt.AdviceGraphFacts
