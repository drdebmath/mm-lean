module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesLowTheta

@[expose] public section

/-!
# Online exploration, variant `estimates`: a rule with ratio below `min(ϑ, 2)` on graphs that are not complete

Hub task #7502, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot
strategy that stays below `min(ϑ, 2)` on a class of graphs that are not complete and have unbounded diameter, not on all instances.

**Result.**  One rule, `sparseRule`, explores every instance with ratio at most `ϑ`, has the ratio of `lowTheta` on complete
graphs, and has ratio at most `(1 + Λ)/2` on every **chain of blocks that is not complete** with factor `Λ ≤ 3` (`SparseChain`; `sparseRule_ratio_le` asks `I.known.G ≠ ⊤`), for every number and every
size of the blocks.  This is below `min(ϑ, 2)` if `Λ < min(3, 2 ϑ - 1)`.

A chain of blocks is a graph whose nodes are divided into blocks `0, 1, …, D` such that

* the only links between blocks are bridges, from the exit of a block to the entry of the next one; `s` is the entry of the first
  block and `t` the exit of the last one;
* inside one block, any two announced intervals lie within the factor `Λ`.  Bridges may have any interval, and different blocks may
  have different scales;
* inside one block, a walk without repetitions from the entry, which has not used the exit, is never stuck (`free`).

Two families are given (`sparseKnown`), with one interval `[1, θ]` on every link: chains of complete blocks, and chains of
complete bipartite blocks with equal sides.  For every `θ` with `1 < θ < 3` the ratio on them is at most
`(1 + θ)/2 < min(θ, 2)` (`sparseRule_families`); for `θ = 2` it is `3/2`.  The distance from `s` to `t` is at least `D`, and the graphs
of the second family are bipartite.

## Which instances are missing

* Graphs that are not chains of blocks: a block with a side branch, two blocks joined by two links, `s` or `t` not at the ends.
* Blocks in which the nearest-node walk can get stuck, for example the `2 × 4` grid between opposite
  corners, and cycles in which entry and exit are not linked.
* Blocks in which two intervals differ by the factor `min(3, 2 ϑ - 1)` or more; so one interval for all links with `ϑ ≥ 3`.
* Complete graphs outside the classes of `EstimatesLowTheta`.

On these only the ratio `ϑ` is proved for this rule.

## The argument

The robot goes to the cheapest unvisited neighbour in its block other than the exit, then to the exit, then over the bridge.

* *The walk* (`SparseWalk`).  By `free` the robot visits all nodes of a block before its exit, so it repeats no node.
* *Projection* (`sparse_project`).  Map every node before block `j` to the entry of `j`, and every node after it to the exit.  An
  offline walk becomes a walk in block `j` from the entry to the exit through all its nodes.  What it pays in the
  different blocks and on the bridges adds up to its price (`sparse_split`).
* *One block* (`sparse_block`).  The charging lemma `lowTheta_charge` needs only the links of the graph: of two linked nodes of the
  block other than the exit, the one visited first pays at most the link.  So the argument of `lowTheta_band_ratio` holds in the block, complete
  or not, and gives the factor `(1 + Λ)/2`.
* *Bridges* (`sparse_cross`).  The robot uses every bridge once, and every offline walk uses it at least once.
* *One rule for all instances.*  The layout is read from the known data.  There are finitely many layouts, so one has the least
  factor (`sparse_exists_best`).

## Numerical test (not used in the proofs)

Worst ratio found at `θ = 2`, one interval for all links, weights `1` and `2` only, ties against the robot.  Up to 12 links all weights
were tried; above that a local search of 45 CPU-seconds was used, and its values are not upper limits.

| class, nearest-node rule (through visited nodes) | worst ratio |
|---|---|
| path with 5 nodes from end to end; tree with 7 nodes, `t` a leaf | 1; 1.667 |
| cycles with 5, 6, 7 nodes | 1.571, 1.667, 1.727 |
| grids `2 × 3`, `2 × 4`, `3 × 3` | 1.857, **2**, 1.700 |

| class, rule of this file | worst ratio |
|---|---|
| complete block with 5 nodes; two complete blocks with 4 nodes | 1.500; 1.286 |
| complete bipartite block `K₃,₃`; `K₄,₄`; two blocks `K₃,₃` | 1.400; 1.429; 1.364 |

Grids were dropped since the `2 × 4` grid reaches `2`.  Cycles were not pursued.  In a bipartite block the robot must choose among its
*neighbours* only: if it may also go to a node behind visited nodes, `K₃,₃` gives 1.6, above `3/2`.

## Status

| source | Lean | status |
|---|---|---|
| (none) projection of an offline walk to a block | `sparse_project` | PROVED (hypotheses: every link is mapped to one node or to a link that is not dearer; weights `≥ 0`) |
| (none) the nearest-node walk in one block | `sparse_block` | PROVED (hypotheses: the payments of the rule, `1 ≤ Λ ≤ 3`, links at least `m`, payments at most `Λ m`) |
| (none) the block rule explores, with ratio at most `(1 + Λ)/2` | `sparse_follows_solves`, `sparse_follows_ratio` | PROVED (hypotheses: `SparseChain`; for the ratio `Λ ≤ 3`) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `sparseRule` | `sparseRule_solves`, `sparseRule_ratio_le_vartheta` | PROVED (no hypothesis: every instance) |
| (none) the rule keeps the ratio of `lowTheta` on complete graphs | `sparseRule_complete` | PROVED (hypothesis: complete graph) |
| (none) ratio at most `(1 + Λ)/2` on chains of blocks | `sparseRule_ratio_le` | PROVED (hypotheses: not complete, `SparseChain`, `Λ ≤ 3`) |
| (none) ratio below `min(ϑ, 2)` on chains of blocks | `sparseRule_lt` | PROVED (hypotheses: not complete, `SparseChain`, `Λ < 3`, `Λ < 2 ϑ - 1`) |
| (none) the two families are chains of blocks | `sparseKnown_chain`, `sparseBlocks_free` | PROVED (hypotheses: `k ≥ 2`, `θ ≥ 1`; `k` even for bipartite blocks) |
| (none) ratio at most `(1 + θ)/2 < min(θ, 2)` on both families, distance from `s` to `t` at least `D` | `sparseRule_families` | PROVED (hypotheses: `1 < θ < 3`, `k ≥ 2`, `D ≥ 1`; `k` even for bipartite blocks) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Item (1) of the brief, a lower bound above the known ones: not attempted.
* Item (3) of the brief, a strategy below `min(ϑ, 2)` on ALL instances for some `ϑ`: not reached.
* Whether `(1 + Λ)/2` is best possible on chains of blocks.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta

/-! ## Weights of walks -/

section Walks

variable {V : Type}

/-- The weight of a walk is additive in the link weights. -/
theorem sparse_walkWeight_add (f g : Sym2 V → ℝ) : ∀ l : List V,
    walkWeight (fun e => f e + g e) l = walkWeight f l + walkWeight g l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: l => by
    have := sparse_walkWeight_add f g (b :: l)
    simp only [walkWeight] at this ⊢
    rw [this]; ring

/-- The weight of a walk for a finite sum of link weights. -/
theorem sparse_walkWeight_sum {ι : Type} (S : Finset ι) (f : ι → Sym2 V → ℝ) : ∀ l : List V,
    walkWeight (fun e => ∑ j ∈ S, f j e) l = ∑ j ∈ S, walkWeight (f j) l
  | [] => by simp [walkWeight]
  | [_] => by simp [walkWeight]
  | a :: b :: l => by
    have := sparse_walkWeight_sum S f (b :: l)
    simp only [walkWeight] at this ⊢
    rw [this, Finset.sum_add_distrib]

/-- A walk from a level at most `j` to a level above `j` pays for a link that crosses. -/
theorem sparse_cross {R : V → V → Prop} {g : Sym2 V → ℝ} {lev : V → ℕ} {j : ℕ} {q : ℝ}
    (h0 : ∀ a b, R a b → 0 ≤ g s(a, b)) (hq : ∀ a b, R a b → lev a ≤ j → j < lev b → q ≤ g s(a, b)) (y : V)
    (hy : j < lev y) : ∀ (l : List V) (x : V), lev x ≤ j → (x :: l).getLast? = some y → (x :: l).IsChain R →
      q ≤ walkWeight g (x :: l)
  | [], x, hx, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    omega
  | b :: l, x, hx, hl, hc => by
    have hc' := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hl
    have e : walkWeight g (x :: b :: l) = g s(x, b) + walkWeight g (b :: l) := rfl
    rw [e]
    by_cases hb : lev b ≤ j
    · linarith [sparse_cross h0 hq y hy l b hb hl hc'.2, h0 x b hc'.1]
    · linarith [walkWeight_nonneg h0 _ hc'.2, hq x b hc'.1 hx (not_le.1 hb)]

/-- **Projection of a walk.**  If `π` maps every link to one node or to a link of `R'` that is not dearer, then it maps a walk to
a walk along `R'` that is not dearer, after repetitions are removed. -/
theorem sparse_project {R R' : V → V → Prop} {f g : Sym2 V → ℝ} {π : V → V}
    (h0 : ∀ a b, R a b → 0 ≤ g s(a, b))
    (h : ∀ a b, R a b → π a ≠ π b → R' (π a) (π b) ∧ f s(π a, π b) ≤ g s(a, b)) (y : V) :
    ∀ (l : List V) (x : V), (x :: l).getLast? = some y → (x :: l).IsChain R →
      ∃ l', (π x :: l').getLast? = some (π y) ∧ (π x :: l').IsChain R' ∧
        (∀ v ∈ x :: l, π v ∈ π x :: l') ∧ (∀ v ∈ π x :: l', ∃ u, π u = v) ∧
        walkWeight f (π x :: l') ≤ walkWeight g (x :: l)
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    exact ⟨[], by simp, by simp, by simp, by simp, by simp [walkWeight]⟩
  | b :: l, x, hl, hc => by
    have hc' := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hl
    obtain ⟨l', h1, h2, h3, h4, h5⟩ := sparse_project h0 h y l b hl hc'.2
    have e : walkWeight g (x :: b :: l) = g s(x, b) + walkWeight g (b :: l) := rfl
    by_cases hx : π x = π b
    · rw [hx]
      refine ⟨l', h1, h2, fun v hv => ?_, h4, by rw [e]; linarith [h0 x b hc'.1]⟩
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [hx]; simp
      · exact h3 v hv
    · obtain ⟨g1, g2⟩ := h x b hc'.1 hx
      refine ⟨π b :: l', by rwa [List.getLast?_cons_cons], List.isChain_cons_cons.2 ⟨g1, h2⟩, fun v hv => ?_, fun v hv => ?_, ?_⟩
      · rcases List.mem_cons.1 hv with rfl | hv
        · simp
        · exact List.mem_cons_of_mem _ (h3 v hv)
      · rcases List.mem_cons.1 hv with rfl | hv
        · exact ⟨x, rfl⟩
        · exact h4 v hv
      · rw [e]
        have e' : walkWeight f (π x :: π b :: l') = f s(π x, π b) + walkWeight f (π b :: l') := rfl
        rw [e']; linarith

/-- The payments along a walk without repetitions: node `z` pays the link by which the walk leaves it. -/
theorem sparse_order [DecidableEq V] {d : Sym2 V → ℝ} {t : V} : ∀ (l : List V) (x : V),
    (x :: l).Nodup → (x :: l).getLast? = some t →
    ∃ α : V → ℝ, walkWeight d (x :: l) = ∑ z ∈ (x :: l).toFinset.erase t, α z ∧
      ∀ z ∈ x :: l, z ≠ t → ∃ l₁ y l₂, x :: l = l₁ ++ z :: y :: l₂ ∧ α z = d s(z, y)
  | [], x, _, hlast => by
    obtain rfl : x = t := by simpa using hlast
    exact ⟨fun _ => 0, by simp [walkWeight], fun z hz h => absurd (by simpa using hz) h⟩
  | y :: l, x, hnd, hlast => by
    have hxn : x ∉ y :: l := (List.nodup_cons.1 hnd).1
    have hlast' : (y :: l).getLast? = some t := by rwa [List.getLast?_cons_cons] at hlast
    have hxt : x ≠ t := by
      rintro rfl
      exact hxn (List.mem_of_getLast? hlast')
    obtain ⟨α, h1, h2⟩ := sparse_order (d := d) l y (List.nodup_cons.1 hnd).2 hlast'
    have hne : ∀ z ∈ y :: l, z ≠ x := fun z hz h => hxn (h ▸ hz)
    refine ⟨fun z => if z = x then d s(x, y) else α z, ?_, ?_⟩
    · have hx' : x ∉ (y :: l).toFinset.erase t := fun h =>
        hxn (List.mem_toFinset.1 (Finset.mem_of_mem_erase h))
      rw [List.toFinset_cons (a := x), Finset.erase_insert_of_ne hxt, Finset.sum_insert hx']
      have : ∑ z ∈ (y :: l).toFinset.erase t, (if z = x then d s(x, y) else α z) =
          ∑ z ∈ (y :: l).toFinset.erase t, α z :=
        Finset.sum_congr rfl (fun z hz =>
          ite_eq_right (hne z (List.mem_toFinset.1 (Finset.mem_of_mem_erase hz))))
      rw [this, ← h1, ite_eq_left rfl]
      rfl
    · intro z hz hzt
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨[], y, l, rfl, ite_eq_left rfl⟩
      · obtain ⟨l₁, y', l₂, e, h⟩ := h2 z hz hzt
        exact ⟨x :: l₁, y', l₂, by rw [e]; rfl, by simp only [ite_eq_right (hne z hz)]; exact h⟩

/-- Of two nodes of a walk without repetitions, one is not before the other. -/
theorem sparse_before [DecidableEq V] {H l₁ l₂ m₁ m₂ : List V} {a b : V} (hnd : H.Nodup)
    (h1 : H = l₁ ++ a :: m₁) (h2 : H = l₂ ++ b :: m₂) : b ∉ l₁ ∨ a ∉ l₂ := by
  have key : ∀ (l m : List V) (z : V), (l ++ z :: m).Nodup → (l ++ z :: m).idxOf z = l.length := by
    intro l m z h
    have hz : z ∉ l := fun hz => (List.nodup_append.1 h).2.2 z hz z (by simp) rfl
    rw [List.idxOf_append_of_notMem hz, List.idxOf_cons_self, Nat.add_zero]
  by_contra hc
  push Not at hc
  have e1 : H.idxOf a = l₁.length := by rw [h1]; exact key _ _ _ (h1 ▸ hnd)
  have e2 : H.idxOf b = l₂.length := by rw [h2]; exact key _ _ _ (h2 ▸ hnd)
  have e3 : H.idxOf b < l₁.length := by
    rw [h1, List.idxOf_append_of_mem hc.1]; exact List.idxOf_lt_length_iff.2 hc.1
  have e4 : H.idxOf a < l₂.length := by
    rw [h2, List.idxOf_append_of_mem hc.2]; exact List.idxOf_lt_length_iff.2 hc.2
  omega

/-- **One block.**  Payments `c` of a nearest-node walk in a block `B` with entry `E` and exit `X`, all links in the band
`[m, Λ m]`, `Λ ≤ 3`, against any walk in the block from `E` to `X` through all its nodes: factor `(1 + Λ)/2`.  This is the argument of
`lowTheta_band_ratio`; the graph need not be complete. -/
theorem sparse_block [DecidableEq V] {B : Finset V} {c : V → ℝ} {w : Sym2 V → ℝ} {R : V → V → Prop} {E X : V}
    {m Λ : ℝ} (hm : 0 < m) (hΛ : 1 ≤ Λ) (hΛ3 : Λ ≤ 3) (hEX : E ≠ X) (hEB : E ∈ B) (hXB : X ∈ B)
    (hw : ∀ a b, R a b → m ≤ w s(a, b)) (hcX : c X = 0)
    (hcb : ∀ z ∈ B, z ≠ X → m ≤ c z ∧ c z ≤ Λ * m)
    (hR : ∀ a b, R a b → a ≠ b ∧ a ∈ B ∧ b ∈ B)
    (hpair : ∀ a b, R a b → a ≠ X → b ≠ X → c a ≤ w s(a, b) ∨ c b ≤ w s(a, b))
    (hE : ∀ z, R E z → z ≠ X → c E ≤ w s(E, z)) (hEy : ∃ y ∈ B, y ≠ E ∧ c E = w s(E, y))
    {l : List V} (ht : (E :: l).getLast? = some X) (hc : (E :: l).IsChain R) (hall : ∀ v, v ∈ E :: l ↔ v ∈ B) :
    ∑ z ∈ B, c z ≤ (1 + Λ) / 2 * walkWeight w (E :: l) := by
  have hB : (E :: l).toFinset = B := by ext v; rw [List.mem_toFinset, hall]
  let x : V → ℝ := fun z => if z ∈ B ∧ z ≠ X then c z - m else 0
  have xX : x X = 0 := by simp [x]
  have xn : ∀ z ∈ B, z ≠ X → x z = c z - m := fun z hz hzX => ite_eq_left ⟨hz, hzX⟩
  have x0 : ∀ z, 0 ≤ x z := by
    intro z
    by_cases hz : z ∈ B ∧ z ≠ X
    · rw [xn z hz.1 hz.2]; linarith [(hcb z hz.1 hz.2).1]
    · exact (ite_eq_right hz).ge
  have hcard : 1 ≤ B.card := Finset.card_pos.2 ⟨E, hEB⟩
  have xsum : ∑ z ∈ B, x z = ∑ z ∈ B, c z - B.card * m + m := by
    rw [← Finset.add_sum_erase B x hXB, ← Finset.add_sum_erase B c hXB, xX, hcX,
      Finset.sum_congr rfl (fun z hz => xn z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hXB, nsmul_eq_mul, Nat.cast_sub hcard]
    push_cast; ring
  have hp : ∀ a b, R a b → x a + x b ≤ (Λ - 2) * m + 1 * w s(a, b) := by
    intro a b hab
    obtain ⟨hne, haB, hbB⟩ := hR a b hab
    have h3 := hw a b hab
    by_cases ha : a = X
    · have hb' : b ≠ X := fun h => hne (ha.trans h.symm)
      have : x a = 0 := by rw [ha, xX]
      rw [this, xn b hbB hb']; linarith [(hcb b hbB hb').2]
    by_cases hb' : b = X
    · have : x b = 0 := by rw [hb', xX]
      rw [this, xn a haB ha]; linarith [(hcb a haB ha).2]
    rw [xn a haB ha, xn b hbB hb']
    rcases hpair a b hab ha hb' with h | h <;> linarith [(hcb a haB ha).2, (hcb b hbB hb').2]
  have k0 := lowTheta_charge (f := fun e => (Λ - 2) * m + 1 * w e) hp X l E ht hc
  have k1 := lowTheta_sum_le x0 (E :: l)
  rw [hB, xsum] at k1
  rw [lowTheta_walkWeight_affine, xX, xn E hEB hEX] at k0
  have hl' : (B.card : ℝ) ≤ l.length + 1 := by
    have h := List.toFinset_card_le (E :: l)
    rw [hB] at h
    exact_mod_cast h
  cases l with
  | nil => exact absurd (by simpa using ht) hEX
  | cons p l =>
    rw [List.isChain_cons_cons] at hc
    have k2 := length_le_walkWeight hw (p :: l) (by simp) hc.2
    have hWe : walkWeight w (E :: p :: l) = w s(E, p) + walkWeight w (p :: l) := rfl
    simp only [List.length_cons] at k0 k2 hl'
    push_cast at k0 k2 hl'
    have hsp := hw _ _ hc.1
    rw [hWe] at k0 ⊢
    generalize walkWeight w (p :: l) = W at *
    have hnm : (B.card : ℝ) * m ≤ ((l.length : ℝ) + 1 + 1) * m := mul_le_mul_of_nonneg_right hl' hm.le
    have hpos : 0 ≤ (Λ - 1) * (w s(E, p) + W - ((l.length : ℝ) + 1) * m) :=
      mul_nonneg (sub_nonneg.2 hΛ) (by linarith)
    by_cases hfirst : c E ≤ w s(E, p)
    · nlinarith [hpos]
    · have hpt : p = X := by
        by_contra hp'
        exact hfirst (hE p hc.1 hp')
      have hlt : X ∈ l := by
        cases l with
        | nil =>
          exfalso
          obtain ⟨y, hyB, hy, e⟩ := hEy
          have hy' : y = p := by
            have := (hall y).2 hyB
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            exact this.resolve_left hy
          exact hfirst (by rw [e, hy'])
        | cons q l =>
          rw [List.getLast?_cons_cons, List.getLast?_cons_cons] at ht
          exact List.mem_of_getLast? ht
      have hn2 : B.card ≤ l.length + 1 := by
        have h1 := List.toFinset_card_le (E :: l)
        have h2 : (E :: l).toFinset = B := by
          rw [← hB]
          ext v
          simp only [List.mem_toFinset, List.mem_cons, hpt]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr (h ▸ hlt)
            · exact Or.inr h
        rw [h2] at h1
        simpa using h1
      have hn3 : (B.card : ℝ) * m ≤ ((l.length : ℝ) + 1) * m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn2) hm.le
      have h5 := (hcb _ hEB hEX).2
      nlinarith [hpos, mul_nonneg (sub_nonneg.2 hΛ3) hm.le]

end Walks

/-! ## Chains of blocks -/

/-- **A layout**: every node gets a level (the number of its block), the entry of its block and the exit of its block. -/
structure SparseLayout (n : ℕ) where
  lay : Fin n → Fin n
  en : Fin n → Fin n
  ex : Fin n → Fin n

/-- The level as a natural number. -/
def SparseLayout.lev {n : ℕ} (C : SparseLayout n) (a : Fin n) : ℕ := (C.lay a).val

/-- There are finitely many layouts. -/
theorem sparseLayout_finite (n : ℕ) : Finite (SparseLayout n) :=
  Finite.of_injective (fun C : SparseLayout n => (C.lay, C.en, C.ex)) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

/-- **A chain of blocks with factor `Λ`.**  The blocks are the levels.  The only links between blocks are bridges from the exit of a
block to the entry of the next one.  `s` is the entry of the first block, `t` the exit of the last one.  Inside one block all
announced intervals lie within a factor `Λ`; bridges and different blocks are not compared.  `free` says that a walk without
repetitions from the entry, which has not used the exit, is never stuck: it can go to a new node of the block, and to the exit only
when nothing else is left.  Complete blocks have this property, and so do complete bipartite blocks with equal sides. -/
structure SparseChain (K : Known) (C : SparseLayout K.n) (Λ : ℝ) : Prop where
  one_le : 1 ≤ Λ
  lev_en : ∀ v, C.lev (C.en v) = C.lev v
  lev_ex : ∀ v, C.lev (C.ex v) = C.lev v
  en_eq : ∀ a b, C.lev a = C.lev b → C.en a = C.en b
  ex_eq : ∀ a b, C.lev a = C.lev b → C.ex a = C.ex b
  en_s : C.en K.s = K.s
  ex_t : C.ex K.t = K.t
  s_first : ∀ v, C.lev K.s ≤ C.lev v
  t_last : ∀ v, C.lev v ≤ C.lev K.t
  cross : ∀ a b, K.G.Adj a b → C.lev a < C.lev b → C.lev b = C.lev a + 1 ∧ C.ex a = a ∧ C.en b = b
  next : ∀ v, C.ex v = v → v ≠ K.t → ∃ y, K.G.Adj v y ∧ C.lev y = C.lev v + 1
  single : ∀ v, C.en v = C.ex v → ∀ z, C.lev z = C.lev v → z = C.ex v
  band : ∀ a b a' b', K.G.Adj a b → K.G.Adj a' b' → C.lev a = C.lev b → C.lev a' = C.lev a → C.lev b' = C.lev a →
    K.hi s(a, b) ≤ Λ * K.lo s(a', b')
  free : ∀ v (h : List (Fin K.n)), h.Nodup → h.IsChain K.G.Adj → (∀ z ∈ h, C.lev z = C.lev v) →
    h.head? = some (C.en v) → h.getLast? = some v → C.ex v ∉ h →
      ∃ y, y ∉ h ∧ C.lev y = C.lev v ∧ K.G.Adj v y ∧ (y = C.ex v → ∀ z, C.lev z = C.lev v → z ∈ h ∨ z = C.ex v)

/-- A link changes the level by at most one, so a walk needs a link for every block that it passes. -/
theorem SparseChain.lev_walk {K : Known} {C : SparseLayout K.n} {Λ : ℝ} (hC : SparseChain K C Λ) {a b : Fin K.n}
    (p : K.G.Walk a b) : C.lev b ≤ C.lev a + p.length := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    have h1 : C.lev v ≤ C.lev u + 1 := by
      by_contra hc
      have := (hC.cross u v h (by omega)).1
      omega
    rw [SimpleGraph.Walk.length_cons]
    omega

/-- Among all layouts of a graph as a chain of blocks there is one with the least factor. -/
theorem sparse_exists_best {K : Known} (h : ∃ C Λ, SparseChain K C Λ) :
    ∃ C Λ, SparseChain K C Λ ∧ ∀ C' Λ', SparseChain K C' Λ' → Λ ≤ Λ' := by
  classical
  have := sparseLayout_finite K.n
  let g : SparseLayout K.n → ℝ := fun C => sInf {Λ | SparseChain K C Λ}
  have hbdd : ∀ C, BddBelow {Λ | SparseChain K C Λ} := fun C => ⟨1, fun Λ h => h.one_le⟩
  have hg : ∀ C, (∃ Λ, SparseChain K C Λ) → SparseChain K C (g C) := by
    rintro C ⟨Λ, hC⟩
    have hne : {Λ | SparseChain K C Λ}.Nonempty := ⟨Λ, hC⟩
    refine { hC with one_le := le_csInf hne fun Λ h => h.one_le, band := ?_ }
    intro a b a' b' h1 h2 h3 h4 h5
    have hp := K.lo_pos _ ((SimpleGraph.mem_edgeSet _).2 h2)
    rw [← div_le_iff₀ hp]
    exact le_csInf hne fun Λ h => (div_le_iff₀ hp).2 (h.band a b a' b' h1 h2 h3 h4 h5)
  obtain ⟨C₀, Λ₀, h₀⟩ := h
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image {C | ∃ Λ, SparseChain K C Λ} g (Set.toFinite _) ⟨C₀, Λ₀, h₀⟩
  exact ⟨C, g C, hg C hC, fun C' Λ' h' => (hmin C' ⟨Λ', h'⟩).trans (csInf_le (hbdd C') h')⟩

/-! ## The rule on a chain of blocks -/

open Classical in
/-- **The next node on a chain of blocks**, for a robot at `x`: the cheapest unvisited neighbour in the own block other than its exit; if
there is none, the exit of the block; from the exit, the entry of the next block.  Only revealed weights are read. -/
noncomputable def sparseNextAt (K : Known) (C : SparseLayout K.n) (v : View K) (x : Fin K.n) : Fin K.n :=
  if h : (Finset.univ.filter fun y => y ∉ v.walk ∧ K.G.Adj x y ∧ C.lev y = C.lev x ∧ y ≠ C.ex x).Nonempty then
    Classical.choose (Finset.exists_min_image _ (fun y => (v.revealed s(x, y)).getD 0) h)
  else if x ≠ C.ex x then C.ex x
  else if h : ∃ y, K.G.Adj x y ∧ C.lev y = C.lev x + 1 then Classical.choose h
  else x

/-- The next node for a robot that stands at the end of its walk. -/
noncomputable def sparseNext (K : Known) (C : SparseLayout K.n) (v : View K) : Fin K.n :=
  sparseNextAt K C v (v.walk.getLastD K.s)

/-- A move of the rule from `a` to `b`, after the nodes `l` and `a`. -/
def SparseMove (I : Instance) (C : SparseLayout I.known.n) (l : List (Fin I.known.n)) (a b : Fin I.known.n) : Prop :=
  I.known.G.Adj a b ∧
    (a ≠ C.ex a → C.lev b = C.lev a ∧ ∀ z, z ∉ l → z ≠ a → I.known.G.Adj a z → C.lev z = C.lev a → z ≠ C.ex a →
      I.w s(a, b) ≤ I.w s(a, z)) ∧
    (a = C.ex a → C.lev b = C.lev a + 1)

/-- **The invariant**: the walk `h` repeats no node and stands at `v`; the blocks before the block of `v` are finished, and the walk in
the block of `v` started at its entry. -/
structure SparseWalk (I : Instance) (C : SparseLayout I.known.n) (h : List (Fin I.known.n)) (v : Fin I.known.n) : Prop where
  head : h.head? = some I.known.s
  nodup : h.Nodup
  chain : h.IsChain I.known.G.Adj
  last : h.getLast? = some v
  move : ∀ l₁ a b l₂, h = l₁ ++ a :: b :: l₂ → SparseMove I C l₁ a b
  first : ∀ l₁ a l₂, h = l₁ ++ a :: l₂ → a = C.en a → ∀ z ∈ l₁, C.lev z < C.lev a
  block : ∃ pre blk, h = pre ++ blk ∧ (∀ z, z ∈ pre ↔ C.lev z < C.lev v) ∧ blk.head? = some (C.en v) ∧
    (∀ z ∈ blk, C.lev z = C.lev v) ∧ (v ≠ C.ex v → C.ex v ∉ blk) ∧
    (v = C.ex v → ∀ z, C.lev z = C.lev v → z ∈ blk)

/-- The choice of the rule, in terms of the true weights. -/
theorem sparseNext_spec {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ)
    {h : List (Fin I.known.n)} {v : Fin I.known.n} (H : SparseWalk I C h v) (hv : v ≠ I.known.t) :
    sparseNext I.known C (view I h) ∉ h ∧ SparseMove I C (h.erase v) v (sparseNext I.known C (view I h)) ∧
      (v ≠ C.ex v → sparseNext I.known C (view I h) = C.ex v → ∀ z, C.lev z = C.lev v → z ∈ h ∨ z = C.ex v) := by
  classical
  have hvh : v ∈ h := List.mem_of_getLast? H.last
  have hl : (view I h).walk.getLastD I.known.s = v := by
    show h.getLastD I.known.s = v
    rw [List.getLastD_eq_getLast?, H.last]; rfl
  have hrev : ∀ x, ((view I h).revealed s(v, x)).getD 0 = I.w s(v, x) := by
    intro x
    show (revealed I h s(v, x)).getD 0 = _
    unfold revealed
    rw [ite_eq_left ⟨v, hvh, by simp⟩]
    rfl
  have herase : ∀ z, z ∉ h.erase v → z ≠ v → z ∉ h := fun z hz hzv hzh => hz ((List.mem_erase_of_ne hzv).2 hzh)
  obtain ⟨pre, blk, e, b1, b2, b3, b4, b5⟩ := H.block
  have hblk : ∀ z, C.lev z = C.lev v → (z ∈ h ↔ z ∈ blk) := by
    intro z hz
    rw [e, List.mem_append, b1]
    constructor
    · rintro (h | h)
      · omega
      · exact h
    · exact Or.inr
  have hdef : sparseNext I.known C (view I h) = sparseNextAt I.known C (view I h) v := by
    unfold sparseNext
    rw [hl]
  unfold sparseNextAt at hdef
  by_cases hU : (Finset.univ.filter fun x => x ∉ (view I h).walk ∧ I.known.G.Adj v x ∧ C.lev x = C.lev v ∧
      x ≠ C.ex v).Nonempty
  · rw [dite_eq_left hU] at hdef
    have hspec := Classical.choose_spec (Finset.exists_min_image _
      (fun x => ((view I h).revealed s(v, x)).getD 0) hU)
    rw [← hdef] at hspec
    generalize sparseNext I.known C (view I h) = u at *
    obtain ⟨hmem, hmin⟩ := hspec
    obtain ⟨-, m1, m2, m3, m4⟩ := Finset.mem_filter.1 hmem
    have hvx : v ≠ C.ex v := by
      intro hvx
      exact m1 ((hblk u m3).2 (b5 hvx u m3))
    refine ⟨m1, ⟨m2, fun _ => ⟨m3, fun z hz hzv ha hlz hzx => ?_⟩, fun h => absurd h hvx⟩, fun _ h => absurd h m4⟩
    have := hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, herase z hz hzv, ha, hlz, hzx⟩)
    simpa only [hrev] using this
  · rw [dite_eq_right hU] at hdef
    have hnone : ∀ z, z ∉ h → I.known.G.Adj v z → C.lev z = C.lev v → z = C.ex v := by
      intro z h1 h2 h3
      by_contra h4
      exact hU ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
    by_cases hvx : v = C.ex v
    · rw [ite_eq_right (not_not.2 hvx), dite_eq_left (hC.next v hvx.symm hv)] at hdef
      have hspec := Classical.choose_spec (hC.next v hvx.symm hv)
      rw [← hdef] at hspec
      generalize sparseNext I.known C (view I h) = u at *
      refine ⟨fun hu => ?_, ⟨hspec.1, fun h => absurd hvx h, fun _ => hspec.2⟩, fun h => absurd hvx h⟩
      rw [e, List.mem_append, b1] at hu
      rcases hu with hu | hu
      · omega
      · have := b3 u hu
        omega
    · rw [ite_eq_left hvx] at hdef
      have hnd : blk.Nodup := (List.nodup_append.1 (e ▸ H.nodup)).2.1
      have hch : blk.IsChain I.known.G.Adj := (List.isChain_append.1 (e ▸ H.chain)).2.1
      have hbl : blk.getLast? = some v := by
        have hne : blk ≠ [] := by rintro rfl; simp at b2
        have := H.last
        rwa [e, List.getLast?_append_of_ne_nil _ hne] at this
      obtain ⟨y, y1, y2, y3, y4⟩ := hC.free v blk hnd hch b3 b2 hbl (b4 hvx)
      have hy : y = C.ex v := hnone y (fun hy => y1 ((hblk y y2).1 hy)) y3 y2
      rw [hdef]
      subst hy
      refine ⟨fun hy => y1 ((hblk _ y2).1 hy), ⟨y3, fun _ => ⟨y2, fun z hz hzv ha hlz hzx => ?_⟩, fun h => absurd h hvx⟩, fun _ _ z hz => ?_⟩
      · exact absurd (hnone z (herase z hz hzv) ha hlz) hzx
      · exact (y4 rfl z hz).imp_left (hblk z hz).2

/-- The walk at the start. -/
theorem sparseWalk_start {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ) :
    SparseWalk I C [I.known.s] I.known.s where
  head := rfl
  nodup := by simp
  chain := by simp
  last := rfl
  move := by
    intro l₁ a b l₂ h
    have := congrArg List.length h
    simp at this
    omega
  first := by
    intro l₁ a l₂ h _ z hz
    have := congrArg List.length h
    have := List.length_pos_of_mem hz
    simp at *
    omega
  block := by
    refine ⟨[], [I.known.s], rfl, fun z => ?_, by simp [hC.en_s], by simp, fun h => by simpa using h.symm, fun h z hz => ?_⟩
    · have := hC.s_first z
      simp only [List.not_mem_nil, false_iff]
      omega
    · have := hC.single I.known.s (hC.en_s.trans h) z hz
      rw [this, ← h]; simp

/-- One step of the rule before it reaches `t`. -/
theorem sparseWalk_step {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ)
    {h : List (Fin I.known.n)} {v : Fin I.known.n} (H : SparseWalk I C h v) (hv : v ≠ I.known.t) :
    SparseWalk I C (h ++ [sparseNext I.known C (view I h)]) (sparseNext I.known C (view I h)) := by
  classical
  obtain ⟨h1, h2, h3⟩ := sparseNext_spec hC H hv
  generalize sparseNext I.known C (view I h) = u at *
  have hvh : v ∈ h := List.mem_of_getLast? H.last
  obtain ⟨pre, blk, e, b1, b2, b3, b4, b5⟩ := H.block
  have henh : C.en v ∈ h := by
    rw [e]; exact List.mem_append_right _ (List.mem_of_head? b2)
  have hle : ∀ z ∈ h, C.lev z ≤ C.lev v := by
    intro z hz
    rw [e, List.mem_append, b1] at hz
    rcases hz with hz | hz
    · exact hz.le
    · exact (b3 z hz).le
  refine ⟨?_, ?_, ?_, by simp, ?_, ?_, ?_⟩
  · rw [List.head?_append, H.head]; rfl
  · exact List.nodup_append.2 ⟨H.nodup, by simp, by
      intro a ha b hb
      obtain rfl : b = u := by simpa using hb
      exact fun h => h1 (h ▸ ha)⟩
  · refine List.isChain_append.2 ⟨H.chain, by simp, ?_⟩
    intro x hx y hy
    rw [H.last] at hx
    obtain rfl : v = x := by simpa using hx
    obtain rfl : u = y := by simpa using hy
    exact h2.1
  · intro l₁ a b l₂ he
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l', c, rfl⟩
    · have he' : h ++ [u] = (l₁ ++ [a]) ++ [b] := by rw [he]; simp
      obtain ⟨hh, hu⟩ := List.append_inj' he' rfl
      obtain rfl : u = b := by simpa using hu
      have hl := H.last
      rw [hh] at hl
      obtain rfl : a = v := by simpa using hl
      have hnd := H.nodup
      rw [hh] at hnd
      have hal : a ∉ l₁ := fun ha => (List.nodup_append.1 hnd).2.2 a ha a (by simp) rfl
      have : h.erase a = l₁ := by
        rw [hh, List.erase_append_right _ hal]; simp
      rwa [this] at h2
    · have he' : h ++ [u] = (l₁ ++ a :: b :: l') ++ [c] := by rw [he]; simp
      obtain ⟨hh, -⟩ := List.append_inj' he' rfl
      exact H.move l₁ a b l' hh
  · intro l₁ a l₂ he ha z hz
    rcases List.eq_nil_or_concat l₂ with rfl | ⟨l', c, rfl⟩
    · obtain ⟨hh, hu⟩ := List.append_inj' he rfl
      obtain rfl : u = a := by simpa using hu
      by_cases hvx : v = C.ex v
      · have := h2.2.2 hvx
        have := hle z (hh ▸ hz)
        omega
      · have hlev := (h2.2.1 hvx).1
        exact absurd (by rw [ha, hC.en_eq u v hlev]; exact henh) h1
    · have he' : h ++ [u] = (l₁ ++ a :: l') ++ [c] := by rw [he]; simp
      obtain ⟨hh, -⟩ := List.append_inj' he' rfl
      exact H.first l₁ a l' hh ha z hz
  · by_cases hvx : v = C.ex v
    · have hlev := h2.2.2 hvx
      have hen := (hC.cross v u h2.1 (by omega)).2.2
      refine ⟨h, [u], rfl, fun z => ⟨fun hz => ?_, fun hz => ?_⟩, by simp [hen], by simp, fun h => by simpa using h.symm, fun h z hz => ?_⟩
      · have := hle z hz
        omega
      · rw [e, List.mem_append, b1]
        by_cases hzv : C.lev z < C.lev v
        · exact Or.inl hzv
        · exact Or.inr (b5 hvx z (by omega))
      · rw [hC.single u (hen.trans h) z hz, ← h]; simp
    · have hlev := (h2.2.1 hvx).1
      have hexu := hC.ex_eq u v hlev
      refine ⟨pre, blk ++ [u], by rw [e]; simp, fun z => by rw [b1, hlev], ?_, ?_, fun hu => ?_, fun hu z hz => ?_⟩
      · rw [List.head?_append, b2, hC.en_eq u v hlev]; rfl
      · intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · rw [b3 z hz, hlev]
        · obtain rfl : z = u := by simpa using hz
          rfl
      · rw [hexu] at hu ⊢
        intro hx
        rcases List.mem_append.1 hx with hx | hx
        · exact b4 hvx hx
        · exact hu (by simpa using hx : C.ex v = u).symm
      · rw [hexu] at hu
        rcases h3 hvx hu z (hz.trans hlev) with h | h
        · rw [e, List.mem_append, b1] at h
          rcases h with h | h
          · omega
          · exact List.mem_append_left _ h
        · rw [h, ← hu]; simp

/-- A walk of the rule that stands at `t` is over. -/
theorem sparseWalk_done {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ)
    {h : List (Fin I.known.n)} (H : SparseWalk I C h I.known.t) : Done I.known h := by
  refine ⟨by rw [List.getLastD_eq_getLast?, H.last]; rfl, fun z => ?_⟩
  obtain ⟨pre, blk, e, b1, -, -, -, b5⟩ := H.block
  rw [e, List.mem_append, b1]
  rcases (hC.t_last z).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (b5 hC.ex_t.symm z h)

/-- `A` follows the rule for the layout `C` on the instance `I`. -/
def SparseFollows (A : Algorithm) (I : Instance) (C : SparseLayout I.known.n) : Prop :=
  ∀ v, A.next I.known v = sparseNext I.known C v

/-- One more decision, before the walk is at `t`. -/
theorem sparse_run_step {A : Algorithm} {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ)
    (hA : SparseFollows A I C) {k : ℕ} {v : Fin I.known.n} (H : SparseWalk I C (run A I k) v) (hv : v ≠ I.known.t) :
    ∃ u, SparseWalk I C (run A I (k + 1)) u ∧ (run A I (k + 1)).length = (run A I k).length + 1 := by
  have h2 := (sparseNext_spec hC H hv).2.1.1
  have hl : (run A I k).getLastD I.known.s = v := by rw [List.getLastD_eq_getLast?, H.last]; rfl
  have hrun : run A I (k + 1) = run A I k ++ [sparseNext I.known C (view I (run A I k))] := by
    simp only [run]
    rw [hA, hl, ite_eq_left h2]
  rw [hrun]
  exact ⟨_, sparseWalk_step hC H hv, by simp⟩

/-- Until the exploration is over the invariant holds and the robot moves at every step. -/
theorem sparse_run_inv {A : Algorithm} {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ)
    (hA : SparseFollows A I C) : ∀ k, (∀ j < k, ¬ Done I.known (run A I j)) →
      ∃ v, SparseWalk I C (run A I k) v ∧ (run A I k).length = k + 1
  | 0, _ => ⟨_, sparseWalk_start hC, rfl⟩
  | k + 1, hk => by
    obtain ⟨v, h1, h2⟩ := sparse_run_inv hC hA k (fun j hj => hk j (by omega))
    have hv : v ≠ I.known.t := by
      rintro rfl
      exact hk k (by omega) (sparseWalk_done hC h1)
    obtain ⟨u, g1, g2⟩ := sparse_run_step hC hA h1 hv
    exact ⟨u, g1, by omega⟩

/-- **The rule explores every chain of blocks.** -/
theorem sparse_follows_solves {A : Algorithm} {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ}
    (hC : SparseChain I.known C Λ) (hA : SparseFollows A I C) : Solves A I := by
  by_contra h
  obtain ⟨v, h1, h3⟩ := sparse_run_inv hC hA I.known.n (fun j _ hj => h ⟨j, hj⟩)
  have := h1.nodup.length_le_card
  rw [h3, Fintype.card_fin] at this
  omega

/-- **The payments of the rule**: `c z` is what the robot pays when it leaves `z`. -/
theorem sparse_payments {A : Algorithm} {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ}
    (hC : SparseChain I.known C Λ) (hA : SparseFollows A I C) :
    ∃ c : Fin I.known.n → ℝ, travelled A I = ∑ z, c z ∧ c I.known.t = 0 ∧
      (∀ z, z ≠ C.ex z → ∃ y, I.known.G.Adj z y ∧ C.lev y = C.lev z ∧ c z = I.w s(z, y)) ∧
      (∀ z, z = C.ex z → z ≠ I.known.t → ∃ y, I.known.G.Adj z y ∧ C.lev y = C.lev z + 1 ∧ c z = I.w s(z, y)) ∧
      (∀ a b, a ≠ C.ex a → b ≠ C.ex b → I.known.G.Adj a b → C.lev a = C.lev b →
        c a ≤ I.w s(a, b) ∨ c b ≤ I.w s(a, b)) ∧
      ∀ e z, e = C.en e → e ≠ C.ex e → z ≠ C.ex z → I.known.G.Adj e z → C.lev z = C.lev e → c e ≤ I.w s(e, z) := by
  classical
  have hs : ∃ k, Done I.known (run A I k) := sparse_follows_solves hC hA
  have hD := Nat.find_spec hs
  obtain ⟨v, hH, -⟩ := sparse_run_inv hC hA (Nat.find hs) (fun j hj => Nat.find_min hs hj)
  have htr : travelled A I = walkWeight I.w (run A I (Nat.find hs)) := by
    unfold travelled
    rw [dite_eq_left hs]
  generalize run A I (Nat.find hs) = H at *
  obtain ⟨hlast, hall⟩ := hD
  obtain rfl : v = I.known.t := by
    rw [List.getLastD_eq_getLast?, hH.last] at hlast
    exact hlast
  obtain ⟨l, rfl⟩ : ∃ l, H = I.known.s :: l := by
    have := hH.head
    cases H with
    | nil => simp at this
    | cons a l => exact ⟨l, by simpa using this⟩
  obtain ⟨α, a1, a2⟩ := sparse_order (d := I.w) l I.known.s hH.nodup hH.last
  rw [Finset.eq_univ_iff_forall.2 (fun v => List.mem_toFinset.2 (hall v))] at a1
  have hnt : ∀ z, z ≠ C.ex z → z ≠ I.known.t := by
    rintro z hz rfl
    exact hz hC.ex_t.symm
  refine ⟨fun z => if z = I.known.t then 0 else α z, ?_, by simp, ?_, ?_, ?_, ?_⟩
  · rw [htr, a1, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I.known.t)]
    simp only [ite_true, zero_add]
    exact Finset.sum_congr rfl (fun z hz => (ite_eq_right (Finset.ne_of_mem_erase hz)).symm)
  · intro z hz
    obtain ⟨l₁, y, l₂, e, h⟩ := a2 z (hall z) (hnt z hz)
    have hm := hH.move _ _ _ _ e
    exact ⟨y, hm.1, (hm.2.1 hz).1, by simp only [ite_eq_right (hnt z hz)]; exact h⟩
  · intro z hz hzt
    obtain ⟨l₁, y, l₂, e, h⟩ := a2 z (hall z) hzt
    have hm := hH.move _ _ _ _ e
    exact ⟨y, hm.1, hm.2.2 hz, by simp only [ite_eq_right hzt]; exact h⟩
  · intro a b ha hb hab hlev
    simp only [ite_eq_right (hnt a ha), ite_eq_right (hnt b hb)]
    obtain ⟨l₁, y, l₂, e, h⟩ := a2 a (hall a) (hnt a ha)
    obtain ⟨l₁', y', l₂', e', h'⟩ := a2 b (hall b) (hnt b hb)
    rcases sparse_before hH.nodup e e' with hbf | hbf
    · left
      rw [h]
      exact ((hH.move _ _ _ _ e).2.1 ha).2 b hbf hab.ne.symm hab hlev.symm (by rwa [hC.ex_eq a b hlev])
    · right
      rw [h', Sym2.eq_swap (a := a)]
      exact ((hH.move _ _ _ _ e').2.1 hb).2 a hbf hab.ne hab.symm hlev (by rwa [hC.ex_eq b a hlev.symm])
  · intro x z hx hxx hz hadj hlev
    simp only [ite_eq_right (hnt x hxx)]
    obtain ⟨l₁, y, l₂, e, h⟩ := a2 x (hall x) (hnt x hxx)
    rw [h]
    refine ((hH.move _ _ _ _ e).2.1 hxx).2 z (fun hzl => ?_) hadj.ne.symm hadj hlev (by rwa [← hC.ex_eq z x hlev])
    have := hH.first _ _ _ e hx z hzl
    omega

/-! ## The ratio on a chain of blocks -/

/-- The lower level of the two ends of a link. -/
def sparseLow {n : ℕ} (C : SparseLayout n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => min (C.lev a) (C.lev b), fun _ _ => min_comm _ _⟩

/-- The upper level of the two ends of a link. -/
def sparseHigh {n : ℕ} (C : SparseLayout n) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => max (C.lev a) (C.lev b), fun _ _ => max_comm _ _⟩

/-- The weights of the links inside block `j`; all other links are free. -/
noncomputable def sparseIn {n : ℕ} (C : SparseLayout n) (w : Sym2 (Fin n) → ℝ) (j : ℕ) (e : Sym2 (Fin n)) : ℝ :=
  if sparseLow C e = j ∧ sparseHigh C e = j then w e else 0

/-- The weights of the links from block `j` to a later block; all other links are free. -/
noncomputable def sparseOut {n : ℕ} (C : SparseLayout n) (w : Sym2 (Fin n) → ℝ) (j : ℕ) (e : Sym2 (Fin n)) : ℝ :=
  if sparseLow C e = j ∧ sparseHigh C e ≠ j then w e else 0

/-- Every link belongs to exactly one block, or is a bridge that leaves exactly one block. -/
theorem sparse_split {n : ℕ} (C : SparseLayout n) (w : Sym2 (Fin n) → ℝ) (P : List (Fin n)) :
    walkWeight w P = ∑ j ∈ Finset.range n, (walkWeight (sparseIn C w j) P + walkWeight (sparseOut C w j) P) := by
  have h : w = fun e => ∑ j ∈ Finset.range n, (sparseIn C w j e + sparseOut C w j e) := by
    funext e
    have h1 : ∀ j, sparseIn C w j e + sparseOut C w j e = if sparseLow C e = j then w e else 0 := by
      intro j
      unfold sparseIn sparseOut
      by_cases h1 : sparseLow C e = j <;> by_cases h2 : sparseHigh C e = j <;> simp [h1, h2]
    simp only [h1]
    rw [Finset.sum_ite_eq, ite_eq_left]
    induction e using Sym2.ind with
    | _ a b => exact Finset.mem_range.2 ((min_le_left _ _).trans_lt (C.lay a).isLt)
  conv_lhs => rw [h]
  rw [sparse_walkWeight_sum]
  exact Finset.sum_congr rfl fun j _ => sparse_walkWeight_add _ _ _

/-- **Inside one block** the payments are at most `(1 + Λ)/2` times what an offline walk pays inside this block. -/
theorem sparse_inside {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hC : SparseChain I.known C Λ) (hΛ3 : Λ ≤ 3)
    {c : Fin I.known.n → ℝ}
    (c3 : ∀ z, z ≠ C.ex z → ∃ y, I.known.G.Adj z y ∧ C.lev y = C.lev z ∧ c z = I.w s(z, y))
    (c5 : ∀ a b, a ≠ C.ex a → b ≠ C.ex b → I.known.G.Adj a b → C.lev a = C.lev b →
      c a ≤ I.w s(a, b) ∨ c b ≤ I.w s(a, b))
    (c6 : ∀ e z, e = C.en e → e ≠ C.ex e → z ≠ C.ex z → I.known.G.Adj e z → C.lev z = C.lev e → c e ≤ I.w s(e, z))
    {P : List (Fin I.known.n)} (hP : IsTour I.known P) (v : Fin I.known.n) :
    ∑ z ∈ Finset.univ.filter (fun z => C.lev z = C.lev v), (if z = C.ex v then 0 else c z) ≤
      (1 + Λ) / 2 * walkWeight (sparseIn C I.w (C.lev v)) P := by
  classical
  have hΛ := hC.one_le
  have hwpos : ∀ a b, I.known.G.Adj a b → 0 < I.w s(a, b) := weight_pos I
  have hin0 : ∀ a b, I.known.G.Adj a b → 0 ≤ sparseIn C I.w (C.lev v) s(a, b) := by
    intro a b hab
    unfold sparseIn
    split_ifs
    · exact (hwpos a b hab).le
    · exact le_rfl
  have hlE := hC.lev_en v
  have hlX := hC.lev_ex v
  by_cases hEX : C.en v = C.ex v
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg (by linarith) (walkWeight_nonneg hin0 P hP.2.2.1)
    · intro z hz
      exact ite_eq_left (hC.single v hEX z (Finset.mem_filter.1 hz).2)
  have hexv : ∀ z, C.lev z = C.lev v → C.ex z = C.ex v := fun z hz => hC.ex_eq z v hz
  -- the least lower end in the block
  obtain ⟨y₀, hy1, hy2, -⟩ := c3 (C.en v) (by rwa [hexv _ hlE])
  obtain ⟨⟨a₀, b₀⟩, h0, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun p : Fin I.known.n × Fin I.known.n =>
      I.known.G.Adj p.1 p.2 ∧ C.lev p.1 = C.lev v ∧ C.lev p.2 = C.lev v)
    (fun p => I.known.lo s(p.1, p.2))
    ⟨(C.en v, y₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, hy1, hlE, hy2.trans hlE⟩⟩
  obtain ⟨-, ha0, hla0, hlb0⟩ := Finset.mem_filter.1 h0
  have hm : 0 < I.known.lo s(a₀, b₀) := I.known.lo_pos _ ((SimpleGraph.mem_edgeSet _).2 ha0)
  have hwm : ∀ a b, I.known.G.Adj a b → C.lev a = C.lev v → C.lev b = C.lev v →
      I.known.lo s(a₀, b₀) ≤ I.w s(a, b) ∧ I.w s(a, b) ≤ Λ * I.known.lo s(a₀, b₀) := by
    intro a b hab ha hb
    have hI := I.w_mem _ ((SimpleGraph.mem_edgeSet _).2 hab)
    exact ⟨(hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, ha, hb⟩)).trans hI.1,
      hI.2.trans (hC.band a b a₀ b₀ hab ha0 (ha.trans hb.symm) (hla0.trans ha.symm) (hlb0.trans ha.symm))⟩
  -- the projection to the block
  let π : Fin I.known.n → Fin I.known.n := fun a =>
    if C.lev a < C.lev v then C.en v else if C.lev v < C.lev a then C.ex v else a
  have π1 : ∀ a, C.lev a < C.lev v → π a = C.en v := fun a h => ite_eq_left h
  have π2 : ∀ a, C.lev v < C.lev a → π a = C.ex v := fun a h => by
    simp only [π]; rw [ite_eq_right (by omega), ite_eq_left h]
  have π3 : ∀ a, C.lev a = C.lev v → π a = a := fun a h => by
    simp only [π]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have πl : ∀ a, C.lev (π a) = C.lev v := by
    intro a
    rcases lt_trichotomy (C.lev a) (C.lev v) with h | h | h
    · rw [π1 a h, hlE]
    · rw [π3 a h, h]
    · rw [π2 a h, hlX]
  have hlow : ∀ a b, I.known.G.Adj a b → C.lev a < C.lev b → π a = π b := by
    intro a b hab hlt
    obtain ⟨g1, g2, g3⟩ := hC.cross a b hab hlt
    rcases lt_trichotomy (C.lev b) (C.lev v) with h | h | h
    · rw [π1 a (by omega), π1 b h]
    · rw [π1 a (by omega), π3 b h, ← g3, hC.en_eq b v h]
    · rcases (show C.lev v ≤ C.lev a by omega).lt_or_eq with h' | h'
      · rw [π2 a h', π2 b h]
      · rw [π3 a h'.symm, π2 b h, ← g2, hC.ex_eq a v h'.symm]
  have hproj : ∀ a b, I.known.G.Adj a b → π a ≠ π b →
      (I.known.G.Adj (π a) (π b) ∧ C.lev (π a) = C.lev v ∧ C.lev (π b) = C.lev v) ∧
        I.w s(π a, π b) ≤ sparseIn C I.w (C.lev v) s(a, b) := by
    intro a b hab hne
    have hle : C.lev a = C.lev b := by
      rcases lt_trichotomy (C.lev a) (C.lev b) with h | h | h
      · exact absurd (hlow a b hab h) hne
      · exact h
      · exact absurd (hlow b a hab.symm h).symm hne
    have hav : C.lev a = C.lev v := by
      rcases lt_trichotomy (C.lev a) (C.lev v) with h | h | h
      · exact absurd ((π1 a h).trans (π1 b (hle ▸ h)).symm) hne
      · exact h
      · exact absurd ((π2 a h).trans (π2 b (hle ▸ h)).symm) hne
    have hbv := hle.symm.trans hav
    rw [π3 a hav, π3 b hbv]
    refine ⟨⟨hab, hav, hbv⟩, ?_⟩
    have e1 : sparseLow C s(a, b) = C.lev v := by
      show min (C.lev a) (C.lev b) = _
      rw [hav, hbv, min_self]
    have e2 : sparseHigh C s(a, b) = C.lev v := by
      show max (C.lev a) (C.lev b) = _
      rw [hav, hbv, max_self]
    unfold sparseIn
    rw [ite_eq_left ⟨e1, e2⟩]
  obtain ⟨l, rfl, -⟩ := lowTheta_tour_cons hP
  obtain ⟨-, ht, hc, hall⟩ := hP
  have πs : π I.known.s = C.en v := by
    rcases (hC.s_first v).lt_or_eq with h | h
    · exact π1 _ h
    · rw [π3 _ h, ← hC.en_s]; exact hC.en_eq _ _ h
  have πt : π I.known.t = C.ex v := by
    rcases (hC.t_last v).lt_or_eq with h | h
    · exact π2 _ h
    · rw [π3 _ h.symm, ← hC.ex_t]; exact hC.ex_eq _ _ h.symm
  obtain ⟨l', q1, q2, q3, q4, q5⟩ := sparse_project
    (R' := fun a b => I.known.G.Adj a b ∧ C.lev a = C.lev v ∧ C.lev b = C.lev v) hin0 hproj I.known.t l I.known.s ht hc
  rw [πs] at q1 q2 q3 q4 q5
  rw [πt] at q1
  have hmemB : ∀ z, z ∈ Finset.univ.filter (fun z => C.lev z = C.lev v) ↔ C.lev z = C.lev v := by simp
  have hcE : ∀ z, z ≠ C.ex v → (if z = C.ex v then 0 else c z) = c z := fun z hz => ite_eq_right hz
  refine le_trans (sparse_block (E := C.en v) (X := C.ex v) (w := I.w) hm hΛ hΛ3 hEX ((hmemB _).2 hlE) ((hmemB _).2 hlX)
    (fun a b h => (hwm a b h.1 h.2.1 h.2.2).1) (ite_eq_left rfl) ?_ ?_ ?_ ?_ ?_ q1 q2 ?_)
    (mul_le_mul_of_nonneg_left q5 (by linarith))
  · intro z hz hzX
    rw [hmemB] at hz
    obtain ⟨y, g1, g2, g3⟩ := c3 z (by rwa [hexv z hz])
    rw [hcE z hzX, g3]
    exact hwm z y g1 hz (g2.trans hz)
  · exact fun a b h => ⟨h.1.ne, (hmemB _).2 h.2.1, (hmemB _).2 h.2.2⟩
  · intro a b h ha hb
    rw [hcE a ha, hcE b hb]
    exact c5 a b (by rwa [hexv a h.2.1]) (by rwa [hexv b h.2.2]) h.1 (h.2.1.trans h.2.2.symm)
  · intro z h hz
    rw [hcE _ hEX]
    exact c6 _ z (hC.en_eq _ _ hlE).symm (by rwa [hexv _ hlE]) (by rwa [hexv z h.2.2]) h.1 (h.2.2.trans h.2.1.symm)
  · obtain ⟨y, g1, g2, g3⟩ := c3 (C.en v) (by rwa [hexv _ hlE])
    exact ⟨y, (hmemB _).2 (g2.trans hlE), g1.ne.symm, by rw [hcE _ hEX, g3]⟩
  · intro z
    rw [hmemB]
    constructor
    · intro hz
      obtain ⟨u, rfl⟩ := q4 z hz
      exact πl u
    · intro hz
      have := q3 z (hall z)
      rwa [π3 z hz] at this

/-- **The rule on a chain of blocks with factor `Λ ≤ 3`** has ratio at most `(1 + Λ)/2`, for every number and every size of the
blocks. -/
theorem sparse_follows_ratio {A : Algorithm} {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ}
    (hC : SparseChain I.known C Λ) (hΛ3 : Λ ≤ 3) (hA : SparseFollows A I C) : ratio A I ≤ (1 + Λ) / 2 := by
  classical
  have hΛ := hC.one_le
  obtain ⟨c, c1, c2, c3, c4, c5, c6⟩ := sparse_payments hC hA
  refine lowTheta_ratio_of_tours (by linarith) (fun P hP => ?_)
  have hsum : ∑ z, c z = ∑ j ∈ Finset.range I.known.n, ∑ z ∈ Finset.univ.filter (fun z => C.lev z = j), c z :=
    (Finset.sum_fiberwise_of_maps_to (fun z _ => Finset.mem_range.2 (C.lay z).isLt) _).symm
  rw [c1, hsum, sparse_split C I.w P, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hwpos : ∀ a b, I.known.G.Adj a b → 0 < I.w s(a, b) := weight_pos I
  have hin0 : 0 ≤ walkWeight (sparseIn C I.w j) P := walkWeight_nonneg (fun a b hab => by
    unfold sparseIn
    split_ifs
    · exact (hwpos a b hab).le
    · exact le_rfl) P hP.2.2.1
  have hout : ∀ a b, I.known.G.Adj a b → 0 ≤ sparseOut C I.w j s(a, b) := fun a b hab => by
    unfold sparseOut
    split_ifs
    · exact (hwpos a b hab).le
    · exact le_rfl
  have hout0 := walkWeight_nonneg hout P hP.2.2.1
  by_cases hj : ∃ v, C.lev v = j
  · obtain ⟨v, rfl⟩ := hj
    have k1 := sparse_inside hC hΛ3 c3 c5 c6 hP v
    have hlX := hC.lev_ex v
    have hXB : C.ex v ∈ Finset.univ.filter (fun z => C.lev z = C.lev v) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hlX⟩
    have e1 : ∑ z ∈ Finset.univ.filter (fun z => C.lev z = C.lev v), c z =
        c (C.ex v) + ∑ z ∈ Finset.univ.filter (fun z => C.lev z = C.lev v), (if z = C.ex v then 0 else c z) := by
      rw [← Finset.add_sum_erase _ c hXB, ← Finset.add_sum_erase _ (fun z => if z = C.ex v then 0 else c z) hXB]
      simp only [ite_true, zero_add]
      exact congrArg _ (Finset.sum_congr rfl fun z hz => (ite_eq_right (Finset.ne_of_mem_erase hz)).symm)
    have k2 : c (C.ex v) ≤ walkWeight (sparseOut C I.w (C.lev v)) P := by
      by_cases hXt : C.ex v = I.known.t
      · rw [hXt, c2]; exact hout0
      have hxx : C.ex v = C.ex (C.ex v) := (hC.ex_eq _ _ hlX).symm
      obtain ⟨y, g1, g2, g3⟩ := c4 _ hxx hXt
      have hlt : C.lev v < C.lev I.known.t := by have := hC.t_last y; omega
      obtain ⟨l, rfl, -⟩ := lowTheta_tour_cons hP
      refine sparse_cross (lev := C.lev) (j := C.lev v) hout ?_ I.known.t hlt l I.known.s (hC.s_first v) hP.2.1 hP.2.2.1
      intro a b hab ha hb
      obtain ⟨r1, r2, r3⟩ := hC.cross a b hab (by omega)
      have hav : C.lev a = C.lev v := by omega
      have ea : a = C.ex v := by rw [← r2]; exact hC.ex_eq a v hav
      have hyen := (hC.cross _ y g1 (by omega)).2.2
      have eb : b = y := by rw [← r3, ← hyen]; exact hC.en_eq b y (by omega)
      have e2 : sparseLow C s(a, b) = C.lev v := by
        show min (C.lev a) (C.lev b) = _
        omega
      have e3 : sparseHigh C s(a, b) ≠ C.lev v := by
        show max (C.lev a) (C.lev b) ≠ _
        omega
      unfold sparseOut
      rw [ite_eq_left ⟨e2, e3⟩, g3, ea, eb]
    rw [e1, mul_add]
    nlinarith [mul_nonneg (sub_nonneg.2 hΛ) hout0]
  · rw [Finset.sum_eq_zero]
    · exact mul_nonneg (by linarith) (add_nonneg hin0 hout0)
    · intro z hz
      exact absurd ⟨z, (Finset.mem_filter.1 hz).2⟩ hj

/-! ## One rule for all instances -/

/-- A layout with factor `Λ` that is worth using: the graph is not complete, no layout has a smaller factor, and the bound
`(1 + Λ)/2` is at most `ϑ`. -/
def SparseGood (K : Known) (q : SparseLayout K.n × ℝ) : Prop :=
  K.G ≠ ⊤ ∧ SparseChain K q.1 q.2 ∧ (∀ C' Λ', SparseChain K C' Λ' → q.2 ≤ Λ') ∧ q.2 ≤ 3 ∧ (1 + q.2) / 2 ≤ K.vartheta

open Classical in
/-- **The rule**: on a graph that is not complete and is a chain of blocks with a bound at most `ϑ`, the nearest-node rule block by
block (`sparseNext`), for a layout with the least factor; on all other instances the rule `lowTheta`. -/
noncomputable def sparseRule : Algorithm where
  next K v := if h : ∃ q, SparseGood K q then sparseNext K (Classical.choose h).1 v else lowTheta.next K v

/-- On every instance the rule is the block rule for a good layout, or walks as `lowTheta`. -/
theorem sparseRule_cases (I : Instance) :
    (∃ q, SparseGood I.known q ∧ SparseFollows sparseRule I q.1) ∨
      ((¬ ∃ q, SparseGood I.known q) ∧ run sparseRule I = run lowTheta I) := by
  by_cases h : ∃ q, SparseGood I.known q
  · exact Or.inl ⟨_, Classical.choose_spec h, fun v => by simp only [sparseRule]; exact dite_eq_left h⟩
  · exact Or.inr ⟨h, lowTheta_run_eq (fun v => by simp only [sparseRule]; exact dite_eq_right h)⟩

/-- **The rule explores every instance.** -/
theorem sparseRule_solves (I : Instance) : Solves sparseRule I := by
  rcases sparseRule_cases I with ⟨q, hq, h⟩ | ⟨-, h⟩
  · exact sparse_follows_solves hq.2.1 h
  · exact (lowTheta_same h).1.2 (lowTheta_solves I)

/-- **The rule has ratio at most `ϑ` on every instance.** -/
theorem sparseRule_ratio_le_vartheta (I : Instance) : ratio sparseRule I ≤ I.known.vartheta := by
  rcases sparseRule_cases I with ⟨q, hq, h⟩ | ⟨-, h⟩
  · exact (sparse_follows_ratio hq.2.1 hq.2.2.2.1 h).trans hq.2.2.2.2
  · rw [(lowTheta_same h).2]; exact lowTheta_ratio_le_vartheta I

/-- On complete graphs the rule has the ratio of `lowTheta`, so it keeps the bounds of `EstimatesLowTheta`. -/
theorem sparseRule_complete (I : Instance) (hG : I.known.G = ⊤) : ratio sparseRule I = ratio lowTheta I := by
  rcases sparseRule_cases I with ⟨q, hq, -⟩ | ⟨-, h⟩
  · exact absurd hG hq.1
  · exact (lowTheta_same h).2

/-- **Ratio at most `(1 + Λ)/2` on every chain of blocks with factor `Λ ≤ 3`** that is not a complete graph. -/
theorem sparseRule_ratio_le {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hG : I.known.G ≠ ⊤)
    (hC : SparseChain I.known C Λ) (hΛ3 : Λ ≤ 3) : ratio sparseRule I ≤ (1 + Λ) / 2 := by
  rcases sparseRule_cases I with ⟨q, hq, h⟩ | ⟨h0, -⟩
  · have := hq.2.2.1 C Λ hC
    exact (sparse_follows_ratio hq.2.1 hq.2.2.2.1 h).trans (by linarith)
  · refine (sparseRule_ratio_le_vartheta I).trans (le_of_lt ?_)
    by_contra hc
    obtain ⟨C', Λ', h1, h2⟩ := sparse_exists_best ⟨C, Λ, hC⟩
    have := h2 C Λ hC
    exact h0 ⟨(C', Λ'), hG, h1, h2, this.trans hΛ3, by linarith [not_lt.1 hc]⟩

/-- **Below `min(ϑ, 2)` on chains of blocks**: for `Λ < 3` and `Λ < 2 ϑ - 1`. -/
theorem sparseRule_lt {I : Instance} {C : SparseLayout I.known.n} {Λ : ℝ} (hG : I.known.G ≠ ⊤)
    (hC : SparseChain I.known C Λ) (h3 : Λ < 3) (hθ : Λ < 2 * I.known.vartheta - 1) :
    ratio sparseRule I ≤ (1 + Λ) / 2 ∧ (1 + Λ) / 2 < min I.known.vartheta 2 :=
  ⟨sparseRule_ratio_le hG hC h3.le, lt_min (by linarith) (by linarith)⟩

/-! ## Two families of unbounded diameter -/

/-- **The graphs of the two families** on the nodes `0, 1, …`, in blocks of `k` consecutive nodes.  Consecutive nodes are linked.  In a
block all nodes are linked (`T = false`), or all nodes of different parity (`T = true`, complete bipartite blocks). -/
def sparseGraph (n k : ℕ) (T : Bool) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a.val / k = b.val / k ∧ (T = true → a.val % 2 ≠ b.val % 2)) ∨ a.val + 1 = b.val ∨ b.val + 1 = a.val)
  symm := ⟨by
    rintro a b ⟨h, h'⟩
    refine ⟨h.symm, ?_⟩
    rcases h' with ⟨h1, h2⟩ | h1 | h1
    · exact Or.inl ⟨h1.symm, fun hT => (h2 hT).symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- Consecutive nodes are linked, so the graph is connected. -/
theorem sparseGraph_connected (n k : ℕ) (T : Bool) (hn : 0 < n) : (sparseGraph n k T).Connected := by
  have key : ∀ (m : ℕ) (hm : m < n), (sparseGraph n k T).Reachable ⟨0, hn⟩ ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ => SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm
      have hadj : (sparseGraph n k T).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
        ⟨fun h => absurd (congrArg Fin.val h) (by show ¬ m = m + 1; omega), Or.inr (Or.inl rfl)⟩
      exact (ih (by omega)).trans hadj.reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨0, hn⟩, fun a => key a.val a.isLt⟩

/-- **The known data of the two families**: `D + 1` blocks of `k` nodes, the interval `[1, θ]` on every link, `s` the first and `t` the
last node. -/
noncomputable def sparseKnown (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := k * (D + 1)
  G := sparseGraph (k * (D + 1)) k T
  connected := sparseGraph_connected _ _ _ (by positivity)
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := ⟨0, by positivity⟩
  t := ⟨k * D + (k - 1), by rw [Nat.mul_succ]; omega⟩
  s_ne_t := fun h => absurd (congrArg Fin.val h) (by show ¬ 0 = k * D + (k - 1); omega)

/-- The block of a node number. -/
theorem sparse_div {k r : ℕ} (hr : r < k) (q : ℕ) : (k * q + r) / k = q := by
  rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

/-- The block numbers are at most `D`. -/
theorem sparse_div_le {k D a : ℕ} (h : a < k * (D + 1)) : a / k ≤ D :=
  Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul h)

/-- **The layout of the two families**: the blocks of `k` consecutive nodes, with their first and their last node. -/
def sparseBlocks (D k : ℕ) (hk : 2 ≤ k) : SparseLayout (k * (D + 1)) where
  lay a := ⟨a.val / k, (Nat.div_le_self _ _).trans_lt a.isLt⟩
  en a := ⟨k * (a.val / k), (Nat.mul_div_le _ _).trans_lt a.isLt⟩
  ex a := ⟨k * (a.val / k) + (k - 1), by
    have h1 := Nat.mul_le_mul_left k (sparse_div_le a.isLt)
    have h2 : k * (D + 1) = k * D + k := Nat.mul_succ k D
    omega⟩

/-- Even and odd nodes alternate along a walk whose links join nodes of different parity. -/
theorem sparse_alternate {n : ℕ} (y : Fin n) : ∀ (l : List (Fin n)) (x : Fin n), (x :: l).getLast? = some y →
    (x :: l).IsChain (fun a b => a.val % 2 ≠ b.val % 2) →
      ((x :: l).filter fun a => a.val % 2 = 0).length + y.val % 2 + x.val % 2 =
        ((x :: l).filter fun a => a.val % 2 = 1).length + 1
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h <;> simp [h]
  | b :: l, x, hl, hc => by
    have hc' := List.isChain_cons_cons.1 hc
    rw [List.getLast?_cons_cons] at hl
    have ih := sparse_alternate y l b hl hc'.2
    have hne := hc'.1
    rw [List.filter_cons (x := x), List.filter_cons (x := x)]
    generalize (b :: l).filter (fun a => a.val % 2 = 0) = l0 at *
    generalize (b :: l).filter (fun a => a.val % 2 = 1) = l1 at *
    rcases Nat.mod_two_eq_zero_or_one x.val with h | h
    · simp only [h, decide_true, ite_true, List.length_cons, zero_ne_one, decide_false, Bool.false_eq_true, ite_false] at *
      omega
    · simp only [h, decide_true, ite_true, List.length_cons, one_ne_zero, decide_false, Bool.false_eq_true, ite_false] at *
      omega

/-- A block of even size, at an even place, has as many even as odd nodes. -/
theorem sparse_parity_card (D q j : ℕ) :
    (Finset.univ.filter fun a : Fin (2 * q * (D + 1)) => a.val / (2 * q) = j ∧ a.val % 2 = 0).card =
      (Finset.univ.filter fun a : Fin (2 * q * (D + 1)) => a.val / (2 * q) = j ∧ a.val % 2 = 1).card := by
  have hn : 2 * q * (D + 1) = 2 * (q * (D + 1)) := by ring
  have hd : ∀ a b : ℕ, a / 2 = b / 2 → a / (2 * q) = b / (2 * q) := fun a b h => by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]
  refine Finset.card_nbij' (fun a => if h : a.val + 1 < 2 * q * (D + 1) then ⟨a.val + 1, h⟩ else a)
    (fun a => ⟨a.val - 1, by have := a.isLt; omega⟩) ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    have hlt : a.val + 1 < 2 * q * (D + 1) := by have := a.isLt; omega
    simp only [dite_eq_left hlt]
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← h1]; exact hd _ _ (by simp only; omega)
    · simp only; omega
  · intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← h1]; exact hd _ _ (by simp only; omega)
    · simp only; omega
  · intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    have hlt : a.val + 1 < 2 * q * (D + 1) := by have := a.isLt; omega
    simp only [dite_eq_left hlt]
    exact Fin.ext (by simp)
  · intro a ha
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 ha
    have hlt : a.val - 1 + 1 < 2 * q * (D + 1) := by have := a.isLt; omega
    simp only [dite_eq_left hlt]
    exact Fin.ext (by simp only; omega)

/-- **A walk in a block is never stuck**, in complete blocks and in complete bipartite blocks of even size. -/
theorem sparseBlocks_free (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (hT : T = true → 2 ∣ k) (v : Fin (k * (D + 1)))
    (h : List (Fin (k * (D + 1)))) (hnd : h.Nodup) (hch : h.IsChain (sparseGraph (k * (D + 1)) k T).Adj)
    (hlev : ∀ z ∈ h, z.val / k = v.val / k) (hhd : h.head? = some ((sparseBlocks D k hk).en v))
    (hlast : h.getLast? = some v) (hex : (sparseBlocks D k hk).ex v ∉ h) :
    ∃ y, y ∉ h ∧ y.val / k = v.val / k ∧ (sparseGraph (k * (D + 1)) k T).Adj v y ∧
      (y = (sparseBlocks D k hk).ex v → ∀ z, z.val / k = v.val / k → z ∈ h ∨ z = (sparseBlocks D k hk).ex v) := by
  classical
  have hvh : v ∈ h := List.mem_of_getLast? hlast
  have hxl : ((sparseBlocks D k hk).ex v).val / k = v.val / k := sparse_div (by omega) _
  have hxv : (sparseBlocks D k hk).ex v = ⟨k * (v.val / k) + (k - 1), ((sparseBlocks D k hk).ex v).isLt⟩ := rfl
  have hev : ((sparseBlocks D k hk).en v).val = k * (v.val / k) := rfl
  have hexval : ((sparseBlocks D k hk).ex v).val = k * (v.val / k) + (k - 1) := rfl
  clear hxv
  generalize (sparseBlocks D k hk).ex v = X at *
  generalize (sparseBlocks D k hk).en v = E at *
  by_cases h1 : ∃ z, z ∉ h ∧ z ≠ X ∧ z.val / k = v.val / k ∧ (T = true → v.val % 2 ≠ z.val % 2)
  · obtain ⟨z, z1, z2, z3, z4⟩ := h1
    exact ⟨z, z1, z3, ⟨fun e => z1 (e ▸ hvh), Or.inl ⟨z3.symm, z4⟩⟩, fun e => absurd e z2⟩
  push Not at h1
  cases T with
  | false =>
    refine ⟨X, hex, hxl, ⟨fun e => hex (e ▸ hvh), Or.inl ⟨hxl.symm, by simp⟩⟩, fun _ z hz => ?_⟩
    by_contra hc
    push Not at hc
    exact absurd (h1 z hc.1 hc.2 hz).1 (by simp)
  | true =>
    obtain ⟨q, rfl⟩ := hT rfl
    have hE0 : E.val % 2 = 0 := by rw [hev, Nat.mul_assoc]; omega
    have hX1 : X.val % 2 = 1 := by rw [hexval, Nat.mul_assoc]; omega
    have hpar : h.IsChain (fun a b => a.val % 2 ≠ b.val % 2) := by
      refine List.IsChain.imp (fun a b hab => ?_) hch
      rcases hab.2 with ⟨-, h2⟩ | h2 | h2
      · exact h2 rfl
      · omega
      · omega
    have halt : (h.filter fun a => a.val % 2 = 0).length + v.val % 2 = (h.filter fun a => a.val % 2 = 1).length + 1 := by
      cases h with
      | nil => simp at hhd
      | cons x l =>
        obtain rfl : x = E := by simpa using hhd
        have := sparse_alternate v l x hlast hpar
        omega
    have hcard := sparse_parity_card D q (v.val / (2 * q))
    set Z := Finset.univ.filter fun a : Fin (2 * q * (D + 1)) => a.val / (2 * q) = v.val / (2 * q) ∧ a.val % 2 = 0
    set O := Finset.univ.filter fun a : Fin (2 * q * (D + 1)) => a.val / (2 * q) = v.val / (2 * q) ∧ a.val % 2 = 1
    have hXO : X ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxl, hX1⟩
    have hOpos : 0 < O.card := Finset.card_pos.2 ⟨X, hXO⟩
    have cz : (h.filter fun a => a.val % 2 = 0).toFinset.card = (h.filter fun a => a.val % 2 = 0).length :=
      List.toFinset_card_of_nodup (hnd.filter _)
    have co : (h.filter fun a => a.val % 2 = 1).toFinset.card = (h.filter fun a => a.val % 2 = 1).length :=
      List.toFinset_card_of_nodup (hnd.filter _)
    have hZs : (h.filter fun a => a.val % 2 = 0).toFinset ⊆ Z := by
      intro a ha
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hlev a ha.1, ha.2⟩
    have hOs : (h.filter fun a => a.val % 2 = 1).toFinset ⊆ O.erase X := by
      intro a ha
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
      exact Finset.mem_erase.2 ⟨fun e => hex (e ▸ ha.1), Finset.mem_filter.2 ⟨Finset.mem_univ _, hlev a ha.1, ha.2⟩⟩
    have hO1 := Finset.card_le_card hOs
    rw [Finset.card_erase_of_mem hXO] at hO1
    -- the walk stands at an even node
    have hv0 : v.val % 2 = 0 := by
      by_contra hv
      have hv1 : v.val % 2 = 1 := by omega
      have hZle : Z ⊆ (h.filter fun a => a.val % 2 = 0).toFinset := by
        intro a ha
        obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 ha
        simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨?_, a2⟩
        by_contra hc
        have := (h1 a hc (fun e => by rw [e] at a2; omega) a1).2
        omega
      have := Finset.card_le_card hZle
      omega
    -- all odd nodes but the exit are visited, so all even nodes are
    have hOle : O.erase X ⊆ (h.filter fun a => a.val % 2 = 1).toFinset := by
      intro a ha
      obtain ⟨a0, a3⟩ := Finset.mem_erase.1 ha
      obtain ⟨-, a1, a2⟩ := Finset.mem_filter.1 a3
      simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, a2⟩
      by_contra hc
      have := (h1 a hc a0 a1).2
      omega
    have hO2 := Finset.card_le_card hOle
    rw [Finset.card_erase_of_mem hXO] at hO2
    have hZeq := Finset.eq_of_subset_of_card_le hZs (by omega)
    refine ⟨X, hex, hxl, ⟨fun e => hex (e ▸ hvh), Or.inl ⟨hxl.symm, fun _ => by omega⟩⟩, fun _ z hz => ?_⟩
    by_cases hzX : z = X
    · exact Or.inr hzX
    left
    rcases Nat.mod_two_eq_zero_or_one z.val with h2 | h2
    · have : z ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, h2⟩
      rw [← hZeq, List.mem_toFinset] at this
      exact (List.mem_filter.1 this).1
    · have := hOle (Finset.mem_erase.2 ⟨hzX, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz, h2⟩⟩)
      rw [List.mem_toFinset] at this
      exact (List.mem_filter.1 this).1

/-- **Both families are chains of blocks with factor `θ`.** -/
theorem sparseKnown_chain (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (hT : T = true → 2 ∣ k) (θ : ℝ) (hθ : 1 ≤ θ) :
    SparseChain (sparseKnown D k hk T θ hθ) (sparseBlocks D k hk) θ where
  one_le := hθ
  lev_en v := by
    show k * (v.val / k) / k = v.val / k
    exact Nat.mul_div_cancel_left _ (by omega)
  lev_ex v := sparse_div (by omega) _
  en_eq a b h := Fin.ext (by
    show k * (a.val / k) = k * (b.val / k)
    rw [show a.val / k = b.val / k from h])
  ex_eq a b h := Fin.ext (by
    show k * (a.val / k) + (k - 1) = k * (b.val / k) + (k - 1)
    rw [show a.val / k = b.val / k from h])
  en_s := Fin.ext (by show k * (0 / k) = 0; simp)
  ex_t := Fin.ext (by
    show k * ((k * D + (k - 1)) / k) + (k - 1) = k * D + (k - 1)
    rw [sparse_div (by omega)])
  s_first v := by
    show 0 / k ≤ _
    simp
  t_last v := by
    show v.val / k ≤ (k * D + (k - 1)) / k
    rw [sparse_div (by omega)]
    exact sparse_div_le v.isLt
  cross a b hab hlt := by
    have hlt' : a.val / k < b.val / k := hlt
    have hb : a.val + 1 = b.val := by
      rcases hab.2 with h | h | h
      · exact absurd h.1 hlt'.ne
      · exact h
      · exact absurd (Nat.div_le_div_right (c := k) (show b.val ≤ a.val by omega)) (by omega)
    have hdvd : k ∣ a.val + 1 := by
      by_contra hc
      have := Nat.succ_div_of_not_dvd hc
      rw [hb] at this
      omega
    have h1 := Nat.succ_div_of_dvd hdvd
    rw [hb] at h1 hdvd
    have h2 := Nat.mul_div_cancel' hdvd
    rw [h1, Nat.mul_succ] at h2
    refine ⟨h1, Fin.ext ?_, Fin.ext ?_⟩
    · show k * (a.val / k) + (k - 1) = a.val
      omega
    · show k * (b.val / k) = b.val
      rw [h1, Nat.mul_succ]
      exact h2
  next v hv hvt := by
    have hv' : k * (v.val / k) + (k - 1) = v.val := congrArg Fin.val hv
    have hD : v.val / k < D := by
      refine lt_of_le_of_ne (sparse_div_le v.isLt) (fun h => hvt (Fin.ext ?_))
      exact hv'.symm.trans (congrArg (fun q => k * q + (k - 1)) h)
    have hle : k * (v.val / k + 1) ≤ k * D := Nat.mul_le_mul_left k hD
    have hlt : v.val + 1 < k * (D + 1) := by
      rw [Nat.mul_succ] at hle ⊢
      omega
    refine ⟨⟨v.val + 1, hlt⟩, ⟨fun h => absurd (congrArg Fin.val h) (by show ¬ v.val = v.val + 1; omega), Or.inr (Or.inl rfl)⟩, ?_⟩
    show (v.val + 1) / k = v.val / k + 1
    exact Nat.succ_div_of_dvd ⟨v.val / k + 1, by rw [Nat.mul_succ]; omega⟩
  single v h := by
    have : k * (v.val / k) = k * (v.val / k) + (k - 1) := congrArg Fin.val h
    omega
  band _ _ _ _ _ _ _ _ _ := (mul_one θ).ge
  free v h h1 h2 h3 h4 h5 h6 := sparseBlocks_free D k hk T hT v h h1 h2 h3 h4 h5 h6

/-- The ratio `ϑ` of both families is `θ`. -/
theorem sparseKnown_vartheta (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (θ : ℝ) (hθ : 1 ≤ θ) :
    (sparseKnown D k hk T θ hθ).vartheta = θ := by
  have hn : k ≤ k * (D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hadj : (sparseKnown D k hk T θ hθ).G.Adj (⟨0, by omega⟩ : Fin (k * (D + 1))) (⟨1, by omega⟩ : Fin (k * (D + 1))) :=
    ⟨fun h => absurd (congrArg Fin.val h) (by show ¬ 0 = 1; omega), Or.inr (Or.inl rfl)⟩
  have : Nonempty (sparseKnown D k hk T θ hθ).G.edgeSet := ⟨⟨_, (SimpleGraph.mem_edgeSet _).2 hadj⟩⟩
  have hc : ∀ e : (sparseKnown D k hk T θ hθ).G.edgeSet,
      (sparseKnown D k hk T θ hθ).hi e / (sparseKnown D k hk T θ hθ).lo e = θ := fun e => div_one θ
  simp only [Known.vartheta, hc, ciSup_const]

/-- **The diameter is unbounded**: a walk from `s` to `t` has at least `D` links. -/
theorem sparseKnown_far (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (hT : T = true → 2 ∣ k) (θ : ℝ) (hθ : 1 ≤ θ)
    (p : (sparseKnown D k hk T θ hθ).G.Walk (sparseKnown D k hk T θ hθ).s (sparseKnown D k hk T θ hθ).t) :
    D ≤ p.length := by
  have hC := sparseKnown_chain D k hk T hT θ hθ
  have h2 : SparseLayout.lev (n := (sparseKnown D k hk T θ hθ).n) (sparseBlocks D k hk) (sparseKnown D k hk T θ hθ).t = D :=
    sparse_div (by omega) D
  have h3 : SparseLayout.lev (n := (sparseKnown D k hk T θ hθ).n) (sparseBlocks D k hk) (sparseKnown D k hk T θ hθ).s = 0 :=
    Nat.zero_div k
  have h1 := hC.lev_walk p
  rw [h2, h3, Nat.zero_add] at h1
  exact h1

/-- With at least two blocks the graph is not complete. -/
theorem sparseKnown_not_complete (D k : ℕ) (hk : 2 ≤ k) (T : Bool) (θ : ℝ) (hθ : 1 ≤ θ) (hD : 1 ≤ D) :
    (sparseKnown D k hk T θ hθ).G ≠ ⊤ := by
  intro h
  have hadj : (sparseKnown D k hk T θ hθ).G.Adj (sparseKnown D k hk T θ hθ).s (sparseKnown D k hk T θ hθ).t := by
    rw [h]; exact (SimpleGraph.top_adj _ _).2 (sparseKnown D k hk T θ hθ).s_ne_t
  have hkD : k ≤ k * D := Nat.le_mul_of_pos_right _ hD
  rcases hadj.2 with ⟨h1, -⟩ | h1 | h1
  · have h1' : 0 / k = (k * D + (k - 1)) / k := h1
    rw [sparse_div (by omega), Nat.zero_div] at h1'
    omega
  · have h1' : 0 + 1 = k * D + (k - 1) := h1
    omega
  · have h1' : k * D + (k - 1) + 1 = 0 := h1
    omega

/-- With complete bipartite blocks every link joins an even and an odd node, so the graph is bipartite. -/
theorem sparseKnown_bipartite (D k : ℕ) (hk : 2 ≤ k) (θ : ℝ) (hθ : 1 ≤ θ) (a b : Fin (k * (D + 1)))
    (h : (sparseKnown D k hk true θ hθ).G.Adj a b) : a.val % 2 ≠ b.val % 2 := by
  rcases h.2 with ⟨-, h2⟩ | h2 | h2
  · exact h2 rfl
  · omega
  · omega

/-- **The gain on graphs that are not complete, of unbounded diameter.**  For every `θ` with `1 < θ < 3` the rule has ratio at most
`(1 + θ)/2 < min(θ, 2)` on every chain of at least two complete blocks, or complete bipartite blocks with equal sides, with the interval
`[1, θ]` on every link: for every number `D + 1` of blocks, every block size `k` and all weights in the intervals.  The distance
from `s` to `t` is at least `D`. -/
theorem sparseRule_families {θ : ℝ} (h1 : 1 < θ) (h3 : θ < 3) :
    (1 + θ) / 2 < min θ 2 ∧ ∀ (D k : ℕ) (hk : 2 ≤ k) (T : Bool), 1 ≤ D → (T = true → 2 ∣ k) → ∀ I : Instance,
      I.known = sparseKnown D k hk T θ h1.le →
        I.known.vartheta = θ ∧ I.known.G ≠ ⊤ ∧ ratio sparseRule I ≤ (1 + θ) / 2 ∧
          ∀ p : I.known.G.Walk I.known.s I.known.t, D ≤ p.length := by
  refine ⟨lt_min (by linarith) (by linarith), fun D k hk T hD hT I hI => ?_⟩
  obtain ⟨K, w, hw⟩ := I
  simp only at hI
  subst hI
  have hG := sparseKnown_not_complete D k hk T θ h1.le hD
  exact ⟨sparseKnown_vartheta D k hk T θ h1.le, hG,
    sparseRule_ratio_le (I := ⟨_, w, hw⟩) hG (sparseKnown_chain D k hk T hT θ h1.le) h3.le,
    sparseKnown_far D k hk T hT θ h1.le⟩

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse
