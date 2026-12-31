module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers11
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.FweExecCommon

@[expose] public section

/-!
# Five-ring tower start: three-consecutive end can stay while center moves

Navarra2025Oblivious, Theorem III.3, p.5 → `fiveTowerMoveS_manyFwd_rest_endStay` → PROVED.
This branch uses the no-multiplicity sequential round-robin model and the normalized tower start.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub task 2407).  The adversary keeps the invariant

* at least three occupied nodes, or
* exactly two occupied nodes `a`, `a + 2` (distance two), each holding at least two robots

under any cyclic order (the identity order is used).  The start `{0, 1, 3}` has three occupied
nodes, and neither state is gathered.  One activation of robot `r`:

* two nodes at distance two, two robots on each: a stay keeps the state; a move goes to a free
  node (both neighbours of `r` are free) while both old nodes stay occupied: three nodes.
* four or more nodes: one move empties at most one node.
* three nodes, `r` not alone: no node is emptied.
* three nodes, `r` alone: by the shape of the support around `r` (`mfes_choice`): an end of three
  consecutive nodes stays (`hStay`, orientation chosen); a robot of the pair of `{0, 1, 3}` stays
  (`hS`); the isolated robot of `{0, 2, 3}` stays or moves to a free node.  For the center of three
  consecutive nodes (view `{0, 1, -1}` in both orientations): a stay keeps the state; otherwise
  the adversary sends it to the end whose opposite end holds two robots (one exists, since the
  `k - 1 ≥ 3` other robots are on the two ends: `k ≥ 5` by `hn`, `hc2`), giving two nodes at
  distance two with two robots each.

The fixed-order prefix suggested in the brief is not needed: the invariant holds for every order.
Hypotheses `h3`, `hF1`, `hnE`, `hnS`, `hnH`, `hNoIn`, `hCenter` are not used. -/

/-- One activation of robot `r` with orientation `o` (no multiplicity detection). -/
def mfes_step (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (r : Fin alg.robots)
    (o : Bool) : Fin alg.robots → ZMod n :=
  Function.update c r (dest .none alg c o r)

/-- An invariant kept round by round under the round robin of `π` gives an execution. -/
theorem mfes_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots))
    (Inv : ℕ → (Fin alg.robots → ZMod w.n) → Prop) (h0 : Inv 0 (w.start alg.robots))
    (hstep : ∀ t c, Inv t c →
      ∃ o, Inv (t + 1) (mfes_step alg c (π ⟨t % alg.robots, Nat.mod_lt _ hk⟩) o))
    (hng : ∀ t c, Inv t c → ¬ Gathered c) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos :=
  fec_exec axes hm hs ho alg w hk π Inv h0 hstep hng


/-- The set of relative positions of the occupied nodes with respect to robot `r` on the 5-ring: the image of all differences `c j - c r` for `j : Fin k`. It always contains `0`, coming from `j = r`. -/
def mfes_rel {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) : Finset (ZMod 5) :=
  Finset.univ.image (fun j => c j - c r)

/-- The six ways to place two other occupied nodes relative to the active robot. -/
theorem mfes_shapes : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ b →
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 2} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 4, 3} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 4} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 1, 3} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 2, 4} ∨
    ({0, a, b} : Finset (ZMod 5)) = {0, 2, 3} := by decide

/-- If the relative-position set `mfes_rel c r` has cardinality `3`, then it is one of the six 3-element subsets of `ZMod 5` containing `0`: `{0, 1, 2}`, `{0, 4, 3}`, `{0, 1, 4}`, `{0, 1, 3}`, `{0, 2, 4}` or `{0, 2, 3}`. -/
theorem mfes_rel_shapes {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k)
    (hcard : (mfes_rel c r).card = 3) :
    mfes_rel c r = {0, 1, 2} ∨ mfes_rel c r = {0, 4, 3} ∨
    mfes_rel c r = {0, 1, 4} ∨ mfes_rel c r = {0, 1, 3} ∨
    mfes_rel c r = {0, 2, 4} ∨ mfes_rel c r = {0, 2, 3} := by
  have hzero : 0 ∈ mfes_rel c r :=
    Finset.mem_image.mpr ⟨r, Finset.mem_univ r, sub_self _⟩
  have htwo : ((mfes_rel c r).erase 0).card = 2 := by
    rw [Finset.card_erase_of_mem hzero, hcard]
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp htwo
  have hne (x : ZMod 5) (hx : x ∈ ({a, b} : Finset (ZMod 5))) : x ≠ 0 :=
    Finset.ne_of_mem_erase (he.symm ▸ hx)
  rw [← Finset.insert_erase hzero, he]
  exact mfes_shapes a b (hne a (by simp)) (hne b (by simp)) hab

/-- Translates a description of the relative-position set into the view seen by robot `r`. If `mfes_rel c r = T` and `P` characterises membership of `sign o * z` in `T`, then the no-multiplicity view at `c r` with orientation `o` is the indicator of `P`: it is `1` at `z` exactly when `P z` holds, and `0` otherwise. -/
theorem mfes_view_rel {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (o : Bool)
    (T : Finset (ZMod 5)) (P : ZMod 5 → Prop) [DecidablePred P]
    (hT : mfes_rel c r = T) (hP : ∀ z, sign o * z ∈ T ↔ P z) :
    view .none c (c r) o = fun z => if P z then 1 else 0 := by
  apply view_eq_ite_of_iff
  intro z
  rw [← hP, ← hT]
  change (∃ l, c l = c r + sign o * z) ↔ sign o * z ∈ Finset.univ.image (fun j => c j - c r)
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun j => by rw [sub_eq_iff_eq_add, add_comm]

/-- The cardinality of the relative-position set `mfes_rel c r` equals the cardinality of the image of `c`, the set of occupied nodes. Translating every position by `- c r` is injective, so it does not change the number of distinct positions. -/
theorem mfes_rel_card {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) :
    (mfes_rel c r).card = (Finset.univ.image c).card := by
  change (Finset.univ.image (((· - c r) : ZMod 5 → ZMod 5) ∘ c)).card = _
  rw [← Finset.image_image]
  exact Finset.card_image_of_injective _ fun _ _ h => sub_left_inj.mp h

/-- Erasing the node `c r` occupied by robot `r` from the set of occupied nodes loses nothing that a move of `r` to `y` cannot restore through the other robots: every occupied node other than `c r` is still in the image of `Function.update c r y`, since robots `j ≠ r` keep their positions. -/
theorem mfes_erase_subset {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (y : ZMod 5) :
    (Finset.univ.image c).erase (c r) ⊆ Finset.univ.image (Function.update c r y) := by
  intro z hz
  obtain ⟨hne, hz⟩ := Finset.mem_erase.mp hz
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz
  have hjr : j ≠ r := fun e => hne (e ▸ hj.symm)
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [Function.update_of_ne hjr, hj]⟩

/-! ### Small facts on the 5-ring -/

/-- Basic arithmetic on the 5-ring: for every `p : ZMod 5`, `p` differs from both neighbours `p - 1` and `p + 1`, the two neighbours differ from each other, and `p - 1 + 2 = p + 1`. -/
theorem mfes_fd : ∀ p : ZMod 5, p ≠ p - 1 ∧ p ≠ p + 1 ∧ p - 1 ≠ p + 1 ∧ p - 1 + 2 = p + 1 := by
  decide

/-- No node of the 5-ring is at distance two from itself: `a ≠ a + 2` for every `a : ZMod 5`. -/
theorem mfes_ne2 : ∀ a : ZMod 5, a ≠ a + 2 := by decide

/-- Decodes a relative position on the 5-ring: if `x - p` is `0`, `1` or `4`, then respectively `x = p`, `x = p + 1` or `x = p - 1` (using `4 = -1` in `ZMod 5`). -/
theorem mfes_relx : ∀ x p : ZMod 5,
    (x - p = 0 → x = p) ∧ (x - p = 1 → x = p + 1) ∧ (x - p = 4 → x = p - 1) := by decide

/-- A neighbour of a node at distance two from `a` is away from both `a` and `a + 2`. If `x = a` or `x = a + 2` and `y = x + 1` or `y = x - 1`, then `y ≠ a`, `y ≠ a + 2`, and `a ≠ a + 2`. -/
theorem mfes_dist2 : ∀ a x y : ZMod 5, (x = a ∨ x = a + 2) → (y = x + 1 ∨ y = x - 1) →
    y ≠ a ∧ y ≠ a + 2 ∧ a ≠ a + 2 := by decide

/-- With no multiplicity detection, the destination of robot `r` at `c r` under orientation `o` is either its current node `c r` (stay) or one of the two neighbouring nodes `c r + 1` and `c r - 1`. -/
theorem mfes_dest_cases (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n) (o : Bool)
    (r : Fin alg.robots) :
    dest .none alg c o r = c r ∨ dest .none alg c o r = c r + 1 ∨
      dest .none alg c o r = c r - 1 := by
  unfold dest
  generalize alg.move n (view .none c (c r) o) = m
  cases m <;> cases o
  · left; show c r + -1 * 0 = c r; ring
  · left; show c r + 1 * 0 = c r; ring
  · right; right; show c r + -1 * 1 = c r - 1; ring
  · right; left; show c r + 1 * 1 = c r + 1; ring
  · right; left; show c r + -1 * -1 = c r + 1; ring
  · right; right; show c r + 1 * -1 = c r - 1; ring

/-- The difference `c l - c r` between the positions of any two robots `l` and `r` lies in the relative-position set `mfes_rel c r`, by definition of that set as the image of all such differences. -/
theorem mfes_mem_rel {k : ℕ} (c : Fin k → ZMod 5) (r l : Fin k) : c l - c r ∈ mfes_rel c r :=
  Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩

theorem mfes_three {k : ℕ} (c : Fin k → ZMod 5) (x y z : ZMod 5) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : ∃ j, c j = x) (hy : ∃ j, c j = y) (hz : ∃ j, c j = z) :
    3 ≤ (Finset.univ.image c).card := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  obtain ⟨l, hl⟩ := hz
  have hsub : ({x, y, z} : Finset (ZMod 5)) ⊆ Finset.univ.image c := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
  have h3 : ({x, y, z} : Finset (ZMod 5)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have := Finset.card_le_card hsub
  omega

/-- Of `≥ 3` robots on two nodes `p - 1`, `p + 1`, two share a node. -/
theorem mfes_two_side {k : ℕ} (hk : 4 ≤ k) (c : Fin k → ZMod 5) (r : Fin k) (p : ZMod 5)
    (h : ∀ l, l ≠ r → c l = p - 1 ∨ c l = p + 1) :
    (∃ i j, i ≠ j ∧ c i = p + 1 ∧ c j = p + 1) ∨ (∃ i j, i ≠ j ∧ c i = p - 1 ∧ c j = p - 1) := by
  let T := Finset.univ.erase r
  have hT : 3 ≤ T.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
    omega
  have hsub : T ⊆ T.filter (fun l => c l = p + 1) ∪ T.filter (fun l => c l = p - 1) := by
    intro l hl
    rcases h l (Finset.ne_of_mem_erase hl) with h1 | h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, h1⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, h1⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  by_cases h1 : 1 < (T.filter (fun l => c l = p + 1)).card
  · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1
    exact Or.inl ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
  · have h2 : 1 < (T.filter (fun l => c l = p - 1)).card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h2
    exact Or.inr ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩

/-! ### The invariant -/

/-- Two occupied nodes at distance two, every robot sharing its node with another. -/
def mfes_D2 {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ a : ZMod 5, (∀ j, c j = a ∨ c j = a + 2) ∧ (∃ j, c j = a) ∧ (∃ j, c j = a + 2) ∧
    ∀ j, ∃ l, l ≠ j ∧ c l = c j

/-- The invariant kept by the adversary. -/
def mfes_Inv {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  3 ≤ (Finset.univ.image c).card ∨ mfes_D2 c

theorem mfes_inv_ng {k : ℕ} (c : Fin k → ZMod 5) (hc : mfes_Inv c) : ¬ Gathered c := by
  intro hg
  rcases hc with hc | ⟨a, -, ⟨ja, hja⟩, ⟨jb, hjb⟩, -⟩
  · obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.image c).card)
    obtain ⟨i, -, -⟩ := Finset.mem_image.mp hz
    have hsub : Finset.univ.image c ⊆ {c i} := by
      intro z hz
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_singleton, ← hj]
      exact hg j i
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  · have := hg ja jb
    rw [hja, hjb] at this
    exact mfes_ne2 a this

/-- The center of three consecutive nodes, alone, moved to `y`: two nodes at distance two. -/
theorem mfes_C_D2 {k : ℕ} (c : Fin k → ZMod 5) (r : Fin k) (y z : ZMod 5)
    (hyz : (y = c r - 1 ∧ z = c r + 1) ∨ (y = c r + 1 ∧ z = c r - 1))
    (hoth : ∀ l, l ≠ r → c l = c r - 1 ∨ c l = c r + 1)
    (hy : ∃ q, c q = y) (hz : ∃ i j, i ≠ j ∧ c i = z ∧ c j = z) :
    mfes_D2 (Function.update c r y) := by
  obtain ⟨q, hq⟩ := hy
  obtain ⟨i, j, hij, hi, hj⟩ := hz
  obtain ⟨f1, f2, f3, f4⟩ := mfes_fd (c r)
  have hry : c r ≠ y := by
    rcases hyz with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [h1]; exact f1
    · rw [h1]; exact f2
  have hrz : c r ≠ z := by
    rcases hyz with ⟨-, h2⟩ | ⟨-, h2⟩
    · rw [h2]; exact f2
    · rw [h2]; exact f1
  have key : y = c r - 1 ∨ y = c r + 1 := by
    rcases hyz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hlz : ∀ l, l ≠ r → c l = y ∨ c l = z := by
    intro l hl
    rcases hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hoth l hl
    · rw [h1, h2]; exact (hoth l hl).symm
  have hqr : q ≠ r := fun e => hry (by rw [← e, hq])
  have hir : i ≠ r := fun e => hrz (by rw [← e, hi])
  have hjr : j ≠ r := fun e => hrz (by rw [← e, hj])
  refine ⟨c r - 1, ?_⟩
  rw [f4]
  refine ⟨fun l => ?_, ?_, ?_, fun l => ?_⟩
  · by_cases hl : l = r
    · rw [hl, Function.update_self]; exact key
    · rw [Function.update_of_ne hl]; exact hoth l hl
  · rcases hyz with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact ⟨r, by rw [Function.update_self, h1]⟩
    · exact ⟨i, by rw [Function.update_of_ne hir, hi, h2]⟩
  · rcases hyz with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact ⟨i, by rw [Function.update_of_ne hir, hi, h2]⟩
    · exact ⟨r, by rw [Function.update_self, h1]⟩
  · by_cases hl : l = r
    · rw [hl]
      exact ⟨q, hqr, by rw [Function.update_of_ne hqr, hq, Function.update_self]⟩
    · rw [Function.update_of_ne hl]
      rcases hlz l hl with h | h
      · exact ⟨r, Ne.symm hl, by rw [Function.update_self, h]⟩
      · by_cases hli : l = i
        · exact ⟨j, by rw [hli]; exact Ne.symm hij, by rw [Function.update_of_ne hjr, hj, h]⟩
        · exact ⟨i, Ne.symm hli, by rw [Function.update_of_ne hir, hi, h]⟩

/-- In a three-node support, either `r` is the center of three consecutive nodes, or the
adversary can make `r` stay or move to a free node. -/
theorem mfes_choice (alg : RingProgram)
    (hS : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hStay : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (hcard : (mfes_rel c r).card = 3) :
    mfes_rel c r = {0, 1, 4} ∨
      ∃ o, sign o * ((alg.move 5 (view .none c (c r) o)).delta : ZMod 5) = 0 ∨
        sign o * ((alg.move 5 (view .none c (c r) o)).delta : ZMod 5) ∉ mfes_rel c r := by
  rcases mfes_rel_shapes c r hcard with h | h | h | h | h | h
  · right
    rcases hStay with hs | hs
    · refine ⟨true, Or.inl ?_⟩
      rw [mfes_view_rel c r true _ (fun z => z = 0 ∨ z = 1 ∨ z = 2) h (by decide), hs]
      decide
    · refine ⟨false, Or.inl ?_⟩
      rw [mfes_view_rel c r false _ (fun z => z = 0 ∨ z = -1 ∨ z = -2) h (by decide), hs]
      decide
  · right
    rcases hStay with hs | hs
    · refine ⟨false, Or.inl ?_⟩
      rw [mfes_view_rel c r false _ (fun z => z = 0 ∨ z = 1 ∨ z = 2) h (by decide), hs]
      decide
    · refine ⟨true, Or.inl ?_⟩
      rw [mfes_view_rel c r true _ (fun z => z = 0 ∨ z = -1 ∨ z = -2) h (by decide), hs]
      decide
  · exact Or.inl h
  · right
    rcases hS with hs | hs
    · refine ⟨true, Or.inl ?_⟩
      rw [mfes_view_rel c r true _ (fun z => z = 0 ∨ z = 1 ∨ z = 3) h (by decide), hs]
      decide
    · refine ⟨false, Or.inl ?_⟩
      rw [mfes_view_rel c r false _ (fun z => z = 0 ∨ z = 2 ∨ z = 4) h (by decide), hs]
      decide
  · right
    rcases hS with hs | hs
    · refine ⟨false, Or.inl ?_⟩
      rw [mfes_view_rel c r false _ (fun z => z = 0 ∨ z = 1 ∨ z = 3) h (by decide), hs]
      decide
    · refine ⟨true, Or.inl ?_⟩
      rw [mfes_view_rel c r true _ (fun z => z = 0 ∨ z = 2 ∨ z = 4) h (by decide), hs]
      decide
  · right
    refine ⟨true, ?_⟩
    rw [h]
    cases alg.move 5 (view .none c (c r) true)
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

/-- The invariant is kept by one activation, for a suitable orientation. -/
theorem mfes_step_inv (alg : RingProgram) (hk4 : 4 ≤ alg.robots)
    (hS : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hStay : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (r : Fin alg.robots) (hc : mfes_Inv c) :
    ∃ o, mfes_Inv (mfes_step alg c r o) := by
  rcases hc with hc | ⟨a, hall, ⟨ja, hja⟩, ⟨jb, hjb⟩, hcomp⟩
  · let S := Finset.univ.image c
    have hr : c r ∈ S := Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩
    have hcard : (S.erase (c r)).card = S.card - 1 := Finset.card_erase_of_mem hr
    by_cases h3 : S.card = 3
    · rcases mfes_choice alg hS hStay c r ((mfes_rel_card c r).trans h3) with hC | ⟨o, hsafe⟩
      · by_cases hal : ∃ l, l ≠ r ∧ c l = c r
        · obtain ⟨l, hlr, hl⟩ := hal
          refine ⟨true, Or.inl ?_⟩
          have hsub : S ⊆ Finset.univ.image (mfes_step alg c r true) := by
            intro z hz
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hz
            by_cases hjr : j = r
            · refine Finset.mem_image.mpr ⟨l, Finset.mem_univ l, ?_⟩
              unfold mfes_step
              rw [Function.update_of_ne hlr, hl, ← hjr, hj]
            · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by
                unfold mfes_step; rw [Function.update_of_ne hjr, hj]⟩
          have := Finset.card_le_card hsub
          change 3 ≤ S.card at hc
          omega
        · have hal' : ∀ l, l ≠ r → c l ≠ c r := fun l hl e => hal ⟨l, hl, e⟩
          have hoth : ∀ l, l ≠ r → c l = c r - 1 ∨ c l = c r + 1 := by
            intro l hl
            have hm := mfes_mem_rel c r l
            rw [hC] at hm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            have hx := mfes_relx (c l) (c r)
            rcases hm with h | h | h
            · exact absurd (hx.1 h) (hal' l hl)
            · exact Or.inr (hx.2.1 h)
            · exact Or.inl (hx.2.2 h)
          have hocc : ∀ y, (y = c r - 1 ∨ y = c r + 1) → ∃ q, c q = y := by
            intro y hy
            have h1 : (1 : ZMod 5) ∈ mfes_rel c r := by rw [hC]; decide
            have h4 : (4 : ZMod 5) ∈ mfes_rel c r := by rw [hC]; decide
            rcases hy with rfl | rfl
            · obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h4
              exact ⟨q, (mfes_relx (c q) (c r)).2.2 hq⟩
            · obtain ⟨q, -, hq⟩ := Finset.mem_image.mp h1
              exact ⟨q, (mfes_relx (c q) (c r)).2.1 hq⟩
          have hv : ∀ o, view .none c (c r) o =
              fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0 := fun o =>
            mfes_view_rel c r o _ (fun z => z = 0 ∨ z = 1 ∨ z = -1) hC (by cases o <;> decide)
          by_cases hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) = .stay
          · refine ⟨true, Or.inl ?_⟩
            have hd : dest .none alg c true r = c r := by
              unfold dest; rw [hv true, hm]; show c r + 1 * 0 = c r; ring
            unfold mfes_step; rw [hd, Function.update_eq_self]; exact hc
          · have go : ∀ y z, (y = c r - 1 ∧ z = c r + 1) ∨ (y = c r + 1 ∧ z = c r - 1) →
                (∃ i j, i ≠ j ∧ c i = z ∧ c j = z) → ∃ o, mfes_Inv (mfes_step alg c r o) := by
              intro y z hyz hz
              have hy : y = c r - 1 ∨ y = c r + 1 :=
                hyz.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
              obtain ⟨o, ho⟩ := exists_orient_add_delta_eq _ hm (c r) y hy
              refine ⟨o, Or.inr ?_⟩
              have hd : dest .none alg c o r = y := by unfold dest; rw [hv o]; exact ho
              unfold mfes_step; rw [hd]
              exact mfes_C_D2 c r y z hyz hoth (hocc y hy) hz
            rcases mfes_two_side hk4 c r (c r) hoth with hz | hz
            · exact go (c r - 1) (c r + 1) (Or.inl ⟨rfl, rfl⟩) hz
            · exact go (c r + 1) (c r - 1) (Or.inr ⟨rfl, rfl⟩) hz
      · refine ⟨o, Or.inl ?_⟩
        let y := dest .none alg c o r
        change 3 ≤ (Finset.univ.image (Function.update c r y)).card
        rcases hsafe with hsame | hfresh
        · have hy : y = c r := by change c r + _ = c r; rw [hsame, add_zero]
          rw [hy, Function.update_eq_self]; exact hc
        · have hnew : y ∉ S := by
            intro h
            obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
            apply hfresh
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj]; unfold y dest; ring⟩
          have hsub : insert y (S.erase (c r)) ⊆ Finset.univ.image (Function.update c r y) := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, Function.update_self _ _ _⟩
            · exact mfes_erase_subset c r y hz
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun hy => hnew (Finset.mem_of_mem_erase hy)), hcard,
            h3] at hle
          exact hle
    · refine ⟨true, Or.inl ?_⟩
      have hle := Finset.card_le_card (mfes_erase_subset c r (dest .none alg c true r))
      change 3 ≤ (Finset.univ.image (Function.update c r (dest .none alg c true r))).card
      rw [hcard] at hle
      change 3 ≤ S.card at hc
      omega
  · refine ⟨true, ?_⟩
    have hfree : ∀ x, (∃ j, c j = x) → ∃ q, q ≠ r ∧ c q = x := by
      rintro x ⟨j, hj⟩
      by_cases hjr : j = r
      · obtain ⟨l, hlr, hl⟩ := hcomp r
        exact ⟨l, hlr, by rw [hl, ← hjr, hj]⟩
      · exact ⟨j, hjr, hj⟩
    have fin : (dest .none alg c true r = c r + 1 ∨ dest .none alg c true r = c r - 1) →
        mfes_Inv (mfes_step alg c r true) := by
      intro hd
      left
      obtain ⟨hya, hyb, hab⟩ := mfes_dist2 a (c r) _ (hall r) hd
      obtain ⟨qa, hqa, hqa'⟩ := hfree a ⟨ja, hja⟩
      obtain ⟨qb, hqb, hqb'⟩ := hfree (a + 2) ⟨jb, hjb⟩
      unfold mfes_step
      exact mfes_three _ a (a + 2) _ hab (Ne.symm hya) (Ne.symm hyb)
        ⟨qa, by rw [Function.update_of_ne hqa, hqa']⟩
        ⟨qb, by rw [Function.update_of_ne hqb, hqb']⟩
        ⟨r, Function.update_self _ _ _⟩
    rcases mfes_dest_cases alg c true r with hd | hd | hd
    · right
      unfold mfes_step
      rw [hd, Function.update_eq_self]
      exact ⟨a, hall, ⟨ja, hja⟩, ⟨jb, hjb⟩, hcomp⟩
    · exact fin (Or.inl hd)
    · exact fin (Or.inr hd)

/-- The fixed-order adversary for this branch of the five-ring tower start. -/
theorem fiveTowerMoveS_manyFwd_rest_endStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .fwd) (hnS : alg.move w.n (fun z => if z = 1 then 0 else 1) ≠ .stay)
    (hnH : alg.move w.n (fun z => if z = 1 then 0 else 1) = .fwd → alg.move w.n (fun z => if z = -2 then 0 else 1) ≠ .stay ∧ alg.move w.n (fun z => if z = 2 then 0 else 1) ≠ .stay)
    (hNoIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hStay : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hle, c0⟩
  dsimp at h5
  subst n
  obtain ⟨a, b, hab, ha, hb⟩ := hn.2.1
  obtain ⟨l, hl⟩ := hn.2.2.1
  obtain ⟨d, hd⟩ := hn.2.2.2
  change c0 alg.robots a = 0 at ha
  change c0 alg.robots b = 0 at hb
  change c0 alg.robots l = 1 at hl
  change c0 alg.robots d = 3 at hd
  have hk4 : 4 ≤ alg.robots := by
    have hpos : ∀ x y : Fin alg.robots, c0 alg.robots x ≠ c0 alg.robots y → x ≠ y :=
      fun x y h e => h (congrArg _ e)
    have h1 : l ≠ d := hpos l d (by rw [hl, hd]; decide)
    have h2 : b ∉ ({l, d} : Finset (Fin alg.robots)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hpos b l (by rw [hb, hl]; decide), hpos b d (by rw [hb, hd]; decide)⟩
    have h3' : a ∉ ({b, l, d} : Finset (Fin alg.robots)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hpos a l (by rw [ha, hl]; decide), hpos a d (by rw [ha, hd]; decide)⟩
    have hc : ({a, b, l, d} : Finset (Fin alg.robots)).card = 4 := by
      rw [Finset.card_insert_of_notMem h3', Finset.card_insert_of_notMem h2, Finset.card_pair h1]
    have := Finset.card_le_univ ({a, b, l, d} : Finset (Fin alg.robots))
    rw [Fintype.card_fin] at this
    omega
  have hk : 0 < alg.robots := by omega
  refine mfes_exec axes hm hs ho alg _ hk (Equiv.refl _) (fun _ c => mfes_Inv c) ?_
    (fun t c hc => mfes_step_inv alg hk4 hS hStay c _ hc) (fun t c hc => mfes_inv_ng c hc)
  show mfes_Inv (c0 alg.robots)
  left
  have hsub : ({0, 1, 3} : Finset (ZMod 5)) ⊆ Finset.univ.image (c0 alg.robots) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
    · exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩
    · exact Finset.mem_image.mpr ⟨d, Finset.mem_univ d, hd⟩
  exact (show 3 ≤ ({0, 1, 3} : Finset (ZMod 5)).card by decide).trans (Finset.card_le_card hsub)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
