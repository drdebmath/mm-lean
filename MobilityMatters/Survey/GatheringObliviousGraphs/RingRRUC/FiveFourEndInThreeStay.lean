module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndInThreeAway
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# The 5-ring with one hole, endpoints move inward and the three-node endpoint stays

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_endInThreeStay` → PROVED
(CONDITIONAL: the move hypotheses `h0`, `h1`).
Conditional proof piece for task #1374 under no multiplicity detection and round robin.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
Status table (task #1394, piece of #1374; [Navarra2025Oblivious] Corollary III.1, pp. 5–6):

source → Lean name → status
* Cor. III.1, branch "endpoints move inward, the three-node endpoint stays" →
  `fiveFour_endInThreeStay` → PROVED (CONDITIONAL: the move hypotheses `h0`, `h1` of this branch of
  the corollary).  The sub-branch where the centre of three consecutive nodes leaves and a robot of two
  nodes at distance two moves away in both frames is `fiveFour_endInThreeAway` (task #1419,
  `RingRRUC/FiveFourEndInThreeAway.lean`, proved); every other sub-branch is proved here.

The adversary.  The order first activates every robot at the endpoint `y + 1` next to the hole `y`
(frame into the four-node interval: by `h0` they move to `y + 2`), which gives three consecutive nodes
`y + 2, y + 3, y + 4`.  From then on the configurations stay in a set that every robot, whatever its turn,
can keep with some orientation:
* the centre stays: three consecutive nodes, every robot stays (endpoints by `h1`, frame towards the
  centre);
* the centre leaves and a robot at distance two can stay or can move to the middle node: three consecutive
  nodes, or two nodes at distance two with at least two robots each.  The centre is sent to the endpoint
  with fewer robots, so that when it empties both sides keep two robots (`k ≥ 5`); from two nodes at
  distance two a robot stays or returns to the middle node.
The orientation is chosen from the current configuration; the cyclic permutation is fixed once (the
robots at `y + 1` first, `Tuple.sort`), and the prefix robots keep their turns.  Multiplicities are
arbitrary.
-/

/-- Updating robot `j` of the configuration `c` to the node `v` changes the number of robots at `x`: `count (Function.update c j v) x` plus one if `c j = x` equals `count c x` plus one if `v = x`. -/
private theorem eits_count_update {n k : ℕ} (c : Fin k → ZMod n) (j : Fin k) (v x : ZMod n) :
    count (Function.update c j v) x + (if c j = x then 1 else 0) =
      count c x + (if v = x then 1 else 0) := by
  simp only [count, Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, (if Function.update c j v i = x then 1 else 0) =
      ∑ i ∈ Finset.univ.erase j, (if c i = x then 1 else 0) :=
    Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  rw [hrest, Function.update_self]
  ring

/-- If every robot of `c` is at one of the three distinct nodes `a`, `b`, `d` of the 5-ring (`hab`, `had`, `hbd`, `h`), the three counts `count c a`, `count c b`, `count c d` add up to the number of robots `k`. -/
private theorem eits_count3 {k : ℕ} (c : Fin k → ZMod 5) (a b d : ZMod 5)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (h : ∀ j, c j = a ∨ c j = b ∨ c j = d) :
    count c a + count c b + count c d = k := by
  simp only [count, Finset.card_filter, ← Finset.sum_add_distrib]
  have hone : ∀ i : Fin k, ((if c i = a then 1 else 0) + (if c i = b then 1 else 0) +
      (if c i = d then 1 else 0) : ℕ) = 1 := by
    intro i
    rcases h i with h | h | h <;> simp [h, hab, had, hbd, hab.symm, had.symm, hbd.symm]
  rw [Finset.sum_congr rfl (fun i _ => hone i)]
  simp

/-- If robot `j` of `c` is at the node `x` (`h : c j = x`), then `count c x` is positive. -/
private theorem eits_count_pos {n k : ℕ} {c : Fin k → ZMod n} {j : Fin k} {x : ZMod n}
    (h : c j = x) : 0 < count c x :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- If `count c x` is positive, some robot `j` of `c` is at the node `x`. -/
private theorem eits_exists_of_pos {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (h : 0 < count c x) : ∃ j, c j = x := by
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h
  exact ⟨j, (Finset.mem_filter.mp hj).2⟩

/-- If no robot `i` of `c` is at the node `x` (`h : ∀ i, c i ≠ x`), then `count c x = 0`. -/
private theorem eits_count_zero_of {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (h : ∀ i, c i ≠ x) : count c x = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun i _ => h i))

/-- If `count c x = 0`, then every robot `i` of `c` is at a node different from `x`. -/
private theorem eits_ne_of_count_zero {n k : ℕ} {c : Fin k → ZMod n} {x : ZMod n}
    (h : count c x = 0) (i : Fin k) : c i ≠ x := fun hi => by
  have := eits_count_pos hi
  omega

/-- If two distinct nodes `a ≠ b` of the 5-ring both hold a robot of `c` (`ha`, `hb`), then `c` is not `Gathered`. -/
private theorem eits_ng {k : ℕ} {c : Fin k → ZMod 5} {a b : ZMod 5} (ha : 0 < count c a)
    (hb : 0 < count c b) (hab : a ≠ b) : ¬ Gathered c := by
  intro hg
  obtain ⟨i, hi⟩ := eits_exists_of_pos ha
  obtain ⟨j, hj⟩ := eits_exists_of_pos hb
  exact hab (hi.symm.trans ((hg i j).trans hj))

/-- If every robot of `c` is at a node satisfying `S` (`h`), and the node `v` satisfies `S` (`hv`), then after moving robot `j` to `v` every robot of `Function.update c j v` is still at a node satisfying `S`. -/
private theorem eits_upd_mem {k : ℕ} {c : Fin k → ZMod 5} {S : ZMod 5 → Prop}
    (h : ∀ i, S (c i)) (j : Fin k) (v : ZMod 5) (hv : S v) :
    ∀ i, S (Function.update c j v i) := by
  intro i
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h i

/-- If the occupied nodes of `c` are exactly those satisfying `P` (`hP`: each node with `P` is occupied, `hN`: every robot is at a node with `P`), then the view without multiplicity detection of `c` from the node `p` with orientation `o` is the indicator function `fun z => if P (p + sign o * z) then 1 else 0`. -/
private theorem eits_view {k : ℕ} (c : Fin k → ZMod 5) (P : ZMod 5 → Prop) [DecidablePred P]
    (hP : ∀ y, P y → 0 < count c y) (hN : ∀ j, P (c j)) (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if P (p + sign o * z) then 1 else 0 :=
  tower5_view_indicator c P
    (fun y => ⟨fun h => eits_exists_of_pos (hP y h), fun ⟨j, hj⟩ => hj ▸ hN j⟩) p o

/-! Facts of the 5-ring, checked by evaluation. -/

/-- On the 5-ring the three nodes `x - 1`, `x`, `x + 1` are pairwise distinct (checked by `decide`). -/
private theorem eits_ne : ∀ x : ZMod 5, x - 1 ≠ x ∧ x ≠ x + 1 ∧ x - 1 ≠ x + 1 := by decide

/-- Facts about the nodes `y + 2`, `y + 3`, `y + 4` of the 5-ring, for every `y`: they differ from `y`, `y + 3` and `y + 4` differ from `y + 1`, `y + 2 = y + 3 - 1`, `y + 4 = y + 3 + 1` and `y + 3 ≠ y + 4` (checked by `decide`). -/
private theorem eits_yfacts : ∀ y : ZMod 5, y + 2 ≠ y ∧ y + 3 ≠ y ∧ y + 4 ≠ y ∧ y + 3 ≠ y + 1 ∧
    y + 4 ≠ y + 1 ∧ y + 2 = y + 3 - 1 ∧ y + 4 = y + 3 + 1 ∧ y + 3 ≠ y + 4 := by decide

/-- On the 5-ring, a node `v` different from the hole `y` and from `y + 1` is one of the three consecutive nodes `y + 3 - 1`, `y + 3`, `y + 3 + 1` (checked by `decide`). -/
private theorem eits_rest : ∀ y v : ZMod 5, v ≠ y → v ≠ y + 1 →
    v = y + 3 - 1 ∨ v = y + 3 ∨ v = y + 3 + 1 := by decide

/-- For every `y z : ZMod 5`, the indicator of `y + 1 + sign true * z ≠ y` is `0` exactly when `z = -1`, and `1` otherwise (checked by `decide`). -/
private theorem eits_v0 : ∀ y z : ZMod 5,
    (if y + 1 + sign true * z ≠ y then (1 : ℕ) else 0) = if z = -1 then 0 else 1 := by decide

/-- For every `y : ZMod 5`, a forward move from `y + 1` with `sign true` lands at `y + 2` (checked by `decide`). -/
private theorem eits_f2 : ∀ y : ZMod 5, y + 1 + sign true * (Move.delta (n := 5) .fwd) = y + 2 := by
  decide

/-- For every `x z : ZMod 5`, with `sign true` the node `x - 1 + sign true * z` lies in the three consecutive nodes `x - 1`, `x`, `x + 1` exactly when `z = 0 ∨ z = 1 ∨ z = 2` (checked by `decide`). -/
private theorem eits_vL : ∀ x z : ZMod 5, (x - 1 + sign true * z = x - 1 ∨
    x - 1 + sign true * z = x ∨ x - 1 + sign true * z = x + 1) ↔ (z = 0 ∨ z = 1 ∨ z = 2) := by
  decide

/-- For every `x z : ZMod 5`, with `sign false` the node `x + 1 + sign false * z` lies in the three consecutive nodes `x - 1`, `x`, `x + 1` exactly when `z = 0 ∨ z = 1 ∨ z = 2` (checked by `decide`). -/
private theorem eits_vR : ∀ x z : ZMod 5, (x + 1 + sign false * z = x - 1 ∨
    x + 1 + sign false * z = x ∨ x + 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = 1 ∨ z = 2) := by
  decide

/-- For every orientation `o : Bool` and every `x z : ZMod 5`, the node `x + sign o * z` lies in the three consecutive nodes `x - 1`, `x`, `x + 1` exactly when `z = -1 ∨ z = 0 ∨ z = 1` (checked by `decide`). -/
private theorem eits_vC : ∀ (o : Bool) (x z : ZMod 5), (x + sign o * z = x - 1 ∨
    x + sign o * z = x ∨ x + sign o * z = x + 1) ↔ (z = -1 ∨ z = 0 ∨ z = 1) := by
  decide

/-- For every `x z : ZMod 5`, with `sign true` the node `x - 1 + sign true * z` is one of the two distance-two nodes `x - 1` and `x + 1` (not `x`) exactly when `z = 0 ∨ z = 2` (checked by `decide`). -/
private theorem eits_dLt : ∀ x z : ZMod 5, (x - 1 + sign true * z = x - 1 ∨
    x - 1 + sign true * z = x + 1) ↔ (z = 0 ∨ z = 2) := by decide

/-- For every `x z : ZMod 5`, with `sign false` the node `x - 1 + sign false * z` is one of the two distance-two nodes `x - 1` and `x + 1` (not `x`) exactly when `z = 0 ∨ z = -2` (checked by `decide`). -/
private theorem eits_dLf : ∀ x z : ZMod 5, (x - 1 + sign false * z = x - 1 ∨
    x - 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = -2) := by decide

/-- For every `x z : ZMod 5`, with `sign false` the node `x + 1 + sign false * z` is one of the two distance-two nodes `x - 1` and `x + 1` (not `x`) exactly when `z = 0 ∨ z = 2` (checked by `decide`). -/
private theorem eits_dRf : ∀ x z : ZMod 5, (x + 1 + sign false * z = x - 1 ∨
    x + 1 + sign false * z = x + 1) ↔ (z = 0 ∨ z = 2) := by decide

/-- For every `x z : ZMod 5`, with `sign true` the node `x + 1 + sign true * z` is one of the two distance-two nodes `x - 1` and `x + 1` (not `x`) exactly when `z = 0 ∨ z = -2` (checked by `decide`). -/
private theorem eits_dRt : ∀ x z : ZMod 5, (x + 1 + sign true * z = x - 1 ∨
    x + 1 + sign true * z = x + 1) ↔ (z = 0 ∨ z = -2) := by decide

/-- For every `x : ZMod 5`, the four combinations of orientation and move direction send `x` to `x - 1` or `x + 1` as stated: `sign false` with `.fwd` gives `x - 1`, `sign true` with `.fwd` gives `x + 1`, `sign true` with `.bwd` gives `x - 1`, and `sign false` with `.bwd` gives `x + 1` (checked by `decide`). -/
private theorem eits_mv : ∀ x : ZMod 5,
    x + sign false * (Move.delta (n := 5) .fwd) = x - 1 ∧
    x + sign true * (Move.delta (n := 5) .fwd) = x + 1 ∧
    x + sign true * (Move.delta (n := 5) .bwd) = x - 1 ∧
    x + sign false * (Move.delta (n := 5) .bwd) = x + 1 := by decide

/-- For every `x : ZMod 5`, the four inward combinations move from `x - 1` or `x + 1` to `x`: `x - 1` with `sign true` and `.fwd`, `x + 1` with `sign false` and `.fwd`, `x - 1` with `sign false` and `.bwd`, and `x + 1` with `sign true` and `.bwd` (checked by `decide`). -/
private theorem eits_dm : ∀ x : ZMod 5,
    x - 1 + sign true * (Move.delta (n := 5) .fwd) = x ∧
    x + 1 + sign false * (Move.delta (n := 5) .fwd) = x ∧
    x - 1 + sign false * (Move.delta (n := 5) .bwd) = x ∧
    x + 1 + sign true * (Move.delta (n := 5) .bwd) = x := by decide

/-! Configurations. -/

/-- Exactly the three consecutive nodes `x - 1, x, x + 1` are occupied. -/
def eitsC3 {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop :=
  (∀ j, c j = x - 1 ∨ c j = x ∨ c j = x + 1) ∧
    0 < count c (x - 1) ∧ 0 < count c x ∧ 0 < count c (x + 1)

/-- Exactly the nodes `x - 1, x + 1` are occupied, each by at least two robots. -/
def eitsD2 {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) : Prop :=
  (∀ j, c j = x - 1 ∨ c j = x + 1) ∧ 1 < count c (x - 1) ∧ 1 < count c (x + 1)

/-- A configuration `c : Fin k → ZMod 5` is `eitsSafe` when, for some centre `x : ZMod 5`, it is either `eitsC3 c x` (robots only on the three consecutive nodes `x - 1`, `x`, `x + 1`, each occupied) or `eitsD2 c x` (robots only on the two distance-two nodes `x - 1` and `x + 1`, each occupied by at least two robots). -/
def eitsSafe {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ x, eitsC3 c x ∨ eitsD2 c x

private theorem eits_c3_ng {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsC3 c x) :
    ¬ Gathered c :=
  eits_ng h.2.1 h.2.2.1 (eits_ne x).1

private theorem eits_safe_ng {k : ℕ} {c : Fin k → ZMod 5} (h : eitsSafe c) : ¬ Gathered c := by
  obtain ⟨x, h | h⟩ := h
  · exact eits_c3_ng h
  · exact eits_ng (by have := h.2.1; omega) (by have := h.2.2; omega) (eits_ne x).2.2

private theorem eits_c3_view {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsC3 c x)
    (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = x - 1 ∨ p + sign o * z = x ∨
      p + sign o * z = x + 1) then 1 else 0 :=
  eits_view c (fun y => y = x - 1 ∨ y = x ∨ y = x + 1)
    (by rintro y (rfl | rfl | rfl); exacts [h.2.1, h.2.2.1, h.2.2.2]) h.1 p o

private theorem eits_d2_view {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsD2 c x)
    (p : ZMod 5) (o : Bool) :
    view .none c p o = fun z => if (p + sign o * z = x - 1 ∨ p + sign o * z = x + 1)
      then 1 else 0 :=
  eits_view c (fun y => y = x - 1 ∨ y = x + 1)
    (by rintro y (rfl | rfl); exacts [Nat.zero_lt_of_lt h.2.1, Nat.zero_lt_of_lt h.2.2]) h.1 p o

private theorem eits_dest_of_view (alg : RingProgram) {c : Fin alg.robots → ZMod 5}
    {j : Fin alg.robots} {o : Bool} {V : ZMod 5 → ℕ} (h : view .none c (c j) o = V) :
    dest .none alg c o j = c j + sign o * (alg.move 5 V).delta := by
  show c j + sign o * (alg.move 5 (view .none c (c j) o)).delta = _
  rw [h]

private theorem eits_end_stay (alg : RingProgram)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    {c : Fin alg.robots → ZMod 5} {x : ZMod 5} (h : eitsC3 c x) (j : Fin alg.robots)
    (hj : c j = x - 1 ∨ c j = x + 1) : ∃ o, dest .none alg c o j = c j := by
  rcases hj with hj | hj
  · have hv : view .none c (c j) true = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
      rw [eits_c3_view h, hj]
      funext z
      exact if_congr (eits_vL x z) rfl rfl
    exact ⟨true, by rw [eits_dest_of_view alg hv, h1]; simp [Move.delta]⟩
  · have hv : view .none c (c j) false = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
      rw [eits_c3_view h, hj]
      funext z
      exact if_congr (eits_vR x z) rfl rfl
    exact ⟨false, by rw [eits_dest_of_view alg hv, h1]; simp [Move.delta]⟩

private theorem eits_centre_dest (alg : RingProgram) {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (h : eitsC3 c x) (j : Fin alg.robots) (hj : c j = x) (o : Bool) :
    dest .none alg c o j = x + sign o *
      (alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0)).delta := by
  have hv : view .none c (c j) o = fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
    rw [eits_c3_view h, hj]
    funext z
    exact if_congr (eits_vC o x z) rfl rfl
  rw [eits_dest_of_view alg hv, hj]

private theorem eits_centre_move (alg : RingProgram)
    (hC : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    {c : Fin alg.robots → ZMod 5} {x : ZMod 5} (h : eitsC3 c x) (j : Fin alg.robots)
    (hj : c j = x) (v : ZMod 5) (hv : v = x - 1 ∨ v = x + 1) :
    ∃ o, dest .none alg c o j = v := by
  have hd := eits_centre_dest alg h j hj
  rcases hv with rfl | rfl
  · cases hM : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
    | stay => exact absurd hM hC
    | fwd => exact ⟨false, by rw [hd, hM]; exact (eits_mv x).1⟩
    | bwd => exact ⟨true, by rw [hd, hM]; exact (eits_mv x).2.2.1⟩
  · cases hM : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) with
    | stay => exact absurd hM hC
    | fwd => exact ⟨true, by rw [hd, hM]; exact (eits_mv x).2.1⟩
    | bwd => exact ⟨false, by rw [hd, hM]; exact (eits_mv x).2.2.2⟩

private theorem eits_vd2 {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsD2 c x) (j : Fin k) :
    (c j = x - 1 →
      view .none c (c j) true = (fun z => if z = 0 ∨ z = 2 then 1 else 0) ∧
      view .none c (c j) false = (fun z => if z = 0 ∨ z = -2 then 1 else 0)) ∧
    (c j = x + 1 →
      view .none c (c j) false = (fun z => if z = 0 ∨ z = 2 then 1 else 0) ∧
      view .none c (c j) true = (fun z => if z = 0 ∨ z = -2 then 1 else 0)) := by
  refine ⟨fun hj => ⟨?_, ?_⟩, fun hj => ⟨?_, ?_⟩⟩ <;> rw [eits_d2_view h, hj] <;> funext z
  · exact if_congr (eits_dLt x z) rfl rfl
  · exact if_congr (eits_dLf x z) rfl rfl
  · exact if_congr (eits_dRf x z) rfl rfl
  · exact if_congr (eits_dRt x z) rfl rfl

private theorem eits_d2_stay (alg : RingProgram)
    (hD : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .stay)
    {c : Fin alg.robots → ZMod 5} {x : ZMod 5} (h : eitsD2 c x) (j : Fin alg.robots)
    (hj : c j = x - 1 ∨ c j = x + 1) : ∃ o, dest .none alg c o j = c j := by
  have hv := eits_vd2 h j
  rcases hj with hj | hj <;> rcases hD with hD | hD
  · exact ⟨true, by rw [eits_dest_of_view alg (hv.1 hj).1, hD]; simp [Move.delta]⟩
  · exact ⟨false, by rw [eits_dest_of_view alg (hv.1 hj).2, hD]; simp [Move.delta]⟩
  · exact ⟨false, by rw [eits_dest_of_view alg (hv.2 hj).1, hD]; simp [Move.delta]⟩
  · exact ⟨true, by rw [eits_dest_of_view alg (hv.2 hj).2, hD]; simp [Move.delta]⟩

private theorem eits_d2_in (alg : RingProgram)
    (hD : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    {c : Fin alg.robots → ZMod 5} {x : ZMod 5} (h : eitsD2 c x) (j : Fin alg.robots)
    (hj : c j = x - 1 ∨ c j = x + 1) : ∃ o, dest .none alg c o j = x := by
  have hv := eits_vd2 h j
  rcases hj with hj | hj <;> rcases hD with hD | hD
  · exact ⟨true, by rw [eits_dest_of_view alg (hv.1 hj).1, hD, hj]; exact (eits_dm x).1⟩
  · exact ⟨false, by rw [eits_dest_of_view alg (hv.1 hj).2, hD, hj]; exact (eits_dm x).2.2.1⟩
  · exact ⟨false, by rw [eits_dest_of_view alg (hv.2 hj).1, hD, hj]; exact (eits_dm x).2.1⟩
  · exact ⟨true, by rw [eits_dest_of_view alg (hv.2 hj).2, hD, hj]; exact (eits_dm x).2.2.2⟩

/-- The centre of three consecutive nodes leaves towards the endpoint with fewer robots: three
consecutive nodes remain, or two nodes at distance two with at least two robots each (`k ≥ 5`). -/
private theorem eits_K12 {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsC3 c x) {j : Fin k}
    (hj : c j = x) (hk : 5 ≤ k) : ∃ v, (v = x - 1 ∨ v = x + 1) ∧
      (eitsC3 (Function.update c j v) x ∨ eitsD2 (Function.update c j v) x) := by
  obtain ⟨hmem, h1, h2, h3⟩ := h
  obtain ⟨n1, n2, n3⟩ := eits_ne x
  have e := eits_count_update c j
  by_cases hmany : 1 < count c x
  · refine ⟨x + 1, Or.inr rfl, Or.inl ⟨eits_upd_mem (S := fun y => y = x - 1 ∨ y = x ∨ y = x + 1)
      hmem j _ (Or.inr (Or.inr rfl)), ?_, ?_, ?_⟩⟩
    · have := e (x + 1) (x - 1)
      rw [hj, if_neg (Ne.symm n1), if_neg (Ne.symm n3)] at this
      omega
    · have := e (x + 1) x
      rw [hj, if_pos rfl, if_neg (Ne.symm n2)] at this
      omega
    · have := e (x + 1) (x + 1)
      rw [hj, if_neg n2, if_pos rfl] at this
      omega
  · have hone : count c x = 1 := by omega
    have hsum := eits_count3 c (x - 1) x (x + 1) n1 n3 n2 hmem
    have hz : ∀ v, (v = x - 1 ∨ v = x + 1) → count (Function.update c j v) x = 0 := by
      intro v hv
      have := e v x
      rw [hj, if_pos rfl] at this
      rcases hv with rfl | rfl
      · rw [if_neg n1] at this
        omega
      · rw [if_neg (Ne.symm n2)] at this
        omega
    have hmem2 : ∀ v, (v = x - 1 ∨ v = x + 1) →
        ∀ i, Function.update c j v i = x - 1 ∨ Function.update c j v i = x + 1 := by
      intro v hv i
      have hm := eits_upd_mem (S := fun y => y = x - 1 ∨ y = x ∨ y = x + 1) hmem j v
        (by rcases hv with rfl | rfl <;> simp) i
      have hne := eits_ne_of_count_zero (hz v hv) i
      rcases hm with hm | hm | hm
      · exact Or.inl hm
      · exact absurd hm hne
      · exact Or.inr hm
    by_cases hle : count c (x - 1) ≤ count c (x + 1)
    · refine ⟨x - 1, Or.inl rfl, Or.inr ⟨hmem2 _ (Or.inl rfl), ?_, ?_⟩⟩
      · have := e (x - 1) (x - 1)
        rw [hj, if_neg (Ne.symm n1), if_pos rfl] at this
        omega
      · have := e (x - 1) (x + 1)
        rw [hj, if_neg n2, if_neg n3] at this
        omega
    · refine ⟨x + 1, Or.inr rfl, Or.inr ⟨hmem2 _ (Or.inr rfl), ?_, ?_⟩⟩
      · have := e (x + 1) (x - 1)
        rw [hj, if_neg (Ne.symm n1), if_neg (Ne.symm n3)] at this
        omega
      · have := e (x + 1) (x + 1)
        rw [hj, if_neg n2, if_pos rfl] at this
        omega

/-- A robot of two nodes at distance two returns to the middle node: three consecutive nodes. -/
private theorem eits_K3 {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} (h : eitsD2 c x) {j : Fin k}
    (hj : c j = x - 1 ∨ c j = x + 1) : eitsC3 (Function.update c j x) x := by
  obtain ⟨hmem, h1, h3⟩ := h
  obtain ⟨n1, n2, n3⟩ := eits_ne x
  have hx0 : count c x = 0 := eits_count_zero_of (fun i hi => by
    rcases hmem i with h | h <;> rw [h] at hi
    exacts [n1 hi, n2 hi.symm])
  refine ⟨eits_upd_mem (S := fun y => y = x - 1 ∨ y = x ∨ y = x + 1)
    (fun i => (hmem i).elim Or.inl (fun h => Or.inr (Or.inr h))) j x (Or.inr (Or.inl rfl)),
    ?_, ?_, ?_⟩
  · have := eits_count_update c j x (x - 1)
    rw [if_neg (Ne.symm n1)] at this
    split_ifs at this <;> omega
  · have := eits_count_update c j x x
    rw [if_pos rfl, hx0] at this
    rcases hj with hj | hj <;> rw [hj] at this
    · rw [if_neg n1] at this
      omega
    · rw [if_neg (Ne.symm n2)] at this
      omega
  · have := eits_count_update c j x (x + 1)
    rw [if_neg n2] at this
    split_ifs at this <;> omega

private theorem eits_step1 (alg : RingProgram)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (hC0 : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (hc : ∃ x, eitsC3 c x) (j : Fin alg.robots) :
    ∃ o, ∃ x, eitsC3 (Function.update c j (dest .none alg c o j)) x := by
  obtain ⟨x, h⟩ := hc
  have hst : ∃ o, dest .none alg c o j = c j := by
    rcases h.1 j with hj | hj | hj
    · exact eits_end_stay alg h1 h j (Or.inl hj)
    · exact ⟨true, by rw [eits_centre_dest alg h j hj, hC0, hj]; simp [Move.delta]⟩
    · exact eits_end_stay alg h1 h j (Or.inr hj)
  obtain ⟨o, ho⟩ := hst
  exact ⟨o, x, by rw [ho, Function.update_eq_self]; exact h⟩

private theorem eits_step23 (alg : RingProgram) (hk : 5 ≤ alg.robots)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (hC : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hD : (alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
        alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .stay) ∨
      (alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
        alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd))
    (c : Fin alg.robots → ZMod 5) (hc : eitsSafe c) (j : Fin alg.robots) :
    ∃ o, eitsSafe (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨x, h | h⟩ := hc
  · rcases h.1 j with hj | hj | hj
    · obtain ⟨o, ho⟩ := eits_end_stay alg h1 h j (Or.inl hj)
      exact ⟨o, x, Or.inl (by rw [ho, Function.update_eq_self]; exact h)⟩
    · obtain ⟨v, hv, hsafe⟩ := eits_K12 h hj hk
      obtain ⟨o, ho⟩ := eits_centre_move alg hC h j hj v hv
      exact ⟨o, x, by rw [ho]; exact hsafe⟩
    · obtain ⟨o, ho⟩ := eits_end_stay alg h1 h j (Or.inr hj)
      exact ⟨o, x, Or.inl (by rw [ho, Function.update_eq_self]; exact h)⟩
  · have hj := h.1 j
    rcases hD with hD | hD
    · obtain ⟨o, ho⟩ := eits_d2_stay alg hD h j hj
      exact ⟨o, x, Or.inr (by rw [ho, Function.update_eq_self]; exact h)⟩
    · obtain ⟨o, ho⟩ := eits_d2_in alg hD h j hj
      exact ⟨o, x, Or.inl (by rw [ho]; exact eits_K3 h hj)⟩

/-! The execution: a fixed cyclic order, orientations chosen from the configuration. -/

/-- A cyclic order of the robots that starts with the robots satisfying `Q`. -/
private theorem eits_sort {k : ℕ} (Q : Fin k → Prop) [DecidablePred Q] :
    ∃ π : Equiv.Perm (Fin k), ∃ m, m ≤ k ∧ ∀ j, ((π.symm j).val < m ↔ Q j) := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin k → ℕ, ∀ j, f j = if Q j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have hex : ∃ i, k ≤ i ∨ ∃ h : i < k, ¬ Q (Tuple.sort f ⟨i, h⟩) := ⟨k, Or.inl le_rfl⟩
  refine ⟨Tuple.sort f, Nat.find hex, Nat.find_min' hex (Or.inl le_rfl),
    fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
  · have hmin := Nat.find_min hex hj
    push_neg at hmin
    have := hmin.2 hmin.1
    simpa using this
  · by_contra hcon
    push_neg at hcon
    rcases Nat.find_spec hex with h | ⟨h, hne⟩
    · have := ((Tuple.sort f).symm j).isLt
      omega
    · have hle : (⟨Nat.find hex, h⟩ : Fin k) ≤ (Tuple.sort f).symm j := Fin.le_def.mpr hcon
      have hmono := Tuple.monotone_sort f hle
      simp [hf, hj, hne] at hmono

/-- The positions under a cyclic activation `act` and an orientation strategy `ori`. -/
noncomputable def eitsPos (alg : RingProgram) (s0 : Fin alg.robots → ZMod 5)
    (act : ℕ → Fin alg.robots) (ori : ℕ → (Fin alg.robots → ZMod 5) → Bool) :
    ℕ → Fin alg.robots → ZMod 5
  | 0 => s0
  | t + 1 => Function.update (eitsPos alg s0 act ori t) (act t)
      (dest .none alg (eitsPos alg s0 act ori t) (ori t (eitsPos alg s0 act ori t)) (act t))

/-- **The assembly**: the robots at the endpoint `y + 1` go first (inward, by `h0`), then any set of
configurations that contains the resulting three consecutive nodes, that every robot can keep with
some orientation, and that excludes gathered configurations, gives a round-robin execution that never
gathers. -/
private theorem eits_assemble (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hn : 3 ≤ 5) (s : (k : ℕ) → Fin k → ZMod 5) (hk : 5 ≤ alg.robots)
    (y : ZMod 5) (hy : ∀ j, s alg.robots j ≠ y) (hcov : ∀ x, x ≠ y → ∃ j, s alg.robots j = x)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (Safe : (Fin alg.robots → ZMod 5) → Prop)
    (hstep : ∀ c, Safe c → ∀ j, ∃ o, Safe (Function.update c j (dest .none alg c o j)))
    (hinit : ∀ c, eitsC3 c (y + 3) → Safe c)
    (hsng : ∀ c, Safe c → ¬ Gathered c) :
    ∃ e : Execution axes ⟨5, hn, s⟩ alg, ¬ Gathers e.pos := by
  classical
  have hk0 : 0 < alg.robots := by omega
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := eits_yfacts y
  obtain ⟨π, m, hmk, hmem⟩ := eits_sort (fun j => s alg.robots j = y + 1)
  have hmem' : ∀ j, (π.symm j).val < m ↔ s alg.robots j = y + 1 := hmem
  let act : ℕ → Fin alg.robots := fun t => π ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let ori : ℕ → (Fin alg.robots → ZMod 5) → Bool := fun t c =>
    if t < m then true else if hc : Safe c then Classical.choose (hstep c hc (act t)) else true
  let pos := eitsPos alg (s alg.robots) act ori
  have hpos : ∀ t, pos (t + 1) = Function.update (pos t) (act t)
      (dest .none alg (pos t) (ori t (pos t)) (act t)) := fun t => rfl
  have hori_lt : ∀ t c, t < m → ori t c = true := by
    intro t c h
    simp only [ori]
    rw [if_pos h]
  have hori_ge : ∀ t c, ¬ t < m → (hc : Safe c) →
      ori t c = Classical.choose (hstep c hc (act t)) := by
    intro t c h hc
    simp only [ori]
    rw [if_neg h, dif_pos hc]
  -- the prefix: the robots at `y + 1` move to `y + 2`, one per round
  have hph : ∀ t, t ≤ m →
      pos t = fun j => if (π.symm j).val < t then y + 2 else s alg.robots j := by
    intro t
    induction t with
    | zero =>
      intro _
      funext j
      simp [pos, eitsPos]
    | succ t ih =>
      intro ht
      have hpt := ih (by omega)
      have htm : t < m := by omega
      have hact : act t = π ⟨t, by omega⟩ := by
        show π ⟨t % alg.robots, Nat.mod_lt t hk0⟩ = π ⟨t, by omega⟩
        congr 1
        exact Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hsym : (π.symm (act t)).val = t := by rw [hact, Equiv.symm_apply_apply]
      have hsa : s alg.robots (act t) = y + 1 := (hmem' _).1 (by rw [hsym]; exact htm)
      have hpa : pos t (act t) = y + 1 := by
        rw [hpt]
        simp [hsym, hsa]
      have hP : ∀ z, z ≠ y → 0 < count (pos t) z := by
        intro z hz
        by_cases hz1 : z = y + 1
        · exact eits_count_pos (hpa.trans hz1.symm)
        · obtain ⟨j, hj⟩ := hcov z hz
          refine eits_count_pos (j := j) ?_
          rw [hpt]
          have hnl : ¬ (π.symm j).val < t := fun h => hz1 (hj ▸ (hmem' j).1 (by omega))
          simp only [hnl, if_false]
          exact hj
      have hN : ∀ j, pos t j ≠ y := by
        intro j
        rw [hpt]
        dsimp only
        split_ifs
        · exact f1
        · exact hy j
      have hv : view .none (pos t) (pos t (act t)) (ori t (pos t)) =
          fun z => if z = -1 then 0 else 1 := by
        rw [hpa, hori_lt t _ htm, eits_view (pos t) (fun z => z ≠ y) hP hN]
        funext z
        exact eits_v0 y z
      have hd : dest .none alg (pos t) (ori t (pos t)) (act t) = y + 2 := by
        rw [eits_dest_of_view alg hv, h0, hpa, hori_lt t _ htm]
        exact eits_f2 y
      rw [hpos, hd]
      funext j
      by_cases hj : j = act t
      · subst hj
        rw [Function.update_self, hsym]
        simp
      · rw [Function.update_of_ne hj, hpt]
        have hne : (π.symm j).val ≠ t := fun h =>
          hj (π.symm.injective (Fin.ext (h.trans hsym.symm)))
        by_cases hlt : (π.symm j).val < t
        · simp [hlt, show (π.symm j).val < t + 1 by omega]
        · simp [hlt, show ¬ (π.symm j).val < t + 1 by omega]
  have hpm := hph m le_rfl
  have hsafe : ∀ t, m ≤ t → Safe (pos t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      apply hinit
      refine ⟨fun j => ?_, ?_, ?_, ?_⟩
      · rw [hpm]
        dsimp only
        split_ifs with h
        · exact Or.inl f6
        · exact eits_rest y _ (hy j) (fun h' => h ((hmem' j).2 h'))
      · obtain ⟨j, hj⟩ := hcov (y + 2) f1
        refine eits_count_pos (j := j) ?_
        rw [hpm]
        dsimp only
        split_ifs
        · exact f6
        · rw [hj]; exact f6
      · obtain ⟨j, hj⟩ := hcov (y + 3) f2
        refine eits_count_pos (j := j) ?_
        rw [hpm]
        dsimp only
        rw [if_neg (fun h => f4 (hj ▸ (hmem' j).1 h))]
        exact hj
      · obtain ⟨j, hj⟩ := hcov (y + 4) f3
        refine eits_count_pos (j := j) ?_
        rw [hpm]
        dsimp only
        rw [if_neg (fun h => f5 (hj ▸ (hmem' j).1 h)), hj]
        exact f7
    | succ t ht ih =>
      rw [hpos, hori_ge t _ (by omega) ih]
      exact Classical.choose_spec (hstep (pos t) ih (act t))
  obtain ⟨j3, hj3⟩ := hcov (y + 3) f2
  obtain ⟨j4, hj4⟩ := hcov (y + 4) f3
  have hng : ∀ t, ¬ Gathered (pos t) := by
    intro t
    by_cases ht : t ≤ m
    · intro hg
      have e3 : pos t j3 = y + 3 := by
        rw [hph t ht]
        dsimp only
        rw [if_neg (fun h => f4 (hj3 ▸ (hmem' j3).1 (by omega)))]
        exact hj3
      have e4 : pos t j4 = y + 4 := by
        rw [hph t ht]
        dsimp only
        rw [if_neg (fun h => f5 (hj4 ▸ (hmem' j4).1 (by omega)))]
        exact hj4
      exact f8 (e3.symm.trans ((hg j3 j4).trans e4))
    · exact hsng _ (hsafe t (by omega))
  refine ⟨⟨pos, fun t => ({act t} : Set (Fin alg.robots)), fun t _ => ori t (pos t), rfl,
    ?_, ?_, ?_⟩, not_gathers_of_forall hng⟩
  · intro t j hj
    rw [Set.mem_singleton_iff] at hj
    subst hj
    rw [hm, hpos, Function.update_self]
  · intro t j hj
    rw [Set.mem_singleton_iff] at hj
    rw [hpos, Function.update_of_ne hj]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨act t, rfl⟩, ?_⟩, π, ?_⟩
    · intro a t
      refine ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩
      · have := Nat.le_mul_of_pos_left t hk0
        omega
      · have hfin : (⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk0⟩ :
            Fin alg.robots) = π.symm a :=
          Fin.ext (by simp [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm a).isLt])
        show a ∈ ({π ⟨(alg.robots * t + (π.symm a).val) % alg.robots, Nat.mod_lt _ hk0⟩} :
          Set (Fin alg.robots))
        rw [hfin, Equiv.apply_symm_apply]
        exact Set.mem_singleton _
    · intro t j htj
      show ({π ⟨t % alg.robots, Nat.mod_lt t hk0⟩} : Set (Fin alg.robots)) = {π j}
      rw [show (⟨t % alg.robots, Nat.mod_lt t hk0⟩ : Fin alg.robots) = j from Fin.ext htj]

/-- A round-robin adversary when endpoints move inward and the three-node endpoint stays. -/
theorem fiveFour_endInThreeStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨n, hn, s⟩ := w
  obtain rfl : n = 5 := h5
  obtain ⟨y, hy, hcov⟩ := hc
  have h0' : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd := h0
  have h1' : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay := h1
  by_cases hC0 : alg.move 5 (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay
  · exact eits_assemble axes hm hs ho alg hn s hk y hy hcov h0' (fun c => ∃ x, eitsC3 c x)
      (fun c hc j => eits_step1 alg h1' hC0 c hc j) (fun c hc => ⟨_, hc⟩)
      (fun c hc => by obtain ⟨x, hx⟩ := hc; exact eits_c3_ng hx)
  · by_cases hD : (alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .stay ∨
        alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .stay) ∨
      (alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd ∨
        alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    · exact eits_assemble axes hm hs ho alg hn s hk y hy hcov h0' eitsSafe
        (fun c hc j => eits_step23 alg hk h1' hC0 hD c hc j) (fun c hc => ⟨_, Or.inl hc⟩)
        (fun c hc => eits_safe_ng hc)
    · have hA : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd := by
        cases hA' : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) with
        | stay => exact absurd (Or.inl (Or.inl hA')) hD
        | fwd => exact absurd (Or.inr (Or.inl hA')) hD
        | bwd => rfl
      have hB : alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .fwd := by
        cases hB' : alg.move 5 (fun z => if z = 0 ∨ z = -2 then 1 else 0) with
        | stay => exact absurd (Or.inl (Or.inr hB')) hD
        | bwd => exact absurd (Or.inr (Or.inr hB')) hD
        | fwd => rfl
      exact fiveFour_endInThreeAway axes hm hs ho alg ⟨5, hn, s⟩ rfl hk hng ⟨y, hy, hcov⟩
        h0 h1 hC0 hA hB

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
