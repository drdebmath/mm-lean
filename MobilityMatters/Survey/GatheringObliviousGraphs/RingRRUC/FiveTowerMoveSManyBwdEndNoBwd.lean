module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyBwd, inner robots forced inward: P, P' merge, E fwd, E' not bwd

Piece of hub task 1433 (`RingRRUC.fiveTowerMoveS_manyBwd`, [Navarra2025Oblivious] Theorem III.3,
p.5; proof only sketched for k = 5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`,
at least two on `0`, at least one on `1`, at least two on `3`; no multiplicity detection, sequential
round robin (ONE cyclic order for the whole run, chosen by the adversary; orientation free per
activation).  Start views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair
robots, one of them stays: `hS`), `V3 = {0,2,3}` (robot on `3`, moves: `h3`, either side).
Four-node views (hole `h`): an end robot (`h ± 1`) sees `F1 = {z ≠ -1}` (`hF1`: moves backward, into
the hole) or `F1' = {z ≠ 1}`; an inner robot (`h ± 2`) sees `F2 = {z ≠ -2}` or `F2' = {z ≠ 2}`.
Here `hF2 : F2 = fwd`, `hF2' : F2' = bwd`: an inner robot can only move onto the other inner node,
so a lone inner robot leaves its end isolated (possibly a single robot, which then must move:
three consecutive nodes follow).  Two-node views: `P = {0,1}`, `P' = {0,-1}`; three-consecutive
end views `E = {0,1,2}`, `E' = {0,-1,-2}`.
Sub-case: `P = fwd`, `P' = bwd`, `E = fwd`, `E' ≠ bwd`.
FINDING (hub 1433, exhaustive search on the abstraction "count per node in 0, 1, >= 2", every
robot activated in any order, adversary choosing only orientations): an order-independent invariant
exists for every rule of this case EXCEPT when `P = fwd`, `P' = bwd`, `E = fwd` and `E' = bwd` all
hold; for those rules a search over the round-robin orders (k = 5, 6, all starts) still finds an
adversary, which must then use the choice of the cyclic order.
WARNING: from-start sibling theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be chained
after a prefix (the order is fixed from round 0).  Pattern: `RingRRUC/FiveTowerMoveSManyStayBwd.lean`
(invariant over occupied-node shapes, orientation chosen per step, order by robot index).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
For this sub-case the orientation strategy uses split triples, consecutive triples, four
or five occupied nodes, and distance-two pairs. If a distance-two robot can stay or move
away, occupancy suffices. Otherwise a distance-two pair needs two towers, a consecutive
triple needs a tower on at least one end, and a split triple needs a tower anywhere.

| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3, p. 5 (this sub-case) | `fiveTowerMoveS_manyBwd_endNoBwd` | PROVED |
-/

/-- Says that the occupied nodes of `c` are exactly `x + v` for `v ∈ sites`: for every offset `v`, some robot is at `x + v` if and only if `v ∈ sites`. Hence no robot lies outside the translated set `sites`, and every site in `sites` is occupied. -/
def enbShape {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (sites : Finset (ZMod 5)) :
    Prop := ∀ v, (∃ j, c j = x + v) ↔ v ∈ sites

/-- Says that node `p` is occupied by at least two distinct robots: there are indices `i ≠ j` with `c i = p` and `c j = p`. -/
def enbTower {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) : Prop :=
  ∃ i j, i ≠ j ∧ c i = p ∧ c j = p

/-- The split-triple offset set `{0, 2, 3}`: a single node at offset `0` and a consecutive pair at offsets `2` and `3`, with offset `1` empty. -/
def enbSplit : Finset (ZMod 5) := {0, 2, 3}
/-- The consecutive-triple offset set `{0, 1, 2}`: three occupied nodes in consecutive positions, with `0` and `2` as the two ends. -/
def enbTriple : Finset (ZMod 5) := {0, 1, 2}
/-- The four-node offset set `{0, 1, 2, 3}`: four occupied nodes in consecutive positions. -/
def enbFour : Finset (ZMod 5) := {0, 1, 2, 3}
/-- The distance-two pair offset set `{0, 2}`: two occupied nodes at distance two, with offset `1` empty between them. -/
def enbPair : Finset (ZMod 5) := {0, 2}

/-- The invariant for the configuration `c`, parameterized by the proposition `tight`. Each constructor gives a shape `enbShape c x sites` for a translate by `x` of one of the offset sets above: `split` (`enbSplit`), `triple` (`enbTriple`), `four` (`enbFour`), `full` (all of `Finset.univ`), or `pair` (`enbPair`). When `tight` holds, the `split`, `triple`, and `pair` constructors additionally require a tower (`enbTower`) at one of the specified positions: for `split`, at `x + 0`, `x + 2`, or `x + 3`; for `triple`, at an end, `x + 0` or `x + 2`; for `pair`, at both `x + 0` and `x + 2`. The `four` and `full` constructors require no tower condition. -/
inductive enbInv {k : ℕ} (tight : Prop) (c : Fin k → ZMod 5) : Prop
  | split (x : ZMod 5) (shape : enbShape c x enbSplit)
      (tower : tight → enbTower c (x + 0) ∨ enbTower c (x + 2) ∨ enbTower c (x + 3))
  | triple (x : ZMod 5) (shape : enbShape c x enbTriple)
      (tower : tight → enbTower c (x + 0) ∨ enbTower c (x + 2))
  | four (x : ZMod 5) (shape : enbShape c x enbFour)
  | full (x : ZMod 5) (shape : enbShape c x Finset.univ)
  | pair (x : ZMod 5) (shape : enbShape c x enbPair)
      (tower : tight → enbTower c (x + 0) ∧ enbTower c (x + 2))

/-- The start-view indicator `V1`: `1` at offsets `0`, `1`, and `3`, and `0` elsewhere. In the split start (occupied offsets `enbSplit` = `{0, 2, 3}`), each pair robot, on offset `2` or `3`, sees `V1` in one orientation and `V2` in the other. -/
def enbV1 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0
/-- The start-view indicator `V2`: `1` at offsets `0`, `2`, and `4`, and `0` elsewhere. In the split start (occupied offsets `{0, 2, 3}`), it is the other-orientation view of the pair robots on offsets `2` and `3`, which see `V1` in the opposite orientation. -/
def enbV2 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0
/-- The start-view indicator `V3`: `1` at offsets `0`, `2`, and `3`, and `0` elsewhere. In the split start (occupied offsets `{0, 2, 3}`), it is the view of the single robot on offset `0`, in both orientations. -/
def enbV3 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The three-consecutive end-view indicator `E'`: `1` at offsets `0`, `-1`, and `-2`, and `0` elsewhere. It is the view of an end robot of a consecutive triple, seen in the backward orientation. -/
def enbEnd (z : ZMod 5) : ℕ := if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0
/-- The centre-view indicator: `1` at offsets `0`, `1`, and `-1`, and `0` elsewhere. It is the view of the middle robot of a consecutive triple, which sees its own node and both neighbours. -/
def enbCenter (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0
/-- The two-node view indicator for the distance-two pair `enbPair`: `1` at offset `0` and at offset `d`, and `0` elsewhere. It is the view seen at one end of a pair whose other node is at offset `d` (here `d = 2` or `d = -2`, according to orientation). -/
def enbD (d z : ZMod 5) : ℕ := if z = 0 ∨ z = d then 1 else 0
/-- The four-node view indicator: `0` at the hole offset `d` and `1` at every other offset. It is the view of a robot in a configuration occupying all but the node at offset `d` from the viewer's node; in this file `d = -1` (the `F1` view) or `d = -2` (the `F2` view). -/
def enbHole (d z : ZMod 5) : ℕ := if z = d then 0 else 1

/-- Says that `alg` is tight on the distance-two views: it moves forward on `enbD 2` and backward on `enbD (-2)`. In a pair (`enbPair`) this forces a robot at either end inward, onto the other end's neighbour; when `enbTight alg` does not hold, `enbAway` instead finds a staying or outward move. -/
def enbTight (alg : RingProgram) : Prop :=
  alg.move 5 (enbD 2) = .fwd ∧ alg.move 5 (enbD (-2)) = .bwd

/-- Computes the destination of robot `i` from its offset `a` in the `enbShape` description: given `hshape : enbShape c x sites` and `hi : c i = x + a`, and given `hV` identifying the view `V` with the indicator of `a + sign o * z ∈ sites`, the destination of `i` under orientation `o` is `x + (a + sign o * (alg.move 5 V).delta)`. -/
private theorem enbDest {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : enbShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z) :
    dest .none alg c o i = x + (a + sign o * (alg.move 5 V).delta) := by
  classical
  have hv : view .none c (c i) o = V := by
    funext z
    rw [← hV z]
    simp only [view, cap, hi, add_assoc]
    split_ifs with h
    · obtain ⟨j, hj⟩ := (hshape _).2 h
      have hpos : 0 < count c (x + (a + sign o * z)) :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      exact Nat.min_eq_right hpos
    · have hzero : count c (x + (a + sign o * z)) = 0 := by
        simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies]
        intro j hj
        exact h ((hshape _).1 ⟨j, hj⟩)
      simp [hzero]
  unfold dest
  rw [hv, hi, add_assoc]

/-- A symmetric view lets the adversary choose either neighboring node when the rule moves. -/
private theorem enbEither {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (shape : enbShape c x sites)
    (hi : c i = x + a) {V : ZMod 5 → ℕ}
    (hv : ∀ (o : Bool) z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z)
    (hm : alg.move 5 V ≠ .stay) (hb : b = a + 1 ∨ b = a - 1) :
    ∃ o, dest .none alg c o i = x + b := by
  rcases hb with rfl | rfl
  · cases h : alg.move 5 V with
    | stay => exact absurd h hm
    | fwd => exact ⟨true, by simp [enbDest shape hi true (hv true), h, sign, Move.delta]⟩
    | bwd => exact ⟨false, by simp [enbDest shape hi false (hv false), h, sign, Move.delta]⟩
  · cases h : alg.move 5 V with
    | stay => exact absurd h hm
    | fwd =>
      exact ⟨false, by simp [enbDest shape hi false (hv false), h, sign, Move.delta, sub_eq_add_neg]⟩
    | bwd =>
      exact ⟨true, by simp [enbDest shape hi true (hv true), h, sign, Move.delta, sub_eq_add_neg]⟩

/-- If `alg` stays on the view `V` identified by `hv` with the indicator of `a + sign o * z ∈ sites`, then updating `c` at `i` (whose position `hi : c i = x + a` lies in the `enbShape c x sites` configuration) at its destination leaves the configuration unchanged. -/
private theorem enbStay {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (shape : enbShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hv : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z)
    (hm : alg.move 5 V = .stay) :
    Function.update c i (dest .none alg c o i) = c := by
  rw [enbDest shape hi o hv, hm, Move.delta, mul_zero, add_zero, ← hi, Function.update_eq_self]

/-- Characterises occupancy after one update: some robot is at `p` in `Function.update c i d` if and only if `p = d` (the moved robot `i` now occupies `d`) or some other robot `j ≠ i` already had `c j = p`. -/
private theorem enbUpdate {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) (d p : ZMod 5) :
    (∃ j, Function.update c i d j = p) ↔ p = d ∨ ∃ j, j ≠ i ∧ c j = p := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, hj, hq⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simpa [Function.update_of_ne hj] using hq⟩

/-- Given `hi : c i = p`, there is another robot at `p` (some `j ≠ i` with `c j = p`) if and only if `p` is a tower in `c`, i.e. `enbTower c p`. -/
private theorem enbHasOther {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {p : ZMod 5}
    (hi : c i = p) : (∃ j, j ≠ i ∧ c j = p) ↔ enbTower c p := by
  constructor
  · rintro ⟨j, hji, hj⟩
    exact ⟨j, i, hji, hj, hi⟩
  · rintro ⟨j, l, hjl, hj, hl⟩
    by_cases hji : j = i
    · exact ⟨l, fun hli => hjl (hji.trans hli.symm), hl⟩
    · exact ⟨j, hji, hj⟩

/-- After a move the destination is occupied; the source stays occupied exactly for a tower. -/
private theorem enbShapeAfter {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} (shape : enbShape c x sites) (hi : c i = x + a) (v : ZMod 5) :
    (∃ j, Function.update c i (x + b) j = x + v) ↔
      v = b ∨ (v ∈ sites ∧ v ≠ a) ∨ (v = a ∧ enbTower c (x + a)) := by
  rw [enbUpdate, add_right_inj]
  by_cases hv : v = a
  · subst v
    simp [enbHasOther hi]
  · have hremain : (∃ j, j ≠ i ∧ c j = x + v) ↔ v ∈ sites := by
      rw [← shape v]
      constructor
      · rintro ⟨j, -, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_, hj⟩
        rintro rfl
        exact hv (add_left_cancel (hj.symm.trans hi))
    simp [hv, hremain]

/-- Shape preservation when the source stays occupied: if `c` has shape `enbShape c x sites`, `hi : c i = x + a`, the source `x + a` is a tower (`ht`), and `geom` says the new occupied offsets from the new origin `x + r` are exactly those `v` with `r + v = b` (the destination) or `r + v ∈ sites`, then the updated configuration has shape `enbShape (Function.update c i (x + b)) (x + r) next`. -/
private theorem enbKeep {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {x a b r : ZMod 5}
    {sites next : Finset (ZMod 5)} (shape : enbShape c x sites) (hi : c i = x + a)
    (ht : enbTower c (x + a))
    (geom : ∀ v, r + v = b ∨ r + v ∈ sites ↔ v ∈ next) :
    enbShape (Function.update c i (x + b)) (x + r) next := by
  intro v
  rw [add_assoc, enbShapeAfter shape hi]
  have ha := (shape a).1 ⟨i, hi⟩
  by_cases hv : r + v = a <;> simpa [hv, ha, ht] using geom v

/-- Shape preservation when the source becomes empty: if `c` has shape `enbShape c x sites`, `hi : c i = x + a`, the source `x + a` is not a tower (`ht`), and `geom` says the new occupied offsets from the new origin `x + r` are exactly those `v` with `r + v = b` (the destination) or `r + v ∈ sites ∧ r + v ≠ a` (an old site other than the source), then the updated configuration has shape `enbShape (Function.update c i (x + b)) (x + r) next`. -/
private theorem enbDrop {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {x a b r : ZMod 5}
    {sites next : Finset (ZMod 5)} (shape : enbShape c x sites) (hi : c i = x + a)
    (ht : ¬ enbTower c (x + a))
    (geom : ∀ v, r + v = b ∨ (r + v ∈ sites ∧ r + v ≠ a) ↔ v ∈ next) :
    enbShape (Function.update c i (x + b)) (x + r) next := by
  intro v
  rw [add_assoc, enbShapeAfter shape hi]
  simpa [ht] using geom v

/-- A tower at `p` survives an update: if `h : enbTower c p` and the moved robot `i` was not at `p` (`hne : c i ≠ p`), then `p` is still a tower in `Function.update c i d`, for any destination `d`. -/
private theorem enbKeepTower {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {d p : ZMod 5}
    (h : enbTower c p) (hne : c i ≠ p) : enbTower (Function.update c i d) p := by
  obtain ⟨j, l, hjl, hj, hl⟩ := h
  have hji : j ≠ i := fun he => hne (he ▸ hj)
  have hli : l ≠ i := fun he => hne (he ▸ hl)
  exact ⟨j, l, hjl, by simpa [Function.update_of_ne hji] using hj,
    by simpa [Function.update_of_ne hli] using hl⟩

/-- Moving a robot onto an occupied node creates a tower: if `i` is not already at `d` (`hne : c i ≠ d`) and some robot is at `d` (`h`), then `d` is a tower in `Function.update c i d`, witnessed by `i` and that robot. -/
private theorem enbMerge {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {d : ZMod 5}
    (hne : c i ≠ d) (h : ∃ j, c j = d) : enbTower (Function.update c i d) d := by
  obtain ⟨j, hj⟩ := h
  have hji : j ≠ i := fun he => hne (he ▸ hj)
  exact ⟨i, j, hji.symm, by simp, by simpa [Function.update_of_ne hji] using hj⟩

/-- One step from a split triple: if `c` has shape `enbShape c x enbSplit`, `tower` gives a tower at `x + 0`, `x + 2` or `x + 3` whenever `enbTight alg` holds, the robot on offset `0` moves on `enbV3` (`h3`), and at least one pair view stays (`hS`), then for every robot `i` some orientation `o` leaves the updated configuration in the invariant `enbInv (enbTight alg)`. -/
private theorem enbSplitStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (shape : enbShape c x enbSplit)
    (tower : enbTight alg → enbTower c (x + 0) ∨ enbTower c (x + 2) ∨ enbTower c (x + 3))
    (h3 : alg.move 5 enbV3 ≠ .stay)
    (hS : alg.move 5 enbV1 = .stay ∨ alg.move 5 enbV2 = .stay) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 2 ∨ a = 3 := by
    simpa [enbSplit] using (shape a).1 ⟨i, hi⟩
  rcases ha with ha | ha
  · rw [ha] at hi
    have hv : ∀ (o : Bool) (z : ZMod 5),
        (if (0 : ZMod 5) + sign o * z ∈ enbSplit then 1 else 0 : ℕ) = enbV3 z := by decide
    by_cases ht : enbTower c (x + 0)
    · obtain ⟨o, hd⟩ := enbEither shape hi hv h3 (b := 1) (by decide)
      exact ⟨o, by rw [hd]; exact .four (x + 0) (enbKeep shape hi ht (by decide))⟩
    · by_cases h2 : enbTower c (x + 2)
      · obtain ⟨o, hd⟩ := enbEither shape hi hv h3 (b := 4) (by decide)
        refine ⟨o, ?_⟩
        rw [hd]
        refine .triple (x + 2) (enbDrop shape hi ht (by decide)) (fun _ => Or.inl ?_)
        simpa only [add_zero] using enbKeepTower (i := i) (d := x + 4) h2
          (by rw [hi]; exact fun h => (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel h))
      · obtain ⟨o, hd⟩ := enbEither shape hi hv h3 (b := 1) (by decide)
        refine ⟨o, ?_⟩
        rw [hd]
        refine .triple (x + 1) (enbDrop shape hi ht (by decide)) (fun tight => Or.inr ?_)
        have h3t := ((tower tight).resolve_left ht).resolve_left h2
        simpa only [add_assoc, show (1 : ZMod 5) + 2 = 3 by decide] using
          enbKeepTower (i := i) (d := x + 1) h3t
            (by rw [hi]; exact fun h => (by decide : (0 : ZMod 5) ≠ 3) (add_left_cancel h))
  · rcases hS with hs | hs
    · have hv : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ enbSplit then 1 else 0 : ℕ) = enbV1 z := by decide
      obtain ⟨o, ho⟩ := hv a ha
      exact ⟨o, by rw [enbStay shape hi o ho hs]; exact .split x shape tower⟩
    · have hv : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ enbSplit then 1 else 0 : ℕ) = enbV2 z := by decide
      obtain ⟨o, ho⟩ := hv a ha
      exact ⟨o, by rw [enbStay shape hi o ho hs]; exact .split x shape tower⟩

private theorem enbKeepAt {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {x a b q : ZMod 5}
    (hi : c i = x + a) (hne : a ≠ q) (h : enbTower c (x + q)) :
    enbTower (Function.update c i (x + b)) (x + q) :=
  enbKeepTower h fun he => hne (add_left_cancel (hi.symm.trans he))

private theorem enbMergeAt {k : ℕ} {c : Fin k → ZMod 5} {i : Fin k} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} (shape : enbShape c x sites) (hi : c i = x + a)
    (hne : a ≠ b) (hb : b ∈ sites) : enbTower (Function.update c i (x + b)) (x + b) :=
  enbMerge (fun he => hne (add_left_cancel (hi.symm.trans he))) ((shape b).2 hb)

private theorem enbTripleStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (shape : enbShape c x enbTriple)
    (tower : enbTight alg → enbTower c (x + 0) ∨ enbTower c (x + 2))
    (hE' : alg.move 5 enbEnd ≠ .bwd) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by
    simpa [enbTriple] using (shape a).1 ⟨i, hi⟩
  rcases ha with ha | ha | ha <;> rw [ha] at hi
  · have hv : ∀ z, (if (0 : ZMod 5) + sign false * z ∈ enbTriple then 1 else 0 : ℕ) =
        enbEnd z := by decide
    refine ⟨false, ?_⟩
    cases hm : alg.move 5 enbEnd with
    | stay => rw [enbStay shape hi false hv hm]; exact .triple x shape tower
    | bwd => exact absurd hm hE'
    | fwd =>
      have hd : dest .none alg c false i = x + 4 := by
        rw [enbDest shape hi false hv, hm]
        exact congrArg (x + ·) (by decide)
      rw [hd]
      by_cases ht : enbTower c (x + 0)
      · exact .four (x + 4) (enbKeep shape hi ht (by decide))
      · refine .split (x + 4) (enbDrop shape hi ht (by decide)) (fun tight => Or.inr (Or.inr ?_))
        have h := enbKeepAt (b := 4) hi (by decide) ((tower tight).resolve_left ht)
        simpa only [add_assoc, show (4 : ZMod 5) + 3 = 2 by decide] using h
  · have hv : ∀ (o : Bool) z, (if (1 : ZMod 5) + sign o * z ∈ enbTriple then 1 else 0 : ℕ) =
        enbCenter z := by decide
    by_cases hm : alg.move 5 enbCenter = .stay
    · exact ⟨true, by rw [enbStay shape hi true (hv true) hm]; exact .triple x shape tower⟩
    by_cases h2 : enbTower c (x + 2)
    · obtain ⟨o, hd⟩ := enbEither shape hi hv hm (b := 0) (by decide)
      refine ⟨o, ?_⟩
      rw [hd]
      have hnew := enbMergeAt shape hi (b := 0) (by decide) (by decide)
      by_cases ht : enbTower c (x + 1)
      · refine .triple (x + 0) (enbKeep shape hi ht (by decide)) (fun _ => Or.inl ?_)
        simpa only [add_zero] using hnew
      · refine .pair (x + 0) (enbDrop shape hi ht (by decide)) (fun _ => ⟨?_, ?_⟩)
        · simpa only [add_zero] using hnew
        · simpa only [add_zero] using enbKeepAt (b := 0) hi (by decide) h2
    · obtain ⟨o, hd⟩ := enbEither shape hi hv hm (b := 2) (by decide)
      refine ⟨o, ?_⟩
      rw [hd]
      have hnew := enbMergeAt shape hi (b := 2) (by decide) (by decide)
      by_cases ht : enbTower c (x + 1)
      · refine .triple (x + 0) (enbKeep shape hi ht (by decide)) (fun _ => Or.inr ?_)
        simpa only [add_zero] using hnew
      · refine .pair (x + 0) (enbDrop shape hi ht (by decide)) (fun tight => ⟨?_, ?_⟩)
        · simpa only [add_zero] using enbKeepAt (b := 2) hi (by decide)
            ((tower tight).resolve_right h2)
        · simpa only [add_zero] using hnew
  · have hv : ∀ z, (if (2 : ZMod 5) + sign true * z ∈ enbTriple then 1 else 0 : ℕ) =
        enbEnd z := by decide
    refine ⟨true, ?_⟩
    cases hm : alg.move 5 enbEnd with
    | stay => rw [enbStay shape hi true hv hm]; exact .triple x shape tower
    | bwd => exact absurd hm hE'
    | fwd =>
      have hd : dest .none alg c true i = x + 3 := by
        rw [enbDest shape hi true hv, hm]
        exact congrArg (x + ·) (by decide)
      rw [hd]
      by_cases ht : enbTower c (x + 2)
      · exact .four (x + 0) (enbKeep shape hi ht (by decide))
      · refine .split (x + 3) (enbDrop shape hi ht (by decide)) (fun tight => Or.inr (Or.inl ?_))
        have h := enbKeepAt (b := 3) hi (by decide) ((tower tight).resolve_right ht)
        simpa only [add_assoc, show (3 : ZMod 5) + 2 = 0 by decide] using h

private theorem enbFourStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (shape : enbShape c x enbFour) (hF1 : alg.move 5 (enbHole (-1)) = .bwd)
    (hF2 : alg.move 5 (enbHole (-2)) = .fwd) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    simpa [enbFour] using (shape a).1 ⟨i, hi⟩
  rcases ha with ha | ha | ha | ha <;> rw [ha] at hi
  · refine ⟨true, ?_⟩
    have hd : dest .none alg c true i = x + 4 := by
      rw [enbDest shape hi true (V := enbHole (-1)) (by decide), hF1]
      exact congrArg (x + ·) (by decide)
    rw [hd]
    by_cases ht : enbTower c (x + 0)
    · exact .full (x + 0) (enbKeep shape hi ht (by decide))
    · exact .four (x + 1) (enbDrop shape hi ht (by decide))
  · refine ⟨true, ?_⟩
    have hd : dest .none alg c true i = x + 2 := by
      rw [enbDest shape hi true (V := enbHole (-2)) (by decide), hF2]
      exact congrArg (x + ·) (by decide)
    rw [hd]
    by_cases ht : enbTower c (x + 1)
    · exact .four (x + 0) (enbKeep shape hi ht (by decide))
    · refine .split (x + 0) (enbDrop shape hi ht (by decide)) (fun _ => Or.inr (Or.inl ?_))
      simpa only [add_zero] using enbMergeAt shape hi (b := 2) (by decide) (by decide)
  · refine ⟨false, ?_⟩
    have hd : dest .none alg c false i = x + 1 := by
      rw [enbDest shape hi false (V := enbHole (-2)) (by decide), hF2]
      exact congrArg (x + ·) (by decide)
    rw [hd]
    by_cases ht : enbTower c (x + 2)
    · exact .four (x + 0) (enbKeep shape hi ht (by decide))
    · refine .split (x + 3) (enbDrop shape hi ht (by decide)) (fun _ => Or.inr (Or.inr ?_))
      simpa only [add_assoc, show (3 : ZMod 5) + 3 = 1 by decide] using
        enbMergeAt shape hi (b := 1) (by decide) (by decide)
  · refine ⟨false, ?_⟩
    have hd : dest .none alg c false i = x + 4 := by
      rw [enbDest shape hi false (V := enbHole (-1)) (by decide), hF1]
      exact congrArg (x + ·) (by decide)
    rw [hd]
    by_cases ht : enbTower c (x + 3)
    · exact .full (x + 0) (enbKeep shape hi ht (by decide))
    · exact .four (x + 4) (enbDrop shape hi ht (by decide))

private theorem enbFullStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (shape : enbShape c x Finset.univ) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  have hall : enbShape c (c i) Finset.univ := by
    intro v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨j, hj⟩ := (shape (c i + v - x)).2 (Finset.mem_univ _)
    exact ⟨j, by rw [hj]; abel⟩
  have hi : c i = c i + 0 := (add_zero _).symm
  let d := dest .none alg c true i
  refine ⟨true, ?_⟩
  change enbInv _ (Function.update c i d)
  by_cases he : d = c i
  · rw [he, Function.update_eq_self]
    exact .full x shape
  have hd : c i + (d - c i) = d := by abel
  have hdelta : d - c i ≠ 0 := fun h => he (sub_eq_zero.mp h)
  rw [← hd]
  by_cases ht : enbTower c (c i + 0)
  · exact .full (c i + 0) (enbKeep hall hi ht (by simp))
  · refine .four (c i + 1) (enbDrop hall hi ht ?_)
    intro v
    have h : ∀ v : ZMod 5, (1 + v ≠ 0) ↔ v ∈ enbFour := by decide
    simp only [Finset.mem_univ, true_and]
    rw [← h v]
    exact or_iff_right_of_imp fun heq hz => hdelta (heq.symm.trans hz)

/-- If the distance-two views do not both force the inward move, select a stay or outward move. -/
private theorem enbAway {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {i : Fin alg.robots} (shape : enbShape c x enbPair) (hi : c i = x + a) (o : Bool)
    (hv : ∀ z, (if a + sign o * z ∈ enbPair then 1 else 0 : ℕ) = enbD 2 z)
    (hv' : ∀ z, (if a + sign (!o) * z ∈ enbPair then 1 else 0 : ℕ) = enbD (-2) z)
    (h : ¬ enbTight alg) :
    ∃ f, dest .none alg c f i = c i ∨ dest .none alg c f i = x + (a - sign o) := by
  cases hm : alg.move 5 (enbD 2) with
  | stay =>
    refine ⟨o, Or.inl ?_⟩
    rw [enbDest shape hi o hv, hm, Move.delta, mul_zero, add_zero, ← hi]
  | bwd =>
    refine ⟨o, Or.inr ?_⟩
    rw [enbDest shape hi o hv, hm, Move.delta, mul_neg_one, sub_eq_add_neg]
  | fwd =>
    cases hm' : alg.move 5 (enbD (-2)) with
    | stay =>
      refine ⟨!o, Or.inl ?_⟩
      rw [enbDest shape hi (!o) hv', hm', Move.delta, mul_zero, add_zero, ← hi]
    | fwd =>
      refine ⟨!o, Or.inr ?_⟩
      rw [enbDest shape hi (!o) hv', hm', Move.delta, mul_one, sign_not, sub_eq_add_neg]
    | bwd => exact absurd ⟨hm, hm'⟩ h

private theorem enbPairStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (shape : enbShape c x enbPair)
    (tower : enbTight alg → enbTower c (x + 0) ∧ enbTower c (x + 2)) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 2 := by
    simpa [enbPair] using (shape a).1 ⟨i, hi⟩
  rcases ha with ha | ha <;> rw [ha] at hi
  · by_cases ht : enbTight alg
    · refine ⟨true, ?_⟩
      have hd : dest .none alg c true i = x + 1 := by
        rw [enbDest shape hi true (V := enbD 2) (by decide), ht.1]
        exact congrArg (x + ·) (by decide)
      rw [hd]
      refine .triple (x + 0) (enbKeep shape hi (tower ht).1 (by decide)) (fun _ => Or.inr ?_)
      simpa only [add_zero] using enbKeepAt (b := 1) hi (by decide) (tower ht).2
    · obtain ⟨o, hd | hd⟩ := enbAway shape hi true (by decide) (by decide) ht
      · exact ⟨o, by rw [hd, Function.update_eq_self]; exact .pair x shape tower⟩
      · rw [show (0 : ZMod 5) - sign true = 4 by decide] at hd
        refine ⟨o, ?_⟩
        rw [hd]
        by_cases h0 : enbTower c (x + 0)
        · exact .split (x + 2) (enbKeep shape hi h0 (by decide)) (fun h => absurd h ht)
        · exact .pair (x + 2) (enbDrop shape hi h0 (by decide)) (fun h => absurd h ht)
  · by_cases ht : enbTight alg
    · refine ⟨false, ?_⟩
      have hd : dest .none alg c false i = x + 1 := by
        rw [enbDest shape hi false (V := enbD 2) (by decide), ht.1]
        exact congrArg (x + ·) (by decide)
      rw [hd]
      refine .triple (x + 0) (enbKeep shape hi (tower ht).2 (by decide)) (fun _ => Or.inl ?_)
      simpa only [add_zero] using enbKeepAt (b := 1) hi (by decide) (tower ht).1
    · obtain ⟨o, hd | hd⟩ := enbAway shape hi false (by decide) (by decide) ht
      · exact ⟨o, by rw [hd, Function.update_eq_self]; exact .pair x shape tower⟩
      · rw [show (2 : ZMod 5) - sign false = 3 by decide] at hd
        refine ⟨o, ?_⟩
        rw [hd]
        by_cases h2 : enbTower c (x + 2)
        · exact .split (x + 0) (enbKeep shape hi h2 (by decide)) (fun h => absurd h ht)
        · exact .pair (x + 3) (enbDrop shape hi h2 (by decide)) (fun h => absurd h ht)

private theorem enbStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5}
    (h3 : alg.move 5 enbV3 ≠ .stay) (hS : alg.move 5 enbV1 = .stay ∨ alg.move 5 enbV2 = .stay)
    (hF1 : alg.move 5 (enbHole (-1)) = .bwd) (hF2 : alg.move 5 (enbHole (-2)) = .fwd)
    (hE' : alg.move 5 enbEnd ≠ .bwd) (h : enbInv (enbTight alg) c) (i : Fin alg.robots) :
    ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i)) := by
  cases h with
  | split _ shape tower => exact enbSplitStep shape tower h3 hS i
  | triple _ shape tower => exact enbTripleStep shape tower hE' i
  | four _ shape => exact enbFourStep shape hF1 hF2 i
  | full _ shape => exact enbFullStep shape i
  | pair _ shape tower => exact enbPairStep shape tower i

private theorem enbTwoNodes {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5}
    {sites : Finset (ZMod 5)} (shape : enbShape c x sites) (h0 : 0 ∈ sites) (h2 : 2 ∈ sites) :
    ¬ Gathered c := by
  obtain ⟨i, hi⟩ := (shape 0).2 h0
  obtain ⟨j, hj⟩ := (shape 2).2 h2
  intro h
  exact (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel (hi.symm.trans ((h i j).trans hj)))

private theorem enbNotGathered {k : ℕ} {c : Fin k → ZMod 5} {tight : Prop}
    (h : enbInv tight c) : ¬ Gathered c := by
  cases h <;> exact enbTwoNodes ‹enbShape _ _ _› (by decide) (by decide)

/-- **ManyBwd, inner robots forced inward, P, P' merge, E fwd, E' not bwd** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyBwd_endNoBwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .bwd)
    (hF2 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hF2' : alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd)
    (hP : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hP' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : enbInv (enbTight alg) (start alg.robots) := by
    refine .split 3 ?_ (fun _ => Or.inl (by simpa only [add_zero, enbTower] using hc2))
    intro v
    have hsites : ∀ v : ZMod 5, v ∈ enbSplit ↔ 3 + v = 0 ∨ 3 + v = 1 ∨ 3 + v = 3 := by
      decide
    rw [hsites]
    constructor
    · rintro ⟨j, hj⟩
      rw [← hj]
      exact hall j
    · rintro (heq | heq | heq)
      · exact ⟨i0, hi0.trans heq.symm⟩
      · exact ⟨i1, hi1.trans heq.symm⟩
      · exact ⟨i3, hi3.trans heq.symm⟩
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i3.isLt
  let activeRobot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let frame (c : Fin alg.robots → ZMod 5) (i : Fin alg.robots) : Bool :=
    if h : ∃ o, enbInv (enbTight alg) (Function.update c i (dest .none alg c o i))
    then h.choose else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c (frame c (activeRobot t)) (activeRobot t))
  have hinv : ∀ t, enbInv (enbTight alg) (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      have hex := enbStep h3 hS hF1 hF2 hE' ih (activeRobot t)
      change enbInv (enbTight alg) (Function.update (pos t) (activeRobot t)
        (dest .none alg (pos t) (frame (pos t) (activeRobot t)) (activeRobot t)))
      simpa only [frame, dite_eq_left hex] using hex.choose_spec
  let e : Execution axes w alg := {
    pos := pos
    active := rrSchedule alg.robots hk
    orient := fun t i => frame (pos t) i
    start := rfl
    step_active := by
      intro t i hi
      change i ∈ ({activeRobot t} : Set (Fin alg.robots)) at hi
      obtain rfl := Set.mem_singleton_iff.mp hi
      rw [hm]
      change Function.update (pos t) (activeRobot t) _ (activeRobot t) = _
      exact Function.update_self _ _ _
    step_idle := by
      intro t i hi
      change i ∉ ({activeRobot t} : Set (Fin alg.robots)) at hi
      change Function.update (pos t) (activeRobot t) _ i = pos t i
      exact Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h)) _ _
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨activeRobot t, rfl⟩, rrSchedule_fair _ hk⟩,
        Equiv.refl _, fun t j hj => ?_⟩
      change ({activeRobot t} : Set (Fin alg.robots)) = {j}
      rw [show activeRobot t = j from Fin.ext hj]
  }
  exact ⟨e, not_gathers_of_forall fun t => enbNotGathered (hinv t)⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
