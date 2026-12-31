module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwdPairNoFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwdPairNoBwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwdEndNoFwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwdEndNoBwd
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerMoveSManyBwdCore

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case ManyBwd

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: two or more robots on `3`; `F1` moves backward, into the hole.
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).

Proof (hub 1433).  Invariant: a tower on the isolated node of three occupied nodes (the start, hole
pattern `{0,2,3}` from the isolated node), four consecutive occupied nodes, or every node occupied.
The isolated tower moves (`V3`) and leaves four nodes; pair robots stay (`hS`, `V1`/`V2` are mirror
views).  On four nodes an end robot enters the hole (`F1 = bwd`): four nodes again, or five if its node
keeps a robot.  On five nodes any move leaves four or five.  An inner robot stays or reaches its end
(`F2 ∈ {stay, bwd}` or `F2' ∈ {stay, fwd}`): four nodes, or a tower on the new isolated end.  The
orientation is chosen per step, the order is the robot index.  Remaining case `F2 = fwd`, `F2' = bwd`
(an inner robot can only move onto the other inner node): split into hub 1527-1531 by the two-node
views `P = {0,1}`, `P' = {0,-1}` and the end views `E = {0,1,2}`, `E' = {0,-1,-2}` (an exhaustive search
finds an order-independent adversary unless `P = fwd`, `P' = bwd`, `E = fwd`, `E' = bwd`: the core).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, this case | `fiveTowerMoveS_manyBwd` | PROVED |
| inner robot can stay or reach its end | `mbwEasy` (private) | PROVED |
| `F2 = fwd`, `F2' = bwd`, `P ≠ fwd` | `fiveTowerMoveS_manyBwd_pairNoFwd` | PROVED (hub 1527) |
| `P = fwd`, `P' ≠ bwd` | `fiveTowerMoveS_manyBwd_pairNoBwd` | PROVED (hub 1528) |
| `P`, `P'` merge, `E ≠ fwd` | `fiveTowerMoveS_manyBwd_endNoFwd` | PROVED (hub 1529) |
| `P`, `P'` merge, `E = fwd`, `E' ≠ bwd` | `fiveTowerMoveS_manyBwd_endNoBwd` | PROVED (hub 1530) |
| core: `P`, `P'` merge, `E`, `E'` inward | `fiveTowerMoveS_manyBwd_core` | PROVED (hub 1531) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- `mbwOcc c p` says that the node `p` is occupied in the configuration `c`: some robot `i` satisfies `c i = p`. -/
def mbwOcc {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) : Prop :=
  ∃ i, c i = p

/-- The occupied nodes, recorded as offsets from `x`. -/
def mbwShape {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) (sites : Finset (ZMod 5)) :
    Prop :=
  ∀ v : ZMod 5, mbwOcc c (x + v) ↔ v ∈ sites

/-- The three occupied offsets from the isolated node in a split shape: `x`, `x + 2` and `x + 3`, with offsets `1` and `4` unoccupied. -/
def mbwSplit : Finset (ZMod 5) := {0, 2, 3}

/-- The four consecutive occupied offsets from `x`: `x`, `x + 1`, `x + 2` and `x + 3`, with offset `4` unoccupied. -/
def mbwFour : Finset (ZMod 5) := {0, 1, 2, 3}

/-- A tower on the isolated node of three occupied nodes, four consecutive occupied nodes, or
every node occupied. -/
def mbwInv {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  (∃ x, mbwShape c x mbwSplit ∧ (∃ i j, i ≠ j ∧ c i = x ∧ c j = x)) ∨
    (∃ x, mbwShape c x mbwFour) ∨ (∀ p, mbwOcc c p)

/-- The view pattern with value `1` at offsets `0`, `1` and `3`, and value `0` at the other offsets. -/
def mbwV1 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0

/-- The view pattern with value `1` at offsets `0`, `2` and `4`, and value `0` at the other offsets. -/
def mbwV2 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0

/-- The view pattern with value `1` at offsets `0`, `2` and `3`, and value `0` at the other offsets. -/
def mbwV3 (z : ZMod 5) : ℕ := if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0

/-- The hole indicator for the offset `d`: `0` when `z = d` and `1` otherwise. -/
def mbwHole (d z : ZMod 5) : ℕ := if z = d then 0 else 1

/-- If `hshape` says the occupied nodes are exactly `x + v` for `v ∈ sites`, `hi` puts robot `i` at `x + a`, and `hV` identifies `V` with the capped occupancy seen from `i` under orientation `o`, then `i`'s destination is `x + a + sign o * (alg.move 5 V).delta`. -/
private theorem mbwDest {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z) :
    dest .none alg c o i = x + a + sign o * (alg.move 5 V).delta := by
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
  rw [hv, hi]

/-- The destination of a robot whose view is `V`, as an offset from `x`. -/
private theorem mbwTo {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z) {m : Move}
    (hmv : alg.move 5 V = m) (hb : a + sign o * m.delta = b) :
    dest .none alg c o i = x + b := by
  rw [mbwDest hshape hi o hV, hmv, add_assoc, hb]

/-- After moving robot `i` to `p`, a node `q` is occupied in the updated configuration exactly when `q = p`, or some other robot `j ≠ i` already occupied `q` in `c`. -/
private theorem mbwUpdOcc {k : ℕ} (c : Fin k → ZMod 5) (i : Fin k) (p q : ZMod 5) :
    mbwOcc (Function.update c i p) q ↔ q = p ∨ ∃ j, j ≠ i ∧ c j = q := by
  classical
  constructor
  · rintro ⟨j, hj⟩
    by_cases h : j = i
    · subst j
      exact Or.inl (by simpa using hj.symm)
    · exact Or.inr ⟨j, h, by simpa [Function.update_of_ne h] using hj⟩
  · rintro (rfl | ⟨j, hj, hq⟩)
    · exact ⟨i, by simp⟩
    · exact ⟨j, by simpa [Function.update_of_ne hj] using hq⟩

/-- If `hshape` says the occupied nodes are exactly `x + v` for `v ∈ sites` and `hi` puts robot `i` at `x + a`, then after moving `i` to `x + b`, the offset `v` is occupied exactly when `v = b`, or `v ∈ sites` with `v ≠ a`, or `v = a` and some other robot `j ≠ i` remains at `x + a`. -/
private theorem mbwUpdShape {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin k} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (v : ZMod 5) :
    mbwOcc (Function.update c i (x + b)) (x + v) ↔
      v = b ∨ (v ∈ sites ∧ v ≠ a) ∨ (v = a ∧ ∃ j, j ≠ i ∧ c j = x + a) := by
  rw [mbwUpdOcc, add_right_inj]
  by_cases hv : v = a
  · subst v
    simp
  · have hremain : (∃ j, j ≠ i ∧ c j = x + v) ↔ v ∈ sites := by
      rw [← hshape v]
      constructor
      · rintro ⟨j, -, hj⟩
        exact ⟨j, hj⟩
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_, hj⟩
        rintro rfl
        exact hv (add_left_cancel (hj.symm.trans hi))
    simp [hv, hremain]

/-- If `hshape` describes the occupied offsets from `x`, `hi` puts robot `i` at `x + a`, and `hkeep` gives another robot `j ≠ i` at `x + a`, then moving `i` to `x + b` leaves the shape from `x` with `insert b sites`: the old offset `a` stays occupied. -/
private theorem mbwKeep {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin k} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (hkeep : ∃ j, j ≠ i ∧ c j = x + a) :
    mbwShape (Function.update c i (x + b)) x (insert b sites) := by
  intro v
  rw [mbwUpdShape hshape hi]
  by_cases hv : v = a
  · subst v
    have ha := (hshape a).1 ⟨i, hi⟩
    simp [hkeep, ha]
  · simp [hv]

/-- If `hshape` describes the occupied offsets from `x`, `hi` puts robot `i` at `x + a`, and `hnk` says no other robot is at `x + a`, then moving `i` to `x + b` leaves the shape from `x + y` equal to `sites'`, provided `hnew` says the remaining occupied offsets, shifted by `y`, are exactly `sites'`. -/
private theorem mbwLeave {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin k} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (hnk : ¬ ∃ j, j ≠ i ∧ c j = x + a) (y : ZMod 5)
    (sites' : Finset (ZMod 5))
    (hnew : ∀ v : ZMod 5, (v = b ∨ v ∈ sites ∧ v ≠ a) ↔ v - y ∈ sites') :
    mbwShape (Function.update c i (x + b)) (x + y) sites' := by
  intro v
  rw [add_assoc, mbwUpdShape hshape hi]
  simpa [hnk] using hnew (y + v)

private theorem mbwStay {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x a : ZMod 5}
    {sites : Finset (ZMod 5)} {i : Fin alg.robots} (hshape : mbwShape c x sites)
    (hi : c i = x + a) (o : Bool) {V : ZMod 5 → ℕ}
    (hV : ∀ z, (if a + sign o * z ∈ sites then 1 else 0 : ℕ) = V z)
    (hst : alg.move 5 V = .stay) :
    Function.update c i (dest .none alg c o i) = c := by
  rw [mbwDest hshape hi o hV, hst, Move.delta, mul_zero, add_zero, ← hi]
  exact Function.update_eq_self i c

private theorem mbwFive_of {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5}
    (h : mbwShape c x (insert 4 mbwFour)) : ∀ p, mbwOcc c p := by
  intro p
  have hu : p - x ∈ insert (4 : ZMod 5) mbwFour := by
    have : ∀ v : ZMod 5, v ∈ insert (4 : ZMod 5) mbwFour := by decide
    exact this _
  simpa using (h (p - x)).2 hu

/-- An inner robot of four nodes moves to its end: four nodes, or a tower on an isolated node. -/
private theorem mbwFourIn {k : ℕ} {c : Fin k → ZMod 5} {x a b : ZMod 5} {i : Fin k}
    (hshape : mbwShape c x mbwFour) (hi : c i = x + a)
    (hb : b ∈ mbwFour) (hab : a ≠ b)
    (hnew : ∀ v : ZMod 5, (v = b ∨ v ∈ mbwFour ∧ v ≠ a) ↔ v - b ∈ mbwSplit) :
    mbwInv (Function.update c i (x + b)) := by
  classical
  by_cases hkeep : ∃ j, j ≠ i ∧ c j = x + a
  · exact Or.inr (Or.inl ⟨x, by simpa [Finset.insert_eq_of_mem hb] using
      (mbwKeep (b := b) hshape hi hkeep)⟩)
  · apply Or.inl
    refine ⟨x + b, mbwLeave hshape hi hkeep b mbwSplit hnew, ?_⟩
    obtain ⟨j, hj⟩ := (hshape b).2 hb
    have hjne : j ≠ i := by
      rintro rfl
      exact hab (add_left_cancel (hi.symm.trans hj))
    exact ⟨i, j, hjne.symm, by simp, by simpa [Function.update_of_ne hjne] using hj⟩

/-- An end robot of four nodes moves into the hole: four or five occupied nodes. -/
private theorem mbwFourEnd {k : ℕ} {c : Fin k → ZMod 5} {x a : ZMod 5} {i : Fin k}
    (hshape : mbwShape c x mbwFour) (hi : c i = x + a) (y : ZMod 5)
    (hnew : ∀ v : ZMod 5, (v = 4 ∨ v ∈ mbwFour ∧ v ≠ a) ↔ v - y ∈ mbwFour) :
    mbwInv (Function.update c i (x + 4)) := by
  classical
  by_cases hkeep : ∃ j, j ≠ i ∧ c j = x + a
  · exact Or.inr (Or.inr (mbwFive_of (mbwKeep (b := 4) hshape hi hkeep)))
  · exact Or.inr (Or.inl ⟨x + y, mbwLeave hshape hi hkeep y mbwFour hnew⟩)

private theorem mbwSplitStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (hshape : mbwShape c x mbwSplit) (htower : ∃ i j, i ≠ j ∧ c i = x ∧ c j = x)
    (h3 : alg.move 5 mbwV3 ≠ .stay)
    (hS : alg.move 5 mbwV1 = .stay ∨ alg.move 5 mbwV2 = .stay) (i : Fin alg.robots) :
    ∃ o, mbwInv (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 2 ∨ a = 3 := by
    simpa [mbwSplit] using (hshape a).1 ⟨i, hi⟩
  rcases ha with ha | ha
  · rw [ha] at hi
    have hex : ∃ j, j ≠ i ∧ c j = x + 0 := by
      obtain ⟨r, s, hrs, hr, hst⟩ := htower
      by_cases h : r = i
      · exact ⟨s, fun hsi => hrs (h.trans hsi.symm), by simpa using hst⟩
      · exact ⟨r, h, by simpa using hr⟩
    have hfour : mbwInv (Function.update c i (x + 1)) :=
      Or.inr (Or.inl ⟨x, by
        have heq : insert (1 : ZMod 5) mbwSplit = mbwFour := by decide
        rw [← heq]
        exact mbwKeep hshape hi hex⟩)
    have hview : ∀ (o : Bool) (z : ZMod 5),
        (if (0 : ZMod 5) + sign o * z ∈ mbwSplit then 1 else 0 : ℕ) = mbwV3 z := by
      decide
    cases hmove : alg.move 5 mbwV3 with
    | stay => exact absurd hmove h3
    | fwd =>
      refine ⟨true, ?_⟩
      rw [mbwTo hshape hi true (hview true) hmove (b := 1) (by decide)]
      exact hfour
    | bwd =>
      refine ⟨false, ?_⟩
      rw [mbwTo hshape hi false (hview false) hmove (b := 1) (by decide)]
      exact hfour
  · rcases hS with hS | hS
    · have hview : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ mbwSplit then 1 else 0 : ℕ) = mbwV1 z := by decide
      obtain ⟨o, ho⟩ := hview a ha
      exact ⟨o, by rw [mbwStay hshape hi o ho hS]; exact Or.inl ⟨x, hshape, htower⟩⟩
    · have hview : ∀ a : ZMod 5, a = 2 ∨ a = 3 → ∃ o : Bool, ∀ z : ZMod 5,
          (if a + sign o * z ∈ mbwSplit then 1 else 0 : ℕ) = mbwV2 z := by decide
      obtain ⟨o, ho⟩ := hview a ha
      exact ⟨o, by rw [mbwStay hshape hi o ho hS]; exact Or.inl ⟨x, hshape, htower⟩⟩

private theorem mbwFourStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {x : ZMod 5}
    (hshape : mbwShape c x mbwFour) (hF1 : alg.move 5 (mbwHole (-1)) = .bwd)
    (hin : (alg.move 5 (mbwHole (-2)) = .stay ∨ alg.move 5 (mbwHole 2) = .stay) ∨
      (alg.move 5 (mbwHole (-2)) = .bwd ∨ alg.move 5 (mbwHole 2) = .fwd))
    (i : Fin alg.robots) :
    ∃ o, mbwInv (Function.update c i (dest .none alg c o i)) := by
  let a := c i - x
  have hi : c i = x + a := by dsimp [a]; abel
  have ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    simpa [mbwFour] using (hshape a).1 ⟨i, hi⟩
  rcases ha with ha | ha | ha | ha <;> rw [ha] at hi
  · refine ⟨true, ?_⟩
    rw [mbwTo hshape hi true (V := mbwHole (-1)) (by decide) hF1 (b := 4) (by decide)]
    exact mbwFourEnd hshape hi 1 (by decide)
  · rcases hin with (hst | hst) | (hmv | hmv)
    · exact ⟨true, by
        rw [mbwStay hshape hi true (V := mbwHole (-2)) (by decide) hst]
        exact Or.inr (Or.inl ⟨x, hshape⟩)⟩
    · exact ⟨false, by
        rw [mbwStay hshape hi false (V := mbwHole 2) (by decide) hst]
        exact Or.inr (Or.inl ⟨x, hshape⟩)⟩
    · refine ⟨true, ?_⟩
      rw [mbwTo hshape hi true (V := mbwHole (-2)) (by decide) hmv (b := 0) (by decide)]
      exact mbwFourIn hshape hi (by decide) (by decide) (by decide)
    · refine ⟨false, ?_⟩
      rw [mbwTo hshape hi false (V := mbwHole 2) (by decide) hmv (b := 0) (by decide)]
      exact mbwFourIn hshape hi (by decide) (by decide) (by decide)
  · rcases hin with (hst | hst) | (hmv | hmv)
    · exact ⟨false, by
        rw [mbwStay hshape hi false (V := mbwHole (-2)) (by decide) hst]
        exact Or.inr (Or.inl ⟨x, hshape⟩)⟩
    · exact ⟨true, by
        rw [mbwStay hshape hi true (V := mbwHole 2) (by decide) hst]
        exact Or.inr (Or.inl ⟨x, hshape⟩)⟩
    · refine ⟨false, ?_⟩
      rw [mbwTo hshape hi false (V := mbwHole (-2)) (by decide) hmv (b := 3) (by decide)]
      exact mbwFourIn hshape hi (by decide) (by decide) (by decide)
    · refine ⟨true, ?_⟩
      rw [mbwTo hshape hi true (V := mbwHole 2) (by decide) hmv (b := 3) (by decide)]
      exact mbwFourIn hshape hi (by decide) (by decide) (by decide)
  · refine ⟨false, ?_⟩
    rw [mbwTo hshape hi false (V := mbwHole (-1)) (by decide) hF1 (b := 4) (by decide)]
    exact mbwFourEnd hshape hi 4 (by decide)

private theorem mbwFiveStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5}
    (h : ∀ p, mbwOcc c p) (i : Fin alg.robots) :
    ∃ o, mbwInv (Function.update c i (dest .none alg c o i)) := by
  classical
  refine ⟨true, ?_⟩
  set d := dest .none alg c true i
  by_cases hkeep : ∃ j, j ≠ i ∧ c j = c i
  · refine Or.inr (Or.inr fun p => ?_)
    rw [mbwUpdOcc]
    obtain ⟨j, hj⟩ := h p
    by_cases hji : j = i
    · subst hji
      obtain ⟨j', hj', hj'e⟩ := hkeep
      exact Or.inr ⟨j', hj', hj'e.trans hj⟩
    · exact Or.inr ⟨j, hji, hj⟩
  by_cases hd : d = c i
  · rw [hd, Function.update_eq_self]
    exact Or.inr (Or.inr h)
  have key : ∀ q, mbwOcc (Function.update c i d) q ↔ q ≠ c i := by
    intro q
    rw [mbwUpdOcc]
    constructor
    · rintro (rfl | ⟨j, hji, hj⟩)
      · exact hd
      · rintro rfl
        exact hkeep ⟨j, hji, hj⟩
    · intro hq
      obtain ⟨j, hj⟩ := h q
      refine Or.inr ⟨j, ?_, hj⟩
      rintro rfl
      exact hq hj.symm
  refine Or.inr (Or.inl ⟨c i + 1, fun v => ?_⟩)
  have hf : ∀ v : ZMod 5, v ∈ mbwFour ↔ 1 + v ≠ 0 := by decide
  rw [key, hf, add_assoc]
  constructor
  · intro h1 h2
    apply h1
    rw [h2, add_zero]
  · intro h1 h2
    exact h1 (add_left_cancel (h2.trans (add_zero _).symm))

private theorem mbwNotGathered {k : ℕ} {c : Fin k → ZMod 5} (h : mbwInv c) :
    ¬ Gathered c := by
  have hnodes : ∃ x, mbwOcc c (x + 0) ∧ mbwOcc c (x + 2) := by
    rcases h with ⟨x, hx, -⟩ | ⟨x, hx⟩ | h
    · exact ⟨x, (hx 0).2 (by decide), (hx 2).2 (by decide)⟩
    · exact ⟨x, (hx 0).2 (by decide), (hx 2).2 (by decide)⟩
    · exact ⟨0, h _, h _⟩
  obtain ⟨x, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hnodes
  intro h
  have heq : x + 0 = x + 2 := hi.symm.trans ((h i j).trans hj)
  exact (by decide : (0 : ZMod 5) ≠ 2) (add_left_cancel heq)

/-- **The case where an inner robot of four nodes can stay or reach its end.** -/
private theorem mbwEasy (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .bwd)
    (hin : (alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay ∨
        alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay) ∨
      (alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd ∨
        alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, ⟨i3, hi3⟩⟩ := hn
  have hstart : mbwInv (start alg.robots) := by
    apply Or.inl
    refine ⟨3, ?_, hc2⟩
    intro v
    have hsites : ∀ v : ZMod 5, v ∈ mbwSplit ↔ 3 + v = 0 ∨ 3 + v = 1 ∨ 3 + v = 3 := by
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
    if h : ∃ o, mbwInv (Function.update c i (dest .none alg c o i))
    then h.choose else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c (frame c (activeRobot t)) (activeRobot t))
  have hinv : ∀ t, mbwInv (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      have hex : ∃ o, mbwInv (Function.update (pos t) (activeRobot t)
          (dest .none alg (pos t) o (activeRobot t))) := by
        rcases ih with ⟨x, hshape, htower⟩ | ⟨x, hshape⟩ | hfive
        · exact mbwSplitStep hshape htower h3 hS _
        · exact mbwFourStep hshape hF1 hin _
        · exact mbwFiveStep hfive _
      change mbwInv (Function.update (pos t) (activeRobot t)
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
  exact ⟨e, not_gathers_of_forall fun t => mbwNotGathered (hinv t)⟩

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: ManyBwd**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyBwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc2 : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hF1 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hbad : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd ∧
      alg.move w.n (fun z => if z = 2 then 0 else 1) = .bwd
  · obtain ⟨hF2, hF2'⟩ := hbad
    by_cases hP : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd
    swap
    · exact fiveTowerMoveS_manyBwd_pairNoFwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2 hF2' hP
    by_cases hP' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd
    swap
    · exact fiveTowerMoveS_manyBwd_pairNoBwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2 hF2' hP hP'
    by_cases hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd
    swap
    · exact fiveTowerMoveS_manyBwd_endNoFwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2 hF2' hP hP' hE
    by_cases hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd
    swap
    · exact fiveTowerMoveS_manyBwd_endNoBwd axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2 hF2' hP hP' hE hE'
    exact fiveTowerMoveS_manyBwd_core axes hm hs ho alg w h5 hn h3 hS hc2 hF1 hF2 hF2' hP hP' hE hE'
  · refine mbwEasy axes hm hs ho alg w h5 hn h3 hS hc2 hF1 ?_
    cases h2 : alg.move w.n (fun z => if z = -2 then 0 else 1) <;>
      cases h2' : alg.move w.n (fun z => if z = 2 then 0 else 1) <;>
      simp_all

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
