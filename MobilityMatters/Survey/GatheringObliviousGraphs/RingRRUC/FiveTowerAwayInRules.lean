module

public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveTowerAwayInBlocks

@[expose] public section

/-!
# Five-ring tower block proof: realize the five-ring block moves by orientation

Navarra2025Oblivious, Theorem III.3, p. 5 → `realizesMoves` → PROVED.

With no multiplicity detection the view of a robot at `p` is the indicator of the occupied
set seen from `p`; it is fixed by the four memberships of `p + 1, …, p + 4`. The lemma
`RealizeAux.geo` checks, over all such memberships, positions and destinations (`decide`),
which local view and orientation realize each `Allowed` move; the hypotheses on `alg.move`
then give the move.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Occupancy of the offset `z` seen from a robot's node `p` on the 5-ring, given the four
memberships `b1, …, b4` of `p + 1, …, p + 4` in the occupied set. Offset `0` is always occupied
(the robot's own node). In `realizesMoves`, `hmem` shows `c j + x ∈ nodes c ↔ tbl … x`. -/
def RealizeAux.tbl (b1 b2 b3 b4 : Bool) (z : ZMod 5) : Bool :=
  if z = 0 then true else if z = 1 then b1 else if z = 2 then b2 else if z = 3 then b3 else b4

/-- The view (`0`/`1` per offset) of a robot whose occupancy table is given by `b1, …, b4`,
read with positive orientation. `realizesMoves` proves `view .none c (c j) true = vp …` (`hvt`). -/
def RealizeAux.vp (b1 b2 b3 b4 : Bool) : ZMod 5 → ℕ := fun z => if RealizeAux.tbl b1 b2 b3 b4 z then 1 else 0
/-- The same view read with the reversed orientation: offset `z` shows the occupancy at `-z`.
`realizesMoves` proves `view .none c (c j) false = vn …` (`hvf`). -/
def RealizeAux.vn (b1 b2 b3 b4 : Bool) : ZMod 5 → ℕ := fun z => if RealizeAux.tbl b1 b2 b3 b4 (-z) then 1 else 0

/-- The occupied offsets described by `b1, …, b4`, as a subset of `ZMod 5` (always containing
`0`). Translating it by the robot's node `c j` gives `nodes c` (`hS'` in `realizesMoves`). -/
def RealizeAux.ofBits (b1 b2 b3 b4 : Bool) : Finset (ZMod 5) :=
  Finset.univ.filter (fun z => RealizeAux.tbl b1 b2 b3 b4 z = true)


set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Finite case table (checked by `decide` over all `cross`, `p`, `d` and bits): if the move
from `p` to `p + d` is `Allowed` for the occupied set `p + ofBits b1 b2 b3 b4`, then the offset `d`
and the views `vp`/`vn` fall into one of nine listed shapes. Each shape names a view whose answer
`alg.move` is constrained by a hypothesis of `realizesMoves`, which then picks the orientation. -/
theorem RealizeAux.geo : ∀ (cross : Bool) (p d : ZMod 5) (b1 b2 b3 b4 : Bool),
    Allowed cross ((RealizeAux.ofBits b1 b2 b3 b4).image (fun x => p + x)) p (p + d) →
    (d = 1 ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = -1 then 0 else 1)) ∨
    (d = -1 ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 1 then 0 else 1)) ∨
    (cross = false ∧ d = 0 ∧
      ((RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = -2 then 0 else 1) ∧
          RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 2 then 0 else 1)) ∨
        (RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 2 then 0 else 1) ∧
          RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = -2 then 0 else 1)))) ∨
    (cross = true ∧ ((d = 1 ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = -2 then 0 else 1)) ∨
      (d = -1 ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 2 then 0 else 1)))) ∨
    ((d = 1 ∨ d = -1) ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ∧
      RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0)) ∨
    (d = -1 ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)) ∨
    (d = 1 ∧ RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0)) ∨
    ((d = 1 ∨ d = -1) ∧ RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
      RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0)) ∨
    (d = 0 ∧ ((RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
          RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0)) ∨
        (RealizeAux.vp b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
          RealizeAux.vn b1 b2 b3 b4 = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0)))) := by
  decide

/-- Without multiplicity detection, the capped robot count at node `x` is the indicator of `x`
being occupied. Used to rewrite `view .none` into `vp`/`vn` in `realizesMoves`. -/
theorem RealizeAux.cap_count {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5) :
    cap .none (count c x) = if x ∈ nodes c then 1 else 0 := by
  classical
  unfold cap count nodes
  split_ifs with h
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    have : 0 < (Finset.univ.filter (fun j => c j = c i)).card :=
      Finset.card_pos.2 ⟨i, by simp⟩
    show min _ 1 = 1
    omega
  · have : Finset.univ.filter (fun j => c j = x) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hj
      exact h (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
    simp [this]

/-- A move that is neither `stay` nor `bwd` is `fwd`. -/
theorem RealizeAux.move_fwd {m : Move} (h1 : m ≠ .stay) (h2 : m ≠ .bwd) : m = .fwd := by
  cases m <;> simp_all

/-- A move that is neither `stay` nor `fwd` is `bwd`. -/
theorem RealizeAux.move_bwd {m : Move} (h1 : m ≠ .stay) (h2 : m ≠ .fwd) : m = .bwd := by
  cases m <;> simp_all

/-- Under the listed constraints on the answers of `alg` to the 5-ring views, every destination
allowed by `Allowed cross` is reached by some orientation (`Realizes alg cross`), for the choice
`cross = true` exactly when neither distance-two view (`if z = -2 …`, `if z = 2 …`) stays.
Proof: rewrite the occupied set and both views through `ofBits`, `vp`, `vn`, split on
`RealizeAux.geo`, and in each case choose the orientation whose view gives the required move. -/
theorem realizesMoves (alg : RingProgram)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hF1 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .fwd)
    (hnE : alg.move 5 (fun z => if z = -2 then 0 else 1) ≠ .bwd ∧ alg.move 5 (fun z => if z = 2 then 0 else 1) ≠ .fwd)

    (hNoIn : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .fwd ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .bwd)
    (hCenter : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hNoStay : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay ∧
      alg.move 5 (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hInFour : alg.move 5 (fun z => if z = 1 then 0 else 1) = .bwd) :
    ∃ cross : Bool, Realizes alg cross := by
  classical
  refine ⟨!(decide (alg.move 5 (fun z => if z = -2 then 0 else 1) = .stay ∨
      alg.move 5 (fun z => if z = 2 then 0 else 1) = .stay)), ?_⟩
  intro c j q hq
  have hpS : c j ∈ nodes c := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
  have hmem : ∀ x, (c j + x ∈ nodes c) ↔
      RealizeAux.tbl (decide (c j + 1 ∈ nodes c)) (decide (c j + 2 ∈ nodes c))
        (decide (c j + 3 ∈ nodes c)) (decide (c j + 4 ∈ nodes c)) x = true := by
    intro x
    have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by revert x; decide
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · simp only [add_zero, hpS, true_iff]; rfl
    all_goals
      show _ ↔ decide _ = true
      simp
  set b1 := decide (c j + 1 ∈ nodes c)
  set b2 := decide (c j + 2 ∈ nodes c)
  set b3 := decide (c j + 3 ∈ nodes c)
  set b4 := decide (c j + 4 ∈ nodes c)
  have hS' : nodes c = (RealizeAux.ofBits b1 b2 b3 b4).image (fun x => c j + x) := by
    ext x
    simp only [Finset.mem_image, RealizeAux.ofBits, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨x - c j, (hmem _).1 (by simpa using hx), by ring⟩
    · rintro ⟨z, hz, rfl⟩
      exact (hmem z).2 hz
  have hvt : view .none c (c j) true = RealizeAux.vp b1 b2 b3 b4 := by
    funext z
    simp only [view, RealizeAux.cap_count, sign, ite_true, one_mul, RealizeAux.vp, hmem]
  have hvf : view .none c (c j) false = RealizeAux.vn b1 b2 b3 b4 := by
    funext z
    simp only [view, RealizeAux.cap_count, sign, Bool.false_eq_true, ite_false, neg_one_mul, RealizeAux.vn, hmem]
  obtain ⟨d, rfl⟩ : ∃ d, q = c j + d := ⟨q - c j, by ring⟩
  rw [hS'] at hq
  have hdt : ∀ m, alg.move 5 (RealizeAux.vp b1 b2 b3 b4) = m →
      dest .none alg c true j = c j + m.delta := by
    intro m hm
    simp only [dest, hvt, hm, sign, ite_true, one_mul]
  have hdf : ∀ m, alg.move 5 (RealizeAux.vn b1 b2 b3 b4) = m →
      dest .none alg c false j = c j - m.delta := by
    intro m hm
    simp only [dest, hvf, hm, sign, Bool.false_eq_true, ite_false, neg_one_mul, sub_eq_add_neg]
  rcases RealizeAux.geo _ _ _ _ _ _ _ hq with
    ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨hc, rfl, (⟨hv1, hv2⟩ | ⟨hv1, hv2⟩)⟩ |
    ⟨hc, (⟨rfl, hv⟩ | ⟨rfl, hv⟩)⟩ | ⟨hd, hv1, hv2⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ |
    ⟨hd, hv1, hv2⟩ | ⟨rfl, (⟨hv1, hv2⟩ | ⟨hv1, hv2⟩)⟩
  · exact ⟨true, by rw [hdt .fwd (by rw [hv, hF1])]; rfl⟩
  · exact ⟨true, by rw [hdt .bwd (by rw [hv, hInFour])]; rfl⟩
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
    rcases hc with h | h
    · exact ⟨true, by rw [hdt .stay (by rw [hv1, h])]; simp [Move.delta]⟩
    · exact ⟨false, by rw [hdf .stay (by rw [hv2, h])]; simp [Move.delta]⟩
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hc
    rcases hc with h | h
    · exact ⟨false, by rw [hdf .stay (by rw [hv2, h])]; simp [Move.delta]⟩
    · exact ⟨true, by rw [hdt .stay (by rw [hv1, h])]; simp [Move.delta]⟩
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_or] at hc
    exact ⟨true, by rw [hdt .fwd (by rw [hv]; exact RealizeAux.move_fwd hc.1 hnE.1)]; rfl⟩
  · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_or] at hc
    exact ⟨true, by rw [hdt .bwd (by rw [hv]; exact RealizeAux.move_bwd hc.2 hnE.2)]; rfl⟩
  · cases hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = -1 then 1 else 0) with
    | stay => exact absurd hm hCenter
    | fwd =>
      rcases hd with rfl | rfl
      · exact ⟨true, by rw [hdt .fwd (by rw [hv1, hm])]; rfl⟩
      · exact ⟨false, by rw [hdf .fwd (by rw [hv2, hm])]; simp [Move.delta, sub_eq_add_neg]⟩
    | bwd =>
      rcases hd with rfl | rfl
      · exact ⟨false, by rw [hdf .bwd (by rw [hv2, hm])]; simp [Move.delta]⟩
      · exact ⟨true, by rw [hdt .bwd (by rw [hv1, hm])]; rfl⟩
  · exact ⟨true, by rw [hdt .bwd (by rw [hv]; exact RealizeAux.move_bwd hNoStay.1 hNoIn.1)]; rfl⟩
  · refine ⟨false, ?_⟩
    rw [hdf .bwd (by rw [hv]; exact RealizeAux.move_bwd hNoStay.1 hNoIn.1)]
    simp [Move.delta]
  · cases hm : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact absurd hm h3
    | fwd =>
      rcases hd with rfl | rfl
      · exact ⟨true, by rw [hdt .fwd (by rw [hv1, hm])]; rfl⟩
      · exact ⟨false, by rw [hdf .fwd (by rw [hv2, hm])]; simp [Move.delta, sub_eq_add_neg]⟩
    | bwd =>
      rcases hd with rfl | rfl
      · exact ⟨false, by rw [hdf .bwd (by rw [hv2, hm])]; simp [Move.delta]⟩
      · exact ⟨true, by rw [hdt .bwd (by rw [hv1, hm])]; rfl⟩
  · rcases hS with h | h
    · exact ⟨true, by rw [hdt .stay (by rw [hv1, h])]; simp [Move.delta]⟩
    · exact ⟨false, by rw [hdf .stay (by rw [hv2, h])]; simp [Move.delta]⟩
  · rcases hS with h | h
    · exact ⟨false, by rw [hdf .stay (by rw [hv2, h])]; simp [Move.delta]⟩
    · exact ⟨true, by rw [hdt .stay (by rw [hv1, h])]; simp [Move.delta]⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TowerAwayIn
