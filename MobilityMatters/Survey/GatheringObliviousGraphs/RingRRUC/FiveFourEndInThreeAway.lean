module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole: endpoints move inward, the three-node endpoint stays, the centre leaves, and a robot at distance two moves away

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_endInThreeAway` → PROVED (CONDITIONAL: the move hypotheses of this case).
Conditional proof piece for task #1394 (#1374) under no multiplicity detection and round robin.
A pair of occupied nodes at distance two persists throughout the execution. The frame choice
uses only the stay move at a three-node endpoint and the backward move in the view `{0, 2}`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Two nodes `p q` of the 5-ring are separated when their difference `q - p` is `2` or `-2`,
    i.e. when they are at distance two on the ring. --/
def awaySeparated (p q : ZMod 5) : Prop :=
  q - p = 2 ∨ q - p = -2

/-- A configuration `c` is away-safe when some two robots occupy separated nodes: there are
    indices `i j` with `awaySeparated (c i) (c j)`. --/
def awaySafe {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ i j, awaySeparated (c i) (c j)

/-- The node seen at frame coordinate `z` by a robot at node `p` with orientation `o`:
    `p + sign o * z`, where `sign true = 1` and `sign false = -1`. Coordinate `0` maps to `p`
    itself, and `o = false` reverses the coordinate order. --/
def awayFrame (p : ZMod 5) (o : Bool) (z : ZMod 5) : ZMod 5 :=
  p + sign o * z

/-- Separation is symmetric: from `awaySeparated p q`, the difference `p - q` is the negation
    of `q - p`, so it is `-2` or `2`, giving `awaySeparated q p`. --/
private theorem awaySeparated_symm {p q : ZMod 5} (h : awaySeparated p q) :
    awaySeparated q p := by
  unfold awaySeparated at *
  rw [← neg_sub q p]
  rcases h with h | h
  · exact Or.inr (congrArg Neg.neg h)
  · rw [h, neg_neg]
    exact Or.inl rfl

/-- A frame preserves separation: for fixed `p` and `o`, the images `awayFrame p o a` and
    `awayFrame p o b` are separated exactly when `a` and `b` are, since the frame sends the
    difference `b - a` to `sign o * (b - a)`. --/
private theorem awayFrame_separated (p : ZMod 5) (o : Bool) (a b : ZMod 5) :
    awaySeparated (awayFrame p o a) (awayFrame p o b) ↔ awaySeparated a b := by
  have h : awayFrame p o b - awayFrame p o a = sign o * (b - a) := by
    unfold awayFrame
    ring
  unfold awaySeparated
  rw [h]
  cases o with
  | false =>
    have hn : (sign false : ZMod 5) * (b - a) = a - b := by simp [sign]
    rw [hn]
    exact ⟨awaySeparated_symm, awaySeparated_symm⟩
  | true => simp [sign]

/-- For fixed `p` and `o`, `awayFrame p o` is injective: distinct frame coordinates map to
    distinct nodes of the 5-ring. --/
private theorem awayFrame_injective (p : ZMod 5) (o : Bool) :
    Function.Injective (awayFrame p o) := by
  intro a b h
  cases o <;> simpa [awayFrame, sign] using h

/-- Every node `z` of the 5-ring is one of `0`, `1`, `2`, `-2` or `-1` (in this order). --/
private theorem awayFive (z : ZMod 5) :
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = -2 ∨ z = -1 := by
  exact (by decide : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = -2 ∨ x = -1) z

/-- The blind view of robot `j` at configuration `c` with orientation `o`. If `Q` marks
    exactly the frame coordinates occupied by some robot, i.e.
    `∀ z, (∃ i, c i = awayFrame (c j) o z) ↔ Q z`, then the multiplicity-`.none` view
    `view .none c (c j) o` reports `1` at `z` when `Q z` holds and `0` otherwise. --/
private theorem awayView {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (o : Bool)
    (Q : ZMod 5 → Prop) [DecidablePred Q]
    (h : ∀ z, (∃ i, c i = awayFrame (c j) o z) ↔ Q z) :
    view .none c (c j) o = fun z => if Q z then 1 else 0 := by
  funext z
  change min (count c (awayFrame (c j) o z)) 1 = _
  by_cases hz : Q z
  · obtain ⟨i, hi⟩ := (h z).2 hz
    have hpos : 0 < count c (awayFrame (c j) o z) := by
      exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    rw [ite_eq_left hz, min_eq_right (by omega)]
  · have hzero : count c (awayFrame (c j) o z) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hz ((h z).1 ⟨i, (Finset.mem_filter.mp hi).2⟩)
    simp [hz, hzero]

/-- A frame can preserve a distance-two pair on each activation, independently of the robot order. -/
private theorem awayStep (alg : RingProgram)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (hpin : alg.move 5 (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : awaySafe c) :
    ∃ o, awaySafe (Function.update c j (dest .none alg c o j)) := by
  by_cases hfree : ∃ i l, c i ≠ c j ∧ c l ≠ c j ∧ awaySeparated (c i) (c l)
  · obtain ⟨i, l, hi, hl, hil⟩ := hfree
    refine ⟨true, i, l, ?_⟩
    rw [Function.update_of_ne (fun e => hi (congrArg c e)),
      Function.update_of_ne (fun e => hl (congrArg c e))]
    exact hil
  -- If every distance-two pair uses the active node, orient toward its other node.
  have ⟨i, hi⟩ : ∃ i, awaySeparated (c j) (c i) := by
    obtain ⟨i, l, hil⟩ := hc
    by_cases hi : c i = c j
    · exact ⟨l, by simpa only [hi] using hil⟩
    by_cases hl : c l = c j
    · exact ⟨i, by simpa only [hl] using awaySeparated_symm hil⟩
    exact (hfree ⟨i, l, hi, hl, hil⟩).elim
  obtain ⟨o, ho⟩ : ∃ o, c i = awayFrame (c j) o 2 := by
    rcases hi with hi | hi
    · exact ⟨true, by simpa [awayFrame, sign, add_comm] using sub_eq_iff_eq_add.mp hi⟩
    · exact ⟨false, by simpa [awayFrame, sign, add_comm] using sub_eq_iff_eq_add.mp hi⟩
  let v := awayFrame (c j) o
  let occ := fun z => ∃ i, c i = v z
  have hv0 : v 0 = c j := by simp [v, awayFrame]
  have hzero : occ 0 := ⟨j, hv0.symm⟩
  have htwo : occ 2 := ⟨i, ho⟩
  have hnode {a : ZMod 5} (ha : a ≠ 0) : v a ≠ c j :=
    fun he => ha (awayFrame_injective _ _ (he.trans hv0.symm))
  have excluded {a b : ZMod 5} (ha : a ≠ 0) (hb : b ≠ 0)
      (hab : awaySeparated a b) (oa : occ a) (ob : occ b) : False := by
    obtain ⟨i, hi⟩ := oa
    obtain ⟨l, hl⟩ := ob
    apply hfree
    refine ⟨i, l, ?_, ?_, ?_⟩
    · rw [hi]
      exact hnode ha
    · rw [hl]
      exact hnode hb
    · rw [hi, hl]
      exact (awayFrame_separated _ _ _ _).2 hab
  have preserve {a b : ZMod 5} (hd : dest .none alg c o j = v a) (ob : occ b)
      (hb : b ≠ 0) (hab : awaySeparated a b) :
      awaySafe (Function.update c j (dest .none alg c o j)) := by
    obtain ⟨l, hl⟩ := ob
    have hlj : l ≠ j := fun e => hnode hb (hl.symm.trans (congrArg c e))
    refine ⟨j, l, ?_⟩
    rw [Function.update_self, Function.update_of_ne hlj, hd, hl]
    exact (awayFrame_separated _ _ _ _).2 hab
  refine ⟨o, ?_⟩
  have hn1 : ¬ occ (-1) :=
    fun h => excluded (a := 2) (b := -1) (by decide) (by decide) (by unfold awaySeparated; decide) htwo h
  by_cases hn2 : occ (-2)
  · -- With both distance-two nodes occupied, every destination still has a partner.
    cases hm : alg.move 5 (view .none c (c j) o) with
    | stay =>
      apply preserve (a := 0) (b := 2) _ htwo (by decide) (by unfold awaySeparated; decide)
      simp only [dest, hm, Move.delta, v, awayFrame]
    | fwd =>
      apply preserve (a := 1) (b := -2) _ hn2 (by decide) (by unfold awaySeparated; decide)
      simp only [dest, hm, Move.delta, v, awayFrame]
    | bwd =>
      apply preserve (a := -1) (b := 2) _ htwo (by decide) (by unfold awaySeparated; decide)
      simp only [dest, hm, Move.delta, v, awayFrame]
  · by_cases hp1 : occ 1
    · have hv : view .none c (c j) o =
          (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) := by
        apply awayView
        intro z
        change occ z ↔ _
        rcases awayFive z with rfl | rfl | rfl | rfl | rfl
        · exact iff_of_true hzero (by decide)
        · exact iff_of_true hp1 (by decide)
        · exact iff_of_true htwo (by decide)
        · exact iff_of_false hn2 (by decide)
        · exact iff_of_false hn1 (by decide)
      apply preserve (a := 0) (b := 2) _ htwo (by decide) (by unfold awaySeparated; decide)
      simp only [dest, hv, h1, Move.delta, v, awayFrame]
    · have hv : view .none c (c j) o = (fun z => if z = 0 ∨ z = 2 then 1 else 0) := by
        apply awayView
        intro z
        change occ z ↔ _
        rcases awayFive z with rfl | rfl | rfl | rfl | rfl
        · exact iff_of_true hzero (by decide)
        · exact iff_of_false hp1 (by decide)
        · exact iff_of_true htwo (by decide)
        · exact iff_of_false hn2 (by decide)
        · exact iff_of_false hn1 (by decide)
      apply preserve (a := -1) (b := 2) _ htwo (by decide) (by unfold awaySeparated; decide)
      simp only [dest, hv, hpin, Move.delta, v, awayFrame]

/-- A round-robin adversary when endpoints move inward, the three-node endpoint stays, the centre of three
consecutive nodes leaves, and a robot of two nodes at distance two moves away from the other node in
both frames. -/
theorem fiveFour_endInThreeAway (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay)
    (hcen : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hpin : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd)
    (hpout : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, _, hcov⟩ := hc
  have hne {a : ZMod 5} (ha : a ≠ 0) : y + a ≠ y :=
    fun h => ha (add_left_cancel (h.trans (add_zero y).symm))
  obtain ⟨i, hi⟩ := hcov (y + 1) (hne (a := 1) (by decide))
  have hnegTwo : (-2 : ZMod 5) ≠ 0 := by decide
  obtain ⟨l, hl⟩ := hcov (y + (-2)) (hne hnegTwo)
  have hstart : awaySafe (s alg.robots) := by
    refine ⟨i, l, ?_⟩
    change s alg.robots i = y + 1 at hi
    change s alg.robots l = y + (-2) at hl
    rw [hi, hl]
    exact (awayFrame_separated y true 1 (-2)).2 (by unfold awaySeparated; decide)
  have hk0 : 0 < alg.robots := by omega
  let active := rrSchedule alg.robots hk0
  let index : ℕ → Fin alg.robots := fun t => ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let orient (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) : Bool :=
    if h : awaySafe c then Classical.choose (awayStep alg h1 hpin c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hsafe : ∀ t, awaySafe (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (awayStep alg h1 hpin (pos t) (index t) ih)
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = index t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨Equiv.refl _, fun t j ht => ?_⟩
    change ({index t} : Set (Fin alg.robots)) = {j}
    rw [show index t = j from Fin.ext ht]
  refine ⟨{
    pos := pos
    active := active
    orient := fun t => orient (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨index t, rfl⟩, rrSchedule_fair _ hk0⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · apply not_gathers_of_forall
    intro t hg
    change Gathered (pos t) at hg
    obtain ⟨i, l, hp⟩ := hsafe t
    have he : pos t l - pos t i = 0 := by rw [hg l i, sub_self]
    rcases hp with hp | hp
    · exact (by decide : (0 : ZMod 5) ≠ 2) (he.symm.trans hp)
    · exact (by decide : (0 : ZMod 5) ≠ -2) (he.symm.trans hp)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
