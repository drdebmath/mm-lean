module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case AllHoleNear

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: no robot of a four-node configuration can stay; ends can move into the hole, inners only near.
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.

**Proof (hub task 1462).**  An invariant, for every team size and every round-robin order: the
occupied nodes are at least four, or three nodes that are not consecutive (the shape
`{a, a+1, a+3}`).  In such a configuration every view a robot can have is `V1`, `V2`, `V3`, one of
the four-node views, or the full ring; with the adversary choosing the orientation under which an
END robot of a four-node configuration moves into the hole (`hH`), every move keeps the invariant:
a shape robot on `a+3` stays, a robot on `a` or `a+1` steps away (shape again, or four nodes); an
inner robot moves near (four nodes, or a shape); an end robot moves into the hole (four or five
nodes); from five nodes any move leaves at least four.  The finite check is `ashn_finite`
(`decide` over the 32 occupancy sets, the 5 positions and both cases of `hH`); the execution
activates robot `t mod k` in round `t` (`rrSchedule`) and never has fewer than three occupied
nodes, so it never gathers.  `hE1`, `hE2` are not needed.

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (p.5), this case of the 5-ring tower start | `fiveTower_awayStay_allHoleNear` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A set of nodes of the 5-ring, given by its five membership bits. -/
def ashn_mk (b0 b1 b2 b3 b4 : Bool) : ZMod 5 → Bool :=
  fun x => if x = 0 then b0 else if x = 1 then b1 else if x = 2 then b2 else if x = 3 then b3
    else b4

/-- Every node of `ZMod 5` is one of `0`, `1`, `2`, `3` or `4`. This exhaustive disjunction is used to check functions on the 5-ring by cases. -/
theorem ashn_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

/-- A function `B : ZMod 5 → Bool` is determined by its five values `B 0`, `B 1`, `B 2`, `B 3` and `B 4`: rebuilding it with `ashn_mk` from those values recovers `B`. -/
theorem ashn_mk_eta (B : ZMod 5 → Bool) : B = ashn_mk (B 0) (B 1) (B 2) (B 3) (B 4) := by
  funext x
  rcases ashn_cases x with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The number of occupied nodes. -/
def ashn_card (B : ZMod 5 → Bool) : ℕ :=
  (if B 0 then 1 else 0) + (if B 1 then 1 else 0) + (if B 2 then 1 else 0) +
    (if B 3 then 1 else 0) + (if B 4 then 1 else 0)

/-- Three consecutive occupied nodes. -/
def ashn_consec (B : ZMod 5 → Bool) : Bool :=
  (B 0 && B 1 && B 2) || (B 1 && B 2 && B 3) || (B 2 && B 3 && B 4) || (B 3 && B 4 && B 0) ||
    (B 4 && B 0 && B 1)

/-- The invariant: at least four occupied nodes, or three that are not consecutive. -/
def ashn_good (B : ZMod 5 → Bool) : Bool :=
  decide (4 ≤ ashn_card B) || (decide (ashn_card B = 3) && !ashn_consec B)

/-- The occupied nodes after a robot on `p` moves to `d`; `e`: another robot stays on `p`. -/
def ashn_new (B : ZMod 5 → Bool) (p d : ZMod 5) (e : Bool) : ZMod 5 → Bool :=
  fun x => decide (x = d) || (B x && (decide (x ≠ p) || e))

/-- The view `V` is the set with these five bits. -/
def ashn_is (V : ZMod 5 → Bool) (b0 b1 b2 b3 b4 : Bool) : Bool :=
  (V 0 == b0) && (V 1 == b1) && (V 2 == b2) && (V 3 == b3) && (V 4 == b4)

/-- The answers of the rule that the case fixes (`h`: which end view goes into the hole). -/
def ashn_tbl (h : Bool) (V : ZMod 5 → Bool) : Option Move :=
  if ashn_is V true false true true false then some .stay
  else if ashn_is V true true false true false then some .bwd
  else if ashn_is V true false true false true then some .fwd
  else if ashn_is V true true true false true then some .bwd
  else if ashn_is V true true false true true then some .fwd
  else if ashn_is V true true true true false then (if h then some .bwd else none)
  else if ashn_is V true false true true true then (if h then none else some .fwd)
  else none

/-- Checks that the move `m`, taken from node `p` under orientation `o` to `p + sign o * m.delta`, preserves the invariant `ashn_good` for both possibilities in `ashn_new`: the first conjunct takes the flag `false` (no other robot remains on `p`) and the second takes `true` (another robot remains on `p`). -/
def ashn_okm (B : ZMod 5 → Bool) (p : ZMod 5) (o : Bool) (m : Move) : Bool :=
  ashn_good (ashn_new B p (p + sign o * m.delta) false) &&
    ashn_good (ashn_new B p (p + sign o * m.delta) true)

/-- For the case flag `h`, occupancy `B`, node `p` and orientation `o`, looks up the rule `ashn_tbl h` on the view `fun z => B (p + sign o * z)`. If the table gives some move `m`, checks `ashn_okm B p o m`; if it gives `none`, checks that all three moves `.stay`, `.fwd` and `.bwd` preserve the invariant. -/
def ashn_stepOK (h : Bool) (B : ZMod 5 → Bool) (p : ZMod 5) (o : Bool) : Bool :=
  match ashn_tbl h (fun z => B (p + sign o * z)) with
  | some m => ashn_okm B p o m
  | none => ashn_okm B p o .stay && ashn_okm B p o .fwd && ashn_okm B p o .bwd

/-- Finite check of one activation. For every `h`, every occupancy `ashn_mk b0 b1 b2 b3 b4` and every node `p`, if the occupancy is `ashn_good` and `p` is occupied, then some orientation `o` makes `ashn_stepOK h` hold for that occupancy and `p`. -/
theorem ashn_finite : ∀ h b0 b1 b2 b3 b4 : Bool, ∀ p : ZMod 5,
    ashn_good (ashn_mk b0 b1 b2 b3 b4) = true → ashn_mk b0 b1 b2 b3 b4 p = true →
    ∃ o : Bool, ashn_stepOK h (ashn_mk b0 b1 b2 b3 b4) p o = true := by
  decide

/-- A good occupancy is not gathered: if `ashn_mk b0 b1 b2 b3 b4` is `ashn_good`, then there are two distinct nodes `x` and `y`, both occupied, with `x ≠ y`. -/
theorem ashn_finite_ng : ∀ b0 b1 b2 b3 b4 : Bool,
    ashn_good (ashn_mk b0 b1 b2 b3 b4) = true → ∃ x y : ZMod 5, x ≠ y ∧
      ashn_mk b0 b1 b2 b3 b4 x = true ∧ ashn_mk b0 b1 b2 b3 b4 y = true := by
  decide

/-- If `ashn_is V b0 b1 b2 b3 b4 = true`, i.e. `V` agrees with the given bits at all five nodes `0` through `4`, then `V` is exactly `ashn_mk b0 b1 b2 b3 b4`. -/
theorem ashn_is_eq {V : ZMod 5 → Bool} {b0 b1 b2 b3 b4 : Bool}
    (h : ashn_is V b0 b1 b2 b3 b4 = true) : V = ashn_mk b0 b1 b2 b3 b4 := by
  simp only [ashn_is, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  funext x
  rcases ashn_cases x with rfl | rfl | rfl | rfl | rfl
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2]; rfl
  · rw [h3]; rfl
  · rw [h4]; rfl

/-- The indicator view of a bit set. -/
abbrev ashn_ind (V : ZMod 5 → Bool) : ZMod 5 → ℕ := fun z => if V z = true then 1 else 0

/-- The rule's answer on a view of the table. -/
theorem ashn_link (alg : RingProgram)
    (h3 : alg.move 5 (ashn_ind (ashn_mk true false true true false)) = .stay)
    (h1 : alg.move 5 (ashn_ind (ashn_mk true true false true false)) = .bwd)
    (h2 : alg.move 5 (ashn_ind (ashn_mk true false true false true)) = .fwd)
    (hI1 : alg.move 5 (ashn_ind (ashn_mk true true true false true)) = .bwd)
    (hI2 : alg.move 5 (ashn_ind (ashn_mk true true false true true)) = .fwd)
    (h : Bool) (hp : h = true → alg.move 5 (ashn_ind (ashn_mk true true true true false)) = .bwd)
    (hm : h = false → alg.move 5 (ashn_ind (ashn_mk true false true true true)) = .fwd)
    (V : ZMod 5 → Bool) (m : Move) (ht : ashn_tbl h V = some m) :
    alg.move 5 (ashn_ind V) = m := by
  unfold ashn_tbl at ht
  by_cases c1 : ashn_is V true false true true false = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)] at ht; cases ht; rw [ashn_is_eq c1]; exact h3
  rw [ite_eq_right_of_eq_false _ _ (eq_false c1)] at ht
  by_cases c2 : ashn_is V true true false true false = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)] at ht; cases ht; rw [ashn_is_eq c2]; exact h1
  rw [ite_eq_right_of_eq_false _ _ (eq_false c2)] at ht
  by_cases c3 : ashn_is V true false true false true = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c3)] at ht; cases ht; rw [ashn_is_eq c3]; exact h2
  rw [ite_eq_right_of_eq_false _ _ (eq_false c3)] at ht
  by_cases c4 : ashn_is V true true true false true = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c4)] at ht; cases ht; rw [ashn_is_eq c4]; exact hI1
  rw [ite_eq_right_of_eq_false _ _ (eq_false c4)] at ht
  by_cases c5 : ashn_is V true true false true true = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c5)] at ht; cases ht; rw [ashn_is_eq c5]; exact hI2
  rw [ite_eq_right_of_eq_false _ _ (eq_false c5)] at ht
  by_cases c6 : ashn_is V true true true true false = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c6)] at ht
    cases h
    · simp at ht
    · simp only [↓reduceIte, Option.some.injEq] at ht
      subst ht; rw [ashn_is_eq c6]; exact hp rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false c6)] at ht
  by_cases c7 : ashn_is V true false true true true = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c7)] at ht
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at ht
      subst ht; rw [ashn_is_eq c7]; exact hm rfl
    · simp at ht
  rw [ite_eq_right_of_eq_false _ _ (eq_false c7)] at ht
  simp at ht

/-- The occupied nodes of a configuration. -/
def ashn_occ {k : ℕ} (c : Fin k → ZMod 5) : ZMod 5 → Bool := fun x => decide (∃ i, c i = x)

/-- With no multiplicity detection, the view of a robot at `p` under orientation `o` is the indicator `ashn_ind` of the occupancy `ashn_occ c`, shifted by orientation: relative node `z` corresponds to the absolute node `p + sign o * z`, recorded as `1` when that node is occupied and `0` otherwise. -/
theorem ashn_view {k : ℕ} (c : Fin k → ZMod 5) (p : ZMod 5) (o : Bool) :
    view .none c p o = ashn_ind (fun z => ashn_occ c (p + sign o * z)) := by
  funext z
  simp only [view, cap, ashn_ind, ashn_occ, decide_eq_true_eq]
  by_cases h : ∃ j, c j = p + sign o * z
  · obtain ⟨j, hj⟩ := h
    have hpos : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    simp only [show ∃ j, c j = p + sign o * z from ⟨j, hj⟩, ↓reduceIte]
    exact Nat.min_eq_right hpos
  · have h0 : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact h ⟨j, hj⟩
    simp only [h, h0, ↓reduceIte]
    rfl

/-- Updating robot `j` of `c` to node `d` changes the occupancy to `ashn_new (ashn_occ c) (c j) d`, with the flag `decide (∃ i, i ≠ j ∧ c i = c j)`: whether another robot than `j` also occupies the source node `c j`. -/
theorem ashn_occ_update {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d : ZMod 5) :
    ashn_occ (Function.update c j d) =
      ashn_new (ashn_occ c) (c j) d (decide (∃ i, i ≠ j ∧ c i = c j)) := by
  classical
  funext x
  apply Bool.eq_iff_iff.2
  simp only [ashn_occ, ashn_new, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij; left; simpa using hi.symm
    · rw [Function.update_of_ne hij] at hi
      right
      refine ⟨⟨i, hi⟩, ?_⟩
      by_cases hx : x = c j
      · right; exact ⟨i, hij, hi.trans hx⟩
      · left; exact hx
  · rintro (hx | ⟨⟨i, hi⟩, hx | ⟨i', hi'j, hi'⟩⟩)
    · exact ⟨j, by simp [hx]⟩
    · have hij : i ≠ j := fun h => hx (by rw [← hi, h])
      exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
    · by_cases hxj : x = c j
      · exact ⟨i', by rw [Function.update_of_ne hi'j, hi', hxj]⟩
      · have hij : i ≠ j := fun h => hxj (by rw [← hi, h])
        exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩

/-- **One activation keeps the invariant**, for a well-chosen orientation. -/
theorem ashn_step (alg : RingProgram)
    (h3 : alg.move 5 (ashn_ind (ashn_mk true false true true false)) = .stay)
    (h1 : alg.move 5 (ashn_ind (ashn_mk true true false true false)) = .bwd)
    (h2 : alg.move 5 (ashn_ind (ashn_mk true false true false true)) = .fwd)
    (hI1 : alg.move 5 (ashn_ind (ashn_mk true true true false true)) = .bwd)
    (hI2 : alg.move 5 (ashn_ind (ashn_mk true true false true true)) = .fwd)
    (h : Bool) (hp : h = true → alg.move 5 (ashn_ind (ashn_mk true true true true false)) = .bwd)
    (hm : h = false → alg.move 5 (ashn_ind (ashn_mk true false true true true)) = .fwd)
    (c : Fin alg.robots → ZMod 5) (hc : ashn_good (ashn_occ c) = true) (j : Fin alg.robots) :
    ∃ o, ashn_good (ashn_occ (Function.update c j (dest .none alg c o j))) = true := by
  have hB := ashn_mk_eta (ashn_occ c)
  have hpj : ashn_occ c (c j) = true := by simp [ashn_occ]
  rw [hB] at hc hpj
  obtain ⟨o, ho⟩ := ashn_finite h _ _ _ _ _ (c j) hc hpj
  rw [← hB] at ho
  refine ⟨o, ?_⟩
  rw [ashn_occ_update]
  simp only [dest, ashn_view]
  generalize decide (∃ i, i ≠ j ∧ c i = c j) = e
  unfold ashn_stepOK at ho
  have key : ∀ m, ashn_okm (ashn_occ c) (c j) o m = true →
      ashn_good (ashn_new (ashn_occ c) (c j) (c j + sign o * m.delta) e) = true := by
    intro m hok
    simp only [ashn_okm, Bool.and_eq_true] at hok
    cases e
    · exact hok.1
    · exact hok.2
  generalize ht : ashn_tbl h (fun z => ashn_occ c (c j + sign o * z)) = T at ho
  cases T with
  | some m =>
    rw [ashn_link alg h3 h1 h2 hI1 hI2 h hp hm _ m ht]
    exact key m ho
  | none =>
    simp only [Bool.and_eq_true] at ho
    obtain ⟨⟨hs, hf⟩, hb⟩ := ho
    cases alg.move 5 (ashn_ind (fun z => ashn_occ c (c j + sign o * z)))
    · exact key _ hs
    · exact key _ hf
    · exact key _ hb

/-- A configuration `c` whose occupancy `ashn_occ c` is `ashn_good` is not gathered: goodness gives two distinct occupied nodes, hence two distinct robots at different nodes, contradicting `Gathered c`. -/
theorem ashn_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : ashn_good (ashn_occ c) = true) :
    ¬ Gathered c := by
  intro hg
  have hB := ashn_mk_eta (ashn_occ c)
  rw [hB] at hc
  obtain ⟨x, y, hxy, hx, hy⟩ := ashn_finite_ng _ _ _ _ _ hc
  rw [← hB] at hx hy
  simp only [ashn_occ, decide_eq_true_eq] at hx hy
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨i', rfl⟩ := hy
  exact hxy (hg i i')

/-- For a sequential scheduler with round-robin order, the cyclic schedule `rrSchedule k hk` (robot `t % k` in round `t`) is allowed, provided there is at least one robot, `0 < k`; the proof uses `hs` and `ho` to rewrite `axes` to those scheduler and order values. -/
theorem ashn_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) :
    axes.scheduler.allows axes.order (rrSchedule k hk) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, rrSchedule_fair k hk⟩, Equiv.refl _, fun t j htj => ?_⟩
  have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
  simp only [rrSchedule, hj, Equiv.refl_apply]

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: AllHoleNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_allHoleNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hH : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .bwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨n, hn3, st⟩ := w
  simp only at h5
  subst h5
  have e3 : (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) =
      ashn_ind (ashn_mk true false true true false) := by funext z; revert z; decide
  have e1 : (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) =
      ashn_ind (ashn_mk true true false true false) := by funext z; revert z; decide
  have e2 : (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) =
      ashn_ind (ashn_mk true false true false true) := by funext z; revert z; decide
  have eI1 : (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) =
      ashn_ind (ashn_mk true true true false true) := by funext z; revert z; decide
  have eI2 : (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) =
      ashn_ind (ashn_mk true true false true true) := by funext z; revert z; decide
  have eE1 : (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) =
      ashn_ind (ashn_mk true true true true false) := by funext z; revert z; decide
  have eE2 : (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) =
      ashn_ind (ashn_mk true false true true true) := by funext z; revert z; decide
  have h3' : alg.move 5 (ashn_ind (ashn_mk true false true true false)) = .stay := by
    rw [← e3]; exact h3
  have h1' : alg.move 5 (ashn_ind (ashn_mk true true false true false)) = .bwd := by
    rw [← e1]; exact h1
  have h2' : alg.move 5 (ashn_ind (ashn_mk true false true false true)) = .fwd := by
    rw [← e2]; exact h2
  have hI1' : alg.move 5 (ashn_ind (ashn_mk true true true false true)) = .bwd := by
    rw [← eI1]; exact hI1
  have hI2' : alg.move 5 (ashn_ind (ashn_mk true true false true true)) = .fwd := by
    rw [← eI2]; exact hI2
  have hH' : alg.move 5 (ashn_ind (ashn_mk true true true true false)) = .bwd ∨
      alg.move 5 (ashn_ind (ashn_mk true false true true true)) = .fwd := by
    rw [← eE1, ← eE2]; exact hH
  -- which end view goes into the hole
  obtain ⟨hb, hpb, hmb⟩ : ∃ h : Bool,
      (h = true → alg.move 5 (ashn_ind (ashn_mk true true true true false)) = .bwd) ∧
      (h = false → alg.move 5 (ashn_ind (ashn_mk true false true true true)) = .fwd) := by
    rcases hH' with hx | hx
    · exact ⟨true, fun _ => hx, fun h => absurd h (by decide)⟩
    · exact ⟨false, fun h => absurd h (by decide), fun _ => hx⟩
  obtain ⟨hall, ⟨i0, _, _, hi0, _⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) b1.isLt
  have hfix : ∀ (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots), ∃ o : Bool,
      ashn_good (ashn_occ c) = true →
        ashn_good (ashn_occ (Function.update c j (dest .none alg c o j))) = true := by
    intro c j
    by_cases hc : ashn_good (ashn_occ c) = true
    · obtain ⟨o, ho⟩ := ashn_step alg h3' h1' h2' hI1' hI2' hb hpb hmb c hc j
      exact ⟨o, fun _ => ho⟩
    · exact ⟨true, fun h => absurd h hc⟩
  choose f hf using hfix
  let r : ℕ → Fin alg.robots := fun t => ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let pos : ℕ → Fin alg.robots → ZMod 5 := fun t =>
    Nat.rec (motive := fun _ => Fin alg.robots → ZMod 5) (st alg.robots)
      (fun t c => Function.update c (r t) (dest .none alg c (f c (r t)) (r t))) t
  have hpos : ∀ t, pos (t + 1) =
      Function.update (pos t) (r t) (dest .none alg (pos t) (f (pos t) (r t)) (r t)) :=
    fun t => rfl
  have hstart : ashn_good (ashn_occ (st alg.robots)) = true := by
    have hocc : ashn_occ (st alg.robots) = ashn_mk true true false true false := by
      funext x
      have hx : ashn_mk true true false true false x = decide (x = 0 ∨ x = 1 ∨ x = 3) := by
        revert x; decide
      rw [hx]
      apply Bool.eq_iff_iff.2
      simp only [ashn_occ, decide_eq_true_eq]
      constructor
      · rintro ⟨j, rfl⟩; exact hall j
      · rintro (rfl | rfl | rfl)
        exacts [⟨i0, hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    rw [hocc]; decide
  have hinv : ∀ t, ashn_good (ashn_occ (pos t)) = true := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih => rw [hpos]; exact hf _ _ ih
  refine ⟨⟨pos, rrSchedule alg.robots hk, fun t j => f (pos t) j, rfl, ?_, ?_,
    ashn_allows axes hs ho _ hk⟩, ?_⟩
  · intro t j hj
    simp only [rrSchedule, Set.mem_singleton_iff] at hj
    rw [hm, hpos, hj]
    exact Function.update_self _ _ _
  · intro t j hj
    simp only [rrSchedule, Set.mem_singleton_iff] at hj
    rw [hpos]
    exact Function.update_of_ne hj _ _
  · exact not_gathers_of_forall (fun t => ashn_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
