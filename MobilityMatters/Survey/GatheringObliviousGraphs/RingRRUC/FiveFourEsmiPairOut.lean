module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmiPairOut` → PROVED (pair-away branch).
The fixed cyclic order puts the endpoint robots first. They stay while the
inner robots exchange sites on each pass through the order. When an inner site
empties between turns, the active robot uses the pair-away move to refill it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Place the robots satisfying `P` in the first slots of a fixed cyclic order. -/
private theorem pairOut_order {k : ℕ} (P : Fin k → Prop) :
    ∃ π : Equiv.Perm (Fin k), ∀ i j, P i → ¬ P j → (π.symm i).val < (π.symm j).val := by
  classical
  let ep := Fintype.equivFin {i // P i}
  let en := Fintype.equivFin {i // ¬ P i}
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  rw [Fintype.card_sum, Fintype.card_fin] at hc
  let e := (Equiv.sumCompl P).symm.trans
    ((ep.sumCongr en).trans (finSumFinEquiv.trans (finCongr hc)))
  refine ⟨e.symm, ?_⟩
  intro i j hi hj
  change (e i).val < (e j).val
  have hpi : (Equiv.sumCompl P).symm i = Sum.inl ⟨i, hi⟩ := by
    simp [Equiv.sumCompl, hi]
  have hnj : (Equiv.sumCompl P).symm j = Sum.inr ⟨j, hj⟩ := by
    simp [Equiv.sumCompl, hj]
  simp only [e, Equiv.trans_apply, hpi, hnj]
  change (finSumFinEquiv (n := Fintype.card {i // ¬ P i}) (Sum.inl (ep ⟨i, hi⟩))).val <
    (finSumFinEquiv (m := Fintype.card {i // P i}) (Sum.inr (en ⟨j, hj⟩))).val
  rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  change (ep ⟨i, hi⟩).val < Fintype.card {i // P i} + (en ⟨j, hj⟩).val
  exact lt_of_lt_of_le (ep ⟨i, hi⟩).isLt (Nat.le_add_right _ _)

/-- The number of completed activations of slot `i` just before round `t`. -/
def pairOut_visits (k t i : ℕ) : ℕ :=
  t / k + if i < t % k then 1 else 0

/-- Successor step for `pairOut_visits`. Assuming `1 < k` and `i < k`, passing from round `t` to `t + 1` increments the count of completed activations of slot `i` by exactly 1 when `i` is the slot activated at `t`, i.e. when `i = t % k`, and leaves it unchanged otherwise. Recall `pairOut_visits k t i = t / k + if i < t % k then 1 else 0`. -/
private theorem pairOut_visits_succ {k i : ℕ} (hk : 1 < k) (hi : i < k) (t : ℕ) :
    pairOut_visits k (t + 1) i =
      pairOut_visits k t i + if i = t % k then 1 else 0 := by
  have ht := Nat.mod_lt t (by omega : 0 < k)
  have hd : 1 / k = 0 := Nat.div_eq_of_lt hk
  have hm : 1 % k = 1 := Nat.mod_eq_of_lt hk
  unfold pairOut_visits
  rw [Nat.add_div (by omega : 0 < k), Nat.add_mod t 1 k, hd, hm]
  by_cases h : t % k + 1 < k
  · rw [Nat.mod_eq_of_lt h, ite_eq_right (by omega : ¬ k ≤ t % k + 1)]
    split_ifs <;> omega
  · have he : t % k + 1 = k := by omega
    rw [he, Nat.mod_self, ite_eq_left (Nat.le_refl k), ite_eq_right (by omega : ¬ i < 0)]
    split_ifs <;> omega

/-- With no multiplicity detection, `cap .none (count c x)` is `1` exactly when some robot `i` is at `x` (the proposition `∃ i, c i = x`), and `0` otherwise: the occupancy count `count c x` is capped at 1. The decidability instance is needed to evaluate the occupancy test. -/
private theorem pairOut_cap {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5)
    [Decidable (∃ i, c i = x)] :
    cap .none (count c x) = if ∃ i, c i = x then 1 else 0 := by
  have hpos : 0 < count c x ↔ ∃ i, c i = x := by
    simp [count, Finset.card_pos, Finset.Nonempty]
  split_ifs with h
  · exact Nat.min_eq_right (hpos.mpr h)
  · have hz : count c x = 0 := Nat.eq_zero_of_not_pos (mt hpos.mp h)
    simp [cap, hz]

/-- Destination of robot `j` in the `y`-translated configuration `fun i => y + q i`, under orientation `o`, when robot `j` is at relative offset `p` from `y` (`hp : q j = p`). The view presented to the program is `u`, where `hrule` says `alg.move 5 u = m`, `hpattern` says `u z = 1` exactly when some robot is at relative offset `p + sign o * z`, and `hbin` says every value of `u` is `0` or `1`. The destination is therefore `y + (p + sign o * m.delta)`: the robot's current node `y + p` moved by `m.delta` in the direction fixed by `o`. -/
private theorem pairOut_destination {alg : RingProgram} (q : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (y p : ZMod 5) (o : Bool) (hp : q j = p)
    (u : ZMod 5 → ℕ) (m : Move) (hrule : alg.move 5 u = m)
    (hpattern : ∀ z, (∃ i, q i = p + sign o * z) ↔ u z = 1)
    (hbin : ∀ z, u z = 0 ∨ u z = 1) :
    dest .none alg (fun i => y + q i) o j = y + (p + sign o * m.delta) := by
  have hv : view .none (fun i => y + q i) (y + q j) o = u := by
    funext z
    simp only [view, hp, add_assoc, pairOut_cap, add_right_inj, hpattern]
    rcases hbin z with h | h <;> simp [h]
  rw [dest, hv, hrule, hp, add_assoc]

/-- Some orientation makes the move legal for robot `j` in the `y`-translated configuration `fun i => y + q i`, given the prescribed responses `h0`, `h1` and `hout` of `alg.move 5` to the three named views. Every robot is at a nonzero relative offset (`hq`), the endpoint offsets `1` and `4` are occupied (`he1`, `he4`), and if the active robot is at an endpoint then both inner offsets `2` and `3` are occupied (`hfull`). The conclusion supplies an orientation `o` with `dest .none alg (fun i => y + q i) o j = y + (if q j = 1 ∨ q j = 4 then q j else -q j)`: an endpoint robot stays at its offset, while an inner robot flips its offset (`2 ↔ 3`, since `-2 = 3` and `-3 = 2` in `ZMod 5`). -/
private theorem pairOut_legal (alg : RingProgram) (q : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (y : ZMod 5)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (hout : (alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd))
    (hq : ∀ i, q i = 1 ∨ q i = 2 ∨ q i = 3 ∨ q i = 4)
    (he1 : ∃ i, q i = 1) (he4 : ∃ i, q i = 4)
    (hfull : q j = 1 ∨ q j = 4 → (∃ i, q i = 2) ∧ (∃ i, q i = 3)) :
    ∃ o, dest .none alg (fun i => y + q i) o j =
      y + (if q j = 1 ∨ q j = 4 then q j else -q j) := by
  have hsupp (x : ZMod 5) : (∃ i, q i = x) ↔
      x = 1 ∨ x = 4 ∨ (x = 2 ∧ (∃ i, q i = 2)) ∨ (x = 3 ∧ (∃ i, q i = 3)) := by
    constructor
    · rintro ⟨i, rfl⟩
      rcases hq i with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl ⟨h, i, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, i, h⟩))
      · exact Or.inr (Or.inl h)
    · rintro (rfl | rfl | ⟨rfl, h⟩ | ⟨rfl, h⟩)
      · exact he1
      · exact he4
      · exact h
      · exact h
  -- With both inner sites occupied, use the orientation pointing away from the hole.
  by_cases hf : (∃ i, q i = 2) ∧ (∃ i, q i = 3)
  · have hS (x : ZMod 5) : (∃ i, q i = x) ↔ x = 1 ∨ x = 4 ∨ x = 2 ∨ x = 3 := by
      rw [hsupp]
      simp only [hf.1, hf.2, and_true]
    rcases hq j with hp | hp | hp | hp
    · refine ⟨true, (pairOut_destination q j y 1 true hp _ _ h0 ?_ (by intro z; split <;> simp)).trans ?_⟩
      · intro z; rw [hS]; revert z; decide
      · rw [hp]; congr 1
    · refine ⟨true, (pairOut_destination q j y 2 true hp _ _ h1 ?_ (by intro z; split <;> simp)).trans ?_⟩
      · intro z; rw [hS]; revert z; decide
      · rw [hp]; congr 1
    · refine ⟨false, (pairOut_destination q j y 3 false hp _ _ h1 ?_ (by intro z; split <;> simp)).trans ?_⟩
      · intro z; rw [hS]; revert z; decide
      · rw [hp]; congr 1
    · refine ⟨false, (pairOut_destination q j y 4 false hp _ _ h0 ?_ (by intro z; split <;> simp)).trans ?_⟩
      · intro z; rw [hS]; revert z; decide
      · rw [hp]; congr 1
  · -- Only the occupied inner site can act. Its robot can move into the missing site.
    have hj : q j = 2 ∨ q j = 3 := by
      rcases hq j with h | h | h | h
      · exact (hf (hfull (Or.inl h))).elim
      · exact Or.inl h
      · exact Or.inr h
      · exact (hf (hfull (Or.inr h))).elim
    rcases hj with hp | hp
    · have h2 : ∃ i, q i = 2 := ⟨j, hp⟩
      have h3 : ¬ ∃ i, q i = 3 := fun h => hf ⟨h2, h⟩
      have hS (x : ZMod 5) : (∃ i, q i = x) ↔ x = 1 ∨ x = 4 ∨ x = 2 := by
        rw [hsupp]
        simp only [h2, h3, and_true, and_false, or_false]
      rcases hout with hm | hm
      · refine ⟨false, (pairOut_destination q j y 2 false hp _ _ hm ?_ (by intro z; split <;> simp)).trans ?_⟩
        · intro z; rw [hS]; revert z; decide
        · rw [hp]; congr 1
      · refine ⟨true, (pairOut_destination q j y 2 true hp _ _ hm ?_ (by intro z; split <;> simp)).trans ?_⟩
        · intro z; rw [hS]; revert z; decide
        · rw [hp]; congr 1
    · have h3 : ∃ i, q i = 3 := ⟨j, hp⟩
      have h2 : ¬ ∃ i, q i = 2 := fun h => hf ⟨h, h3⟩
      have hS (x : ZMod 5) : (∃ i, q i = x) ↔ x = 1 ∨ x = 4 ∨ x = 3 := by
        rw [hsupp]
        simp only [h2, h3, and_true, and_false, false_or]
      rcases hout with hm | hm
      · refine ⟨true, (pairOut_destination q j y 3 true hp _ _ hm ?_ (by intro z; split <;> simp)).trans ?_⟩
        · intro z; rw [hS]; revert z; decide
        · rw [hp]; congr 1
      · refine ⟨false, (pairOut_destination q j y 3 false hp _ _ hm ?_ (by intro z; split <;> simp)).trans ?_⟩
        · intro z; rw [hS]; revert z; decide
        · rw [hp]; congr 1

/-- The pair-away branch of Corollary III.1 for the 5-ring with one hole, under no multiplicity detection (`hm`), sequential scheduling (`hs`) and round-robin order (`ho`). The instance `w` has five nodes (`h5`), the program has at least five robots (`hk`), and the start is not gathered (`hng`). The node `y` is empty at the start (`hy`) and every other node is occupied (`hcov`); `h0`, `h1` and `hout` prescribe `alg.move w.n` on the three named views. The conclusion builds an execution `e` of `axes`, `w` and `alg` that never gathers: robots are tracked by their offsets from `y`, the endpoint robots (offsets `1` and `4`) stay, and inner robots (offsets `2` and `3`) flip to the other inner offset on each activation, refilling an emptied inner site through the pair-away move. -/
theorem fiveFour_esmiPairOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hout : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  let a (j : Fin alg.robots) : ZMod 5 := start _ j - y
  have ha (j) : y + a j = start _ j := by
    dsimp [a]
    ring
  have hinit (x : ZMod 5) (hx : x ≠ 0) : ∃ j, a j = x := by
    have hxy : y + x ≠ y := by
      intro he
      apply hx
      exact add_left_cancel (show y + x = y + 0 by simpa using he)
    obtain ⟨j, hj⟩ := hcov (y + x) hxy
    exact ⟨j, add_left_cancel ((ha j).trans hj)⟩
  have hnodes : ∀ z : ZMod 5, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
  have hnode (j) : a j = 1 ∨ a j = 2 ∨ a j = 3 ∨ a j = 4 := by
    rcases hnodes (a j) with hz | h
    · exact (hy j (by change start _ j = y; rw [← ha j, hz, add_zero])).elim
    · exact h
  let P (j : Fin alg.robots) := a j = 1 ∨ a j = 4
  obtain ⟨π, horder⟩ := pairOut_order P
  have hkpos : 0 < alg.robots := by omega
  let slot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩
  let current (t : ℕ) := π (slot t)
  let visits (t : ℕ) (j : Fin alg.robots) :=
    pairOut_visits alg.robots t (π.symm j).val
  have hstep (t j) : visits (t + 1) j = visits t j + if j = current t then 1 else 0 := by
    change pairOut_visits _ _ _ = pairOut_visits _ _ _ + _
    rw [pairOut_visits_succ (by omega : 1 < alg.robots) (π.symm j).isLt]
    have he : (π.symm j).val = t % alg.robots ↔ j = current t := by
      constructor
      · intro h
        exact π.symm.injective (show π.symm j = π.symm (current t) by
          simpa [current] using (Fin.ext h : π.symm j = slot t))
      · rintro rfl
        simp [current, slot]
    simp only [he]
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 :=
    if P j then a j else if visits t j % 2 = 0 then a j else -a j
  have hfixed (t j) (hp : P j) : q t j = a j := by simp [q, hp]
  have haInner (j) (hp : ¬ P j) : a j = 2 ∨ a j = 3 := by
    rcases hnode j with h | h | h | h
    · exact (hp (Or.inl h)).elim
    · exact Or.inl h
    · exact Or.inr h
    · exact (hp (Or.inr h)).elim
  have hneg : (-(2 : ZMod 5) = 3) ∧ (-(3 : ZMod 5) = 2) := by decide
  have hinner (t j) (hp : ¬ P j) : q t j = 2 ∨ q t j = 3 := by
    by_cases hpar : visits t j % 2 = 0 <;>
      rcases haInner j hp with h | h <;> simp [q, hp, hpar, h, hneg.1, hneg.2]
  have hclass (t j) : (q t j = 1 ∨ q t j = 4) ↔ P j := by
    by_cases he : P j
    · rw [hfixed t j he]
    · have hd : ∀ x : ZMod 5, (x = 2 ∨ x = 3) → ¬ (x = 1 ∨ x = 4) := by decide
      simp [he, hd _ (hinner t j he)]
  obtain ⟨j1, hj1⟩ := hinit 1 (by decide)
  obtain ⟨j4, hj4⟩ := hinit 4 (by decide)
  obtain ⟨j2, hj2⟩ := hinit 2 (by decide)
  obtain ⟨j3, hj3⟩ := hinit 3 (by decide)
  have hj2' : ¬ P j2 := by change ¬ (a j2 = 1 ∨ a j2 = 4); rw [hj2]; decide
  have hj3' : ¬ P j3 := by change ¬ (a j3 = 1 ∨ a j3 = 4); rw [hj3]; decide
  have hend1 (t) : q t j1 = 1 := (hfixed t j1 (Or.inl hj1)).trans hj1
  have hend4 (t) : q t j4 = 4 := (hfixed t j4 (Or.inr hj4)).trans hj4
  have hfull (t) (he : P (current t)) :
      (∃ i, q t i = 2) ∧ (∃ i, q t i = 3) := by
    -- No inner robot has acted in the current pass through the order.
    have hbefore (i) (hi : ¬ P i) : visits t i = t / alg.robots := by
      have hlt := horder (current t) i he hi
      have hh : t % alg.robots < (π.symm i).val := by simpa [current, slot] using hlt
      simp [visits, pairOut_visits, Nat.not_lt.mpr hh.le]
    by_cases ht : (t / alg.robots) % 2 = 0
    · exact ⟨⟨j2, by simp [q, hj2', hbefore j2 hj2', ht, hj2]⟩,
        ⟨j3, by simp [q, hj3', hbefore j3 hj3', ht, hj3]⟩⟩
    · exact ⟨⟨j3, by simp [q, hj3', hbefore j3 hj3', ht, hj3, hneg.2]⟩,
        ⟨j2, by simp [q, hj2', hbefore j2 hj2', ht, hj2, hneg.1]⟩⟩
  have hflip (t) (hp : ¬ P (current t)) : q (t + 1) (current t) = -q t (current t) := by
    have hv : visits (t + 1) (current t) = visits t (current t) + 1 := by simp [hstep]
    simp only [q, ite_eq_right hp, hv]
    split_ifs <;> first | (exfalso; omega) | simp
  have hlegal (t) : ∃ o, y + q (t + 1) (current t) =
      dest .none alg (fun i => y + q t i) o (current t) := by
    have hq (i) : q t i = 1 ∨ q t i = 2 ∨ q t i = 3 ∨ q t i = 4 := by
      by_cases he : P i
      · rw [hfixed t i he]
        exact hnode i
      · rcases hinner t i he with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
    obtain ⟨o, hdest⟩ := pairOut_legal alg (q t) (current t) y h0 h1 hout hq
      ⟨j1, hend1 t⟩ ⟨j4, hend4 t⟩ (fun h => hfull t ((hclass _ _).mp h))
    refine ⟨o, ?_⟩
    rw [hdest]
    by_cases he : P (current t)
    · rw [ite_eq_left ((hclass _ _).mpr he), hfixed (t + 1) _ he, hfixed t _ he]
    · rw [ite_eq_right (mt (hclass _ _).mp he), hflip t he]
  choose o horient using hlegal
  let e : Execution axes ⟨5, hn, start⟩ alg :=
    { pos := fun t j => y + q t j
      active := fun t => {current t}
      orient := fun t _ => o t
      start := by
        funext j
        change y + q 0 j = start _ j
        simpa [q, visits, pairOut_visits] using ha j
      step_active := by
        intro t j hj
        change j = current t at hj
        subst j
        simpa only [hm] using horient t
      step_idle := by
        intro t j hj
        change ¬ j = current t at hj
        have hv : visits (t + 1) j = visits t j := by simp [hstep, hj]
        change y + q (t + 1) j = y + q t j
        simp only [q, hv]
      sched := by
        rw [hs, ho]
        change ((∀ t, ∃ j, ({current t} : Set (Fin alg.robots)) = {j}) ∧
          (∀ j t, ∃ t' ≥ t, j ∈ ({current t'} : Set (Fin alg.robots)))) ∧ _
        refine ⟨⟨fun t => ⟨current t, rfl⟩, ?_⟩, π, ?_⟩
        · intro j t
          let s := (π.symm j).val
          have hmul : t ≤ t * alg.robots := by
            simpa only [Nat.mul_one] using Nat.mul_le_mul_left t hkpos
          refine ⟨t * alg.robots + s, by omega, ?_⟩
          change j = current (t * alg.robots + s)
          have hslot : slot (t * alg.robots + s) = π.symm j := by
            apply Fin.ext
            change (t * alg.robots + s) % alg.robots = s
            simp [Nat.add_mod, Nat.mod_eq_of_lt (π.symm j).isLt, s]
          simp [current, hslot]
        · intro t j hj
          have hs' : slot t = j := Fin.ext hj
          simp [current, hs'] }
  refine ⟨e, ?_⟩
  rintro ⟨T, x, hx⟩
  have h14 : (1 : ZMod 5) = 4 := add_left_cancel (calc
    y + 1 = e.pos T j1 := by change y + 1 = y + q T j1; rw [hend1]
    _ = x := hx T le_rfl j1
    _ = e.pos T j4 := (hx T le_rfl j4).symm
    _ = y + 4 := by change y + q T j4 = y + 4; rw [hend4])
  exact (by decide : (1 : ZMod 5) ≠ 4) h14

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
