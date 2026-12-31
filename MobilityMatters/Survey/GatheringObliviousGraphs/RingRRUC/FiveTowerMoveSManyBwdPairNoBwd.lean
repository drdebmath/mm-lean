module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyBwd, inner robots forced inward: P fwd, P' not bwd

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
Sub-case: `P = fwd`, `P' ≠ bwd`.
FINDING (hub 1433, exhaustive search on the abstraction "count per node in 0, 1, >= 2", every
robot activated in any order, adversary choosing only orientations): an order-independent invariant
exists for every rule of this case EXCEPT when `P = fwd`, `P' = bwd`, `E = fwd` and `E' = bwd` all
hold; for those rules a search over the round-robin orders (k = 5, 6, all starts) still finds an
adversary, which must then use the choice of the cyclic order.
WARNING: from-start sibling theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be chained
after a prefix (the order is fixed from round 0).  Pattern: `RingRRUC/FiveTowerMoveSManyStayBwd.lean`
(invariant over occupied-node shapes, orientation chosen per step, order by robot index).

Proof (hub 1528).  Mirror of hub 1527: the invariant is simply "not gathered".  A single activation
gathers only if the moving robot is the last one on its node and every other robot is on one
adjacent node.  In the frame with that partner node behind, the robot sees `P' = {0,-1}`, and
`P' ≠ bwd` keeps it off the partner (any frame works when the other robots occupy two nodes or a
node at distance two).  The start is not gathered (robots on `0` and `1`).  The orientation is
chosen per step, the order is the robot index.  The other hypotheses of the stub are not needed.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, sub-case `P = fwd`, `P' ≠ bwd` | `fiveTowerMoveS_manyBwd_pairNoBwd` | PROVED |
| one step keeps the team ungathered | `pnbStep` (private) | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem pnbNe (p r : ZMod 5) (o : Bool) (m : Move) (h : sign o * m.delta ≠ r) :
    p + sign o * m.delta ≠ p + r := fun e => h (add_left_cancel e)

/-- With `P' ≠ bwd`, every activated robot has a frame in which the configuration stays
ungathered: only the last robot of one of two adjacent occupied nodes could merge, and in the frame
with its partner behind it sees `P'`. -/
private theorem pnbStep {alg : RingProgram} {c : Fin alg.robots → ZMod 5}
    (hP' : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0) ≠ .bwd)
    (hc : ¬ Gathered c) (i : Fin alg.robots) :
    ∃ o, ¬ Gathered (Function.update c i (dest .none alg c o i)) := by
  classical
  by_cases hsplit : ∃ j k, j ≠ i ∧ k ≠ i ∧ c j ≠ c k
  · obtain ⟨j, k, hj, hk, hjk⟩ := hsplit
    refine ⟨true, fun hg => hjk ?_⟩
    have := hg j k
    simpa [Function.update_of_ne hj, Function.update_of_ne hk] using this
  push Not at hsplit
  have hex : ∃ j, j ≠ i ∧ c j ≠ c i := by
    simp only [Gathered, not_forall] at hc
    obtain ⟨a, b, hab⟩ := hc
    by_cases ha : a = i
    · subst ha
      exact ⟨b, fun h => hab (h ▸ rfl), fun h => hab h.symm⟩
    · by_cases hb : b = i
      · subst hb
        exact ⟨a, ha, hab⟩
      · exact absurd (hsplit a b ha hb) hab
  obtain ⟨j, hji, hjne⟩ := hex
  set r : ZMod 5 := c j - c i with hrdef
  have hq : c j = c i + r := by rw [hrdef]; abel
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hq
    exact hjne hq
  have hview : ∀ o : Bool, view .none c (c i) o =
      fun z => if sign o * z = 0 ∨ sign o * z = r then 1 else 0 := by
    intro o
    funext z
    simp only [view, cap]
    split_ifs with h
    · have hpos : 0 < count c (c i + sign o * z) := by
        rcases h with h | h
        · exact Finset.card_pos.mpr ⟨i, by simp [h]⟩
        · exact Finset.card_pos.mpr ⟨j, by simp [h, hq]⟩
      exact Nat.min_eq_right hpos
    · have hzero : count c (c i + sign o * z) = 0 := by
        simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
          true_implies]
        intro k hk
        by_cases hki : k = i
        · subst hki
          apply h
          left
          have := hk
          rw [eq_comm, add_eq_left] at this
          exact this
        · apply h
          right
          have hkq : c k = c i + r := (hsplit k j hki hji).trans hq
          exact (add_left_cancel (hk.symm.trans hkq))
      simp [hzero]
  suffices hd : ∃ o, dest .none alg c o i ≠ c j by
    obtain ⟨o, ho⟩ := hd
    refine ⟨o, fun hg => ho ?_⟩
    have := hg i j
    simpa [Function.update_of_ne hji] using this
  have hcases : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 :=
    (by decide : ∀ r : ZMod 5, r ≠ 0 → r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) r hr
  rcases hcases with h1 | h2 | h3 | h4
  · refine ⟨false, ?_⟩
    have hfun : (fun z : ZMod 5 => if sign false * z = 0 ∨ sign false * z = r then 1 else 0 :
        ZMod 5 → ℕ) = fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0 := by
      rw [h1]
      funext z
      revert z
      decide
    unfold dest
    rw [hview false, hfun, hq, h1]
    apply pnbNe
    revert hP'
    generalize alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0) = m
    cases m <;> decide
  · refine ⟨true, ?_⟩
    unfold dest
    rw [hq, h2]
    apply pnbNe
    generalize alg.move 5 (view .none c (c i) true) = m
    cases m <;> decide
  · refine ⟨true, ?_⟩
    unfold dest
    rw [hq, h3]
    apply pnbNe
    generalize alg.move 5 (view .none c (c i) true) = m
    cases m <;> decide
  · refine ⟨true, ?_⟩
    have hfun : (fun z : ZMod 5 => if sign true * z = 0 ∨ sign true * z = r then 1 else 0 :
        ZMod 5 → ℕ) = fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0 := by
      rw [h4]
      funext z
      revert z
      decide
    unfold dest
    rw [hview true, hfun, hq, h4]
    apply pnbNe
    revert hP'
    generalize alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0) = m
    cases m <;> decide

/-- **ManyBwd, inner robots forced inward, P fwd, P' not bwd** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyBwd_pairNoBwd (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hP' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) ≠ .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  let w : RingInstance := ⟨5, hnge, start⟩
  change alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 then 1 else 0) ≠ .bwd at hP'
  obtain ⟨-, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  have hstart : ¬ Gathered (start alg.robots) := by
    intro hg
    have h01 := (hi0.symm.trans (hg i0 i1)).trans hi1
    exact (by decide : (0 : ZMod 5) ≠ 1) h01
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i1.isLt
  let activeRobot (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let frame (c : Fin alg.robots → ZMod 5) (i : Fin alg.robots) : Bool :=
    if h : ∃ o, ¬ Gathered (Function.update c i (dest .none alg c o i))
    then h.choose else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (start alg.robots) fun t c =>
      Function.update c (activeRobot t) (dest .none alg c (frame c (activeRobot t)) (activeRobot t))
  have hinv : ∀ t, ¬ Gathered (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      have hex : ∃ o, ¬ Gathered (Function.update (pos t) (activeRobot t)
          (dest .none alg (pos t) o (activeRobot t))) := pnbStep hP' ih _
      change ¬ Gathered (Function.update (pos t) (activeRobot t)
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
  exact ⟨e, not_gathers_of_forall hinv⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
