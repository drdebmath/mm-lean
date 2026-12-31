module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, V3 moves, a pair robot may stay, ManyBwd, inner robots forced inward: core (P, P' merge, E, E' inward)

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
Sub-case (core): `P = fwd`, `P' = bwd`, `E = fwd`, `E' = bwd` (two adjacent robots always merge, an end of three consecutive nodes always moves inward). The adversary must use the choice of the cyclic order.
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

/-! Helpers (prefix `mbc`).  Strategy: the round-robin order sorts the robots by group
(`Tuple.sort`): robots on `0` (group A), on `1` (B), then the robots on `3` (C1, C2, and the
rest C3).  Every robot of a group follows the same trajectory, a table of its node after `n`
activations (`n = 0..4`, periodic of period 2 from `n = 3`): after a short prefix all robots
sit on two adjacent nodes and move to the other node at every activation, one robot always
being on the opposite side, so the configuration is never gathered.  Each step is checked by
`decide` on the occupied nodes (`mbcCrit`): the view of the activated robot is one whose move
the hypotheses fix (or `V3`, a pair view `V1`/`V2`, the full view), and the move reaches the
next table entry. -/

/-- The view of an occupied-node set, as an indicator. -/
def mbcInd (X : Finset (ZMod 5)) (z : ZMod 5) : ℕ := if z ∈ X then 1 else 0

/-- The occupied nodes seen from `p` with orientation `o`, as frame offsets. -/
def mbcRel (O : Finset (ZMod 5)) (p : ZMod 5) (o : Bool) : Finset (ZMod 5) :=
  Finset.univ.filter (fun z => p + sign o * z ∈ O)

/-- The successor of a table index `r`: `4` wraps to `3`, and every other `r` goes to `r + 1`. Thus the tail of a trajectory alternates between indices `3` and `4`. -/
def mbcNxt (r : ℕ) : ℕ := if r = 4 then 3 else r + 1

/-- Reduces an activation count `n` to a table index: `n` itself when `n ≤ 4`, and otherwise `3 + (n - 3) % 2`, so the reduced index stays in `0` to `4` and alternates between `3` and `4` once `n` passes `4`. -/
def mbcRed (n : ℕ) : ℕ := if n ≤ 4 then n else 3 + (n - 3) % 2

/-- Reducing the next activation count `n + 1` gives the `mbcNxt` successor of the reduction of `n`: `mbcRed (n + 1) = mbcNxt (mbcRed n)`. -/
private theorem mbcRed_succ (n : ℕ) : mbcRed (n + 1) = mbcNxt (mbcRed n) := by
  unfold mbcRed mbcNxt
  split_ifs <;> omega

/-- Every reduced activation count is a valid table index: `mbcRed n ≤ 4` for all `n`. -/
private theorem mbcRed_le (n : ℕ) : mbcRed n ≤ 4 := by
  unfold mbcRed
  split_ifs <;> omega

/-- A move the hypotheses fix takes the robot at `p` to `q`. -/
abbrev mbcCrit (amove : Bool) (O : Finset (ZMod 5)) (p q : ZMod 5) : Prop :=
  (∃ o : Bool, mbcRel O p o = {0, 1, 2, 3} ∧ p - sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 1, 2, 4} ∧ p + sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 1, 3, 4} ∧ p - sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 1} ∧ p + sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 4} ∧ p - sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 1, 2} ∧ p + sign o = q) ∨
  (∃ o : Bool, mbcRel O p o = {0, 4, 3} ∧ p - sign o = q) ∨
  (mbcRel O p true = {0, 2, 3} ∧ mbcRel O p false = {0, 2, 3} ∧ (q = p + 1 ∨ q = p - 1)) ∨
  (q = p ∧ ((mbcRel O p true = {0, 1, 3} ∧ mbcRel O p false = {0, 2, 4}) ∨
     (mbcRel O p true = {0, 2, 4} ∧ mbcRel O p false = {0, 1, 3}))) ∨
  (mbcRel O p true = Finset.univ ∧ mbcRel O p false = Finset.univ ∧
     ((amove = true ∧ (q = p + 1 ∨ q = p - 1)) ∨ (amove = false ∧ q = p)))

/-- The occupied nodes when the activated robot is of group `G`, at table index `r`, and
(`first`) no robot of its group has moved yet in this round. -/
abbrev mbcOcc {ng : ℕ} (T : Fin ng → ℕ → ZMod 5) (G : Fin ng) (r : ℕ) (first : Bool) :
    Finset (ZMod 5) :=
  Finset.univ.image (fun g : Fin ng => if g < G then T g (mbcNxt r) else T g r) ∪
    (if first then ∅ else {T G (mbcNxt r)})

/-- The orientation sign for `true` is `1` in `ZMod 5`: `sign true = 1`. -/
private theorem mbcSignT : (sign true : ZMod 5) = 1 := by simp [sign]

/-- The orientation sign for `false` is `-1` in `ZMod 5`: `sign false = -1`. -/
private theorem mbcSignF : (sign false : ZMod 5) = -1 := by simp [sign]

/-- Given the fixed moves `h3` (view `{0, 2, 3}` is not `.stay`), `hS` (view `{0, 1, 3}` or view `{0, 2, 4}` is `.stay`), `hF1` (view `{0, 1, 2, 3}` is `.bwd`), `hF2` (view `{0, 1, 2, 4}` is `.fwd`), `hF2'` (view `{0, 1, 3, 4}` is `.bwd`), `hP` (view `{0, 1}` is `.fwd`), `hP'` (view `{0, 4}` is `.bwd`), `hE` (view `{0, 1, 2}` is `.fwd`), `hE'` (view `{0, 4, 3}` is `.bwd`), and `hA` (the full view `Finset.univ` is not `.stay` when `amove = true`, and is `.stay` when `amove = false`), any step certified by `h : mbcCrit amove O p q` is realised by some orientation `o`: `p + sign o * (alg.move 5 (mbcInd (mbcRel O p o))).delta = q`. -/
private theorem mbcMove {alg : RingProgram} {amove : Bool}
    (h3 : alg.move 5 (mbcInd {0, 2, 3}) ≠ .stay)
    (hS : alg.move 5 (mbcInd {0, 1, 3}) = .stay ∨ alg.move 5 (mbcInd {0, 2, 4}) = .stay)
    (hF1 : alg.move 5 (mbcInd {0, 1, 2, 3}) = .bwd)
    (hF2 : alg.move 5 (mbcInd {0, 1, 2, 4}) = .fwd)
    (hF2' : alg.move 5 (mbcInd {0, 1, 3, 4}) = .bwd)
    (hP : alg.move 5 (mbcInd {0, 1}) = .fwd)
    (hP' : alg.move 5 (mbcInd {0, 4}) = .bwd)
    (hE : alg.move 5 (mbcInd {0, 1, 2}) = .fwd)
    (hE' : alg.move 5 (mbcInd {0, 4, 3}) = .bwd)
    (hA : (amove = true ∧ alg.move 5 (mbcInd Finset.univ) ≠ .stay) ∨
      (amove = false ∧ alg.move 5 (mbcInd Finset.univ) = .stay))
    (O : Finset (ZMod 5)) (p q : ZMod 5) (h : mbcCrit amove O p q) :
    ∃ o : Bool, p + sign o * (alg.move 5 (mbcInd (mbcRel O p o))).delta = q := by
  rcases h with ⟨o, hr, hq⟩ | ⟨o, hr, hq⟩ | ⟨o, hr, hq⟩ | ⟨o, hr, hq⟩ | ⟨o, hr, hq⟩ |
      ⟨o, hr, hq⟩ | ⟨o, hr, hq⟩ | ⟨ht, hf, hq⟩ | ⟨hq, ⟨ht, hf⟩ | ⟨ht, hf⟩⟩ | ⟨ht, hf, hq⟩
  · exact ⟨o, by rw [hr, hF1, ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hF2, ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hF2', ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hP, ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hP', ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hE, ← hq]; simp only [Move.delta]; ring⟩
  · exact ⟨o, by rw [hr, hE', ← hq]; simp only [Move.delta]; ring⟩
  · cases hm : alg.move 5 (mbcInd {0, 2, 3}) with
    | stay => exact absurd hm h3
    | fwd =>
      rcases hq with rfl | rfl
      · exact ⟨true, by rw [ht, hm, mbcSignT]; simp only [Move.delta]; ring⟩
      · exact ⟨false, by rw [hf, hm, mbcSignF]; simp only [Move.delta]; ring⟩
    | bwd =>
      rcases hq with rfl | rfl
      · exact ⟨false, by rw [hf, hm, mbcSignF]; simp only [Move.delta]; ring⟩
      · exact ⟨true, by rw [ht, hm, mbcSignT]; simp only [Move.delta]; ring⟩
  · subst hq
    rcases hS with hs | hs
    · exact ⟨true, by rw [ht, hs]; simp [Move.delta]⟩
    · exact ⟨false, by rw [hf, hs]; simp [Move.delta]⟩
  · subst hq
    rcases hS with hs | hs
    · exact ⟨false, by rw [hf, hs]; simp [Move.delta]⟩
    · exact ⟨true, by rw [ht, hs]; simp [Move.delta]⟩
  · rcases hq with ⟨rfl, hq⟩ | ⟨rfl, rfl⟩
    · have h3' : alg.move 5 (mbcInd Finset.univ) ≠ .stay := by
        rcases hA with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h (by decide)
      cases hm : alg.move 5 (mbcInd Finset.univ) with
      | stay => exact absurd hm h3'
      | fwd =>
        rcases hq with rfl | rfl
        · exact ⟨true, by rw [ht, hm, mbcSignT]; simp only [Move.delta]; ring⟩
        · exact ⟨false, by rw [hf, hm, mbcSignF]; simp only [Move.delta]; ring⟩
      | bwd =>
        rcases hq with rfl | rfl
        · exact ⟨false, by rw [hf, hm, mbcSignF]; simp only [Move.delta]; ring⟩
        · exact ⟨true, by rw [ht, hm, mbcSignT]; simp only [Move.delta]; ring⟩
    · have hs : alg.move 5 (mbcInd Finset.univ) = .stay := by
        rcases hA with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h (by decide)
        · exact h
      exact ⟨true, by rw [ht, hs]; simp [Move.delta]⟩

/-- The capped view of a configuration whose occupied nodes are `O`. -/
private theorem mbcView {k : ℕ} (c : Fin k → ZMod 5) (O : Finset (ZMod 5))
    (hO : ∀ x, (∃ j, c j = x) ↔ x ∈ O) (p : ZMod 5) (o : Bool) :
    view .none c p o = mbcInd (mbcRel O p o) := by
  classical
  funext z
  simp only [view, cap, mbcInd, mbcRel, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · obtain ⟨j, hj⟩ := (hO _).2 h
    have hpos : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    exact Nat.min_eq_right hpos
  · have hzero : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact h ((hO _).1 ⟨j, hj⟩)
    simp [hzero]

/-- The number of activations of the robot of rank `ρ` before round `t`. -/
def mbcAct (k ρ t : ℕ) : ℕ := t / k + if ρ < t % k then 1 else 0

/-- With `hk : 0 < k` and `hρ : ρ < k`, passing from round `t` to `t + 1` increases `mbcAct k ρ` by `1` exactly when the rank `ρ` is the robot activated at round `t`, i.e. when `ρ = t % k`; otherwise `mbcAct k ρ` is unchanged. -/
private theorem mbcAct_succ {k : ℕ} (hk : 0 < k) {ρ : ℕ} (hρ : ρ < k) (t : ℕ) :
    mbcAct k ρ (t + 1) = mbcAct k ρ t + if ρ = t % k then 1 else 0 := by
  unfold mbcAct
  have h1 := Nat.div_add_mod t k
  have h2 := Nat.mod_lt t hk
  by_cases hm : t % k + 1 < k
  · have e : (t + 1) / k = t / k ∧ (t + 1) % k = t % k + 1 := by
      rw [Nat.div_mod_unique hk]
      exact ⟨by linarith, hm⟩
    rw [e.1, e.2]
    generalize t / k = q at *
    generalize t % k = m at *
    split_ifs <;> omega
  · have e : (t + 1) / k = t / k + 1 ∧ (t + 1) % k = 0 := by
      rw [Nat.div_mod_unique hk]
      have : t % k + 1 = k := by omega
      refine ⟨?_, hk⟩
      rw [mul_add, mul_one]
      linarith
    rw [e.1, e.2]
    generalize t / k = q at *
    generalize t % k = m at *
    split_ifs <;> omega

/-- **The run of a trajectory table.**  The order sorts the robots by group; a robot of group
`g` is on `T g n` after `n` activations (indices reduced by `mbcRed`). -/
private theorem mbcRun (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (hge : 3 ≤ 5) (start : (k : ℕ) → Fin k → ZMod 5) (amove : Bool)
    (hmv : ∀ (O : Finset (ZMod 5)) (p q : ZMod 5), mbcCrit amove O p q →
      ∃ o : Bool, p + sign o * (alg.move 5 (mbcInd (mbcRel O p o))).delta = q)
    (hk : 0 < alg.robots)
    {ng : ℕ} (g0 : Fin alg.robots → Fin ng) (T : Fin ng → ℕ → ZMod 5) (single : Fin ng → Bool)
    (hsurj : ∀ G, ∃ j, g0 j = G)
    (hsingle : ∀ G, single G = true → ∀ i j, g0 i = G → g0 j = G → i = j)
    (hstart : ∀ j, T (g0 j) 0 = start alg.robots j)
    (hcheck : ∀ (G : Fin ng) (r : Fin 5) (first : Bool), (single G = true → first = true) →
      mbcCrit amove (mbcOcc T G r first) (T G r) (T G (mbcNxt r)) ∧
      2 ≤ (mbcOcc T G r first).card) :
    ∃ e : Execution axes ⟨5, hge, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let π : Equiv.Perm (Fin alg.robots) := Tuple.sort g0
  have hmono : Monotone (g0 ∘ π) := Tuple.monotone_sort g0
  let rk : Fin alg.robots → ℕ := fun j => (π.symm j).val
  let P : ℕ → Fin alg.robots → ZMod 5 :=
    fun t j => T (g0 j) (mbcRed (mbcAct alg.robots (rk j) t))
  let act : ℕ → Fin alg.robots := fun t => π ⟨t % alg.robots, Nat.mod_lt t hk⟩
  have hrkact : ∀ t, rk (act t) = t % alg.robots := by
    intro t
    simp [rk, act]
  have hlt : ∀ t j, g0 j < g0 (act t) → rk j < t % alg.robots := by
    intro t j hj
    by_contra h
    have hle : (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) ≤ π.symm j := by
      change t % alg.robots ≤ (π.symm j).val
      have h' : ¬ (π.symm j).val < t % alg.robots := h
      omega
    have := hmono hle
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    exact absurd hj (not_lt.mpr this)
  have hgt : ∀ t j, g0 (act t) < g0 j → t % alg.robots < rk j := by
    intro t j hj
    by_contra h
    have hle : π.symm j ≤ (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) := by
      change (π.symm j).val ≤ t % alg.robots
      have h' : ¬ t % alg.robots < (π.symm j).val := h
      omega
    have := hmono hle
    simp only [Function.comp, Equiv.apply_symm_apply] at this
    exact absurd hj (not_lt.mpr this)
  have hPt : ∀ t j, P t j = T (g0 j)
      (mbcRed (t / alg.robots + if rk j < t % alg.robots then 1 else 0)) := fun _ _ => rfl
  -- the occupied nodes
  have hocc : ∀ t x, (∃ j, P t j = x) ↔ x ∈ mbcOcc T (g0 (act t)) (mbcRed (t / alg.robots))
      (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots)) := by
    intro t x
    have hR1 : mbcRed (t / alg.robots + 1) = mbcNxt (mbcRed (t / alg.robots)) := mbcRed_succ _
    simp only [mbcOcc, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      rw [hPt]
      by_cases hj : rk j < t % alg.robots
      · rw [ite_eq_left hj, hR1]
        rcases lt_or_eq_of_le (show g0 j ≤ g0 (act t) from
            not_lt.mp fun h => absurd (hgt t j h) (by omega)) with hg | hg
        · exact Or.inl ⟨g0 j, by rw [ite_eq_left hg]⟩
        · right
          have hnf : (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots)) = false := by
            simp only [decide_eq_false_iff_not, not_not]
            exact ⟨j, hg, hj⟩
          rw [hnf, hg]
          simp
      · rw [ite_eq_right hj, add_zero]
        have hg : ¬ g0 j < g0 (act t) := fun h => hj (hlt t j h)
        exact Or.inl ⟨g0 j, by rw [ite_eq_right hg]⟩
    · rintro (⟨g, hx⟩ | hx)
      · obtain ⟨j, rfl⟩ := hsurj g
        by_cases hg : g0 j < g0 (act t)
        · refine ⟨j, ?_⟩
          rw [← hx, ite_eq_left hg, hPt, ite_eq_left (hlt t j hg), hR1]
        · rw [ite_eq_right hg] at hx
          rcases lt_or_eq_of_le (not_lt.mp hg) with hg' | hg'
          · refine ⟨j, ?_⟩
            rw [← hx, hPt, ite_eq_right (by have := hgt t j hg'; omega), add_zero]
          · refine ⟨act t, ?_⟩
            rw [← hx, hPt, hrkact, ite_eq_right (lt_irrefl _), add_zero, hg']
      · by_cases hf : ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots
        · obtain ⟨j, hj1, hj2⟩ := hf
          have hd : (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots)) = false := by
            simp only [decide_eq_false_iff_not, not_not]
            exact ⟨j, hj1, hj2⟩
          rw [hd] at hx
          simp only [Bool.false_eq_true, ite_false, Finset.mem_singleton] at hx
          refine ⟨j, ?_⟩
          rw [hx, hPt, ite_eq_left hj2, hR1, hj1]
        · have hd : (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots)) = true := by
            simpa using hf
          rw [hd] at hx
          simp at hx
  -- the check at round `t`
  have hchk : ∀ t, mbcCrit amove
      (mbcOcc T (g0 (act t)) (mbcRed (t / alg.robots))
        (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots)))
      (T (g0 (act t)) (mbcRed (t / alg.robots)))
      (T (g0 (act t)) (mbcNxt (mbcRed (t / alg.robots)))) ∧
      2 ≤ (mbcOcc T (g0 (act t)) (mbcRed (t / alg.robots))
        (decide (¬ ∃ j, g0 j = g0 (act t) ∧ rk j < t % alg.robots))).card := by
    intro t
    have hr : mbcRed (t / alg.robots) < 5 := by have := mbcRed_le (t / alg.robots); omega
    refine hcheck (g0 (act t)) ⟨_, hr⟩ _ ?_
    intro hsg
    simp only [decide_eq_true_eq]
    rintro ⟨j, hj1, hj2⟩
    have := hsingle _ hsg j (act t) hj1 rfl
    rw [this, hrkact] at hj2
    exact lt_irrefl _ hj2
  -- one step
  have hstep : ∀ t, ∃ o, P (t + 1) =
      Function.update (P t) (act t) (dest .none alg (P t) o (act t)) := by
    intro t
    obtain ⟨o, ho⟩ := hmv _ _ _ (hchk t).1
    refine ⟨o, ?_⟩
    funext j
    by_cases hj : j = act t
    · subst hj
      rw [Function.update_self]
      unfold dest
      rw [mbcView (P t) _ (hocc t)]
      have hpa : P t (act t) = T (g0 (act t)) (mbcRed (t / alg.robots)) := by
        rw [hPt, hrkact, ite_eq_right (lt_irrefl _), add_zero]
      rw [hpa, ho]
      change T (g0 (act t)) (mbcRed (mbcAct alg.robots (rk (act t)) (t + 1))) = _
      have hr : ((π.symm (act t)) : ℕ) = t % alg.robots := hrkact t
      rw [mbcAct_succ hk (π.symm (act t)).isLt, hr, ite_eq_left rfl]
      unfold mbcAct
      rw [ite_eq_right (lt_irrefl _), add_zero, mbcRed_succ]
    · rw [Function.update_of_ne hj]
      change T (g0 j) (mbcRed (mbcAct alg.robots (rk j) (t + 1))) =
        T (g0 j) (mbcRed (mbcAct alg.robots (rk j) t))
      rw [mbcAct_succ hk (π.symm j).isLt]
      have hne : rk j ≠ t % alg.robots := by
        intro h
        apply hj
        have : π.symm j = ⟨t % alg.robots, Nat.mod_lt t hk⟩ := Fin.ext h
        simp only [act, ← this, Equiv.apply_symm_apply]
      rw [ite_eq_right hne, add_zero]
  have hng : ∀ t, ¬ Gathered (P t) := by
    intro t hg
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (hchk t).2
    obtain ⟨i, hi⟩ := (hocc t x).2 hx
    obtain ⟨j, hj⟩ := (hocc t y).2 hy
    exact hxy (hi.symm.trans ((hg i j).trans hj))
  let frame (t : ℕ) : Bool :=
    if h : ∃ o, P (t + 1) = Function.update (P t) (act t) (dest .none alg (P t) o (act t))
    then h.choose else true
  have hframe : ∀ t, P (t + 1) =
      Function.update (P t) (act t) (dest .none alg (P t) (frame t) (act t)) := by
    intro t
    simp only [frame, dite_eq_left (hstep t)]
    exact (hstep t).choose_spec
  let e : Execution axes ⟨5, hge, start⟩ alg := {
    pos := P
    active := fun t => {act t}
    orient := fun t _ => frame t
    start := by
      funext j
      change T (g0 j) (mbcRed (0 / alg.robots + if rk j < 0 % alg.robots then 1 else 0)) = _
      simp only [Nat.zero_div, Nat.zero_mod, Nat.not_lt_zero, ite_false, add_zero]
      exact hstart j
    step_active := by
      intro t i hi
      obtain rfl := Set.mem_singleton_iff.mp hi
      rw [hm, hframe t, Function.update_self]
    step_idle := by
      intro t i hi
      rw [hframe t, Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h))]
    sched := by
      rw [hs, ho]
      refine ⟨⟨fun t => ⟨act t, rfl⟩, ?_⟩, π, fun t j hj => ?_⟩
      · intro a t
        refine ⟨alg.robots * t + rk a, ?_, ?_⟩
        · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk
          omega
        · have hmod : (alg.robots * t + rk a) % alg.robots = rk a := by
            rw [Nat.mul_add_mod]
            exact Nat.mod_eq_of_lt (π.symm a).isLt
          have : act (alg.robots * t + rk a) = a := by
            have h' : (⟨(alg.robots * t + rk a) % alg.robots, Nat.mod_lt _ hk⟩ : Fin alg.robots)
                = π.symm a := Fin.ext hmod
            simp only [act, h', Equiv.apply_symm_apply]
          change a ∈ ({act (alg.robots * t + rk a)} : Set (Fin alg.robots))
          rw [this]
          exact Set.mem_singleton a
      · change ({act t} : Set (Fin alg.robots)) = {π j}
        rw [show act t = π j from congrArg π (Fin.ext hj)]
  }
  exact ⟨e, not_gathers_of_forall hng⟩

/-- Trajectories, `c ≥ 3` robots on `3`, the full view moves. Groups A, B, C1, C2, C3. -/
def mbcTabM (g : Fin 5) (r : ℕ) : ZMod 5 :=
  (![![0, 0, 1, 2, 1], ![1, 1, 1, 2, 1], ![3, 2, 2, 2, 1], ![3, 4, 0, 1, 2], ![3, 4, 3, 2, 1]] :
    Fin 5 → Fin 5 → ZMod 5) g ⟨min r 4, by omega⟩

/-- Trajectories, `c ≥ 3` robots on `3`, the full view stays. -/
def mbcTabS (g : Fin 5) (r : ℕ) : ZMod 5 :=
  (![![0, 0, 0, 0, 0], ![1, 1, 1, 1, 1], ![3, 2, 2, 2, 2], ![3, 4, 4, 4, 4], ![3, 3, 3, 3, 3]] :
    Fin 5 → Fin 5 → ZMod 5) g ⟨min r 4, by omega⟩

/-- Trajectories, exactly two robots on `3`. Groups A, B, C1, C2. -/
def mbcTab2 (g : Fin 4) (r : ℕ) : ZMod 5 :=
  (![![0, 0, 1, 2, 3], ![1, 1, 1, 2, 3], ![3, 2, 2, 3, 2], ![3, 4, 3, 2, 3]] :
    Fin 4 → Fin 5 → ZMod 5) g ⟨min r 4, by omega⟩

/-- Marks the singleton groups among the five groups: `mbcSingle5 g` is `true` exactly when `g.val = 2` or `g.val = 3`. In `mbcRun`, groups marked by this test are those for which `hsingle` asserts that at most one robot belongs to the group. -/
def mbcSingle5 (g : Fin 5) : Bool := g.val == 2 || g.val == 3

/-- Marks the singleton groups among the four groups: `mbcSingle4 g` is `true` exactly when `g.val = 2` or `g.val = 3`. In `mbcRun`, groups marked by this test are those for which `hsingle` asserts that at most one robot belongs to the group. -/
def mbcSingle4 (g : Fin 4) : Bool := g.val == 2 || g.val == 3

/-- For the trajectory table `mbcTabM` (full view moves, `amove = true`), for every group `G : Fin 5`, table index `r : Fin 5` and `first`, if `mbcSingle5 G = true` then `first = true`: the step from `mbcTabM G r` to `mbcTabM G (mbcNxt r)` in the occupied set `mbcOcc mbcTabM G r first` is certified by `mbcCrit true`, and that occupied set has cardinality at least `2`, so the configuration is not gathered. -/
private theorem mbcChkM : ∀ (G : Fin 5) (r : Fin 5) (first : Bool),
    (mbcSingle5 G = true → first = true) →
    mbcCrit true (mbcOcc mbcTabM G r first) (mbcTabM G r) (mbcTabM G (mbcNxt r)) ∧
      2 ≤ (mbcOcc mbcTabM G r first).card := by
  decide +kernel

/-- For the trajectory table `mbcTabS` (full view stays, `amove = false`), for every group `G : Fin 5`, table index `r : Fin 5` and `first`, if `mbcSingle5 G = true` then `first = true`: the step from `mbcTabS G r` to `mbcTabS G (mbcNxt r)` in the occupied set `mbcOcc mbcTabS G r first` is certified by `mbcCrit false`, and that occupied set has cardinality at least `2`, so the configuration is not gathered. -/
private theorem mbcChkS : ∀ (G : Fin 5) (r : Fin 5) (first : Bool),
    (mbcSingle5 G = true → first = true) →
    mbcCrit false (mbcOcc mbcTabS G r first) (mbcTabS G r) (mbcTabS G (mbcNxt r)) ∧
      2 ≤ (mbcOcc mbcTabS G r first).card := by
  decide +kernel

private theorem mbcChk2 (amove : Bool) : ∀ (G : Fin 4) (r : Fin 5) (first : Bool),
    (mbcSingle4 G = true → first = true) →
    mbcCrit amove (mbcOcc mbcTab2 G r first) (mbcTab2 G r) (mbcTab2 G (mbcNxt r)) ∧
      2 ≤ (mbcOcc mbcTab2 G r first).card := by
  cases amove <;> decide +kernel

private theorem mbcVS1 : ∀ z : ZMod 5,
    (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) = mbcInd {0, 1, 3} z := by decide

private theorem mbcVS2 : ∀ z : ZMod 5,
    (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) = mbcInd {0, 2, 4} z := by decide

private theorem mbcVF1 : ∀ z : ZMod 5,
    (if z = -1 then 0 else 1 : ℕ) = mbcInd {0, 1, 2, 3} z := by decide

private theorem mbcVF2 : ∀ z : ZMod 5,
    (if z = -2 then 0 else 1 : ℕ) = mbcInd {0, 1, 2, 4} z := by decide

private theorem mbcVF2' : ∀ z : ZMod 5,
    (if z = 2 then 0 else 1 : ℕ) = mbcInd {0, 1, 3, 4} z := by decide

private theorem mbcVP : ∀ z : ZMod 5,
    (if z = 0 ∨ z = 1 then 1 else 0 : ℕ) = mbcInd {0, 1} z := by decide

private theorem mbcVP' : ∀ z : ZMod 5,
    (if z = 0 ∨ z = -1 then 1 else 0 : ℕ) = mbcInd {0, 4} z := by decide

private theorem mbcVE : ∀ z : ZMod 5,
    (if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 : ℕ) = mbcInd {0, 1, 2} z := by decide

private theorem mbcVE' : ∀ z : ZMod 5,
    (if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 : ℕ) = mbcInd {0, 4, 3} z := by decide

/-- **ManyBwd, inner robots forced inward, core (P, P' merge, E, E' inward)** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_manyBwd_core (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnge, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hn hc2
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨i1, hi1⟩, -⟩ := hn
  obtain ⟨i3, j3, hij, hi3, hj3⟩ := hc2
  change start alg.robots i3 = 3 at hi3
  change start alg.robots j3 = 3 at hj3
  change start alg.robots i0 = 0 at hi0
  change start alg.robots i1 = 1 at hi1
  have cv : ∀ (V : ZMod 5 → ℕ) (X : Finset (ZMod 5)) (m : Move), (∀ z, V z = mbcInd X z) →
      alg.move 5 V = m → alg.move 5 (mbcInd X) = m := by
    intro V X m hV h
    rw [← h]
    exact congrArg _ (funext fun z => (hV z).symm)
  have h3' : alg.move 5 (mbcInd {0, 2, 3}) ≠ .stay := by
    intro h
    apply h3
    have e : (fun z : ZMod 5 => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = mbcInd {0, 2, 3} := by
      funext z; revert z; decide
    change alg.move 5 _ = _
    rw [e]
    exact h
  have hS' : alg.move 5 (mbcInd {0, 1, 3}) = .stay ∨ alg.move 5 (mbcInd {0, 2, 4}) = .stay := by
    rcases hS with h | h
    · exact Or.inl (cv _ _ _ mbcVS1 h)
    · exact Or.inr (cv _ _ _ mbcVS2 h)
  have hF1' := cv _ ({0, 1, 2, 3} : Finset (ZMod 5)) _ mbcVF1 hF1
  have hF2a := cv _ ({0, 1, 2, 4} : Finset (ZMod 5)) _ mbcVF2 hF2
  have hF2b := cv _ ({0, 1, 3, 4} : Finset (ZMod 5)) _ mbcVF2' hF2'
  have hPa := cv _ ({0, 1} : Finset (ZMod 5)) _ mbcVP hP
  have hPb := cv _ ({0, 4} : Finset (ZMod 5)) _ mbcVP' hP'
  have hEa := cv _ ({0, 1, 2} : Finset (ZMod 5)) _ mbcVE hE
  have hEb := cv _ ({0, 4, 3} : Finset (ZMod 5)) _ mbcVE' hE'
  have hk : 0 < alg.robots := Nat.zero_lt_of_lt i0.isLt
  have n30 : (3 : ZMod 5) ≠ 0 := by decide
  have n31 : (3 : ZMod 5) ≠ 1 := by decide
  have n10 : (1 : ZMod 5) ≠ 0 := by decide
  by_cases hc3 : ∃ l, start alg.robots l = 3 ∧ l ≠ i3 ∧ l ≠ j3
  · obtain ⟨l3, hl3, hli, hlj⟩ := hc3
    let g0 : Fin alg.robots → Fin 5 := fun j =>
      if start alg.robots j = 0 then 0 else if start alg.robots j = 1 then 1
      else if j = i3 then 2 else if j = j3 then 3 else 4
    have hsurj : ∀ G, ∃ j, g0 j = G := by
      intro G
      fin_cases G
      · exact ⟨i0, by simp [g0, hi0]⟩
      · exact ⟨i1, by simp [g0, hi1, n10]⟩
      · exact ⟨i3, by simp [g0, hi3, n30, n31]⟩
      · exact ⟨j3, by simp [g0, hj3, n30, n31, Ne.symm hij]⟩
      · exact ⟨l3, by simp [g0, hl3, n30, n31, hli, hlj]⟩
    have hsingle : ∀ G, mbcSingle5 G = true → ∀ i j, g0 i = G → g0 j = G → i = j := by
      have h2 : ∀ i, g0 i = 2 → i = i3 := by
        intro i hi
        simp only [g0] at hi
        split_ifs at hi <;> first | assumption | exact absurd hi (by decide)
      have h3 : ∀ i, g0 i = 3 → i = j3 := by
        intro i hi
        simp only [g0] at hi
        split_ifs at hi <;> first | assumption | exact absurd hi (by decide)
      intro G hG i j hi hj
      fin_cases G <;> simp [mbcSingle5] at hG
      · exact (h2 i hi).trans (h2 j hj).symm
      · exact (h3 i hi).trans (h3 j hj).symm
    have hst : ∀ (T : Fin 5 → ℕ → ZMod 5), T 0 0 = 0 → T 1 0 = 1 → T 2 0 = 3 → T 3 0 = 3 →
        T 4 0 = 3 → ∀ j, T (g0 j) 0 = start alg.robots j := by
      intro T t0 t1 t2 t3 t4 j
      simp only [g0]
      rcases hall j with h | h | h
      · rw [ite_eq_left h, t0, h]
      · rw [ite_eq_right (by rw [h]; exact n10), ite_eq_left h, t1, h]
      · rw [ite_eq_right (by rw [h]; exact n30), ite_eq_right (by rw [h]; exact n31), h]
        split_ifs
        · exact t2
        · exact t3
        · exact t4
    by_cases hA : alg.move 5 (mbcInd Finset.univ) = .stay
    · exact mbcRun axes hm hs ho alg hnge start false
        (mbcMove h3' hS' hF1' hF2a hF2b hPa hPb hEa hEb (Or.inr ⟨rfl, hA⟩))
        hk g0 mbcTabS mbcSingle5 hsurj hsingle
        (hst mbcTabS rfl rfl rfl rfl rfl) mbcChkS
    · exact mbcRun axes hm hs ho alg hnge start true
        (mbcMove h3' hS' hF1' hF2a hF2b hPa hPb hEa hEb (Or.inl ⟨rfl, hA⟩))
        hk g0 mbcTabM mbcSingle5 hsurj hsingle
        (hst mbcTabM rfl rfl rfl rfl rfl) mbcChkM
  · let g0 : Fin alg.robots → Fin 4 := fun j =>
      if start alg.robots j = 0 then 0 else if start alg.robots j = 1 then 1
      else if j = i3 then 2 else 3
    have hsurj : ∀ G, ∃ j, g0 j = G := by
      intro G
      fin_cases G
      · exact ⟨i0, by simp [g0, hi0]⟩
      · exact ⟨i1, by simp [g0, hi1, n10]⟩
      · exact ⟨i3, by simp [g0, hi3, n30, n31]⟩
      · exact ⟨j3, by simp [g0, hj3, n30, n31, Ne.symm hij]⟩
    have hsingle : ∀ G, mbcSingle4 G = true → ∀ i j, g0 i = G → g0 j = G → i = j := by
      have h2 : ∀ i, g0 i = 2 → i = i3 := by
        intro i hi
        simp only [g0] at hi
        split_ifs at hi <;> first | assumption | exact absurd hi (by decide)
      have h3 : ∀ i, g0 i = 3 → i = j3 := by
        intro i hi
        simp only [g0] at hi
        split_ifs at hi with ha hb hc
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · exact absurd hi (by decide)
        · have h3i : start alg.robots i = 3 := by
            rcases hall i with h | h | h
            · exact absurd h ha
            · exact absurd h hb
            · exact h
          by_contra hne
          exact hc3 ⟨i, h3i, hc, hne⟩
      intro G hG i j hi hj
      fin_cases G <;> simp [mbcSingle4] at hG
      · exact (h2 i hi).trans (h2 j hj).symm
      · exact (h3 i hi).trans (h3 j hj).symm
    have hst : ∀ j, mbcTab2 (g0 j) 0 = start alg.robots j := by
      intro j
      simp only [g0]
      rcases hall j with h | h | h
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right (by rw [h]; exact n10), ite_eq_left h, h]; rfl
      · rw [ite_eq_right (by rw [h]; exact n30), ite_eq_right (by rw [h]; exact n31), h]
        split_ifs <;> rfl
    by_cases hA : alg.move 5 (mbcInd Finset.univ) = .stay
    · exact mbcRun axes hm hs ho alg hnge start false
        (mbcMove h3' hS' hF1' hF2a hF2b hPa hPb hEa hEb (Or.inr ⟨rfl, hA⟩))
        hk g0 mbcTab2 mbcSingle4 hsurj hsingle hst (mbcChk2 false)
    · exact mbcRun axes hm hs ho alg hnge start true
        (mbcMove h3' hS' hF1' hF2a hF2b hPa hPb hEa hEb (Or.inl ⟨rfl, hA⟩))
        hk g0 mbcTab2 mbcSingle4 hsurj hsingle hst (mbcChk2 true)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
