module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# Three consecutive occupied nodes: the case `Freeze` of the rule's answers

Piece of hub task 1370 (`RingRRUC.threeConsecutive_never`, [Navarra2025Oblivious] Theorem III.2 ii)
p.3-4).  Views named below (frame `z`, orientation `o`, node `p + sign o * z`): `S = {-1,0,1}`
(the centre robot), `E = {0,1,2}`, `E' = {0,-1,-2}` (an end robot facing the centre / away),
`T = {0,1}`, `T' = {0,-1}` (a robot on two adjacent occupied nodes).

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.2 ii), rule case Freeze | `threeConsecutive_freeze` | PROVED |

Proof (hub task 1385): the occupied nodes are exactly `x - 1, x, x + 1`, so the view of the centre
robot is `S` and the view of an end robot is `E` or `E'` according to its orientation, which the
adversary chooses.  The centre answers stay (`hS`) and the adversary gives every end robot the
orientation whose view answers stay (`hE`); then nobody ever moves, under the round-robin order
`0, 1, …, k − 1`, and `x − 1 ≠ x` keeps the robots apart for ever.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The capped count on a start occupying exactly `x − 1, x, x + 1`. -/
theorem freeze_cnt3 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) (y : ZMod n) :
    cap .none (count s y) = if (y = x - 1 ∨ y = x ∨ y = x + 1) then 1 else 0 := by
  show min (count s y) 1 = _
  split_ifs with h
  · have hex : ∃ j, s j = y := by
      rcases h with rfl | rfl | rfl
      exacts [hL, hM, hR]
    obtain ⟨j, hj⟩ := hex
    have : 0 < count s y :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    omega
  · have : count s y = 0 := by
      unfold count
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      have := hall j
      rw [hj] at this
      exact h this
    simp [this]

/-- The view with multiplicity `.none` of a robot at node `p` with orientation `o`, for a start `s` occupying exactly `x - 1`, `x`, `x + 1` (`hall`, each node occupied by some robot: `hL`, `hM`, `hR`): the function sending `z` to `1` if the node `p + sign o * z` is one of `x - 1`, `x`, `x + 1`, and to `0` otherwise. It follows pointwise from `freeze_cnt3`. -/
theorem freeze_view3 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) (p : ZMod n) (o : Bool) :
    view .none s p o = fun z => if (p + sign o * z = x - 1 ∨ p + sign o * z = x ∨
      p + sign o * z = x + 1) then 1 else 0 :=
  funext fun z => freeze_cnt3 s x hall hL hM hR _

/-- For a start `s` occupying exactly `x - 1`, `x`, `x + 1` (hypotheses `hall`, `hL`, `hM`, `hR`), the view with multiplicity `.none` of the centre robot at `x` with orientation `true` is `S = {-1, 0, 1}`: `fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0`. Deduced from `freeze_view3`. -/
theorem freeze_vS {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) :
    view .none s x true = fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0 := by
  rw [freeze_view3 s x hall hL hM hR]
  funext z
  refine if_congr ?_ rfl rfl
  rw [show (sign true : ZMod n) = 1 from rfl]
  constructor <;> rintro (h | h | h) <;>
    first
    | (left; linear_combination h)
    | (right; left; linear_combination h)
    | (right; right; linear_combination h)

/-- For a start `s` occupying exactly `x - 1`, `x`, `x + 1` (hypotheses `hall`, `hL`, `hM`, `hR`), the view with multiplicity `.none` of the end robot at `x - 1` with orientation `true` is `E = {0, 1, 2}`: `fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0`. Deduced from `freeze_view3`. -/
theorem freeze_vE1 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) :
    view .none s (x - 1) true = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  rw [freeze_view3 s x hall hL hM hR]
  funext z
  refine if_congr ?_ rfl rfl
  rw [show (sign true : ZMod n) = 1 from rfl]
  constructor <;> rintro (h | h | h) <;>
    first
    | (left; linear_combination h)
    | (right; left; linear_combination h)
    | (right; right; linear_combination h)

/-- For a start `s` occupying exactly `x - 1`, `x`, `x + 1` (hypotheses `hall`, `hL`, `hM`, `hR`), the view with multiplicity `.none` of the end robot at `x + 1` with orientation `false` is `E = {0, 1, 2}`: `fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0`. Deduced from `freeze_view3`, with `sign false = -1`. -/
theorem freeze_vE2 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) :
    view .none s (x + 1) false = fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0 := by
  rw [freeze_view3 s x hall hL hM hR]
  funext z
  refine if_congr ?_ rfl rfl
  rw [show (sign false : ZMod n) = -1 from rfl]
  constructor <;> rintro (h | h | h) <;>
    first
    | (left; linear_combination h)
    | (right; left; linear_combination h)
    | (right; right; linear_combination h)
    | (left; linear_combination -h)
    | (right; left; linear_combination -h)
    | (right; right; linear_combination -h)

/-- For a start `s` occupying exactly `x - 1`, `x`, `x + 1` (hypotheses `hall`, `hL`, `hM`, `hR`), the view with multiplicity `.none` of the end robot at `x - 1` with orientation `false` is `E' = {0, -1, -2}`: `fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0`. Deduced from `freeze_view3`, with `sign false = -1`. -/
theorem freeze_vF1 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) :
    view .none s (x - 1) false = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 := by
  rw [freeze_view3 s x hall hL hM hR]
  funext z
  refine if_congr ?_ rfl rfl
  rw [show (sign false : ZMod n) = -1 from rfl]
  constructor <;> rintro (h | h | h) <;>
    first
    | (left; linear_combination h)
    | (right; left; linear_combination h)
    | (right; right; linear_combination h)
    | (left; linear_combination -h)
    | (right; left; linear_combination -h)
    | (right; right; linear_combination -h)

/-- For a start `s` occupying exactly `x - 1`, `x`, `x + 1` (hypotheses `hall`, `hL`, `hM`, `hR`), the view with multiplicity `.none` of the end robot at `x + 1` with orientation `true` is `E' = {0, -1, -2}`: `fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0`. Deduced from `freeze_view3`. -/
theorem freeze_vF2 {n k : ℕ} (s : Fin k → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1) (hL : ∃ j, s j = x - 1)
    (hM : ∃ j, s j = x) (hR : ∃ j, s j = x + 1) :
    view .none s (x + 1) true = fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0 := by
  rw [freeze_view3 s x hall hL hM hR]
  funext z
  refine if_congr ?_ rfl rfl
  rw [show (sign true : ZMod n) = 1 from rfl]
  constructor <;> rintro (h | h | h) <;>
    first
    | (left; linear_combination h)
    | (right; left; linear_combination h)
    | (right; right; linear_combination h)

/-- Orientations under which every robot of the start answers stay. -/
theorem freeze_orient {n k : ℕ} (alg : RingProgram) (hk : alg.robots = k)
    (s : Fin alg.robots → ZMod n) (x : ZMod n)
    (hall : ∀ j, s j = x - 1 ∨ s j = x ∨ s j = x + 1)
    (hSx : alg.move n (view .none s x true) = .stay) (bL bR : Bool)
    (hLs : alg.move n (view .none s (x - 1) bL) = .stay)
    (hRs : alg.move n (view .none s (x + 1) bR) = .stay) :
    ∃ ob : Fin alg.robots → Bool, ∀ j, alg.move n (view .none s (s j) (ob j)) = .stay := by
  classical
  refine ⟨fun j => if s j = x - 1 then bL else if s j = x + 1 then bR else true, fun j => ?_⟩
  by_cases h1 : s j = x - 1
  · simp only [if_pos h1]
    rw [h1]
    exact hLs
  · by_cases h2 : s j = x + 1
    · simp only [if_neg h1, if_pos h2]
      rw [h2]
      exact hRs
    · simp only [if_neg h1, if_neg h2]
      have h3 : s j = x := by
        rcases hall j with h | h | h
        · exact absurd h h1
        · exact h
        · exact absurd h h2
      rw [h3]
      exact hSx

/-- **Three consecutive occupied nodes, case `Freeze`** ([Navarra2025Oblivious] Theorem III.2 ii)). -/
theorem threeConsecutive_freeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h4 : 4 ≤ w.n) (hc : Models.onThreeConsecutive (w.start alg.robots))
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hE : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨x, hall, hL, hM, hR⟩ := hc
  obtain ⟨j1, hj1⟩ := hL
  obtain ⟨j0, hj0⟩ := hM
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) j0.isLt
  have hSx : alg.move w.n (view .none (w.start alg.robots) x true) = .stay := by
    rw [freeze_vS _ x hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ hR]
    exact hS
  obtain ⟨ob, hob⟩ : ∃ ob : Fin alg.robots → Bool,
      ∀ j, alg.move w.n (view .none (w.start alg.robots) (w.start alg.robots j) (ob j)) = .stay := by
    rcases hE with hE | hE
    · refine freeze_orient alg rfl _ x hall hSx true false ?_ ?_
      · rw [freeze_vE1 _ x hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ hR]
        exact hE
      · rw [freeze_vE2 _ x hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ hR]
        exact hE
    · refine freeze_orient alg rfl _ x hall hSx false true ?_ ?_
      · rw [freeze_vF1 _ x hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ hR]
        exact hE
      · rw [freeze_vF2 _ x hall ⟨j1, hj1⟩ ⟨j0, hj0⟩ hR]
        exact hE
  refine ⟨{ pos := fun _ => w.start alg.robots
            active := rrSchedule alg.robots hk
            orient := fun _ j => ob j
            start := rfl
            step_active := fun t j _ => ?_
            step_idle := fun _ _ _ => rfl
            sched := ?_ }, ?_⟩
  · show w.start alg.robots j = dest axes.multiplicity alg (w.start alg.robots) (ob j) j
    rw [hm]
    show w.start alg.robots j = w.start alg.robots j + sign (ob j) *
      (alg.move w.n (view .none (w.start alg.robots) (w.start alg.robots j) (ob j))).delta
    rw [hob j]
    simp [Move.delta]
  · rw [hs, ho]
    exact ⟨⟨fun t => ⟨_, rfl⟩, rrSchedule_fair _ hk⟩,
      ⟨Equiv.refl _, fun t j htj => by
        simp only [rrSchedule, Equiv.refl_apply]
        congr 1
        exact Fin.ext htj⟩⟩
  · refine not_gathers_of_forall fun t hg => ?_
    have h10 : w.start alg.robots j1 = w.start alg.robots j0 := hg j1 j0
    rw [hj1, hj0] at h10
    have h1 : (1 : ZMod w.n) = 0 := by linear_combination -h10
    haveI : Fact (1 < w.n) := ⟨by omega⟩
    exact one_ne_zero h1

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
