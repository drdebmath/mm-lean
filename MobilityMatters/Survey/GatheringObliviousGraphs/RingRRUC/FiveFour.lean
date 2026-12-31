module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndInThreeIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndInThreeStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndInThreeOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndStayMiddleIn
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEndStayMiddleOut

@[expose] public section

/-!
# The 5-ring, four occupied nodes, k >= 5

Hub task 268 (row `obligation_lb_Navarra2025Oblivious_ring_rr_0`, per start on
`Models.unsolvableStart_ring_rr`).  [Navarra2025Oblivious] Corollary III.1 (p.5-6); first disjunct of `Models.fiveRingException`.  Stated for every axes with no multiplicity detection and a
sequential round-robin scheduler, so that it serves `ring-rr` and `ring-rr-distinct` alike: for the given
program and start, the adversary has an execution (a round-robin order and orientations) that never gathers.
-/

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_never` → PROVED,
by cases on the rule's answers at the views of the 5-ring with one hole:

| case (endpoint view, then the second view) | Lean name | status |
|---|---|---|
| endpoint stays, interior stays | `fiveFour_freeze` (this file) | PROVED |
| endpoint stays, interior moves inward | `fiveFour_endStayMiddleIn` | PROVED |
| endpoint stays, interior moves outward | `fiveFour_endStayMiddleOut` | PROVED |
| endpoint moves inward, three-node endpoint stays | `fiveFour_endInThreeStay` | PROVED |
| endpoint moves inward, three-node endpoint moves inward | `fiveFour_endInThreeIn` | PROVED |
| endpoint moves inward, three-node endpoint moves outward | `fiveFour_endInThreeOut` | PROVED |
| endpoint moves into the hole | `fiveFour_endOut` | PROVED |

The case where both kinds of robot can stay is proved by a stationary execution; the
other cases are the imported files, each under the rule hypotheses of its case.

The endpoint and interior views place the hole behind the active robot, at distance
one and two respectively. In the inward endpoint branch the three-node endpoint
view points toward the centre.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem fiveFour_view {k : ℕ} (c : Fin k → ZMod 5) (y p : ZMod 5) (o : Bool)
    (hy : ∀ j, c j ≠ y) (hcov : ∀ x, x ≠ y → ∃ j, c j = x) :
    view .none c p o = fun z => if p + sign o * z = y then 0 else 1 := by
  funext z
  simp only [view, cap]
  split_ifs with h
  · rw [h, show count c y = 0 by
      simp [count, hy]]
    simp
  · obtain ⟨j, hj⟩ := hcov _ h
    have hpos : 0 < count c (p + sign o * z) :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega

/-- From a robot on the 5-ring, the unique hole can be behind it in a frame, at distance one or two. -/
private theorem fiveFour_frame : ∀ d : ZMod 5, d ≠ 0 →
    ∃ o : Bool, (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = -1) ∨
      (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = -2) := by
  decide

private theorem fiveFour_freeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (hend : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (hmid : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hmoves : ∀ j, ∃ o,
      dest axes.multiplicity alg (s alg.robots) o j = s alg.robots j := by
    intro j
    let p := s alg.robots j
    obtain ⟨o, hframe⟩ := fiveFour_frame (p - y) (sub_ne_zero.mpr (hy j))
    refine ⟨o, ?_⟩
    have hshift (z : ZMod 5) : p + sign o * z = y ↔ p - y + sign o * z = 0 := by
      constructor <;> intro hz <;> linear_combination hz
    rw [dest, hm, fiveFour_view _ _ _ _ hy hcov]
    change p + sign o * (alg.move 5 (fun z => if p + sign o * z = y then 0 else 1)).delta = p
    rcases hframe with hframe | hframe
    · simp only [hshift, hframe, hend, Move.delta, mul_zero, add_zero]
    · simp only [hshift, hframe, hmid, Move.delta, mul_zero, add_zero]
  choose o hmove using hmoves
  have hk0 : 0 < alg.robots := by omega
  let σ := rrSchedule alg.robots hk0
  refine ⟨⟨fun _ => s alg.robots, σ, fun _ j => o j, rfl,
    fun _ j _ => (hmove j).symm, fun _ _ _ => rfl, ?_⟩, ?_⟩
  · rw [hs, ho]
    refine ⟨⟨fun _ => ⟨_, rfl⟩, rrSchedule_fair _ _⟩, Equiv.refl _, ?_⟩
    intro t j htj
    have he : (⟨t % alg.robots, Nat.mod_lt t hk0⟩ : Fin alg.robots) = j := Fin.ext htj
    simp [σ, rrSchedule, he]
  · exact not_gathers_of_forall (fun _ => hng)

/-- **The 5-ring, four occupied nodes, k >= 5** ([Navarra2025Oblivious] Corollary III.1 (p.5-6); first disjunct of `Models.fiveRingException`). -/
theorem fiveFour_never (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  cases hend : alg.move w.n (fun z => if z = -1 then 0 else 1) with
  | stay =>
    cases hmid : alg.move w.n (fun z => if z = -2 then 0 else 1) with
    | stay => exact fiveFour_freeze axes hm hs ho alg w h5 hk hng hc hend hmid
    | fwd => exact fiveFour_endStayMiddleIn axes hm hs ho alg w h5 hk hng hc hend hmid
    | bwd => exact fiveFour_endStayMiddleOut axes hm hs ho alg w h5 hk hng hc hend hmid
  | fwd =>
    cases hthree : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) with
    | stay => exact fiveFour_endInThreeStay axes hm hs ho alg w h5 hk hng hc hend hthree
    | fwd => exact fiveFour_endInThreeIn axes hm hs ho alg w h5 hk hng hc hend hthree
    | bwd => exact fiveFour_endInThreeOut axes hm hs ho alg w h5 hk hng hc hend hthree
  | bwd => exact fiveFour_endOut axes hm hs ho alg w h5 hk hng hc hend

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
