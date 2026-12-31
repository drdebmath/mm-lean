module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoFwdS
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoFwdT
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoFwdAStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoFwdAMove
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdS
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdT
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmoBwdA

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and the inner nodes move towards their closest endpoints

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_endStayMiddleOut` → PROVED (this proof piece;
the row itself is booked by the parent assembly).
Proof piece for task #1374 under no multiplicity detection and round robin.

**Assembly (hub task 1397).**  Case split on the rule's answer `I'` on the inner view in the
other orientation (`hole at +2`) and, on the split three-node configuration `{0, 1, 3}`, on the
pair views `{0,1,3}`, `{0,2,4}` and the isolated view `{0,2,3}` (the case names of `FiveTower`):

| case | Lean | hub | status |
|---|---|---|---|
| `I'` stay | `fiveFour_esmoFreeze` (here) | 1397 | PROVED (stationary execution) |
| `I'` fwd, a pair view stays | `fiveFour_esmoFwdS` | 1471 | PROVED |
| `I'` fwd, pair toward | `fiveFour_esmoFwdT` | 1472 | PROVED |
| `I'` fwd, pair away, isolated stays | `fiveFour_esmoFwdAStay` | 1473 | PROVED |
| `I'` fwd, pair away, isolated moves | `fiveFour_esmoFwdAMove` | 1474 | PROVED |
| `I'` bwd, a pair view stays | `fiveFour_esmoBwdS` | 1475 | PROVED |
| `I'` bwd, pair toward | `fiveFour_esmoBwdT` | 1476 | PROVED |
| `I'` bwd, pair away | `fiveFour_esmoBwdA` | 1477 | PROVED |

A brute-force search (k = 5, 6, 7, all answers on the other views) found an order-free invariant
for every rule of 1471, 1473, 1475, 1477 and for all but 432, 486 and 324 rules of 1472, 1474,
1476 respectively; for those the round-robin order matters (an adversary exists at k = 5 over the
120 orders).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem esmo_view {k : ℕ} (c : Fin k → ZMod 5) (y p : ZMod 5) (o : Bool)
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

/-- From a robot on the 5-ring, the unique hole is behind it at distance one (an endpoint)
or ahead of it at distance two (an inner node, framed away from its nearer endpoint). -/
private theorem esmo_frame : ∀ d : ZMod 5, d ≠ 0 →
    ∃ o : Bool, (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = -1) ∨
      (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = 2) := by
  decide

/-- **Freeze**: when an inner robot framed away from its nearer endpoint stays, every robot
has a frame in which it stays, so the start is kept forever (any round-robin order). -/
theorem fiveFour_esmoFreeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (hend : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (hmid : alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hmoves : ∀ j, ∃ o,
      dest axes.multiplicity alg (s alg.robots) o j = s alg.robots j := by
    intro j
    let p := s alg.robots j
    obtain ⟨o, hframe⟩ := esmo_frame (p - y) (sub_ne_zero.mpr (hy j))
    refine ⟨o, ?_⟩
    have hshift (z : ZMod 5) : p + sign o * z = y ↔ p - y + sign o * z = 0 := by
      constructor <;> intro hz <;> linear_combination hz
    rw [dest, hm, esmo_view _ _ _ _ hy hcov]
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

/-- A round-robin adversary when endpoints stay and the inner nodes move towards their closest endpoints. -/
theorem fiveFour_endStayMiddleOut (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  have hpair : ∀ a b : Move, ¬ (a = .stay ∨ b = .stay) → ¬ (a = .fwd ∨ b = .bwd) →
      a = .bwd ∧ b = .fwd := by
    intro a b; cases a <;> cases b <;> simp
  cases h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) with
  | stay => exact fiveFour_esmoFreeze axes hm hs ho alg w h5 hk hng hc h0 h2
  | fwd =>
    by_cases hS : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay
    · exact fiveFour_esmoFwdS axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hS
    by_cases hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd
    · exact fiveFour_esmoFwdT axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hS hT
    obtain ⟨hA1, hA2⟩ := hpair _ _ hS hT
    by_cases hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay
    · exact fiveFour_esmoFwdAStay axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hA1 hA2 hV
    · exact fiveFour_esmoFwdAMove axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hA1 hA2 hV
  | bwd =>
    by_cases hS : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay
    · exact fiveFour_esmoBwdS axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hS
    by_cases hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
        alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd
    · exact fiveFour_esmoBwdT axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hS hT
    obtain ⟨hA1, hA2⟩ := hpair _ _ hS hT
    exact fiveFour_esmoBwdA axes hm hs ho alg w h5 hk hng hc h0 h1 h2 hA1 hA2

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
