module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiInnerTower
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiPairOut
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiPairStayIsoStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiPairStayIsoMoves
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiPairTowardIsoStay
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.FiveFourEsmiPairTowardIsoMoves

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and the two inner nodes move towards each other

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_endStayMiddleIn` | PROVED (CONDITIONAL: the move hypotheses `h0`, `h1` of this case) |

One case of the corollary (piece of hub task #1374), under no multiplicity detection and round
robin, for every team `k ≥ 5` and every multiplicity of the start.

The assembly splits off an inner tower, which allows an alternating triple in the activation
order. Without an inner tower, the split-three support is analysed by the responses of a robot
in the adjacent pair and of the isolated robot. The stationary case
`fiveFour_esmi_freeze` is proved here. The other cases depend on the imported proof pieces.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem fiveFour_esmi_view {k : ℕ} (c : Fin k → ZMod 5) (y p : ZMod 5) (o : Bool)
    (hy : ∀ j, c j ≠ y) (hcov : ∀ x, x ≠ y → ∃ j, c j = x) :
    view .none c p o = fun z => if p + sign o * z = y then 0 else 1 := by
  funext z
  simp only [view, cap]
  split_ifs with h
  · rw [h, show count c y = 0 by simp [count, hy]]
    simp
  · obtain ⟨j, hj⟩ := hcov _ h
    have hpos : 0 < count c (p + sign o * z) :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega

private theorem fiveFour_esmi_frame : ∀ d : ZMod 5, d ≠ 0 →
    ∃ o : Bool, (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = -1) ∨
      (∀ z : ZMod 5, d + sign o * z = 0 ↔ z = 2) := by
  decide

/-- If an inner robot also has a frame in which it stays, the whole start can stay forever. -/
private theorem fiveFour_esmi_freeze (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hmoves : ∀ j, ∃ o, dest axes.multiplicity alg (s alg.robots) o j = s alg.robots j := by
    intro j
    let p := s alg.robots j
    obtain ⟨o, hframe⟩ := fiveFour_esmi_frame (p - y) (sub_ne_zero.mpr (hy j))
    refine ⟨o, ?_⟩
    have hshift (z : ZMod 5) : p + sign o * z = y ↔ p - y + sign o * z = 0 := by
      constructor <;> intro hz <;> linear_combination hz
    rw [dest, hm, fiveFour_esmi_view _ _ _ _ hy hcov]
    change p + sign o * (alg.move 5 (fun z => if p + sign o * z = y then 0 else 1)).delta = p
    rcases hframe with hframe | hframe
    · simp only [hshift, hframe, h0, Move.delta, mul_zero, add_zero]
    · simp only [hshift, hframe, h2, Move.delta, mul_zero, add_zero]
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

/-- A round-robin adversary when endpoints stay and the two inner nodes move towards each other. -/
theorem fiveFour_endStayMiddleIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  by_cases hother : alg.move w.n (fun z => if z = 2 then 0 else 1) = .stay
  · exact fiveFour_esmi_freeze axes hm hs ho alg w h5 hk hng hc h0 hother
  obtain ⟨y, hy, hcov⟩ := hc
  by_cases htower : ∃ i j, i ≠ j ∧
      (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) ∧
      w.start alg.robots i = w.start alg.robots j
  · exact fiveFour_esmiInnerTower axes hm hs ho alg w h5 hk hng y hy hcov h0 h1 htower
  have hinner : ∀ i j, (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) →
      w.start alg.robots i = w.start alg.robots j → i = j := by
    intro i j hi hij
    by_contra hne
    exact htower ⟨i, j, hne, hi, hij⟩
  let P := alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0)
  let Q := alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0)
  let V := alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0)
  by_cases hout : P = .bwd ∨ Q = .fwd
  · exact fiveFour_esmiPairOut axes hm hs ho alg w h5 hk hng y hy hcov h0 h1 hout
  by_cases hstay : P = .stay ∨ Q = .stay
  · by_cases hiso : V = .stay
    · exact fiveFour_esmiPairStayIsoStay axes hm hs ho alg w h5 hk hng y hy hcov h0 h1 hstay hiso
    · exact fiveFour_esmiPairStayIsoMoves axes hm hs ho alg w h5 hk hng y hy hcov h0 h1
        hinner hother hstay hiso
  have htoward : P = .fwd ∨ Q = .bwd := by
    have h : ∀ m : Move, m ≠ .stay → m ≠ .bwd → m = .fwd := by
      intro m
      cases m <;> simp
    exact Or.inl (h P (fun hp => hstay (Or.inl hp)) (fun hp => hout (Or.inl hp)))
  by_cases hiso : V = .stay
  · exact fiveFour_esmiPairTowardIsoStay axes hm hs ho alg w h5 hk hng y hy hcov h0 h1
      hinner htoward hiso
  · exact fiveFour_esmiPairTowardIsoMoves axes hm hs ho alg w h5 hk hng y hy hcov h0 h1
      hinner hother htoward hstay hout hiso

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC
