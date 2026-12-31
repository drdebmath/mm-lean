module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Tqoutrstaysafe

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = fresh g, R = stay, W leaves along a fifth coordinate

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1607
(`path3_bad_endOut_high_cOut_tCentre_qOut_rStay`, `HypercubeUPath3EndOutHighCOutTAQOutRStay.lean`), split by the answer `W` of
the rule at the view of the robot at `flipR (flipR y a) b` (frame `1`) after the opening of #1492
(three single robots, RR order `y, x, z`: the centre to `flipR y f`, the leaf `x` to `y`, the
endpoint `z` to `flipR (flipR y a) b`, the robot at `flipR y f` along the fresh `g`) and the robot
at `y` staying (`hR`).  The configuration is `flipR (flipR y f) g`, `y`, `flipR (flipR y a) b`:
`y` is at distance 2 from both others, which are at distance 4.  Branch: the robot at `flipR (flipR y a) b` leaves along a coordinate `h ∉ {a, b, f, g}` (`hW`; vacuous for `d = 4`).

The adversary maintains an invariant from the three single robots on the path.
It uses the adjacent-pair, endpoint, centre and disjoint-coordinate views to avoid
unsafe collisions. For a two-node occupancy at distance two, the rule either stays
or the invariant prevents the singleton from arriving at that view. The specified
opening and the answers `hT`, `hR` and `hW` are unnecessary for this execution.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, R = stay, W leaves along a fifth coordinate | `path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_out` | PROVED (branch) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Knownchoices hiding knownChoices
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Safesuccessor (Word oneFlip twoFlips SafeOrder)
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Tqoutrstaysafe (safeRunFails)

set_option linter.unusedVariables false in
/-- At the view `W` the robot leaves along a fifth coordinate. -/
theorem path3_bad_endOut_high_cOut_tCentre_qOut_rStay_w_out (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = some g)
    (hR : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] y 1) = none)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g)
    (hW : u.move d (hview .none ![flipR (flipR y f) g, y, flipR (flipR y a) b] (flipR (flipR y a) b) 1) = some h) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  clear hd4 heb hT hga hgb hR hW hha hhb hhf hhg h
  let st : Fin 3 → Word d := ![y, flipR y a, flipR y b]
  have hc := Shared.Knownchoices.knownChoices u y a b e f g hab hea hfa hfb hgf hA hE hC hQ
  have hinit : SafeOrder (pairAnswer u y a b) (st 0) (st 1) (st 2) := by
    change SafeOrder (pairAnswer u y a b) y (flipR y a) (flipR y b)
    have hy : y ≠ flipR y a := (flipNe y a).symm
    have hz : flipR y a ≠ flipR y b := fun he => hab (flipIndex he)
    exact ⟨fun he => (hy he).elim, fun he => (hz he).elim,
      fun he => (hy he).elim, fun he => (hz he).elim⟩
  refine ⟨3, by decide, st, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩,
    safeRunFails hd hc st hinit⟩
  intro j
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQOutRStayWOut
