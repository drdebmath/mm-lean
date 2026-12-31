module

public import MobilityMatters.Survey.ExplorationLuminous.PaperRing

@[expose] public section

/-!
# Algorithm 2 on the ring of three nodes

`algorithm2Ring_solves` (`PaperRing.lean`) covers the rings of `n ≥ 4` nodes.  This file adds
the ring of `n = 3` nodes, which the paper [Ooshita2022Ring, Theorem 9] dismisses with "we can
easily verify".

On the ring `ZMod 3` the designated start `GWW` occupies every node, so exploration is done at
time `0`.  In round `0` (FSYNC, every robot active) the robot `G` sees `W (G) W` and is not
enabled; each `W` sees `G (W) W` in one of its two orientations (rule `GWW :: W, ←`), and both
move onto the node of `G`.  After round `0` the three robots form the tower `{G, W, W}` on one
node, with empty neighbours; no guard of Algorithm 2 matches (its guards have a single robot on
the robot's own node), so no robot is ever enabled again.  The scheduler's choices for `← ∨ →`
play no role (no robot executes `GWG`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Ring3

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Survey.ExplorationLuminous.PaperRing
open Colour

/-- The tower `{G, W, W}` on node `0` of the ring of three nodes. -/
def ctow : Config (ZMod 3) Colour 3 := ![(0, G), (0, W), (0, W)]

lemma round0 (s : Fin 3 → ℤ) :
    stepS algorithm2 (c2init (0 : ZMod 3)) (fun _ => true) s = ctow := by
  have hv0 : view (c2init (0 : ZMod 3)) 0 .fwd = ⟨{W}, {G}, {W}, G⟩ := by
    simp [view, occ_three, c2init, leftNode, rightNode, pos]; decide
  have hv1 : view (c2init (0 : ZMod 3)) 1 .fwd = gGWW := by
    simp [view, occ_three, c2init, leftNode, rightNode, pos, gGWW]; decide
  have hv2 : view (c2init (0 : ZMod 3)) 2 .fwd = gGWW.rev := by
    simp [view, occ_three, c2init, leftNode, rightNode, pos, gGWW, View.rev]; decide
  have a2rev : algorithm2 gGWW.rev = some (W, .right) := by
    rw [algorithm2_wellDefined, a2_GWW]; rfl
  obtain ⟨n0, n0'⟩ := a2_none ⟨{W}, {G}, {W}, G⟩
    (by simp [g0GW, g0WG, g0WW, gGWW, gGWG]) (by simp [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG])
  apply config3_ext <;> simp only [stepS, ite_true]
  · rw [newPos_stays hv0 n0 n0']; simp [c2init, ctow, pos]
  · rw [newPos_fwd hv1 a2_GWW]
    simp [c2init, ctow, target, leftNode, pos]
  · rw [newPos_fwd hv2 a2rev]
    simp [c2init, ctow, target, rightNode, pos]; decide

lemma tow_ne (a b c d : Colour) : ({a} + {b} + {c} : Multiset Colour) ≠ {d} := by
  intro h; have := congrArg Multiset.card h; simp at this

lemma terminal : NoEnabled algorithm2 ctow := by
  have hv : ∀ i : Fin 3, view ctow i .fwd = ⟨0, {G} + {W} + {W}, 0, (ctow i).2⟩ := by
    intro i; fin_cases i <;> (simp [view, occ_three, ctow, leftNode, rightNode]; try decide)
  intro i
  obtain ⟨h1, h2⟩ := a2_none ⟨0, {G} + {W} + {W}, 0, (ctow i).2⟩
    (by simp only [g0GW, g0WG, g0WW, gGWW, gGWG, ne_eq, View.mk.injEq, tow_ne, false_and,
      and_false, not_false_eq_true, and_self])
    (by simp only [View.rev, g0GW, g0WG, g0WW, gGWW, gGWG, ne_eq, View.mk.injEq, tow_ne,
      false_and, and_false, not_false_eq_true, and_self])
  exact act_none_of (hv i) h1 h2

/-- Algorithm 2 (over the paper's colours) solves terminating exploration of the ring of
three nodes from `GWW`, in every FSYNC execution. -/
theorem theorem9_three : SolvesFSYNC algorithm2 (c2init (0 : ZMod 3)) ExploresTerminating := by
  intro e he
  have hact : ∀ t, e.active t = fun _ => true := fun t => funext (he t)
  have hrun : ∀ j, e.conf (j + 1) = ctow := by
    intro j
    induction j with
    | zero => rw [e.step, hact, e.start, round0]
    | succ j ih =>
      rw [e.step, hact, ih]
      funext i
      simp only [stepS, ite_true]
      exact newPos_none (terminal i) _
  refine ⟨fun z => ?_, 1, fun t ht => ?_⟩
  · refine ⟨0, ?_⟩
    rw [e.start]
    fin_cases z
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
    rw [hrun j]
    exact terminal

/-- **Algorithm 2 solves terminating exploration of the ring of three nodes** from its
designated start. -/
theorem algorithm2Ring_solves_three : SolvesTerm algorithm2Ring 3 :=
  solves_terminating_map colourEquiv theorem9_three

end MobilityMatters.Survey.ExplorationLuminous.Ring3
