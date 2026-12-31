module

public import MobilityMatters.Assemble.Plane.Core

@[expose] public section

/-!
# The initial Euclidean diameter of a configuration of the plane (task #45, step 2a)

NOT GENERATED. `configDelta0 c` is the greatest distance between two robots of the configuration
`c`, the `Δ₀` of [Castenow2022Unifying] (§2, p.23:6: "`Δ := diam(0)`, i.e. the maximum distance of
any pair of robots in the initial configuration") and the `D_E` of [Poudel2021TimeOptimal] (p.2:
"the greatest Euclidean distance between any pair of robots"). `worldDelta0 w` is the one of the
initial configuration of the instance `w`.

The definition is the same term as `Survey.NearGathering.diameter`; it is stated here, in the
engine, because `Survey/NearGathering/Goal.lean` imports the claims and must not enter engine
code. `Survey/NearGathering/InitialDiameterBridge.lean` proves the two equal (by `rfl`).

`SquareConnected s c` (correction of task #45, 16 Nov 2026) is the **square connectivity** of
[Poudel2021TimeOptimal] (p.2: "a robot is connected to all other robots inside or on the boundary of
the (axis-aligned) square area"; p.4: the `2 × 2` square centred on the robot, "equivalent to the
L∞-distance of 1 around the robot"): two robots are joined when their Chebyshev (L∞) distance is at
most `s`, and the configuration is connected when that graph is. `SquareConnectedStart s w` asks it
of the initial configuration of the instance `w`; it is the class of starts of Theorems 1 and 3 of
[Poudel2021TimeOptimal] ("for any initial connected configuration", p.4 and p.21).
-/

namespace MobilityMatters.Assemble.Plane

open MobilityMatters.Plane

noncomputable section

/-- The **Euclidean diameter** of a configuration: the largest distance between two robots. -/
def configDelta0 {n : ℕ} (c : Config n) : ℝ :=
  sSup (Set.range fun p : Fin n × Fin n => dist (c p.1) (c p.2))

/-- The diameter bounds the distance between any two robots. -/
theorem dist_le_configDelta0 {n : ℕ} (c : Config n) (i j : Fin n) :
    dist (c i) (c j) ≤ configDelta0 c := by
  apply le_csSup
  · exact (Set.finite_range (fun p : Fin n × Fin n => dist (c p.1) (c p.2))).bddAbove
  · exact ⟨(i, j), rfl⟩

/-- The **initial Euclidean diameter `Δ₀`** of an instance of the plane: the diameter of its
initial configuration. -/
def worldDelta0 (w : PlaneWorld) : ℝ := configDelta0 w.2.start

/-- `p` and `q` are at **Chebyshev (L∞) distance** at most `s`: each coordinate differs by at
most `s`, i.e. `q` lies in the axis-aligned square of half-side `s` centred at `p`. -/
def ChebyshevLE (s : ℝ) (p q : P) : Prop := |p 0 - q 0| ≤ s ∧ |p 1 - q 1| ≤ s

theorem ChebyshevLE.symm {s : ℝ} {p q : P} (h : ChebyshevLE s p q) : ChebyshevLE s q p :=
  ⟨by rw [abs_sub_comm]; exact h.1, by rw [abs_sub_comm]; exact h.2⟩

/-- The **square connectivity graph** of a configuration at the Chebyshev range `s`: two distinct
robots are joined when their Chebyshev distance is at most `s` ([Poudel2021TimeOptimal] p.2, p.4). -/
def squareGraph {n : ℕ} (s : ℝ) (c : Config n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ChebyshevLE s (c i) (c j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A configuration is **square-connected** at the Chebyshev range `s`: its square connectivity
graph is connected. -/
def SquareConnected {n : ℕ} (s : ℝ) (c : Config n) : Prop := (squareGraph s c).Connected

/-- The instance **starts square-connected** at the Chebyshev range `s`. -/
def SquareConnectedStart (s : ℝ) (w : PlaneWorld) : Prop := SquareConnected s w.2.start

end

end MobilityMatters.Assemble.Plane
