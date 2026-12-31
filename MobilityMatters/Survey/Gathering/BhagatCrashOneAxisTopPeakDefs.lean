module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono

@[expose] public section

/-!
# `GatheringObstructed`: the slope-2 triangle over the initial top line (definitions)

Hub task #1252 piece ([Bhagat2016Faulttolerant] §4.3, Observation 2, Lemmas 5-7, p.60-61). Let
`H0` be the maximal initial height and `xL ≤ xR` the least and greatest `x` of the initial points
at height `H0` (`TriBase`). `Tri` is the triangle over `[xL, xR]` at height `H0` with slope-2
sides: left side `y 1 - H0 = 2 (y 0 - xL)`, right side `y 1 - H0 = 2 (xR - y 0)`, apex
`((xL + xR) / 2, H0 + (xR - xL))`. A configuration is `Good` when its maximal height is `H0`, every
point at `H0` lies in `[xL, xR]` and both base corners are points of it, or its maximal height is
above `H0` and every point at the maximal height lies on a side of `Tri`. `PkInv` is the invariant
of an event run: the configuration is `Good`; every held snapshot is `Good`, no higher than the
current configuration and has the robot's own current point; every target in progress above the
maximal height lies with the robot's point on one side of `Tri`, a target at the maximal height is
admissible there (`TopOk`), and a robot moving down stands below `H0` or strictly inside the base.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopMono

/-- `y` lies on the left side of the triangle. -/
def OnLeft (H0 xL xR : ℝ) (y : P) : Prop :=
  H0 ≤ y 1 ∧ y 1 ≤ H0 + (xR - xL) ∧ y 1 - H0 = 2 * (y 0 - xL)

/-- `y` lies on the right side of the triangle. -/
def OnRight (H0 xL xR : ℝ) (y : P) : Prop :=
  H0 ≤ y 1 ∧ y 1 ≤ H0 + (xR - xL) ∧ y 1 - H0 = 2 * (xR - y 0)

/-- `x` and `y` lie on one side of the triangle. -/
def SameSide (H0 xL xR : ℝ) (x y : P) : Prop :=
  (OnLeft H0 xL xR x ∧ OnLeft H0 xL xR y) ∨ (OnRight H0 xL xR x ∧ OnRight H0 xL xR y)

/-- `y` is an admissible point at the maximal height `m`: on the base segment when `m = H0`, on a
side of the triangle when `m > H0`. -/
def TopOk (H0 xL xR m : ℝ) (y : P) : Prop :=
  (m = H0 ∧ y 1 = H0 ∧ xL ≤ y 0 ∧ y 0 ≤ xR) ∨
    (H0 < m ∧ (OnLeft H0 xL xR y ∨ OnRight H0 xL xR y))

/-- A **good** configuration: its maximal height is reached at `j₀`, is at least `H0`, every point
at the maximal height is admissible, and at height `H0` both base corners are points of it. -/
def Good {k : ℕ} (H0 xL xR : ℝ) (c : Fin k → P) : Prop :=
  ∃ j₀, (∀ j, c j 1 ≤ c j₀ 1) ∧ H0 ≤ c j₀ 1 ∧
    (∀ j, c j 1 = c j₀ 1 → TopOk H0 xL xR (c j₀ 1) (c j)) ∧
    (c j₀ 1 = H0 → (∃ j, c j = !₂[xL, H0]) ∧ ∃ j, c j = !₂[xR, H0])

/-- The **base** of the triangle: `H0` is the maximal initial height, `[xL, xR]` spans the initial
points at `H0`, and both ends are initial points. -/
def TriBase {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (H0 xL xR : ℝ) : Prop :=
  xL ≤ xR ∧ (∀ j, r.posAt 0 j 1 ≤ H0) ∧
    (∀ j, r.posAt 0 j 1 = H0 → xL ≤ r.posAt 0 j 0 ∧ r.posAt 0 j 0 ≤ xR) ∧
    (∃ j, r.posAt 0 j = !₂[xL, H0]) ∧ ∃ j, r.posAt 0 j = !₂[xR, H0]

/-- The invariant on held snapshots: the robot's own point, good, no higher than the current
configuration. -/
def PkLooked {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (H0 xL xR : ℝ) (t : ℕ) : Prop :=
  ∀ i a cf, (r.state t).phase i = .looked a cf →
    tmPt (cf i).1 = r.posAt t i ∧ Good H0 xL xR (fun j => tmPt (cf j).1) ∧
      ∀ j, ∃ l, tmPt (cf j).1 1 ≤ r.posAt t l 1

/-- The invariant on targets in progress. -/
def PkMoving {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (H0 xL xR : ℝ) (t : ℕ) : Prop :=
  ∀ i (y : P), (r.state t).phase i = .moving y →
    ((∀ l, r.posAt t l 1 < y 1) → SameSide H0 xL xR (r.posAt t i) y) ∧
    ((∀ l, r.posAt t l 1 ≤ y 1) → (∃ l, r.posAt t l 1 = y 1) → TopOk H0 xL xR (y 1) y) ∧
    (y 1 < r.posAt t i 1 → r.posAt t i 1 < H0 ∨
      (r.posAt t i 1 = H0 ∧ xL < r.posAt t i 0 ∧ r.posAt t i 0 < xR))

/-- **The invariant** of an event run. -/
def PkInv {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (H0 xL xR : ℝ) (t : ℕ) : Prop :=
  Good H0 xL xR (r.posAt t) ∧ PkLooked r H0 xL xR t ∧ PkMoving r H0 xL xR t

/-- The base exists as soon as there is a robot. -/
theorem tri_exists {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (i : Fin k) : ∃ H0 xL xR : ℝ, TriBase r H0 xL xR := by
  classical
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨i, Finset.mem_univ i⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup' hne (fun j => r.posAt 0 j 1)
  have htop : (Finset.univ.filter
      (fun j => r.posAt 0 j 1 = Finset.univ.sup' hne (fun j => r.posAt 0 j 1))).Nonempty :=
    ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hm.symm⟩⟩
  obtain ⟨jL, hjL, hL⟩ := Finset.exists_mem_eq_inf' htop (fun j => r.posAt 0 j 0)
  obtain ⟨jR, hjR, hR⟩ := Finset.exists_mem_eq_sup' htop (fun j => r.posAt 0 j 0)
  refine ⟨Finset.univ.sup' hne (fun j => r.posAt 0 j 1),
    (Finset.univ.filter (fun j => r.posAt 0 j 1 = Finset.univ.sup' hne
      (fun j => r.posAt 0 j 1))).inf' htop (fun j => r.posAt 0 j 0),
    (Finset.univ.filter (fun j => r.posAt 0 j 1 = Finset.univ.sup' hne
      (fun j => r.posAt 0 j 1))).sup' htop (fun j => r.posAt 0 j 0),
    (Finset.inf'_le (fun j => r.posAt 0 j 0) hjL).trans
      (Finset.le_sup' (fun j => r.posAt 0 j 0) hjL),
    fun j => Finset.le_sup' (fun j => r.posAt 0 j 1) (Finset.mem_univ j),
    fun j hj => ?_, ⟨jL, ?_⟩, ⟨jR, ?_⟩⟩
  · have hjm : j ∈ Finset.univ.filter
        (fun j => r.posAt 0 j 1 = Finset.univ.sup' hne (fun j => r.posAt 0 j 1)) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
    exact ⟨Finset.inf'_le (fun j => r.posAt 0 j 0) hjm,
      Finset.le_sup' (fun j => r.posAt 0 j 0) hjm⟩
  · exact bc_ext (by rw [bc_vec0]; exact hL.symm)
      (by rw [bc_vec1]; exact (Finset.mem_filter.1 hjL).2)
  · exact bc_ext (by rw [bc_vec0]; exact hR.symm)
      (by rw [bc_vec1]; exact (Finset.mem_filter.1 hjR).2)

/-- The invariant holds initially (every robot waits). -/
theorem pk_base {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) {H0 xL xR : ℝ} (hb : TriBase r H0 xL xR) :
    PkInv r H0 xL xR 0 := by
  obtain ⟨-, hmax, hrange, ⟨jl, hjl⟩, ⟨jr, hjr⟩⟩ := hb
  have h0 : ∀ i, (r.state 0).phase i = .idle := fun _ => rfl
  have hjl1 : r.posAt 0 jl 1 = H0 := by rw [hjl, bc_vec1]
  refine ⟨⟨jl, fun j => by rw [hjl1]; exact hmax j, hjl1.ge,
    fun j hj => Or.inl ⟨hjl1, hj.trans hjl1, hrange j (hj.trans hjl1)⟩,
    fun _ => ⟨⟨jl, hjl⟩, ⟨jr, hjr⟩⟩⟩, ?_, ?_⟩
  · intro i a cf h
    rw [h0] at h
    cases h
  · intro i y h
    rw [h0] at h
    cases h

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopPeakDefs
