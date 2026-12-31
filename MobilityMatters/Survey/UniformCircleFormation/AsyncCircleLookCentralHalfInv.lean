module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStart
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvSafe
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvStep
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfInvExit

@[expose] public section

/-!
# ASYNC uniform circle formation: the Half-disk prefix invariant

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
The invariant `CentralHalfInv` describes the configuration and the residual paths at a Half-disk
time after the Central move of `c` was chosen: the smallest enclosing disk is the one at `start`,
two antipodal robots on `SEC` stand still, and every path is a singleton, a started move strictly
inside `SED/3` off any shared ray, a radial transfer on the principal line (case A, from outside
`SED/3` to `SEC/3`), a case-B transfer to `antiFoot e` by the robot angularly closest to `e` (ties broken by distance, as in `halfDiskMoves`), or a
chosen sixty-degree turn from the principal line (cases A/C) whose target side holds at most one
robot, which came from the opposite ray. Transfer and turn paths are only contained in the
segment to their target: the fresh law admits a shorter segment (GenSpec is not assumed).

Restub (24 Nov 2026, #1080 findings 1–3): paths of classes 3–5 are `⊆` the segment, class 4
compares with robots other than `e` by `≤` with the distance tie-break, and `CentralHalfStart`
places `c` in `SED/3` in its singleton branch too.

Restub (25 Nov 2026, #1080 findings 4–6, by #1037). (5) The ray clause exempts the endpoint
`antiFoot S e` of a case-B transfer (`CentralHalfCaseB`), which shares the ray of the anchor `e`.
Class 4 is now the off-line case-B transfer only; an on-line case-B transfer (the mover on the ray
of `e`) has `antiFoot S e = antiFoot S (x i)` and belongs to class 3. (4) Classes 3 and 5 say that
the robot is the closest one on its ray. (6) `CentralHalfExit` (Geometry file) has a class for a
radial transfer on the old line still in flight at the first exit. Class 5 also records two facts
of the history that a snapshot cannot recover, needed to exclude an off-line case-B transfer in
flight when a turn leaves the line (which would contradict `CentralHalfExit`): the opposite
principal ray holds a robot not on `SEC` (it blocks a case-B mover off the line; case C gives a
`SED/3` robot there), or every other robot and path is on the line (case A); and the turn's own ray
holds another robot not on `SEC` (both case-A and collinear case-C turns have three robots on their
ray), or a robot stands strictly on the far side of the line, so that the turn leaving the line is
the first exit.

Restub (26 Nov 2026, #1080 finding 8, by #1037). Class 5's theta clause is quantified over every
`q ∈ path s j`, not just `x j`: a class-2 robot `j` on the turn's side can progress and move its
position past `π/3` while its path (which shrinks) stays inside the cone.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6 | `CentralHalfCaseB`, `CentralHalfInv` | DEFINITION |
| Lemma 5.3.6, start | `centralHalf_inv_start` | PROVED |
| Lemmas 5.3.4–5.3.5, collision freedom | `centralHalf_inv_safe` | PROVED |
| Lemmas 5.3.4–5.3.6, Half-disk step | `centralHalf_inv_step` | PROVED |
| Lemmas 5.3.4–5.3.6, first exit | `centralHalf_inv_exit` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Class 4 of the invariant: a case-B transfer (procedure Half-disk, case B) from a position off
the principal line `v` to `antiFoot S e`, by the robot angularly closest to the anchor `e` (ties
broken by distance, as in `halfDiskMoves`). Its endpoint shares the ray of `e`. -/
def CentralHalfCaseB {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) (v : P)
    (i : Fin n) (e : P) : Prop :=
  e ∈ S ∧ OnSEC S e ∧ cross v (e - center S) = 0 ∧ cross v (x i - center S) ≠ 0 ∧
    p i ⊆ segment ℝ (x i) (antiFoot S e) ∧
    ∀ j, j ≠ i → x j ≠ e → theta S e (x i) ≤ theta S e (x j) ∧
      (theta S e (x j) = theta S e (x i) → dist (x i) (center S) ≤ dist (x j) (center S))

/-- The Half-disk prefix invariant at time `s` (relative to the Half-disk start `start`). -/
def CentralHalfInv {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P)
    (start s : ℕ) : Prop :=
  let S := cfgAt r s
  let x := r.posAt s
  let o := center S
  start ≤ s ∧ IsHalfDisk S ∧ ¬ IsCentral S ∧ 0 < radius S ∧
    center S = center (cfgAt r start) ∧ radius S = radius (cfgAt r start) ∧
    (∃ k, InSED3 S (x k)) ∧
    (∀ i q, q ∈ path s i → q ≠ o) ∧
    ∃ a b, Antipodal S (x a) (x b) ∧ path s a = {x a} ∧ path s b = {x b} ∧
      (∀ i j, i ≠ j → ∀ q ∈ path s i, ∀ q' ∈ path s j,
        SameRay ℝ (q - o) (q' - o) →
          (SameRay ℝ (x i - o) (q - o) ∨
            ∃ e, CentralHalfCaseB S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
          (SameRay ℝ (x j - o) (q' - o) ∨
            ∃ e, CentralHalfCaseB S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
      ∀ i, path s i = {x i} ∨
        (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
        (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
          path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
          ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
        (∃ e, CentralHalfCaseB S x (path s) (x a - o) i e) ∨
        (cross (x a - o) (x i - o) = 0 ∧ InSED3 S (x i) ∧
          (∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∧
          ((∃ k, cross (x a - o) (x k - o) = 0 ∧ ¬ OnSEC S (x k) ∧
              ¬ SameRay ℝ (x k - o) (x i - o)) ∨
            ∀ k, k ≠ i → cross (x a - o) (x k - o) = 0 ∧
              ∀ q ∈ path s k, cross (x a - o) (q - o) = 0) ∧
          ∃ y, OnSEC3 S y ∧ theta S (x i) y = Real.pi / 3 ∧ path s i ⊆ segment ℝ (x i) y ∧
          ∃ w : P, (w = x a - o ∨ w = -(x a - o)) ∧ 0 < cross w (y - o) ∧
            ((∃ k, k ≠ i ∧ SameRay ℝ (x k - o) (x i - o) ∧ ¬ OnSEC S (x k)) ∨
              ∃ k, cross w (x k - o) < 0) ∧
            (∀ j k, 0 < cross w (x j - o) → 0 < cross w (x k - o) → j = k) ∧
            ∀ j, 0 < cross w (x j - o) → ∀ q ∈ path s j, theta S (antipode S (x i)) q ≤ Real.pi / 3)

/-- `CentralHalfInv` is the copy `CentralHalfInvCore` used by the split pieces (definitionally). -/
theorem centralHalfInv_iff_core {n : ℕ} {tg : View .none → P}
    (r : PlaneEventRun axes_async (localAlgo n tg)) (path : ℕ → Fin n → Set P) (start s : ℕ) :
    CentralHalfInv r path start s ↔ CentralHalfInvCore r path start s :=
  Iff.rfl

/-- The invariant holds at the Half-disk start. -/
theorem centralHalf_inv_start {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path start i) (path start j))
    (hstart : CentralHalfStart r path start) :
    CentralHalfInv r path start start := by
  exact centralHalf_inv_start_core hn r path laws start hD hstart

/-- A fresh Look under the invariant is safe (Lemmas 5.3.4–5.3.5). -/
theorem centralHalf_inv_safe {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ i j, i ≠ j → Disjoint (path s i) (path s j))
    (hinv : CentralHalfInv r path start s) :
    centralHalfSafe r path s := by
  exact centralHalf_inv_safe_core hn r path laws start s hD hinv

/-- One event inside the Half-disk prefix keeps the invariant. -/
theorem centralHalf_inv_step {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInv r path start s) (hhalf : IsHalfDisk (cfgAt r (s + 1))) :
    CentralHalfInv r path start (s + 1) := by
  exact centralHalf_inv_step_core hn r path laws start s hD hinv hhalf

/-- The event that leaves Half-disk gives the certified first exit. -/
theorem centralHalf_inv_exit {n : ℕ} (hn : 5 ≤ n) {W : WalkerRule} {Fs : FinishRule}
    {Cr : CritRule} {tg : View .none → P} (r : PlaneEventRun axes_async (localAlgo n tg))
    (path : ℕ → Fin n → Set P) (laws : CentralHalfPathLaws r W Fs Cr path) (start s : ℕ)
    (hD : ∀ u, s ≤ u → u ≤ s + 1 → ∀ i j, i ≠ j → Disjoint (path u i) (path u j))
    (hinv : CentralHalfInv r path start s) (hhalf : ¬ IsHalfDisk (cfgAt r (s + 1))) :
    CentralHalfExit r path (s + 1) := by
  exact centralHalf_inv_exit_core hn r path laws start s hD hinv hhalf

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
