module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLookCentralHalfGeometry

@[expose] public section

/-!
# ASYNC uniform circle formation: the Half-disk prefix invariant (shared definitions)

Flocchini2017Uniform arXiv, procedure Half-disk p. 36 and Lemmas 5.3.4–5.3.6, pp. 59–63.
`CentralHalfCaseBCore` and `CentralHalfInvCore` are verbatim copies of `CentralHalfCaseB` and
`CentralHalfInv` (AsyncCircleLookCentralHalfInv.lean, task #1080), so that the split pieces of
#1080 (start, safe, step, exit) can state their lemmas without importing that file. The two
pairs are definitionally equal; #1080 proves `CentralHalfInv ↔ CentralHalfInvCore` by `Iff.rfl`.

| Source | Lean name | Status |
| --- | --- | --- |
| Lemmas 5.3.4–5.3.6 | `CentralHalfCaseBCore`, `CentralHalfInvCore` | DEFINITION |
| Lemmas 5.3.4–5.3.6 | `centralHalfInvCore_le` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Copy of `CentralHalfCaseB` (task #1080), class 4 of the invariant: a case-B transfer (procedure Half-disk, case B) from a position off
the principal line `v` to `antiFoot S e`, by the robot angularly closest to the anchor `e` (ties
broken by distance, as in `halfDiskMoves`). Its endpoint shares the ray of `e`. -/
def CentralHalfCaseBCore {n : ℕ} (S : Finset P) (x : Fin n → P) (p : Fin n → Set P) (v : P)
    (i : Fin n) (e : P) : Prop :=
  e ∈ S ∧ OnSEC S e ∧ cross v (e - center S) = 0 ∧ cross v (x i - center S) ≠ 0 ∧
    p i ⊆ segment ℝ (x i) (antiFoot S e) ∧
    ∀ j, j ≠ i → x j ≠ e → theta S e (x i) ≤ theta S e (x j) ∧
      (theta S e (x j) = theta S e (x i) → dist (x i) (center S) ≤ dist (x j) (center S))

/-- Copy of `CentralHalfInv` (task #1080, definitionally equal): the Half-disk prefix invariant at time `s` (relative to the Half-disk start `start`). -/
def CentralHalfInvCore {n : ℕ} {tg : View .none → P}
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
            ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e ∧ q = antiFoot S e) ∧
          (SameRay ℝ (x j - o) (q' - o) ∨
            ∃ e, CentralHalfCaseBCore S x (path s) (x a - o) j e ∧ q' = antiFoot S e)) ∧
      ∀ i, path s i = {x i} ∨
        (¬ IsCoRadialPt S (x i) ∧ InInt3 S (x i) ∧ path s i ⊆ {q | InSED3 S q}) ∨
        (cross (x a - o) (x i - o) = 0 ∧ ¬ InSED3 S (x i) ∧
          path s i ⊆ segment ℝ (x i) (antiFoot S (x i)) ∧
          ∀ k, k ≠ i → SameRay ℝ (x k - o) (x i - o) → dist (x i) o < dist (x k) o) ∨
        (∃ e, CentralHalfCaseBCore S x (path s) (x a - o) i e) ∨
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

/-- The invariant only holds from the Half-disk start on. -/
theorem centralHalfInvCore_le {n : ℕ} {tg : View .none → P}
    {r : PlaneEventRun axes_async (localAlgo n tg)} {path : ℕ → Fin n → Set P} {start s : ℕ}
    (h : CentralHalfInvCore r path start s) : start ≤ s :=
  h.1

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
