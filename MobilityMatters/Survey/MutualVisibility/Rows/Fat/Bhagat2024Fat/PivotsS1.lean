module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1Up
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1Align

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S1 (several robots on the topmost line)

Piece of hub task #3400 (S2 of #3395, plan of #924), [Bhagat2024Fat] §3.2 case S1 and §3.3,
Lemmas 3.2-3.4 (pp. 87-89).  **Statement** of `ready_s1`: if the start has at least two robots `i ≠ j`
on the topmost horizontal line, then by the end of any `4 k + 20` epochs there is a time at which
two robots `a ≠ b` both show `pivot` on one horizontal line and every other robot shows `off` or
`mid` and lies more than 8 below that line.  (Route: the robots of the topmost line mark
themselves `cand` (the two corners) or `mid`, the marking spreading at most one robot per epoch,
hence the `4 k` term; each `cand` corner moves up by `8 ⌈l⌉` (inclined when touching), then
horizontally; the lower one aligns with the higher one; both `pivot`.)  The proof splits into
the invariant before the first ready time (`PivotsS1Inv.inv_s1`), the moves of the corners (`PivotsS1Up.corners_up`)
and their alignment (`PivotsS1Align.align_s1`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.2-3.4, case S1 | `ready_s1` | PROVED (hub task #3405; pieces #3500-#3502 proved) |

Status (hub task #3405, 12 Dec 2026): `ready_s1` PROVED here from two stage lemmas, splitting the
`4 k + 20` epochs into `2 k + 10` and `2 k + 10`: `PivotsS1Up.corners_up` (a ready time, or both ends of
the topmost line show `horizontal move`/`horizontal alignment move`/`pivot` with every other robot
`off`/`mid` at its start point) and `PivotsS1Align.align_s1` (from there, with no earlier ready time,
a ready time).  Both use the invariant `PivotsS1Inv.inv_s1`.  Helpers `s1_ep_split`, `s1_ep_le`
(copied from `PivotsS2`) cut the epochs; `s1_ends` picks the ends `a ≠ b` (least and largest `x` on
the topmost start line; distinct by injectivity).  The pieces `inv_s1` (#3500),
`corners_up` (#3501) and `align_s1` (#3502) of the #3405 split are proved; no `sorry` in the import
chain (rebuilt 23 Dec 2026).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Helper (hub task #3405, copied from `PivotsS2.ep_split`): `m + n` consecutive epochs are `m`
epochs followed by `n`. -/
theorem s1_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper (hub task #3405, copied from `PivotsS2.ep_le`): epochs go forward in time. -/
theorem s1_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (s1_ep_le r C m u t hr)

/-- Helper (hub task #3405): two distinct robots `i ≠ j` of one horizontal line of an injective
start give the two ends `a ≠ b` of the topmost line (least and largest `x`). -/
theorem s1_ends {k : ℕ} (st : Fin k → P) (hinj : Function.Injective st) (i j : Fin k)
    (hij : i ≠ j) (hy : st i 1 = st j 1) :
    ∃ a b : Fin k, a ≠ b ∧ st a 1 = st i 1 ∧ st b 1 = st i 1 ∧
      ∀ l, st l 1 = st i 1 → st a 0 ≤ st l 0 ∧ st l 0 ≤ st b 0 := by
  classical
  set S := Finset.univ.filter (fun l => st l 1 = st i 1) with hS
  have hiS : i ∈ S := by simp [hS]
  have hjS : j ∈ S := by simp [hS, hy]
  obtain ⟨a, haS, hamin⟩ := S.exists_min_image (fun l => st l 0) ⟨i, hiS⟩
  obtain ⟨b, hbS, hbmax⟩ := S.exists_max_image (fun l => st l 0) ⟨i, hiS⟩
  have ha : st a 1 = st i 1 := by simpa [hS] using haS
  have hb : st b 1 = st i 1 := by simpa [hS] using hbS
  have hall : ∀ l, st l 1 = st i 1 → st a 0 ≤ st l 0 ∧ st l 0 ≤ st b 0 := fun l hl =>
    ⟨hamin l (by simp [hS, hl]), hbmax l (by simp [hS, hl])⟩
  refine ⟨a, b, ?_, ha, hb, hall⟩
  rintro rfl
  apply hij
  apply hinj
  have hi := hall i rfl
  have hj := hall j hy.symm
  ext m
  fin_cases m
  · show st i 0 = st j 0
    linarith [hi.1, hi.2, hj.1, hj.2]
  · exact hy

/-- **Pivots ready, case S1** ([Bhagat2024Fat] §3.2-3.3). -/
theorem ready_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) :
    ∀ T, r.EpochsOn d.crashedᶜ (4 * k + 20) 0 T →
      ∃ t ≤ T, ∃ a b : Fin k, a ≠ b ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
        r.posAt t a 1 = r.posAt t b 1 ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
          r.posAt t l 1 + 8 < r.posAt t a 1 := by
  intro T hT
  obtain ⟨a, b, hab, ha, hb, hend⟩ := s1_ends inst.start hinj i j hij hy
  have h2 : r.EpochsOn d.crashedᶜ ((2 * k + 10) + (2 * k + 10)) 0 T := by
    rw [show (2 * k + 10) + (2 * k + 10) = 4 * k + 20 by ring]; exact hT
  obtain ⟨u, h1, h2⟩ := s1_ep_split r _ _ _ 0 T h2
  have huT := s1_ep_le r _ _ u T h2
  obtain ⟨t1, ht1, hG | hU⟩ :=
    PivotsS1Up.corners_up k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend u h1
  · exact ⟨t1, ht1.trans huT, hG⟩
  · by_cases hex : ∃ t' < t1, ∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧
        colAt r t' y = cPivot ∧ r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1
    · obtain ⟨t', ht', hg⟩ := hex
      exact ⟨t', by omega, hg⟩
    · obtain ⟨t, -, htT, hg⟩ :=
        PivotsS1Align.align_s1 k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend t1 hU
          (fun t' ht' hg => hex ⟨t', ht', hg⟩) u T ht1 h2
      exact ⟨t, htT, hg⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1
