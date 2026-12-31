module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Vert
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Horiz
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Select
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2Second

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S2 (one robot on the topmost line)

Piece of hub task #3400 (S2 of #3395, plan of #924), [Bhagat2024Fat] §3.2 case S2 and §3.3,
Lemmas 3.2-3.4 (pp. 87-89).  **Proved** `ready_s2`: if the start has exactly one robot `i` on the
topmost horizontal line, then by the end of any `4 k + 20` epochs there is a time at which two
robots `a ≠ b` both show `pivot` on one horizontal line and every other robot shows `off` or `mid`
and lies more than 8 below that line.  (Route: `i` moves up by `8 ⌈l⌉`, then horizontally, then
shows `pivot`; the farthest robot of the next line moves up to its line, horizontally, `pivot`.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.2-3.4, case S2 | `ready_s2` | PROVED |

Status (hub task #3404): `ready_s2` PROVED here from four stage theorems, each using 2 epochs
(8 ≤ 4 k + 20): `PivotsS2Vert.vertical_i` (`i` moves up, `cVmove`), `PivotsS2Horiz.horizontal_i`
(`i` moves horizontally, `pivot`), `PivotsS2Select.second_select` (the farthest robot `j` of the next
line moves up to the line of `i`), `PivotsS2Second.second_pivot` (`j` moves horizontally, `pivot`).
Helpers `ep_split`, `ep_le` cut the epochs.  The stages are PROVED
(hub tasks #3431, #3432, #3433, #3434); no `sorry` in the import chain.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Helper (hub task #3404): `m + n` consecutive epochs are `m` epochs followed by `n`. -/
theorem ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper (hub task #3404): epochs go forward in time. -/
theorem ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (ep_le r C m u t hr)

/-- **Pivots ready, case S2** ([Bhagat2024Fat] §3.2-3.3). -/
theorem ready_s2 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∀ T, r.EpochsOn d.crashedᶜ (4 * k + 20) 0 T →
      ∃ t ≤ T, ∃ a b : Fin k, a ≠ b ∧ colAt r t a = cPivot ∧ colAt r t b = cPivot ∧
        r.posAt t a 1 = r.posAt t b 1 ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
          r.posAt t l 1 + 8 < r.posAt t a 1 := by
  intro T hT
  have h8 : r.EpochsOn d.crashedᶜ (2 + 2 + 2 + 2) 0 T :=
    PlaneEventRun.EpochsOn.mono (by omega) hT
  obtain ⟨u3, h123, h4⟩ := ep_split r _ (2 + 2 + 2) 2 0 T h8
  obtain ⟨u2, h12, h3⟩ := ep_split r _ (2 + 2) 2 0 u3 h123
  obtain ⟨u1, h1, h2⟩ := ep_split r _ 2 2 0 u2 h12
  obtain ⟨t1, ht1, M1⟩ := PivotsS2Vert.vertical_i k inst hk hinj hfat r d hadm i hi u1 h1
  obtain ⟨t2, -, ht2, M2⟩ :=
    PivotsS2Horiz.horizontal_i k inst hk hinj hfat r d hadm i hi t1 M1 u1 u2 ht1 h2
  obtain ⟨t3, -, ht3, j, hji, M3⟩ :=
    PivotsS2Select.second_select k inst hk hinj hfat r d hadm i hi t2 M2 u2 u3 ht2 h3
  obtain ⟨t, -, htT, hfin⟩ :=
    PivotsS2Second.second_pivot k inst hk hinj hfat r d hadm i hi t3 j hji M3 u3 T ht3 h4
  exact ⟨t, htT, hfin⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2
