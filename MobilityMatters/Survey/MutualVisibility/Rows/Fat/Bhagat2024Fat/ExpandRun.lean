module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandQuietGrow
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandRunEmove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): an expansion in progress frees space within 20 epochs (S4)

Piece of hub task #3418 (`Expand.expand_step`, [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14, pp. 92-93).
`expand_step` is proved from three pieces by the colours at the time `t` (no free space, some robot
not placed): an expansion in progress (`ExpandRun`), a placement in progress (`ExpandPlacing`),
or quiet (`ExpandQuiet`).  **To prove** `expand_running`: at `t` a pivot shows `expansion`, `pivot expand moving` or `expanded`, or some robot shows `expand moving`; within 20 epochs one more robot is placed or `FreeAt` holds (the expansion completes, then `ExpandGeom.doubled_free`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.11-3.14 (the expansion completes) | `expand_running` | PROVED (from the phase certificate, see below) |

Status (hub task #3505, 23 Dec 2026): `expand_running` is PROVED from
`ExpandQuietGrow.grow_step` (hub task #3630: with a pivot in `expansion`/`pivot expand moving`/
`expanded`, 16 epochs from any `u ≥ t` suffice; applied with `u = t` on the first 16 of the 20
epochs) and `ExpandRunEmove.emove_exp` (hub task #3634: an `expand moving` robot exists only while
a pivot shows one of those colours, which reduces the third case to the first two).  Both rest on
the phase certificate (#3721, #6240, #6241).  Helpers `er_ep_split`, `er_ep_le` repeat
`ExpandQuiet.eq_ep_split`/`eq_ep_le` (that module is not imported, to keep `ExpandQuietTurn` out of
the import chain).
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandRun

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: `m + n` consecutive epochs are `m` epochs followed by `n` (as `ExpandQuiet.eq_ep_split`). -/
theorem er_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper: epochs go forward in time (as `ExpandQuiet.eq_ep_le`). -/
theorem er_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (er_ep_le r C m u t hr)

/-- **An expansion in progress frees space within 20 epochs** ([Bhagat2024Fat] Lemmas 3.11-3.14). -/
theorem expand_running
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hE : colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  intro T hT
  have hE' : colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) := by
    rcases hE with h | h | ⟨l, hl⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact ExpandRunEmove.emove_exp k inst hk hinj hfat r d hadm a b hU t₀ hR t ht l hl
  have h20 : r.EpochsOn d.crashedᶜ (16 + 4) t T := by simpa using hT
  obtain ⟨u, h1, h2⟩ := er_ep_split r _ 16 4 t T h20
  have l2 := er_ep_le r _ 4 u T h2
  obtain ⟨t', ht', ht'u, hres⟩ := ExpandQuietGrow.grow_step k inst hk hinj hfat r d hadm a b hU t₀ hR
    t ht hlt hnf hE' t u le_rfl h1
  exact ⟨t', ht', ht'u.trans l2, hres⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandRun
