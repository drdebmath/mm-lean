module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceMv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandPlacingFree
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandPlacingAlign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a placement in progress places a robot or frees space within 20 epochs (S4)

Piece of hub task #3418 (`Expand.expand_step`, [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14, pp. 92-93).
`expand_step` is proved from three pieces by the colours at the time `t` (no free space, some robot
not placed): an expansion in progress (`ExpandRun`), a placement in progress (`ExpandPlacing`),
or quiet (`ExpandQuiet`).  **Proved** `expand_placing`: no expansion colour is shown at `t`, but a pivot shows `free` or some robot shows an aligning or dodging colour (`align1`, `align2`, `mv1`-`mv4`); within 20 epochs one more robot is placed or `FreeAt` holds.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.7-3.9 with 3.10 (a placement under way) | `expand_placing` | PROVED |

Status (hub task #3506, 23 Dec 2026): `expand_placing` PROVED by cases on the colours at `t`
(helpers `ep_ep_split`, `ep_ep_le`): a robot shows `mv1`-`mv4`: `PlaceMv.mv_finish` (placed within
10 epochs); else a pivot shows `free`: `ExpandPlacingFree.placing_free`; else some robot shows
`align1`, `align1 other` or `align2`: `ExpandPlacingAlign.placing_align`.  No `sorry` in the import
chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacing

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: `m + n` consecutive epochs are `m` epochs followed by `n` (as `Place.pl_ep_split`). -/
theorem ep_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper: epochs go forward in time (as `Place.pl_ep_le`). -/
theorem ep_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (ep_ep_le r C m u t hr)

/-- **A placement in progress places a robot or frees space within 20 epochs** ([Bhagat2024Fat]
Lemmas 3.7-3.9, 3.10). -/
theorem expand_placing
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hNE : ¬ (colAt r t a ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨
      colAt r t b ∈ ({cExpansion, cPemove, cExpanded} : Finset Col) ∨ ∃ l, colAt r t l = cEmove))
    (hP : colAt r t a = cFree ∨ colAt r t b = cFree ∨
      ∃ l, colAt r t l ∈ ({cAlign1, cAlign1o, cAlign2, cMv1, cMv2, cMv3, cMv4} : Finset Col)) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  intro T hT
  by_cases hmv : ∃ l, colAt r t l ∈ ({cMv1, cMv2, cMv3, cMv4} : Finset Col)
  · obtain ⟨l, hl⟩ := hmv
    have hl' : colAt r t l = cMv1 ∨ colAt r t l = cMv2 ∨ colAt r t l = cMv3 ∨
        colAt r t l = cMv4 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hl
    have h20 : r.EpochsOn d.crashedᶜ (10 + 10) t T := by simpa using hT
    obtain ⟨u, h1, h2⟩ := ep_ep_split r _ 10 10 t T h20
    have l2 := ep_ep_le r _ 10 u T h2
    obtain ⟨t', h1', h2', hp⟩ := PlaceMv.mv_finish k inst hk hinj hfat r d hadm a b hU t₀ hR t ht
      l hl' t u le_rfl h1
    exact ⟨t', h1', by omega, Or.inl hp⟩
  push Not at hmv
  by_cases hF : colAt r t a = cFree ∨ colAt r t b = cFree
  · exact ExpandPlacingFree.placing_free k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf hNE
      hmv hF T hT
  · have hA : ∃ l, colAt r t l = cAlign1 ∨ colAt r t l = cAlign1o ∨ colAt r t l = cAlign2 := by
      rcases hP with h | h | ⟨l, hl⟩
      · exact absurd (Or.inl h) hF
      · exact absurd (Or.inr h) hF
      · refine ⟨l, ?_⟩
        have h' := hmv l
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl h'
        tauto
    push Not at hF
    exact ExpandPlacingAlign.placing_align k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hnf
      hNE hmv hF hA T hT

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandPlacing
