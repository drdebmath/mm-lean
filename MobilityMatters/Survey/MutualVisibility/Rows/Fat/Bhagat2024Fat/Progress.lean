module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Pivots
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsArrangedReady
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Final
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Count
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.FinalRun

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): mutual visibility within `65 k + 64` epochs (S3, S4, S8)

Pieces S3, S4 and S8 of hub task #3395 (plan of hub task #924), [Bhagat2024Fat] §3.4-3.7,
Lemmas 3.6-3.17 (pp. 89-93).  **Proved** `progress : ProgressStmt bhagatProg 65 64`: on every
admitted event run from a fat injective start of `k ≥ 3` robots, by the end of any `65 k + 64`
epochs some time has every two robots in boundary sight.  Route:
`PivotsArrangedReady.pivots_arranged_ready_weak` (S2, `4 k + 20` epochs); then an
invariant of the arranged configuration (pivots on `L_p`, `vertex`
robots on `S(t)` with the dodging spacing, intermediate robots below) and its two steps: S3, one
more robot placed on `S(t)` within a constant number of epochs while FreeSpaceChecking succeeds
(alignment process and dodging, Lemmas 3.6-3.9), and S4, an expansion doubling the radius within a
constant number of epochs (Lemmas 3.10-3.14), at most `O(k)` of them (Lemma 3.15); S7, once no
robot is below `L_p`, `Final.semicircle_sees` gives the sight (Lemma 3.16); S8 adds the epochs
(Lemma 3.17).
The model has no halt (fidelity item (c)): the goal asks for sight once.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Thm 1, Lemmas 3.6-3.17 (mutual visibility in O(n) rounds) | `progress` | PROVED (for `bhagatProg`, within `65 k + 64` epochs) |

Status (hub task #3401, 23 Dec 2026): `progress` PROVED here from
`PivotsArrangedReady.pivots_arranged_ready_weak` (S2, a ready time within `4 k + 20` epochs),
`Count.count_all` (S8, every robot placed within `61 k + 20` epochs of the ready time; it uses
`Place.place_step`, S3, 41 epochs, and `Expand.expand_step`, S4, 20 epochs, on the invariant
`Arranged.arranged_holds`) and `FinalRun.final_sight` (S7 in the run, 24 epochs).  Epochs:
`(4 k + 20) + (61 k + 20) + 24 = 65 k + 64` (helpers `epochs_split`, `epochs_shift`).
No `sorry` in the import chain.  No survey row is stated here.  Import closure over 60 files:
waived on 22 Dec 2026 for importers of `PhaseCertificate`.  Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Progress

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Helper: `m + n` consecutive epochs split into `m` epochs followed by `n` epochs. -/
theorem epochs_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) (n : ℕ) :
    ∀ (m s T : ℕ), r.EpochsOn C (m + n) s T → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u T := by
  intro m
  induction m with
  | zero => intro s T h; exact ⟨s, le_refl s, by simpa using h⟩
  | succ m ih =>
    intro s T h
    rw [Nat.succ_add] at h
    obtain ⟨u, hu, h'⟩ := h
    obtain ⟨v, h1, h2⟩ := ih u T h'
    exact ⟨v, ⟨u, hu, h1⟩, h2⟩

/-- Helper: epochs from a later start are epochs from an earlier start. -/
theorem epochs_shift {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) {s s' : ℕ} (hs : s ≤ s') :
    ∀ (m T : ℕ), r.EpochsOn C m s' T → r.EpochsOn C m s T := by
  intro m T h
  cases m with
  | zero => exact le_trans hs h
  | succ m =>
    obtain ⟨u, ⟨hu1, hu2⟩, h'⟩ := h
    refine ⟨u, ⟨le_trans hs hu1, fun i hi => ?_⟩, h'⟩
    rcases hu2 i hi with hh | ⟨a, b, h1, h2, h3, h4, h5⟩
    · exact Or.inl hh
    · exact Or.inr ⟨a, b, le_trans hs h1, h2, h3, h4, h5⟩

/-- **Mutual visibility within `65 k + 64` epochs** ([Bhagat2024Fat] Thm 1, Lemma 3.17). -/
theorem progress : ProgressStmt bhagatProg 65 64 := by
  intro k inst hk hinj hfat r d hadm T hT
  have e1 : 65 * k + 64 = (4 * k + 20) + (61 * k + 44) := by ring
  rw [e1] at hT
  obtain ⟨u₁, h₁, h₂⟩ := epochs_split r _ _ _ _ _ hT
  obtain ⟨a, b, -, hU, hready⟩ := PivotsArrangedReady.pivots_arranged_ready_weak k inst hk hinj hfat r d hadm
  obtain ⟨t₀, ht₀, hR⟩ := hready u₁ h₁
  have e2 : 61 * k + 44 = (61 * k + 20) + 24 := by ring
  rw [e2] at h₂
  obtain ⟨u₂, h₃, h₄⟩ := epochs_split r _ _ _ _ _ h₂
  obtain ⟨t₁, ht₀₁, ht₁, hall⟩ := Count.count_all k inst hk hinj hfat r d hadm a b hU t₀ hR u₂
    (epochs_shift r _ ht₀ _ _ h₃)
  exact FinalRun.final_sight k inst hk hinj hfat r d hadm a b hU t₀ hR t₁ ht₀₁ hall T
    (epochs_shift r _ ht₁ _ _ h₄)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Progress
