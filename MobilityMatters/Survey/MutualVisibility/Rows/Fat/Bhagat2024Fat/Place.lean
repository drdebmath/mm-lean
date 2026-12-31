module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceAlign
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceDodge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceMv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PlaceHBlockDesign

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): one more robot placed on `S(t)` (S3)

Piece S3 of hub task #3401 (plan of #3395/#924), [Bhagat2024Fat] §3.4 and §3.7, Lemmas 3.6-3.9
(pp. 89-92), program `bhagatProg` with deviations (viii)-(xv).  `place_step`: after the pivots are
ready at `t₀`, at a time `t` at which some robot is not yet placed and FreeSpaceChecking succeeds on
some side (`FreeAt`), within `41` epochs one more robot is placed (`vertex` or `expand moving`).
Form of design #6243 (22 Dec 2026): `PlaceHBlockDesign.place_step_of` from `PlaceAlign.align_step` (17
epochs), `PlaceDodge.dodge_start` (5) and `PlaceMv.mv_finish` (10), all three proved.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.6-3.9 (a robot reaches `S(t)` in O(1) rounds) | `place_step` | PROVED (for `bhagatProg`, within 41 epochs) |

The theorem is about the program with the repaired selection rule `Program.AlignSel` (deviation (xv),
#6387).  For the rule before that repair the statement failed on a run with 1029 robots (numerical, not
formalised in Lean; notes of #3417 and #3599).

No survey row is stated here.  Import closure over 60 files: waived on 22 Dec 2026 for importers of
`PhaseCertificate`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Place

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: `m + n` consecutive epochs are `m` epochs followed by `n` (as `PivotsS2.ep_split`). -/
theorem pl_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper: epochs go forward in time (as `PivotsS2.ep_le`). -/
theorem pl_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (pl_ep_le r C m u t hr)

/-- **One more robot placed within 41 epochs while there is free space** ([Bhagat2024Fat]
Lemmas 3.6-3.9). -/
theorem place_step
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hfree : FreeAt r t) :
    ∀ T, r.EpochsOn d.crashedᶜ 41 t T → ∃ t', t ≤ t' ∧ t' ≤ T ∧ placed r t < placed r t' := by
  have hO : ∀ (k : ℕ) (inst : PlaneInstance k), 3 ≤ k → Function.Injective inst.start →
      FatConfig inst.start → ∀ (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r),
      RunAdmitted bhagatProg inst r d → ∀ (a b : Fin k) (t₀ : ℕ), Arranged.ArrangedReady r a b t₀ →
      ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b := by
    intro k inst hk hinj hfat r d hadm a b t₀ hR t l hl
    obtain ⟨x, y, _, _, h, ho⟩ := PhaseCertLiveEpoch.live_cert k inst hk hinj hfat r d hadm a b t₀ hR.1
    rcases h.only t l hl with rfl | rfl <;> rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  exact PlaceHBlockDesign.place_step_of
    (fun k inst hk hinj hfat r d hadm a b t₀ hR => PlaceAlign.align_step k inst hk hinj hfat r d hadm a b
      (hO k inst hk hinj hfat r d hadm a b t₀ hR) t₀ hR)
    (fun k inst hk hinj hfat r d hadm a b t₀ hR t₁ ht₁ s hs => PlaceDodge.dodge_start k inst hk hinj hfat
      r d hadm a b (hO k inst hk hinj hfat r d hadm a b t₀ hR) t₀ hR t₁ ht₁ s hs)
    PlaceMv.mv_finish k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt hfree

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Place
