module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Arranged
public import MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandQuietTurn
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.ExpandQuietGrow

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): from a quiet configuration an expansion frees space within 20 epochs (S4)

Piece of hub task #3418 (`Expand.expand_step`, [Bhagat2024Fat] §3.5, Lemmas 3.10-3.14, pp. 92-93).
`expand_step` is proved from three pieces by the colours at the time `t` (no free space, some robot
not placed): an expansion in progress (`ExpandRun`), a placement in progress (`ExpandPlacing`),
or quiet (`ExpandQuiet`).  `expand_quiet`: each pivot shows `pivot` or `prefree` and no robot has a moving colour at `t`; within 20 epochs one more robot is placed or FreeSpaceChecking succeeds (`FreeAt`): both pivots turn `expansion` (`pivotRule`, `NoMoving`, no `FreeS`), the `vertex` robots move to the doubled circle (`vertexRule`, `expand moving`, `vertex`), the pivots follow (`expRule`, `pivot expand moving`, `expanded`, `pivot`), then `ExpandGeom.doubled_free`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.10-3.14 (an expansion in O(1) rounds frees space) | `expand_quiet` | PROVED |

Status (hub task #3504, 23 Dec 2026): `expand_quiet` PROVED from two stages (4 + 16 = 20 epochs;
helpers `eq_ep_split`, `eq_ep_le`, and `Arranged.placed_mono`), both proved:
`ExpandQuietTurn.turn_step` (#3629, Lemma 3.10: a pivot turns `expansion`, or a robot is placed, or
`FreeAt`) and `ExpandQuietGrow.grow_step` (#3630, Lemmas 3.11-3.14: a started expansion frees space).
The import closure is over 60 files, as is that of `Arranged`, which the statement imports.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuiet

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Arranged

/-- Helper: `m + n` consecutive epochs are `m` epochs followed by `n` (as `Place.pl_ep_split`). -/
theorem eq_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t :=
    MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit.ep_ep_split r C

/-- Helper: epochs go forward in time (as `Place.pl_ep_le`). -/
theorem eq_ep_le {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m s t : ℕ), r.EpochsOn C m s t → s ≤ t
  | 0, _, _, h => h
  | m + 1, _, t, ⟨u, hu, hr⟩ => hu.1.trans (eq_ep_le r C m u t hr)

/-- **Quiet start: an expansion frees space within 20 epochs** ([Bhagat2024Fat] Lemmas 3.10-3.14). -/
theorem expand_quiet
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (a b : Fin k) (hU : ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b)
    (t₀ : ℕ) (hR : Arranged.ArrangedReady r a b t₀)
    (t : ℕ) (ht : t₀ ≤ t) (hlt : placed r t < k - 2) (hnf : ¬ FreeAt r t)
    (hq : (colAt r t a = cPivot ∨ colAt r t a = cPrefree) ∧
      (colAt r t b = cPivot ∨ colAt r t b = cPrefree) ∧ ∀ l, colAt r t l ∉ movingS) :
    ∀ T, r.EpochsOn d.crashedᶜ 20 t T →
      ∃ t', t ≤ t' ∧ t' ≤ T ∧ (placed r t < placed r t' ∨ FreeAt r t') := by
  intro T hT
  have h20 : r.EpochsOn d.crashedᶜ (4 + 16) t T := by simpa using hT
  obtain ⟨u, h1, h2⟩ := eq_ep_split r _ 4 16 t T h20
  have l1 := eq_ep_le r _ 4 t u h1
  have l2 := eq_ep_le r _ 16 u T h2
  obtain ⟨t₁, ht₁, ht₁', hA⟩ := ExpandQuietTurn.turn_step k inst hk hinj hfat r d hadm a b hU t₀ hR t ht hlt
    hnf hq u h1
  rcases hA with hp | hf | hE
  · exact ⟨t₁, ht₁, by omega, Or.inl hp⟩
  · exact ⟨t₁, ht₁, by omega, Or.inr hf⟩
  by_cases hp : placed r t < placed r t₁
  · exact ⟨t₁, ht₁, by omega, Or.inl hp⟩
  by_cases hf : FreeAt r t₁
  · exact ⟨t₁, ht₁, by omega, Or.inr hf⟩
  have heq : placed r t₁ = placed r t :=
    le_antisymm (not_lt.mp hp) (placed_mono r d hadm t t₁ ht₁)
  obtain ⟨t₂, ht₂, ht₂', hB⟩ := ExpandQuietGrow.grow_step k inst hk hinj hfat r d hadm a b hU t₀ hR t₁
    (ht.trans ht₁) (heq ▸ hlt) hf hE u T ht₁' h2
  rcases hB with hB | hB
  · exact ⟨t₂, ht₁.trans ht₂, ht₂', Or.inl (heq ▸ hB)⟩
  · exact ⟨t₂, ht₁.trans ht₂, ht₂', Or.inr hB⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ExpandQuiet
