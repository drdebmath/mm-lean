module

public import MobilityMatters.Assemble.Plane.EventCore

@[expose] public section

/-!
# Shared plane fact: splitting a sum of epochs

Status: PROVED.  One reusable lemma replacing seven identical copies
(`ExpandPlacing.ep_ep_split`, `ExpandPlacingAlign.epa_ep_split`,
`ExpandQuiet.eq_ep_split`, `ExpandRun.er_ep_split`, `PivotsS1.s1_ep_split`,
`PivotsS2.ep_split`, `Place.pl_ep_split`).  The old names stay as thin
applications.  New helper, no paper attribution, no survey claim.

| source | Lean name | status |
|---|---|---|
| `r.EpochsOn C (m + n) s t` splits at some `u` | `ep_ep_split` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit

open MobilityMatters.Assemble.Plane

/-- `m + n` consecutive epochs on `C` are `m` epochs followed by `n` epochs,
for some intermediate time `u`. -/
theorem ep_ep_split {k : ℕ} {axes : PlaneAxes} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (C : Set (Fin k)) :
    ∀ (m n s t : ℕ), r.EpochsOn C (m + n) s t → ∃ u, r.EpochsOn C m s u ∧ r.EpochsOn C n u t
  | 0, n, s, t, h => ⟨s, (le_refl s : s ≤ s), by simpa using h⟩
  | m + 1, n, s, t, h => by
    rw [Nat.add_right_comm] at h
    obtain ⟨u, hu, hr⟩ := h
    obtain ⟨v, h1, h2⟩ := ep_ep_split r C m n u t hr
    exact ⟨v, ⟨u, hu, h1⟩, h2⟩

end MobilityMatters.Survey.MutualVisibility.Shared.EpEpSplit
