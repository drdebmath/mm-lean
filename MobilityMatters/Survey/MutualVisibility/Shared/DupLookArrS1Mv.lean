module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertPostLookMv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): DupLookArrS1Mv

The *Look* of a dodging robot (`mv1`–`mv3`) in case S1, shared by `PhaseCertLookS1Mv.look_arr_s1_mv`
and `PhaseCertLookS1Arr.look_arr_s1_mv'` (one proof).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.4–3.5, Lemma 3.8 | `look_arr_s1_mv_shared` | PROVED (from `post_look_mv`) |
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupLookArrS1Mv

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate

/-- ***Look*s of a dodging robot** (`mv1`–`mv3`: moves to `h2`, `h3`, `u_k`) are safe given the prefix certificate. -/
theorem look_arr_s1_mv_shared :
    LookSafeS1 (fun c => c = cMv1 ∨ c = cMv2 ∨ c = cMv3) := by
  intro k inst hk hinj hfat r d hadm Y a b hS t i hpre hev hidle hcol j hji
  obtain ⟨-, hent, hcase⟩ := hpre t le_rfl
  rcases hcase with ⟨hG, -⟩ | hpost
  · exfalso
    by_cases hab : i = a ∨ i = b
    · rcases (hG i).2 hab with ⟨h | h, -⟩ | ⟨h, -⟩ | ⟨h | h | h, -⟩ <;>
        rcases hcol with hc | hc | hc <;> rw [hc] at h <;> exact absurd h (by decide)
    · push Not at hab
      rcases ((hG i).1 hab.1 hab.2).1 with h | h <;>
        rcases hcol with hc | hc | hc <;> rw [hc] at h <;> exact absurd h (by decide)
  exact PhaseCertPostLookMv.post_look_mv k inst hk hinj hfat r d hadm a b t i
    (fun s hs => (hpre s hs).1) hent hpost hev hidle hcol j hji

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.DupLookArrS1Mv
