module

public import MobilityMatters.Survey.Gathering.NakaiLineLive4

@[expose] public section

/-!
# Nakai et al., three robots: the line phase gathers

`proof/gathering-lights-async.md` §8, step 3.  **`line_gathers`**: every fair run of the
one-dimensional model that starts in a state satisfying the line invariant (for some record) gathers:
from some time on, all three robots stay on one point.  The record is eventually constant
(`rec_eventually_const`); no mode other than `G` can last forever (`C1_ends`, `C2_ends`, `GPa_ends`,
`C3a_ends`, `C3b_ends`, `GPb_ends`, `A0_ends`); in `G` the robots are on one point.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical

set_option linter.unusedSectionVars false

theorem line_gathers {s : ℕ → S1} (hR : IsRun1 s) {r₀ : Rc} (h0 : LInv (s 0) r₀) :
    ∃ g T, ∀ t ≥ T, ∀ i, (s t).x i = g := by
  obtain ⟨T, hT⟩ := rec_eventually_const hR h0
  have hinv := linv_all hR h0
  have hI : ∀ t ≥ T, LInv (s t) (recL s r₀ T) := fun t ht => by rw [← hT t ht]; exact hinv t
  have hnext : ∀ t ≥ T, upd (s (t + 1)) (recL s r₀ T) = recL s r₀ T := by
    intro t ht
    have h1 := hT (t + 1) (by omega); have h2 := hT t ht
    have e : recL s r₀ (t + 1) = upd (s (t + 1)) (recL s r₀ t) := rfl
    rw [← h2, ← e, h1, h2]
  cases hr : recL s r₀ T with
  | G g =>
    refine ⟨g, T, fun t ht i => ?_⟩
    have := hI t ht; rw [hr] at this; exact (this i).1
  | A0 P Q => exact (A0_ends hR (T := T) (fun t ht => by have := hI t ht; rw [hr] at this; exact this)).elim
  | C1 P Q d => exact (C1_ends hR (T := T) (fun t ht => by have := hI t ht; rw [hr] at this; exact this)).elim
  | C2 P Q d =>
    have hI2 : ∀ t ≥ T + 1, InvC2 P Q d (s t) := fun t ht => by
      have := hI t (by omega); rw [hr] at this; exact this
    obtain ⟨t, ht, hG⟩ := C2_ends hR hI2
    have hu := hnext (t - 1) (by omega)
    rw [hr, show t - 1 + 1 = t by omega, upd_C2_eq] at hu
    obtain ⟨k, hk⟩ := (hI2 t ht).someM
    rw [if_neg (fun h => h k hk), if_pos hG] at hu
    cases hu
  | GPa g =>
    have hIa : ∀ t ≥ T + 1, InvGPa g (s t) := fun t ht => by
      have := hI t (by omega); rw [hr] at this; exact this
    refine (GPa_ends hR hIa (fun t ht hG => ?_)).elim
    have hu := hnext (t - 1) (by omega)
    rw [hr, show t - 1 + 1 = t by omega, upd_GPa, if_pos hG] at hu
    cases hu
  | C3a P Q d => exact (C3a_ends hR (T := T) (fun t ht => by have := hI t ht; rw [hr] at this; exact this)).elim
  | C3b L R => exact (C3b_ends hR (T := T) (fun t ht => by have := hI t ht; rw [hr] at this; exact this)).elim
  | GPb L R => exact (GPb_ends hR (T := T) (fun t ht => by have := hI t ht; rw [hr] at this; exact this)).elim

end MobilityMatters.Survey.Gathering.Nakai
