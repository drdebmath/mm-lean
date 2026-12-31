module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificateCore
public import MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep

@[expose] public section

/-!
# Shared facts (fat robots, [Bhagat2024Fat]): a held *Look* snapshot persists until the *Compute*

Status: PROVED.  Replaces two identical copies each of `dg_persist`/`al_persist` and
`dg_since`/`al_since` (`PhaseCertArrDodge`, `PhaseCertArrLook`); the old names stay as thin
applications.  The one-step fact they rest on is `Shared.DupDgRstep.dup_rstep` (already shared).
New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| (run level) a held snapshot persists until the *Compute* | `dup_persist` | PROVED |
| (run level) from an idle *Look* at `m`, the snapshot of `m` is held | `dup_since` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.ArrangedInv
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PhaseCertificate
open MobilityMatters.Survey.MutualVisibility.Shared.DupDgRstep

/-- A held snapshot persists until the *Compute*. -/
theorem dup_persist {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k)
    (a' : PlaneAdv k) (cf : Fin k → P × Col) (m : ℕ) (h0 : (r.state m).phase l = .looked a' cf)
    (s : ℕ) (hms : m ≤ s) : (∀ v, m ≤ v → v < s → r.ev v ≠ .compute l) →
      (r.state s).phase l = .looked a' cf ∧ r.posAt s l = r.posAt m l ∧
        colAt r s l = colAt r m l := by
  induction s, hms using Nat.le_induction with
  | base => exact fun _ => ⟨h0, rfl, rfl⟩
  | succ s hs ih =>
    intro h
    obtain ⟨h1, h2, h3⟩ := ih fun v hv hv' => h v hv (by omega)
    rcases DupDgRstep.dup_rstep inst r d hadm s l with ⟨hp, hcc, hp1⟩ | ⟨-, hi, -⟩ | ⟨he, -⟩ |
      ⟨y, q, -, hph0, -⟩ | ⟨y, -, hph0, -⟩
    · exact ⟨hp1.trans h1, hp.trans h2, hcc.trans h3⟩
    · rw [h1] at hi; cases hi
    · exact absurd he (h s hs (by omega))
    · rw [h1] at hph0; cases hph0
    · rw [h1] at hph0; cases hph0

/-- **From an idle *Look* at `m`** to any time before the *Compute*: the snapshot of `m` is held, at
the position and colour of `m`. -/
theorem dup_since {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) (m : ℕ)
    (hev : r.ev m = .look l) (hid : (r.state m).phase l = .idle) (s : ℕ)
    (hnc : ∀ v, m < v → v < s → r.ev v ≠ .compute l) :
    ∀ u, m < u → u ≤ s → (r.state u).phase l = .looked (r.adv m) (r.state m).seen ∧
      r.posAt u l = r.posAt m l ∧ colAt r u l = colAt r m l := by
  have h1 : (r.state (m + 1)).phase l = .looked (r.adv m) (r.state m).seen := by
    change ((r.state m).run _ _ (r.adv m) (r.ev m)).phase l = _
    rw [hev]
    simp only [Assemble.PlaneEvents.EState.run, hid, Function.update_self]
  have h2 : r.posAt (m + 1) l = r.posAt m l ∧ colAt r (m + 1) l = colAt r m l := by
    rcases DupDgRstep.dup_rstep inst r d hadm m l with ⟨hp, hc, -⟩ | ⟨-, -, hp, hc, -⟩ | ⟨he, -⟩ |
      ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · exact ⟨hp, hc⟩
    · exact ⟨hp, hc⟩
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  intro u hu hus
  obtain ⟨g1, g2, g3⟩ := dup_persist inst r d hadm l _ _ (m + 1) h1 u (by omega)
    (fun v hv hv' => hnc v (by omega) (by omega))
  exact ⟨g1, g2.trans h2.1, g3.trans h2.2⟩
end MobilityMatters.Survey.MutualVisibility.Shared.DgSinceCommon
