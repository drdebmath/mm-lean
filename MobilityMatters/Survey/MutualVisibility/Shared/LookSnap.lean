module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv

@[expose] public section

/-!
# Shared fact (fat robots, [Bhagat2024Fat]): the snapshot of an idle *Look*

Status: PROVED.  One reusable lemma replacing six identical copies (`PhaseCertLookS1.look_snap`,
`PhaseCertLookS1Exp.ex_snap`, `PhaseCertLookS1OffSecond.os_snap`, `PhaseCertLookS1OffVdest.vd_snap`,
`PhaseCertOffShared.look_snap`, `PhaseCertS2LookPre.lp_snap`).  New helper, no survey claim.

| source | Lean name | status |
|---|---|---|
| engine reading: the snapshot taken by an idle *Look* at `t` is the configuration at `t` | `look_snap` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Shared.LookSnap

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- The snapshot taken by an idle *Look* at `t` is the configuration at `t`. -/
theorem look_snap {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (adv : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked adv cf) :
    cf = fun j => (r.posAt t j, colAt r t j) := by
  rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
    ⟨-, hp⟩ | ⟨-, -, -, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
  · rw [hph, hidle] at hp; cases hp
  · rw [hph] at hp
    cases hp
    rfl
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he
  · rw [hev] at he; cases he

end MobilityMatters.Survey.MutualVisibility.Shared.LookSnap
