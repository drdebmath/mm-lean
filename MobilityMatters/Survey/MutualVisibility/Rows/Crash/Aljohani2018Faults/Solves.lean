module

public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoBridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoLine
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoClear
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoCls
public import MobilityMatters.Survey.MutualVisibility.Rows.Crash.Aljohani2018Faults.TwoLimit

@[expose] public section

/-!
# Mutual visibility, variant `crash`: our repaired program solves the goal

Hub task 2994, split from 1720.  The program is **our own repaired program** `ProgramTwo.alProgramTwo`
(task 6921), after [Aljohani2018Faults] Algorithms 1-3 (pp. 37-43), not the printed one: the printed
rule, read literally, does not stop (`ProgramTwo.lean`).  The obligations are proved in tasks 6938 to
6943.

| source | Lean | status |
|---|---|---|
| own program, all obligations of the design | `alTwo_obligations` | PROVED |
| own program, after Sect. 5 (pp. 43-48) | `alTwo_solves_all` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Solves

open MobilityMatters.Formalization
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.ProgramTwo

/-- **All obligations of the design hold** for our repaired program. -/
theorem alTwo_obligations : Obligations :=
  ⟨bridge_stmt, line_stmt, corner_step, clear_step, apart_step, cls_step, limit_stmt⟩

/-- **Our repaired program solves the goal** of `model_crash` on every world with at least three
robots. -/
theorem alTwo_solves_all (w : model_crash.World) (h : 3 ≤ model_crash.team w) :
    model_crash.Solves ⟨alProgramTwo, alProgramTwo_admissible⟩ w :=
  alTwo_solves alTwo_obligations w h

end MobilityMatters.Survey.MutualVisibility.Crash.Aljohani2018Faults.Solves
