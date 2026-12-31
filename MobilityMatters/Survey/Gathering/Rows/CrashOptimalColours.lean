module

public import MobilityMatters.Survey.Gathering.Rows.Crash

@[expose] public section

/-!
# Zero-colour optimality for gathering with crashes, on legal starts (hub task 1916)

| tracker row | theorem | status |
|---|---|---|
| `obligation_optimal_colours_crash_at_model` | `obligation_optimal_colours_crash` | PROVED |
| its class, `obligation_optimal_colours_crash_at_model_inhabited` | `optimal_colours_crash_inhabited` | PROVED |

The model is the generated SSYNC variant `model_crash`, the class is `legalCrashStart` (at most one
multiplicity point, [Pattanayak2019Crash] §2).

* The generated row is the claim "at most `0` colours on the class"
  (`Formalization/Claims/Gathering/Crash.lean`). It has the same type as the bound row
  `obligation_Pattanayak2019Crash_crash_3_at_model`, so this file only re-exports the theorem of
  `Rows/Crash.lean` (hub task 771, [Pattanayak2019Crash] Thm 2). No sibling model is involved.
* The lower half of the optimality, `0 ≤` the number of colours, is trivial and is not part of the
  generated statement.
* Witness of the class: `RowsCrash.world3`, three robots at three distinct points of a line.

Deviations: those declared in `Rows/Crash.lean`; none is added here.
-/

namespace MobilityMatters.Survey.Gathering.RowsCrashOptimalColours

/-- The class of the row is inhabited: the model admits three robots at three distinct points. -/
theorem optimal_colours_crash_inhabited :
    Claims.gathering.obligation_optimal_colours_crash_at_model_inhabited :=
  RowsCrash.crash_3_inhabited

/-- **Row `obligation_optimal_colours_crash`**: one program with `0` colours gathers the correct
robots from every legal start of `model_crash`. -/
theorem obligation_optimal_colours_crash :
    Claims.gathering.obligation_optimal_colours_crash_at_model :=
  RowsCrash.obligation_Pattanayak2019Crash_crash_3

end MobilityMatters.Survey.Gathering.RowsCrashOptimalColours
