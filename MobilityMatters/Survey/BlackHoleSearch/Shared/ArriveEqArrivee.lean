module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Shared helper: `arrive` reads only the entry port of the view (hub #4877)

`arrive_entry_only` is the proof common to the three former copies of `arrive_eq_arriveE`
(`TokensFMovesInv`, `TokensMovesSafeInv`, `TokensPortsConfig`); each of those files defines its
own `arriveE e m := arrive ⟨0, e, fun _ => 0, 0⟩ m` and keeps its old name as a thin application.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), Alg. 1 (p. 32), arrival bookkeeping.

| source | Lean name | status |
|---|---|---|
| arrival bookkeeping reads only the entry port | `arrive_entry_only` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
open MobilityMatters.Assemble.BlackHole

/-- `arrive` on a view depends only on the view's entry port. -/
theorem arrive_entry_only (v : NView) (m : Mem) :
    arrive v m = arrive ⟨0, v.entry, fun _ => 0, 0⟩ m := by
  cases m with
  | mk map trace pending sr1 sr2 dang1 flag abort ex stk => cases pending <;> rfl

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
