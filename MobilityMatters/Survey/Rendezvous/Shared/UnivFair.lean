module

public import MobilityMatters.Common.Schedule

@[expose] public section

/-!
# The fully synchronous schedule is fair (shared by the Rendezvous async files)

Hub task #6553 (cleanup).  The proof was repeated in `AsyncNodeOnly`, `AsyncSanity` and
`Rows.AsyncAnonymousImpossible`; those files now apply `Shared.UnivFair.univ_fair`.

| source | Lean | status |
|---|---|---|
| the schedule that activates every agent in every round is fair | `univ_fair` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Shared.UnivFair

/-- The fully synchronous schedule (every agent active in every round) is fair. -/
theorem univ_fair {A : Type} :
    MobilityMatters.Schedule.RoundSchedule.Fair (A := A) (fun _ => Set.univ) :=
  fun _ t => ⟨t, le_rfl, Set.mem_univ _⟩

end MobilityMatters.Survey.Rendezvous.Shared.UnivFair
