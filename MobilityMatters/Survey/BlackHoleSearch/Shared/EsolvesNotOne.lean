module

public import MobilityMatters.Papers.BlackHoleEmerging

@[expose] public section

/-!
# Teams of at most one agent fail with an eventually-emerging black hole

Shared helper (cleanup task 5101). It replaces the two identical proof copies in

* `Survey/BlackHoleSearch/GeneratedEmerging.lean` (`GeneratedEmerging.esolves_not_one`),
* `Survey/BlackHoleSearch/Rows/EmergingSync.lean` (`RowsEmergingSync.esolves_lt_two`).

The old names stay as thin applications of `Shared.EsolvesNotOne.esolves_not_one`.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| helper (lower half of the emerging black hole rows) | `Shared.EsolvesNotOne.esolves_not_one` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Shared.EsolvesNotOne

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel MobilityMatters.Papers.BlackHoleSyncModel
open MobilityMatters.Papers.BlackHoleEmerging

/-- **No agent, or one agent, fails with an eventually-emerging black hole**: a black hole that
is there from time `0` is the initial one (`erun_zero`), and one agent never suffices for it
(`sync_one_agent_fails`). -/
theorem esolves_not_one {V : Type} [DecidableEq V] {D : ℕ} (G : PortGraph V D) (hG : NoLoops G)
    (P : SProtocol ℕ ℕ D) (h u v : V) (hu : u ≠ h) (hv : v ≠ h) (huv : u ≠ v) (k : ℕ)
    (hk : k < 2) : ¬ ESolves G h P k := by
  rintro ⟨hk0, hall⟩
  interval_cases k
  obtain ⟨b, hb, hf⟩ := sync_one_agent_fails G hG P h u v hu hv huv
  apply hf
  refine ⟨by norm_num, ?_⟩
  obtain ⟨T, hT⟩ := hall b 0 (fun e => absurd e hb)
  exact ⟨T, by rwa [erun_zero (net G) P b h hb T] at hT⟩

end MobilityMatters.Survey.BlackHoleSearch.Shared.EsolvesNotOne
