module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.LinearTimeBridge

@[expose] public section

/-!
# A certificate reduction for linear-time synchronous dispersion (hub tasks 416 and 497)

[Kshemkalyani2025Almost] Thm 8.1 p. 21 states that dispersion from arbitrary starts takes
`O(k)` synchronous rounds and `O(log(k + Δ))` bits per agent. Section 8.1 sketches combining
rooted covering DFS with the subsumption of [Kshemkalyani2021NearOptimal] Thm 1.1 p. 2.
The concurrent merge protocol for trees with oscillating settlers and its linear round
bound were, at the time of this reduction (hub tasks 416 and 497), unformalised. The three
attempts are recorded in task 589, which the coordinator cancelled on 21 Nov 2026. The
research half is now supplied unconditionally by
`SyncLinearSettle.exists_syncLinearCert_unconditional` (hub task 1181), so the unconditional
bound statement of the row is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model`;
the theorem in this file remains the certificate-dependent reduction.

| source | Lean name | status |
|---|---|---|
| [Kshemkalyani2025Almost] Thm 8.1 p. 21 (certificate interface) | `LinearTimeSpec.SyncLinearCert` (hub task 587) | DEFINED |
| engine bridge | `LinearTimeBridge.base_6_of_syncLinearCert` (hub task 588) | PROVED (CONDITIONAL on `SyncLinearCert`) |
| [Kshemkalyani2025Almost] Thm 8.1 p. 21 (reduction) | `obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert` | PROVED (CONDITIONAL on the existence of a certified rule) |
| [Kshemkalyani2025Almost] Thm 8.1 p. 21 (row `base_6`, arbitrary starts) | `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model` | PROVED for the generated row, by feeding `SyncLinearSettle.exists_syncLinearCert_unconditional` (hub task 1181) into the reduction above; the printed algorithm is NOT FORMALISED |

Given a certificate, `LinearTimeBridge.toProgram` implements its rule with one control state,
`ds` data values and a register. The certificate bounds time by `C·k + C` and register bits by
`C·log₂(k + D) + C`. The bridge also counts the used (state, data, entry) tuples and the
identifier charge `⌈log₂ k⌉`. In audit #198, the engine's degree bound `D` stands for `Δ`,
labels lie in `[0, k)` in place of the source's polynomial label range, and time measures
dispersion followed by frozen positions. The bridge exposes pre-compute co-located lights
(finding N1), through which a rule can coordinate synchronous updates across co-located
agents. The certificate quantifies over arbitrary starts with all agents active each round.
-/

namespace MobilityMatters.Survey.Dispersion.LinearTimeCore

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- If a rule has a synchronous linear-time certificate for arbitrary starts, its uniform
program meets the generated `base_6` row over `model_base`.  The unconditional bound
statement is `MobilityMatters.Survey.Dispersion.GeneralStartLinear.obligation_Kshemkalyani2025Almost_base_6_at_model` (hub task 1181). -/
theorem obligation_Kshemkalyani2025Almost_base_6_of_syncLinearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      LinearTimeSpec.SyncLinearCert ds rule init C) :
    Claims.dispersion.obligation_Kshemkalyani2025Almost_base_6 model_base
      model_base_assumptions := by
  obtain ⟨ds, hds, rule, init, C, hC⟩ := h
  exact LinearTimeBridge.base_6_of_syncLinearCert ds hds rule init C hC

end MobilityMatters.Survey.Dispersion.LinearTimeCore
