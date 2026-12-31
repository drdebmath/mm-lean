module

public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Async
public import MobilityMatters.Survey.Dispersion.AsyncLinearTimeBridge

@[expose] public section

/-!
# Dispersion in `O(k)` epochs with `O(log (k + Δ))` bits over `model_async` (hub tasks 415, 500)

[Pattanayak2025OptimalAsync] Thm 2 p. 19 (rooted start; the arbitrary start is sketched in §6
p. 20): dispersion in `O(k)` epochs with `O(log (k + Δ))` bits per agent in ASYNC.  The row
`async_3` (arbitrary starts, as generated) is NOT FORMALISED: coordinator ruling of 20 Nov 2026 on
hub task 509, whose notes record the obstacle (three attempts): [Pattanayak2025OptimalAsync] §6
p. 19-20 is a sketch that does not handle foreign DFS trees settling on vacated or scout-absent
nodes (the view shows co-located lights only, no whiteboard), and [Kshemkalyani2025Almost] §8.2
p. 21-22 needs an extra port-labelling assumption absent from `model_async` and gives
`O(k log k)` epochs.  What is proved here is the conditional reduction of the row to the
certificate `LinearCert` of one rule.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg 5, Thm 2 p. 19, §6 p. 20 (arbitrary starts: sketch): a rule with `LinearCert` | — (hub task 509, cancelled) | NOT FORMALISED |
| engine bridge (no source) | `AsyncLinearTimeBridge.async_3_of_linearCert` (hub task 508) | PROVED (CONDITIONAL: `LinearCert`) |
| [Pattanayak2025OptimalAsync] Thm 2 (row `async_3`) | `obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert` | PROVED (CONDITIONAL: some rule has `LinearCert`) |
| [Pattanayak2025OptimalAsync] Thm 2 (row `async_3`), unconditional | — | NOT FORMALISED |

Program: `AsyncLinearTimeBridge.toProgram` of the certified rule (one control state, `ds` data
values, a register).  Constants: those of `LinearCert` (`C·k + C` epochs, `C·log₂ (k + D) + C`
register bits) plus `⌈log₂ (ds·(D + 1))⌉` and the identifier charge `⌈log₂ k⌉`.  Readings (audit
#197): async = fair SSYNC with atomic Look-Compute-Move (A1: the bound certifies SSYNC only), time
in epochs, stabilisation goal, `D` for `Δ`, co-located reads (N1), ids `[0, k)`, arbitrary starts.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncLinearTimeCore

open MobilityMatters.Formalization
open MobilityMatters.Survey.Dispersion.Models

/-- **Row `async_3`, conditionally** ([Pattanayak2025OptimalAsync] Thm 2): if some rule disperses
every fair run from an arbitrary start in `O(k)` epochs with `O(log (k + D))` register bits
(`LinearCert`), then one uniform program disperses every admitted instance of `model_async` within
`O(k)` epochs, with `O(log (k + D))` bits.  The hypothesis is NOT FORMALISED (hub task 509). -/
theorem obligation_Pattanayak2025OptimalAsync_async_3_of_linearCert
    (h : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : AsyncLinearTimeSpec.ARule ds)
      (init : ∀ D, AsyncLinearTimeSpec.AMem ds D) (C : ℕ),
      AsyncLinearTimeSpec.LinearCert ds rule init C) :
    Claims.dispersion.obligation_Pattanayak2025OptimalAsync_async_3 model_async
      model_async_assumptions := by
  obtain ⟨ds, hds, rule, init, C, hC⟩ := h
  exact AsyncLinearTimeBridge.async_3_of_linearCert ds hds rule init C hC

end MobilityMatters.Survey.Dispersion.AsyncLinearTimeCore
