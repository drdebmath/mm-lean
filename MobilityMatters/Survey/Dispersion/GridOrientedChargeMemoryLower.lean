module

public import MobilityMatters.Survey.Dispersion.Models.GridOriented
public import MobilityMatters.Formalization.Claims.Dispersion.GridOriented
public import MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

@[expose] public section

/-!
# Memory lower bound for dispersion on oriented grids: the identifier charge

| Source | Declaration | Status |
| --- | --- | --- |
| Kshemkalyani2020Grids, Table 2 (PDF p.3, Omega(log k)) and p.26; argument of Augustine2018Tradeoffs, Thm 2 (PDF p.6); Kumar2026Grid p.21 | `obligation_lb_Kshemkalyani2020Grids_grid_oriented_1` | PROVED over the generated model `model_grid_oriented` by the identifier charge |

**Where the bound comes from.** The bound holds by the identifier charge: the stored
identifier IS the bound. The generated counted model charges every program that reads
the agents' labels (labels `< k`) `Nat.clog 2 k` bits (`labelCharge`, the cited engine
finding), and `Nat.log2 k ≤ Nat.clog 2 k`. Symmetry forces any program that solves every
admitted instance to read labels: on the admitted 2 x 2 grid with two co-located agents
(`count = k-le-n`, `initial = arbitrary`, anonymous nodes), a label-blind synchronous
program moves them identically, so it never disperses them
(`CrashGridLabelSymmetry.not_labelBlind`). Hence every solving program pays
`Nat.clog 2 k ≥ log2 k` bits on the admitted square grids of side `2^N` with `k = 2^N`
agents, an unbounded family (`CrashGridLabelSymmetry.needsOmega_log`). This is
Kumar2026Grid's reading, p.21: "the Omega(log k) memory lower bound needed just to give k
agents distinct identifiers". It is the paper's identifier counting convention, not a
formalisation of Augustine's pigeonhole argument over arbitrary memory encodings.

The proof is `CrashGridLabelSymmetry.needsOmega_log` applied to the generated axes
`axes_grid_oriented`; the statement is the generated definition applied to the generated model,
unchanged. The axis `orientation = oriented` is recorded by the engine but read by no meaning (GA-ports), so this is the same theorem as the unoriented row; the lower bound does not depend on orientation.

Non-vacuity evidence (cited, not imported, to keep the import closure small):
`MobilityMatters.Survey.Dispersion.UniformRotorSolver.solver_grid_oriented` supplies a program
solving every admitted instance of `model_grid_oriented`.
-/

namespace MobilityMatters.Survey.Dispersion.GridOrientedChargeMemoryLower

open MobilityMatters.Survey.Dispersion.CrashGridLabelSymmetry

/-- `Omega(log k)` memory over `model_grid_oriented`, by the identifier charge. -/
theorem obligation_lb_Kshemkalyani2020Grids_grid_oriented_1 :
    Claims.dispersion.obligation_lb_Kshemkalyani2020Grids_grid_oriented_1
      MobilityMatters.Survey.Dispersion.Models.model_grid_oriented rfl :=
  needsOmega_log MobilityMatters.Survey.Dispersion.Models.axes_grid_oriented rfl rfl rfl rfl rfl

end MobilityMatters.Survey.Dispersion.GridOrientedChargeMemoryLower
