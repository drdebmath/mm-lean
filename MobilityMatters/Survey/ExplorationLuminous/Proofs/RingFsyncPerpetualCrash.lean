module

public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetualCrash
public import MobilityMatters.Survey.ExplorationLuminous.Models.RingFsyncPerpetual

@[expose] public section

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

/-!
# The obligations of `exploration-luminous`: RingFsyncPerpetualCrash

Moved verbatim from `Survey/ExplorationLuminous/Proofs.lean` on 13 Nov 2026 (stage 3 of the
split of the graph-robot engine by assumption, `ownscratch/assumption-split-3/`), in the same
namespace, so every full name is unchanged; `Proofs.lean` imports this file.  This file holds
the crash budget of the variant `ring-fsync-perpetual-crash`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Proofs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphRobots
open MobilityMatters.Survey.ExplorationLuminous.Models

/-- **The crash budget is a parameter of the variant**: the variant "Rings, FSYNC,
perpetual, up to `f` crashes" has the budget `1`, and the fault-free variants have the
budget `0`.  The instance says nothing about the faults. -/
theorem model_ring_fsync_perpetual_crash_budget :
    axes_ring_fsync_perpetual_crash.crashes = 1 ∧ axes_ring_fsync_perpetual.crashes = 0 :=
  ⟨rfl, rfl⟩

end MobilityMatters.Survey.ExplorationLuminous.Proofs
