module

public import MobilityMatters.Survey.ExplorationLuminous.Proofs.RingObliviousAsyncStop

@[expose] public section

/-! # The obstruction of the old generic model (retired 12 Nov 2026)

This file documented that the generic graph model, which read termination as a *stopped
internal state*, could not express the view-dependent stopping of an oblivious robot: on any
ring larger than the team its terminating goal failed (`not_solves`, `no_uniform_solution`), for
the shape of the model.  The variant `ring-oblivious-fsync-stop` was moved to the paper's ring
semantics for that reason (6 Nov 2026).  Since defect queue item 32 the generic engine reads
termination on the configuration (every node visited, and the configuration eventually
constant), so the obstruction no longer holds and the two theorems are withdrawn. -/

namespace MobilityMatters.Survey.ExplorationLuminous.ObliviousFsyncObstruction

end MobilityMatters.Survey.ExplorationLuminous.ObliviousFsyncObstruction
