# Native line upper bounds: deadline units repaired

## Status

The existing wireless upper **3** and face-to-face upper **9** now have full-world
exports into their generated models, for every fixed team k ≥ 2. Four already
counted source upper rows gain native backend exports. The row total stays **55**;
there is no new algorithm, doubling analysis or lower-bound result. A subsequent
C1 inventory audit separately registered the already existing wireless upper as
its own canonical owner, distinct from the obstruction; this is not a new
mathematical result. See `verify/obligation-ownership-links.md`.

Files: `MobilityMatters/Survey/EvacuationLineNative/{Plan,Physical,F2F,Wireless,Contract}.lean`.

## The model defect and exact repair

Before this change, `Assemble/Search.lean` interpreted line evacuation/all's
claimed competitive multiplier T as an **absolute** deadline. A bound 3 means
arrival by 3D, not by 3, when the exit is distance D from the common origin.

`taskStrategy` now changes only the task-local deadline when the exact four-way
match is evacuation/all/line/equal-speeds. It supplies T*dist(start,hidden) to
`TaskWithin`; the chosen algorithm itself is never modified or selected after the
world. `Contract.only_deadline` proves equality to a record update of only T.
The original trajectories, team, reports, coins and distribution are preserved.
The native cost remains expectation of the **original ratio T**, not of T*D.
World/algorithm types, admissibility, admission, untimed goal, natural resource
fields and all assumption strings remain unchanged.

The repair also changes deadline units of other equal-speed line/all variants
(e.g. sender/receiver and crash), but certifies no source algorithm for them.
It deliberately leaves distinct-speed offline normalization unresolved. Disk,
linear-search, weighted and rays behavior are unchanged by explicit definitional
regressions. Linear search and weighted evacuation must not be double-scaled.
Rays remain a separate generated-model blocker. Two old disk/search proof steps
now explicitly normalize the unchanged helper before using their original proofs.

## Source and domain

Independent source/model inspection used the local papers:

- Baeza-Yates–Schott 1995, §2.2, pp. 144–145: unknown D, wireless 3D/V and
  contact-only 9D/V; not absolute constants independent of D.
- Chrobak et al. 2015, §§1.1–2.2, pp. 166–168: unknown d ≥ 1, unit speed,
  contact-only communication; simultaneous group arrival by 9d.
- Bampas et al. 2019, §2, p. 321: normalized exits |p| ≥ 1, ratio v*t/|p|;
  this export is the **v=1, two-robot** specialization.

The native `DomainOk.line` requires horizontal hidden points, common start zero,
line domain and actual exit membership. `LineExit x` is |x| ≥ 1. Thus the native
bridges retain the existing normalized-domain restriction; they do not prove
Baeza-Yates–Schott's stronger all-D>0 result or transcribe its distinct
slowdown-and-fetch protocol. The strict |x|>1 convention in another lower-bound
source does not enter these upper proofs.

The hidden-distance expression is used **only in specification-side scoring**,
not in movement or pre-world algorithm choice. Auxiliary native fields such as
radius are arbitrary and ignored. No convenient embedded-world slice replaces
the original world type. The separate native lower bridge now holds every auxiliary fixed and compares
legal exits ±2, deriving actual pre-discovery agreement without extending to
invalid targets. See `verify/line-native-wireless-lower.md`. Tying auxiliary
radius to target data would need care in any comparison across distances.

## Concrete reuse and quantifiers

`Plan.nativePlan` embeds the existing real-valued paths on the horizontal axis.
`Physical.native_admissible` supplies all eight native clauses from proved
origin, unit speed and appropriate native communication. It does not assume
success or the claimed numerical ratio. Both concrete source-program identities
are `rfl`, including reports, coins and cost declaration.

- Wireless uses existing `WirelessClonedUpper.clonedPos`, retaining both original
  directions for k ≥ 2. Its existing causal theorem gives an actual discovery in
  either world if positions differ. That becomes native `Found`; wireless learning
  is only forward-time and is valid even though the native relation uses first-world
  paths. No exit dependence precedes actual discovery.
- F2F uses the synchronized, exit-independent doubling path. Native communication
  follows because unequal positions in different worlds are impossible. It does
  not rely on a weaker history-factorization predicate or assume a meeting theorem.
  Existing reach/speed estimates are reused, not reproved.

For every fixed k ≥ 2, one admissible algorithm of exactly k robots precedes
universal world quantification. Admissibility and timed success hold even on native
worlds with different teams; the original admission still requires world.k=k.
The separate untimed goal uses that admission to establish its team conjunct.
Every positive world team remains available, and each k-solver has an explicit
admitted successful world. Both real cost theorems quantify over **all** worlds,
not just admitted ones.

Wireless has simultaneous arrival at 3D; F2F has one common arrival time ≤9D.
These are **arrival**, not permanent occupancy, explicit halting or stopping.
Exact declared cost does not assert optimality or a computed first-hit makespan.

## Endpoints

Under `Survey.EvacuationLine.Native`:

- `Wireless.nativeModelLineWirelessUpper3 k hk` and `F2F.nativeModelLineF2Fupper9 k hk`
  are exact-team RClaims with real upper 3 and 9 respectively.
- `Wireless.sourceUpperBY1995_line_wireless_0`,
  `Wireless.sourceBampas2019Speeds_line_wireless_1`,
  `F2F.generatedClaims_BaezaYates1995Parallel_line_f2f_0`, and
  `F2F.generatedClaims_Chrobak2015GroupSearch_line_f2f_1` discharge the original
  generated upper obligations, selecting two robots for those fixed-source exports.
- `uniform_solver`, `simultaneous_arrival`, `solver_cost`, `nonvacuous` in each
  namespace expose the stronger parametric/full-world facts.

The hand-written lower endpoints remain valid, now sharing the two-actual-run
core. Native wireless lower and derived optimality are separately proved in
`verify/line-native-wireless-lower.md`, not inferred automatically from these
upper bridges. Integer-target lower-order-term, distinct-speed and rays questions
remain separate.

## Verification

Targeted one-worker Lean checks pass for the repaired assembler, all five new
modules, source/axiom exports and the relevant disk/search regressions.
New native endpoints and contract invariants use only standard axioms, no
`sorryAx`. The assembler retains two pre-existing style-linter warnings; no new
native-module warning is suppressed. Two independent final read-only Sol referees
approved the full-world semantics, concrete information flow and source limits,
following the independent source/unit audit. A final small refactor shares the
already reviewed physicality constructor across both adapters, with the same
source-program equality and rechecked endpoints.

These are cached-dependency targeted checks, not a clean transitive build or
historical source-certificate refresh. Whole-project canonical ownership and
source-fidelity audits remain open.
