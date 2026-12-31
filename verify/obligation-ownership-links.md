# Bounded C1: ten source/obligation/backend ownership joins

## Status and counting

Current explicit inventory: **25 canonical owners**, up from 24 by registering
one previously proved, separately unowned upper algorithm. **55 discharged rows
remain 55**. Neither new mathematics nor an additional obligation is claimed.

Ten cached catalogue source records and ten generated declarations now have
explicit native theorem/model links across five owners. These are **inventory
joins only**, not proof, declaration-existence, source-fidelity or freshness
certificates. All linked entries retain `OWNERSHIP_ONLY` and empty top-level
`source_ids`. Historical source-certificate payloads remain unchanged from HEAD;
no source-certification counter is increased.

The full stored `data/work-registry.json` remains a historical snapshot (17 owners,
no obligation links). This increment does not pretend to regenerate that registry
through unrelated stale-source gates. Current validation is available from:

```
python3 scripts/build_work_registry.py --check-ownership
```

A later successful full registry build will serialize the same validated structure
under its existing `result_ownership` field. The input metadata and live output,
not the historical snapshot, contain this increment.

## Missing independent upper owner

`wireless-line-opposite-direction-upper` now designates
`WirelessClonedUpper.cloned_real_exact` as its canonical upper witness. It owns
native upper-three, declared-cost-three and the two BY/Bampas upper exports.
The older `EvacuationLine.line_wireless_result` is retained as an explicitly
**two-robot alternative special-case derivation**, not a same-type alias of the
parametric exact-declared-cost theorem.

The positive existence upper bound and the two-run obstruction are distinct
mathematical results. Using the upper to establish lower-bound nonvacuity does
not make its standalone published algorithmic result cease to need an owner.
The obstruction owner still references that upper as a shared component and now
depends on the upper owner for its optimality/nonvacuity package. Derived
optimality remains an export there, not a third owner. Component references do
not steal endpoint ownership.

## The ten joins

All source IDs below start with `evacuation/`; native theorem names are recorded
fully qualified in `data/source-result-validation.json`.

| Source record | Canonical owner | Native export |
|---|---|---|
| `disk-two-wireless/result/Czyzowicz2014Evacuating` | `disk-two-wireless-opposite-arcs-upper` | `TwoWireless.Assembled.source_upper` |
| `disk-three-f2f/result/Czyzowicz2014Evacuating` | existing A4 owner | `ThreeSector.Assembled.source_upper` |
| `disk-many-f2f/result/Czyzowicz2014Evacuating` | same A4 owner | `Sector.Assembled.source_upper` |
| `line-f2f/result/BaezaYates1995Parallel` | synchronized-doubling upper | `Native.F2F.generatedClaims_BaezaYates1995Parallel_line_f2f_0` |
| `line-f2f/result/Chrobak2015GroupSearch` | same doubling upper | `Native.F2F.generatedClaims_Chrobak2015GroupSearch_line_f2f_1` |
| `line-wireless/result/BaezaYates1995Parallel` | new inventory upper owner | `Native.Wireless.sourceUpperBY1995_line_wireless_0` |
| `line-wireless/result/Bampas2019Speeds` | same upper owner | `Native.Wireless.sourceBampas2019Speeds_line_wireless_1` |
| `line-wireless/lower_bound/Czyzowicz2021GroupEvacuation` | two-run obstruction | `Native.WirelessLower.sourceCzyzowicz2021GroupEvacuation_line_wireless_0` |
| `line-wireless/lower_bound/Bampas2019Speeds` | same obstruction | `Native.WirelessLower.sourceBampas2019Speeds_line_wireless_1` |
| `line-wireless/optimality/time` | same obstruction, derived | `Native.WirelessLower.sourceOptimal_time_line_wireless` |

Scope notes travel with each link. In particular:
- Native line domains are normalized `abs(x)>=1`; links do not certify BY's
  stronger all-D>0 theorem. F2F uses synchronized doubling, not BY's fetch protocol.
- Bampas attribution is exactly two robots and v=1. Cloning/generalized lower
  scopes are separately qualified extensions, not attributed wholesale to Bampas.
- Many-robot A4 links the repaired full positive-team numerical contract,
  not its former finite-only placeholder. Its asymptotic lower remains unproved.
- Native lower witnesses at ±2 respect strict source distances. Cost means a
  valid uniform claimed multiplier, not computed per-exit makespan or permanence.

See the corresponding disk, many-team and native line verification reports for
actual Lean/source evidence. This join table does not replace those audits or
create fresh source certificates. Cached catalogue records remain `UNREVIEWED`
for their own declaration linkage and candidate independent-result grouping.

## Validation policy

`ownership.obligation_links` is optional for backward compatibility. When present,
its list items have exactly `source_id`, `declaration`, `theorem`, `model`, `scope`.
The validator rejects unknown/excluded sources, declaration mismatches, malformed
qualified names, empty/untrimmed scopes, foreign-owner or component-only theorem
names, alternative-proof-only links, duplicates even with different scope wording,
and a source/declaration assigned to two owners. Aliases must already terminate
at this owner's canonical/export endpoint. Multiple backend links within one
owner are permitted. Top-level historical source ownership cannot be stolen,
regardless of entry order.

Returned rows explicitly say `NONE_FROM_OWNERSHIP` for both proof and source
certification. Inputs are not mutated. The actual source-certificate pipeline
continues to skip `OWNERSHIP_ONLY`; a regression exercises that pipeline and
obtains zero certificates from otherwise valid links. Names and catalogue
membership are structural checks, not Lean type resolution or model equivalence.

## Verification and limits

- 34 existing registry self-tests pass unchanged.
- 17 focused link tests pass, including the live ten-record join, deterministic
  output, source/owner conflicts, same-owner backends and actual non-promotion.
- Two independent final read-only Sol referees traced all ten catalogue/Claims/
  native-model theorem signatures and approved the bounded code/metadata split;
  an initial independent audit approved separating the existing upper owner.
- A focused Lean audit checks the new owner's canonical endpoint and alternative
  signatures with standard axioms; existing native source audits cover the ten
  linked obligations. These are targeted cached-dependency checks, not a clean
  transitive rebuild.
- Historical source-certificate entries are unchanged, and no full work-registry
  regeneration or project-wide source coverage is claimed.

Untranslated records, the other source records/artifacts, full semantic source
correspondence, stale historical certificates and clean-build gates remain open.
