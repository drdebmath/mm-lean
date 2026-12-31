# Read-only freshness diagnostics for the eleven ownership-linked records

## Result

`python3 scripts/build_work_registry.py --audit-linked-sources` now reports (30 October: eleven records, after the three-wireless disk owner added one link; the new record also matches and is blocked by the same drift):

| Observation | Current result |
|---|---:|
| Distinct linked source records | 11 |
| Distinct source files | 1 |
| Raw payload matches at the recorded pointers | 11 |
| Explicit variant assumptions match | 11 |
| Family/variant IDs and raw/explicit-assumption context all match | 11 |
| Records blocked by whole-file drift | **11** |

The recorded evacuation source locator remains the original flat path. Its one
candidate is now `data/problems/search-evacuation/evacuation.json`. The hashes are:

- snapshot: `6e1037645409aae12da8dc0fde9db0bb5e6f40e6146fb4f61b2681d2be134565`
- current: `07f457abd5a986207a3eb145d49461bc7ad3ad006679f6b7d4bbfb2d8f486976`

Every file status is `FILE_DRIFT` and every linked record's byte gate stays
`BLOCKED`, even though these selected payloads and explicit contexts agree.
**No snapshot hash, locator, pointer, review, certificate or registry was refreshed.**
The full `--check` still exits 1 at alignment's source hash before reaching the
rest of its gates. This linked-record audit neither diagnoses every other file
nor unblocks global generation.

## Scope and semantics

Implementation: `scripts/linked_source_drift.py`, exposed through the existing
work-registry CLI. Scope is only source IDs already present in validated
`ownership.obligation_links`; duplicate backend links do not duplicate records.
The input metadata still has 25 owners and 10 inventory links; obligation total
remains 55. Neither proof nor source certification follows.

`file_gate: MATCH` means **byte/readability diagnostic only**, never full-registry
acceptance. A pointer or context check may still fail. The diagnostic accepts an
in-root nested recorded path; the strict historical resolver still requires its
original flat-locator contract. The JSON explicitly states
`BYTES_AND_READABILITY_ONLY_NOT_FULL_REGISTRY_ACCEPTANCE`. Both certification
fields are `NONE_FROM_DRIFT_AUDIT` in every case.

The helper compares family identity, the variant identity **at the original
pointer's ancestor**, raw record, explicit variant assumptions, and explicit
record assumptions (`assumes`, then `assumptions`). Reordered records/variants
are never searched for and silently reattached elsewhere. Canonical JSON
comparison preserves the difference between booleans and numbers. Model,
family-default and theorem semantics are explicitly **not audited**. Matching
these comparisons is not a complete source-model review.

## Safety and invariants

- A unique byte-identical relocation can be diagnosed without altering the
  recorded path. Ambiguous basenames remain blocked even if one hash matches.
- Present original paths are authoritative; no nicer fallback is selected.
- Outside-root locators, traversal and escaping symlinks are rejected before
  the source-content reader. Descendant opening uses confined directory file
  descriptors and no-follow checks. This is POSIX/local-filesystem code, not
  an all-OS or root/ancestor-race guarantee; it assumes a trusted stable root.
- Invalid snapshots, nonstandard NaN/infinity and numeric overflow are blocked.
- Reads/parses are cached once per current resolved path during an invocation.
  There is no atomic multi-file snapshot, size limit or timeout in this helper.
- Trusted local helper code is loaded without changing `sys.path` or writing
  helper bytecode. External survey reads occur only when auditing is requested.
- CLI output is diagnostic JSON only. Success means a report was produced,
  **not** that a strict registry check passed. The original strict resolver and
  full registry source/certificate pipeline were not relaxed.

Eight protected input/output files were SHA-256 checked before and after the
live CLI: catalogue, contract inventory, source-result validation, source
reviews, normalized contracts, historical work registry, its report, and the
current evacuation source JSON. All remained byte-identical. This is not a
claim about every runtime cache or an atomic filesystem snapshot.

## Verification

Twenty focused tests pass: byte identity/relocation, whole-file-only drift,
payload and assumption changes, family/variant identity, non-reattachment,
boolean-vs-number distinctions, invalid pointers/JSON/hash formats, missing and
ambiguous candidates, escaping candidates never reaching the actual reader,
read caching, deterministic output, unchanged inputs/files, and CLI nonmutation.
A regression explicitly demonstrates that nested `MATCH` is not strict
acceptance; another confirms an unrelated file change still makes the original
strict resolver fail after the diagnostic ran.

The 34 existing registry and 17 obligation-link tests pass. Two independent
read-only Sol referees approved the bounded diagnostic and inspected the live
saved output without rerunning tools. One required explicit byte-gate-only
wording; the helper, CLI help and JSON were corrected, with regressions. No
Lean theorem changed or gained status in this increment.

Broad source/default/model review, current catalogue/contract regeneration,
historical certificate freshness, artifact coverage and clean builds remain
open. These observations explain part of the blockage; they do not remove it.
