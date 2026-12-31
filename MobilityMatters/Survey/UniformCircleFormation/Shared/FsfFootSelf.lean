module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncManyLinkGeometry

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a point on `SEC` is its own footprint

Shared dependency of the five-robot files (cleanup task #4986). The canonical statement is
`mlg_foot_self` (AsyncManyLinkGeometry): for a set `S` with `0 < radius S` and a point `x` on
`SEC(S)`, `foot S x = x`. The former copies `fsf_foot_self` (AsyncFiveSymFinal),
`fsu_foot_self` (AsyncFiveSymUnlocked) and `fsuow_foot_self` (AsyncFiveSymUnlockedOrdWalkers)
had the identical elaborated statement and proof; they are now thin applications of
`mlg_foot_self`, and this module pins that import for them.

| Source | Lean statement | Status |
| --- | --- | --- |
| helper: a point on `SEC` is its own footprint | `mlg_foot_self` (re-used, not restated) | PROVED |
-/
