module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum

@[expose] public section

/-!
# Shared monotonicity of clockwise angles (cleanup of `bas_mono`)

The proof that `cw (center S) y (cwSeq S y i)` strictly increases with `i` was copied in six
files (`bas_mono`, `eqc_mono`, `p4e_mono`, `p4s_mono`, `p3e_mono`, `p3s_mono`). The single proof
already lives in `Shared/BasSum.lean` as `ucf_cw_mono`; the six old names are now thin
applications of it. This module adds no declaration; it only records the decision.

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (clockwise order of `cwSeq`) | `ucf_cw_mono` (Shared/BasSum.lean) | PROVED |
-/
