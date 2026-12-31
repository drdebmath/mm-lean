module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.BasSum

@[expose] public section

/-!
# Uniform circle formation in ASYNC: reversing a clockwise angle (pointer module)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 (clockwise angles around the centre).

| Source | Lean name | Status |
| --- | --- | --- |
| §4.1 (reversing a nonzero clockwise angle) | `ucf_cw_rev` (Shared/BasSum.lean) | PROVED |

Cleanup #4947. The helper `{c a b : P} (h : cw c a b ≠ 0) : cw c b a = 2 * Real.pi - cw c a b`
had six identical proof copies (`bas_cw_add`, `eqc_cw_add`, `p4e_cw_add`, `p4s_cw_add`,
`p3e_cw_add`, `p3s_cw_add`). The common proof already existed as `ucf_cw_rev` in
Shared/BasSum.lean (cleanup #4863), which all six files import, so every old name is now the thin
application `ucf_cw_rev h`. This module declares nothing, so the lemma is not defined twice; it only
records the cleanup and re-exports Shared/BasSum.lean. Axioms of `ucf_cw_rev`: propext,
Classical.choice, Quot.sound.
-/
