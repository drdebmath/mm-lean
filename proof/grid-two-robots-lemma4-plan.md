# Two-robot grid impossibility: plan for Lemma 4 (the centre) — 4 Nov 2026

Status: **formalised, 5 Nov 2026**: `centre` in `MobilityMatters/Theorems/GridTwoRobotsCentre.lean`
(about 1,600 lines, axioms `propext`, `Classical.choice`, `Quot.sound`). The proved statement is stronger than the
target below: it needs only distance 3 from the walls at `t0`, and `B = 2·3k² + 8`. The plan below is kept for the record.

Earlier status: not formalised.  Proved so far (Theorems/GridTwoRobotsGlobal.lean, general grid model of
Assemble/LuminousGrid.lean): `freezeTraps` (traps at distance ≥ 2 frozen for ever), `separated_freeze`
(Lemma 3, distance ≥ 6), `pair_freeze` (Lemma 2, off the boundary, outside the inner-corner exception),
`one_robot_fails`.  Remaining for `TwoRobotsFail` (Survey/ExplorationLuminous/GridOpen.lean): Lemma 4,
Lemmas 5–6, the counting.

## Target (stronger than the report's, convenient for Lemmas 5–6)

```
theorem centre (alg : GridAlgo) (h2 : alg.robots = 2) : ∃ B : ℕ, ∀ m n σ0 t0,
  (σ0 admissible before t0) →
  (∀ i, Far (B+4) (runG alg m n σ0 t0 i).pos) →
  dist (pos i0 at t0) (pos i1 at t0) ≤ 7 →
  ∃ σ, AdmissibleG alg m n σ ∧ (∀ t ≤ t0, runG … σ t = runG … σ0 t) ∧ ∃ ρ,
   (∀ t ≥ t0, ∀ i, pos i within B of ρ (both coordinates))                     -- (A) box for ever
   ∨ (∃ j, ∃ t2 ≥ t0, (∀ t ∈ [t0,t2], ∀ i, coordinate j of pos i within B of ρ)
        ∧ (∀ t ∈ [t0,t2), ∀ i, Far 3 (pos i)) ∧ (∃ i, ¬ Far 3 (pos i at t2))
        ∧ dist (pos at t2) ≤ 1)                                                  -- (B) band until a wall
```

Changes from the report: B existential (a finiteness argument, not L = 2k²; enough since the grid
is chosen after the algorithm); case (2) weakened to a band (the counting uses only the box lines);
this avoids periodicity and the general `canon_perm`.

## Proof plan

1. Canonical view of a pair off the boundary: encode a neighbourhood as a Bool pattern (other robot
   present or not); `nbLtG` agrees with a Bool order; then `decide`: one occupied neighbour at δ has
   the canonical pattern with it at position 3; constant patterns stay constant.  So the realising
   frames are exactly those with g 3 = δ (adjacent pair), or all eight (tower).
2. An abstract 1D system of the pair (positions on a line, colours): deterministic step, choice and
   stop predicates, trajectory, pivot offset κ, bound K = sup of the stretch bounds over the finitely
   many start states.
3. Realisation in the grid: away from walls, a choice-free state gives the deterministic step for
   every admissible frame; at a choice point admissible frames exist for isolate / turn / split with
   either sign.
4. The scheduler: isolate when possible, otherwise pick the sign that brings the next pivot closer
   to ρ0 (as `trapFrame` / `frun`); invariant: a witness (b, v, state, τ) with |b − ρ0|∞ ≤ K.
5. The global argument: first failure of the invariant — never (case A), separation (`pair_freeze`,
   case A), near a wall (case B).  B = 2K + 8.

Estimate: 1000–1500 lines of Lean.
