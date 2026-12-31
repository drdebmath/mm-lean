module

public import MobilityMatters.Survey.Evacuation.Lemmas.DiskTwoSpeedsHalfChordAssembled

@[expose] public section

/-!
# Two wireless robots of different speeds evacuating a disk ([Lamprou2020Fast])

Hub task 435, `evacuation` / `disk_two_speeds`, over the generated model
`Models.model_disk_two_speeds` (audit #224, accepted in `b6e96470`).  Robot `0` is Slow
(speed `1`), robot `1` is Fast (speed `v = M.realParam (.speedOf 1) w = w.speeds 1 ≥ 1`,
`Family/Domain/Disk.lean` l. 26); both start at the centre, one exit on the boundary,
wireless, no faults; the score is the strategy's constant deadline `alg.T` (EF2).

| Source | Lean name | Status |
|---|---|---|
| [Lamprou2020Fast] Thm 5 (Half-Chord, printed p. 4), Lemmas 6-8, Prop. 3-4, Table 1 | `obligation_Lamprou2020Fast_disk_two_speeds_0` | PROVED (via subtasks #591, #592, #593: `Lemmas/DiskTwoSpeedsHalfChord{,Cost,Assembled}`) |
| [Lamprou2020Fast] Lemma 15 (FES), §4.3 (Improved BES), §5.1, §5.3 | `obligation_lb_Lamprou2020Fast_disk_two_speeds_0` | not in this file; PROVED in `DiskTwoSpeedsLower.lean` (hub task 7304) |

**Declared deviations of audit #224 the proof relies on.**  Per-slice reading (ruling of
19 Nov 2026, item 1): for each `V ≥ 2` one algorithm for the instances with `v = V`; it
knows `V` (speeds are part of the instance's shape, EF1).  Off the slice the algorithm keeps
both robots at the centre (only admissibility is asked there).  Slow's own visits of the
boundary are ignored, as in the source (p. 2).

**Why the lower row is not proved here** (it is proved by another argument in
`DiskTwoSpeedsLower.lean`, hub task 7304).  The row asks the Half-Chord time as a lower bound
from some `c ∈ [2.745, 2.755)`.  The source's argument for `v ∈ [c2.75, c4.97)` is the
"Improved BES" bound of §4.3, obtained only by a Matlab grid (step `0.1` in `v`) of a min-max
problem whose derivation is informal (case I "the robots will always avoid", Slow's best
position `K`); there is no proof to formalise.  The rigorous bounds fall short there:
Lemma 17 (Fast alone before time `1`) and Lemma 16 (original BES) give `1.984`, `2.002` at
`v = 4.5` against Half-Chord `2.021`, and Lemma 16 gives `2.413` at `v = 3` against `2.612`;
both meet Half-Chord only from `c4.97 ≈ 4.9699`.  For `v ≥ c4.97` the Lemma 17 argument
applies to every strategy and is a candidate follow-up row.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskTwoSpeeds

/-- [Lamprou2020Fast] Theorem 5: for every `V ≥ 2`, Half-Chord evacuates every instance of the
slice `v = V` by `(1 + 2 arccos (-2/V))/V + √(1 - 4/V²)`. -/
theorem obligation_Lamprou2020Fast_disk_two_speeds_0 :
    Claims.evacuation.obligation_Lamprou2020Fast_disk_two_speeds_0
      Models.model_disk_two_speeds Models.model_disk_two_speeds_assumptions :=
  DiskTwoSpeeds.halfChord_upper

end MobilityMatters.Survey.Evacuation.RowsDiskTwoSpeeds
