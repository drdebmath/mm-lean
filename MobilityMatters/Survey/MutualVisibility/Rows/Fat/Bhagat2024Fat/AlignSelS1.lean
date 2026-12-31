module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.AlignSelDesign

/-!
# The premise that replaces `selF.s1` after the first aligner (#6340): moved by #6387

This file has no declarations. Since 23 Dec 2026 `Program.AlignSel` is the repaired rule R1+R2, and the lemmas
of #6340 are used by the window induction itself, so they are in `PrefreeWindow`.

| lemma of #6340 | now | status |
| --- | --- | --- |
| `NoHBFree`, `noHBFree_init`, `noHBFree_step`, `look_noHB`, `wait_step` | `PrefreeWindow`, same names | PROVED there |
| `selR_never`, `act_still`, `line_clear`, `selFR` | `PrefreeWindow`, same names, for `AlignSel` | PROVED there |
| `selFR_rule` | `PrefreeWindow.selF` | PROVED there |
| `noHBFree_window` | last conjunct of `PrefreeWindow.al_window_inv` | PROVED there |
| `selFR_run` | `PhaseCertLiveEpoch.Cert.selF` | PROVED there |

## Why the restriction to `off`/`mid` in `NoHBFree` is needed (NUMERICAL)

"No `HB` while a pivot is `free`" without it does not hold: a landed robot is itself in the half window of
a side with free space (`KA.st`, last case), and its pivot may still be `free`. In the tests below, `HB` holds in
about half of the states with a `free` pivot and a robot that has left `off`/`mid`, and in none without one.

## Tests (NUMERICAL)

Explorer of #6304 (`ex5.c`: every interleaving of *Look*, *Compute*, *Move* from random partly placed
configurations, stale snapshots), with moves of `align1` stopped at 1/100 and 1/2 added; about 60 s of
CPU. Six runs of the repaired rule, 4.0 million states, none truncated:

* states with the trigger and nobody out of `off`/`mid`: 119840, `HB` in 0;
* aligning *Looks*: 140224, `HB` in 0; 1376 of them with an earlier aligner still selected, 334 of these
  with a level mate that the selected robot does not see.

No aligning *Look* happened while another aligner was stopped in mid-move, as `act_still` predicts.
Arguments of the runs: `126 r 41 1500 800000 4 0 0`, `126 r 42 400 1500000 4 0 5`, `126 h 43 2500 400000 4 0 2`,
`638 f 44 800 800000 4 0 4`, `126 f 45 2000 800000 4 0 5`, `638 r 46 1000 800000 4 0 4`.
-/

@[expose] public section
