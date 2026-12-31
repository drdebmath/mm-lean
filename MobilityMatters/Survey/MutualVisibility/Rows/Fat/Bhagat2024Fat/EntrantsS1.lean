module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): only two robots ever enter the pivot colours, case S1

Piece of hub task #3403 (`pivots_unique`, S2 of #3395, plan of #924), [Bhagat2024Fat] §3.2-3.5,
Lemma 3.1 (pp. 87-88), read over the whole run.  **Proved here:** `entrants_s1`: in every admitted event
run of `bhagatProg` from a fat injective start of `k ≥ 3` robots whose topmost start line holds two robots `i ≠ j` (or more), there are two robots
`a ≠ b` such that every robot that *enters* the leader colours `candFam ∪ pivFam` (shows a colour
outside it at time `t` and inside it at time `t + 1`) is `a` or `b`.  (Only a *Compute* changes a
colour, and the new colour is that of `gRule` (`Bridge.compute_gRule`); `candFam ∪ pivFam` is closed
under `bRule`, and an entry is a *Compute* of an `off` robot in branch 1, 2 or 4 of `selectRule`.
Every phase must be covered: no `off`/`mid` robot re-enters the selection after the pivots exist,
including the `off` robots made by `cAlign2`.)  Expected pair: the two end robots (corners) of the topmost start line, which mark `cand`; every other robot of that line marks `mid` (a corner moves up only after its seen line-mates are marked, `candRule`).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, case S1 | `entrants_s1` | PROVED (hub task #6196, from `PhaseCertificate.entrants_cert`) |

Status (hub task #6196): `PhaseCertificate.entrants_cert` (hub task #3721) gives two robots `a ≠ b`
such that only they ever show a colour of `candFam ∪ pivFam`; a robot that enters the family at step
`t` shows such a colour at `t + 1`, so it is `a` or `b`.  The certificate covers both start cases, so
the hypothesis of case S1 is not used in the proof.  The earlier route through the `EntrantsS1*`
pieces is no longer used.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntrantsS1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- **Only two robots enter the leader colours, case S1** ([Bhagat2024Fat] Lemma 3.1). -/
theorem entrants_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1) :
    ∃ a b : Fin k, a ≠ b ∧ ∀ t l, colAt r t l ∉ candFam ∪ pivFam →
      colAt r (t + 1) l ∈ candFam ∪ pivFam → l = a ∨ l = b := by
  have _hy := hy
  have _htop := htop
  have _hij := hij
  obtain ⟨a, b, hab, h⟩ := PhaseCertificate.entrants_cert k inst hk hinj hfat r d hadm
  exact ⟨a, b, hab, fun t l _ hin => h (t + 1) l hin⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntrantsS1
