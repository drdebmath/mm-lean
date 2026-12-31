module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleThreeLinesNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairBelowNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairAboveNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleOneLineNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7): the final configuration of `poudelProgNC`

Stub of hub task #1728 (split, 27 Nov 2026, after the restub over `ProgramNC`); hub task #1789
(split 27 Nov 2026 into the four start-height cases #1790-#1793, all proved and reviewed ok).
Status: PROVED.

| source | Lean name | status |
|---|---|---|
| robots of a lower start line stay strictly below those of a higher one | `pv_height` | PROVED |
| a point of an open segment is between the heights of its ends | `pv_open_y` | PROVED |
| the case analysis on the start heights | `pv_ordered` | PROVED from the case lemmas |
| [Poudel2021FaultTolerant] Lemmas 5.1-5.3, 5.7 (f = 0): once every robot has terminated, all see each other | `visible_of_halted` | PROVED |
| case: `c`'s start line strictly between those of `a` and `b` | `VisibleThreeLinesNC.visible_three_lines` | PROVED (#1790) |
| case: `a`, `c` line-mates below `b`'s line | `VisiblePairBelowNC.visible_pair_below` | PROVED (#1791) |
| case: `c`, `b` line-mates above `a`'s line | `VisiblePairAboveNC.visible_pair_above` | PROVED (#1792) |
| case: all three line-mates | `VisibleOneLineNC.visible_one_line` | PROVED (#1793) |

**Why this is the real content.**  The same statement for `Program.poudelProg` (hub task #1762) is
refuted in Lean (`Counter1766.visible_of_halted_false`, `Lean/ownscratch/lane2/Refute1762.lean`;
five robots, all terminated before `t = 43`): the old destination had no North-cone pruning, so a
`Transit` robot hidden behind `Final` line-mates at an upper robot's *Look* later ended up on the
segment between two robots.  `poudelProgNC` caps the step by a quarter of `ProgramNC.shadowA` (all
pairs of seen robots) and chooses the slope against every seen robot ([Poudel2021FaultTolerant]
Alg. 4 l. 7, 10, 20-23, 28-31).  The refuting run is blocked under `poudelProgNC` (checked by hand,
#1789 note): there the line partner `m` of the lower mover `a` ended on the segment from the upper
robot `c` to the later position of `a`; now the move of `a` is shorter than `shadowA / 4` for the
pair (`m`, `c`) it sees, so the segment from `c` to any point of the move of `a` crosses `Hor(L)`
strictly on `a`'s side of `m`, while `m` moves outward (`GeometryNC.destNCσ_side`).

**Proof.**  A robot `c` on the open segment between `a` and `b` is at a height between theirs
(`pv_open_y`).  Robots of a lower start line are strictly below robots of a higher one at every
time (`pv_height`: a robot that left its start is strictly above every robot that was South of it
at its decision snapshot, `SafetyNC.nc_strip`, and robots never go up, `SafetyNC.nc_mono_le`), so
`c`'s start line is not strictly above or below both.  With `a` not above `b`, the four remaining
orders of the start heights are the case lemmas (`pv_ordered`).  `ProgressCoreNC.StepRule` is the
same proposition as `SafetyNC.StepRuleNC`.

**Route for the cases** (#1722 ruling, the docstring of `Progress.lean`): Lemma 5.1, while a robot
of the lowest non-`Final` line `L` is not `Final`, every robot of the next line up that looks sees a
non-`Final` robot South (`GeometryNC.destNCσ_sees_all`, `destNCσ_strip`, `destNCσ_side`); then
every robot that moved sees, from where it stopped, every robot of the lower lines, and the robots
of one line see each other.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressVisibleNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC

open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC in
/-- **Robots of a lower start line stay strictly below** robots of a higher one, at every time. -/
theorem pv_height {k : ℕ} (inst : PlaneInstance k) (r : RunNC k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmittedNC inst r d) (hstep : StepRule r) (t : ℕ)
    (i j : Fin k) (h : inst.start j 1 < inst.start i 1) : r.posAt t j 1 < r.posAt t i 1 := by
  have hjb := nc_below inst r d hadm hstep t j
  by_cases hne : r.posAt t i = inst.start i
  · rw [hne]
    linarith
  · obtain ⟨s, hst, σ, hR, hq⟩ := (nc_inv_all inst r d hadm hstep t i).1.resolve_left hne
    have hjs := nc_below inst r d hadm hstep s j
    have h1 := (nc_strip r hR hq hne).2 j (by linarith)
    have h2 := nc_mono_le inst r d hadm hstep hst.le j
    linarith

/-- A point of an open segment is not strictly above both ends, nor strictly below both. -/
theorem pv_open_y {a b x : P} (hx : x ∈ openSegment ℝ a b) :
    ¬ (a 1 < x 1 ∧ b 1 < x 1) ∧ ¬ (x 1 < a 1 ∧ x 1 < b 1) := by
  obtain ⟨s, hs0, hs1, hxs⟩ := MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight.openSegment_coord hx
  have h1 := hxs 1
  constructor
  · rintro ⟨h2, h3⟩
    nlinarith
  · rintro ⟨h2, h3⟩
    nlinarith

/-- The case analysis on the start heights, with `a` not above `b`. -/
theorem pv_ordered {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) (a b c : Fin k) (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hle : inst.start a 1 ≤ inst.start b 1) :
    r.posAt t c ∉ openSegment ℝ (r.posAt t a) (r.posAt t b) := by
  intro hx
  have hy := pv_open_y hx
  rcases lt_or_ge (inst.start b 1) (inst.start c 1) with h1 | h1
  · exact hy.1 ⟨pv_height inst r d hadm hstep t c a (by linarith),
      pv_height inst r d hadm hstep t c b h1⟩
  rcases lt_or_ge (inst.start c 1) (inst.start a 1) with h2 | h2
  · exact hy.2 ⟨pv_height inst r d hadm hstep t a c h2,
      pv_height inst r d hadm hstep t b c (by linarith)⟩
  rcases h1.lt_or_eq with h3 | h3 <;> rcases h2.lt_or_eq with h4 | h4
  · exact MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleThreeLinesNC.visible_three_lines inst hk hinj r d hadm hstep hsafe t hall
      a b c hab hca hcb h4 h3 hx
  · exact MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairBelowNC.visible_pair_below inst hk hinj r d hadm hstep hsafe t hall
      a b c hab hca hcb h4 h3 hx
  · exact MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisiblePairAboveNC.visible_pair_above inst hk hinj r d hadm hstep hsafe t hall
      a b c hab hca hcb h4 h3 hx
  · exact MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.VisibleOneLineNC.visible_one_line inst hk hinj r d hadm hstep hsafe t hall
      a b c hab hca hcb h4 h3 hx

/-- **Once every robot has terminated, every two robots see each other** (`poudelProgNC`). -/
theorem visible_of_halted {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (r : RunNC k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmittedNC inst r d) (hstep : StepRule r)
    (hsafe : ∀ t, NoCollisionOn Finset.univ (r.posAt t)) (t : ℕ)
    (hall : ∀ i, ∃ t' < t, r.HaltsAt t' i) : SeeEachOtherOn Finset.univ (r.posAt t) := by
  intro i _ j _ hij l hli hlj
  rcases le_total (inst.start i 1) (inst.start j 1) with h | h
  · exact pv_ordered inst hk hinj r d hadm hstep hsafe t hall i j l hij hli hlj h
  · rw [openSegment_symm]
    exact pv_ordered inst hk hinj r d hadm hstep hsafe t hall j i l (Ne.symm hij) hlj hli h

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressVisibleNC
