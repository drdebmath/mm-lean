module

public import MobilityMatters.Formalization.Framework.RealPerValue
public import MobilityMatters.Formalization.Claims.Evacuation.DiskTwoSpeeds
public import MobilityMatters.Survey.Evacuation.Models.DiskTwoSpeeds
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskTwoSpeeds
public import MobilityMatters.Survey.EvacuationRows.Tour

@[expose] public section

/-!
# Statement preview: the lower bound of [Lamprou2020Fast] for `v ≥ c2.75` (task #61, step 2a, 16 Nov 2026)

NOT GENERATED. The exact definition `scripts/formalize.py` is to emit (step 2b, coordinator) into
the Claims file `Formalization/Claims/Evacuation/DiskTwoSpeeds.lean`, namespace
`Claims.evacuation`, for entry 2 of task #61 as the coordinator approved it (APPROVAL #61 (2/3),
note of 16 Nov 2026). It is written here in the namespace `Previews.evacuation` so that it does not
clash with the generated name. It is a statement only: no proof is given (status STATED ONLY).

The shape is `RNeedsOn` of `Formalization/Framework/RealPerValue.lean`; in the generated file the
claims file imports that module directly (the umbrella `Framework.lean` is not edited). No model,
`Assemble/` or `Survey/` file changes. The `*_at_model` definition pins the row at the variant's
model, and the `*_at_model_iff` lemma unfolds it by `Iff.rfl`. The slice lemmas below show that the
hypothesis of `RNeedsOn` is not vacuous on any slice `v = V` with `V ≥ 1`.

| entry | source | Lean | status |
|---|---|---|---|
| disk-two-speeds, lower bound 0 | [Lamprou2020Fast] Lemma 15 (FES), p.11; Sec 4.3, pp.13-14; Sec 5.1, p.15; Sec 5.3, p.16 | `obligation_lb_Lamprou2020Fast_disk_two_speeds_0` | STATED ONLY |
| (slice non-vacuity) | the model | `slice_admits`, `tour_solves_slice`, `slice_nonvacuous` | PROVED |
-/

namespace Previews

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

namespace evacuation

/-! ### `disk_two_speeds` -/

/-- **Survey lower bound [Lamprou2020Fast]** on the measure `time`, on the variant "Disk, two
wireless robots of different speeds": the survey writes "matching for $v \ge 2.75$" (preconditions:
speeds $1$ and $v \ge 1$, both known; Section 5). Bottleneck: unknown exit.

Source: [Lamprou2020Fast] (arXiv v1). Lemma 15 (FES lower bound), p.11: every FES strategy needs
time at least $(1 + 2\arccos(-2/s))/s + \sqrt{1 - 4/s^2}$ for $s \ge 2$. Sec 5.1, p.15: the lower
bound for each $s$ is the minimum of the (maximum) BES bound and the FES bound, and "the Improved
BES lower bound is stronger than the FES lower bound for $s \ge c_{2.75}$"; Sec 5.3, p.16:
Half-Chord is optimal for $s \ge c_{2.75}$, since the matching FES lower bound is the weakest in
this interval. So for $s \ge c_{2.75}$ the lower bound is the FES bound of Lemma 15, which equals
the Half-Chord time of Theorem 5, p.4. The survey's "Section 5" is Sec 5.1/5.3.

The threshold. The crossing $c_{2.75}$ is a numerical constant of the paper: the Improved BES
bound (Sec 4.3, Lemma 18, pp.13-14) is computed in Matlab on a grid of step $0.1$ in $s$ (and
$10^{-3}$ in $y$, $k$), and the paper names its constants by their 2-decimal rounding
($c_{4.97} \approx 4.9699$, p.13). The window $2.745 \le c < 2.755$ is therefore the paper's
assertion about its own constant, not a computed precision. The part $[c_{2.75}, c_{4.97})$ rests
on that Matlab computation; Lemmas 15 and 17 alone cover $s \ge c_{4.97}$.

Reading. The speed of the fast robot is the instance's `speeds 1`, `M.realParam (.speedOf 1)`
(on the disk with the goal `all` the speeds are `1` and `v ≥ 1`); it is known to the robots, so
the bound is stated for the algorithms that solve the slice `v = V` (`RNeedsOn`), for each `V`.
On the disk the measure is the strategy's own claimed time `T`, and the adversary chooses the exit.
Only the lower side is stated: the Half-Chord upper bound is the separate results row, and the
variant's optimality is recorded as a gap. -/
def obligation_lb_Lamprou2020Fast_disk_two_speeds_0 (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_disk_two_speeds) : Prop :=
  ∃ c : ℝ, 2.745 ≤ c ∧ c < 2.755 ∧ ∀ V : ℝ, c ≤ V →
    RNeedsOn M (fun w => M.realParam (.speedOf 1) w = V)
      (fun _ => (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2))

/-- The row at the variant's model. -/
def obligation_lb_Lamprou2020Fast_disk_two_speeds_0_at_model : Prop :=
  obligation_lb_Lamprou2020Fast_disk_two_speeds_0 model_disk_two_speeds
    model_disk_two_speeds_assumptions

theorem obligation_lb_Lamprou2020Fast_disk_two_speeds_0_at_model_iff :
    obligation_lb_Lamprou2020Fast_disk_two_speeds_0_at_model ↔
      ∃ c : ℝ, 2.745 ≤ c ∧ c < 2.755 ∧ ∀ V : ℝ, c ≤ V →
        RNeedsOn model_disk_two_speeds
          (fun w => model_disk_two_speeds.realParam (.speedOf 1) w = V)
          (fun _ => (1 + 2 * Real.arccos (-2 / V)) / V + Real.sqrt (1 - 4 / V ^ 2)) :=
  Iff.rfl

/-! ### The slices `v = V` are not vacuous -/

open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Survey.EvacuationRows.Tour

/-- The instance of the disk with two robots of speeds `1` and `V`. -/
noncomputable def sliceInstance (V : ℝ) : SearchInstance :=
  { instanceOf .disk .one 2 with speeds := fun i => if i = 1 then V else 1 }

/-- The instance `sliceInstance V` is a well-formed instance of the variant for every `V ≥ 1`. -/
theorem sliceInstance_wellFormed {V : ℝ} (hV : 1 ≤ V) :
    WellFormed parts_disk_two_speeds (sliceInstance V) := by
  have hr : parts_disk_two_speeds.robots = Family.Robots.Two.meaning := rfl
  have he : parts_disk_two_speeds.exits = Family.Exits.One.meaning := rfl
  have hd : parts_disk_two_speeds.domain = Family.Domain.Disk.meaning := rfl
  have hs : parts_disk_two_speeds.speeds = Model.Speeds.Distinct.meaning := rfl
  have hg : parts_disk_two_speeds.goal = Family.Evacuation.Goal.All.meaning := rfl
  have hb : parts_disk_two_speeds.budget = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact (rfl : (2 : ℕ) = 2)
  · rw [he]; exact exitsOne_ok_instanceOf parts_disk_two_speeds.domain .disk 2
  · rw [hd]; exact disk_ok_instanceOf .one 2
  · show (0 : ℕ) < 2; decide
  · show (0 : ℕ) < 2; decide
  · rw [hb]; show (∅ : Finset ℕ).card ≤ 0; simp
  · rw [hs, hd, hg]
    refine ⟨fun i => ?_, ?_⟩
    · show 0 < (if i = 1 then V else 1)
      split_ifs <;> linarith
    · refine ⟨?_, ?_, fun i hi => ?_⟩
      · show (if (0 : ℕ) = 1 then V else 1) = 1
        simp
      · show 1 ≤ (if (1 : ℕ) = 1 then V else 1)
        simpa using hV
      · show (if i = 1 then V else 1) = 1
        have hi1 : i ≠ 1 := by omega
        simp [hi1]
  · rw [hg]; exact fun h => nomatch h

/-- The **tour** of two robots at speed `1`, as an algorithm of the variant's model. -/
noncomputable def tourAlgo : model_disk_two_speeds.Algo :=
  ⟨tour 2, tour_admissible rfl rfl (show 2 = 2 from rfl) rfl (Or.inr rfl) (Or.inl rfl)
    Model.Algorithm.Deterministic.admitsCoinFree⟩

/-- **Every slice `v = V` with `V ≥ 1` has an instance admitted by every two-robot algorithm.** -/
theorem slice_admits {V : ℝ} (hV : 1 ≤ V) (alg : model_disk_two_speeds.Algo)
    (hk : alg.1.k = 2) :
    ∃ w : model_disk_two_speeds.World, model_disk_two_speeds.admits alg w ∧
      model_disk_two_speeds.realParam (.speedOf 1) w = V :=
  ⟨⟨sliceInstance V, sliceInstance_wellFormed hV⟩, hk.symm, by
    show (if (1 : ℕ) = 1 then V else 1) = V
    simp⟩

/-- **The tour solves every instance of every slice** (indeed every instance). -/
theorem tour_solves_slice (V : ℝ) (w : model_disk_two_speeds.World)
    (_ : model_disk_two_speeds.admits tourAlgo w)
    (_ : model_disk_two_speeds.realParam (.speedOf 1) w = V) :
    model_disk_two_speeds.Solves tourAlgo w :=
  tour_solves_all rfl rfl rfl (show 2 = 2 from rfl) rfl rfl (Or.inr rfl) (Or.inl rfl)
    Model.Algorithm.Deterministic.admitsCoinFree w

/-- **The hypothesis of `RNeedsOn` is met on every slice `v = V`, `V ≥ 1`**: the tour solves every
admitted instance of the slice, and the slice has an instance the tour admits. So the row's
`RNeedsOn` is not vacuous, for every `V ≥ c2.75` in particular. -/
theorem slice_nonvacuous {V : ℝ} (hV : 1 ≤ V) :
    ∃ alg : model_disk_two_speeds.Algo,
      (∀ w, model_disk_two_speeds.admits alg w →
        model_disk_two_speeds.realParam (.speedOf 1) w = V → model_disk_two_speeds.Solves alg w) ∧
      ∃ w, model_disk_two_speeds.admits alg w ∧ model_disk_two_speeds.realParam (.speedOf 1) w = V :=
  ⟨tourAlgo, fun w hw hv => tour_solves_slice V w hw hv, slice_admits hV tourAlgo rfl⟩

end evacuation

end Previews
