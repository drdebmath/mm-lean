module

public import MobilityMatters.Formalization.Framework.RealPerValue
public import MobilityMatters.Formalization.Claims.Evacuation.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskWeightedWireless
public import MobilityMatters.Survey.Evacuation.Rows.DiskWeightedWireless

@[expose] public section

/-!
# Statement preview: the per-weight lower bounds of [Georgiou2025WeightedDisk] Lemma 7 and Theorem 2 on `disk-weighted-wireless` (task #387, step 2a, 4 Dec 2026)

NOT GENERATED. The exact definitions `scripts/formalize.py` is to emit (step 2b, coordinator) into
the claims file `Formalization/Claims/Evacuation/DiskWeightedWireless.lean`, namespace
`Claims.evacuation`, **beside** the existing rows
`obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0` (`RNeeds M (1 + π)`) and
`obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1` (`RNeedsAt` on the weight),
which stay identical (valid, weaker readings: one algorithm for every weight, a supremum over the
weight). Contract: notes of task #387 (3 Dec 2026), approved by the coordinator on 4 Dec 2026.
Written here in the namespace `Previews.evacuation.diskWeightedPerWeight` so that it clashes neither
with the generated names nor with the other previews. Statements only: no proof of the rows is
given (status STATED ONLY).

The shape is `RNeedsOn` of `Formalization/Framework/RealPerValue.lean` (task #61), as in the
accepted preview of task #93 (`Previews/Evacuation/LineWeightedPerWeight.lean`). No model,
`Assemble/` or `Survey/` file changes. Each `*_at_model` definition pins a row at the variant's
model, and the `*_at_model_iff` lemma unfolds it by `Iff.rfl`. The slice lemmas below show that
the hypothesis of `RNeedsOn` is not vacuous on any slice `w = W` with `W ≥ 1`.

Weight convention. The paper's light weight `p ∈ [0, 1]` (called `w` in the PDF) and cost
`(p·T₀ + T₁)/(p+1)` (§2.1-2.2, pp. 5-6) become, for `0 < p ≤ 1` and `W = 1/p ≥ 1`, the model's
`(T₀ + W·T₁)/(1+W)`, with `1/(p+1) = W/(W+1)`. The endpoint `p = 0` (priority evacuation) is a
separate variant and has no weight `W` here.

| entry | source | Lean | status |
|---|---|---|---|
| disk-weighted-wireless, lower bound 0, per weight | [Georgiou2025WeightedDisk] Lemma 7, §5.2 p.17 | `obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight` | STATED ONLY |
| disk-weighted-wireless, lower bound 1, per weight | [Georgiou2025WeightedDisk] Theorem 2, §5.2 p.17 (computer-assisted: 7-gon LP, Lemmas 4, 8, grid step 0.001) | `obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight` | STATED ONLY |
| (slice non-vacuity) | the model; the (π,0)-Detour of `RowsDiskWeightedWireless` (Lemma 6) | `weightWorld_admits`, `detour_solves_slice`, `slice_nonvacuous` | PROVED |
-/

namespace Previews

-- The rows keep the generator's binder `hassumptions`, which a row does not use.
set_option linter.unusedVariables false

open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation.Models

namespace evacuation.diskWeightedPerWeight

/-! ### `disk_weighted_wireless` -/

/-- **Survey lower bound [Georgiou2025WeightedDisk]** on the measure `time`, on the variant
"Disk, weighted evacuation of two wireless robots", **one weight at a time**: at least $1 + \pi$
(Lemma 7).

Source: [Georgiou2025WeightedDisk] (arXiv 2406.19490), §5.2, p.17: "Lemma 7. No algorithm for
$WS\_DISK^g_p$ has evacuation cost less than $1 + \pi$." The weight is a parameter of the problem:
one problem, and one bound, for each weight.

Reading. `w` is the weight of the heavy robot, `M.realParam .weight w` (`W = 1/p`). Since it is
known, the bound is stated for the algorithms that solve the slice `w = W` (`RNeedsOn`, a
supremum), for each `W ≥ 1`. Under the existing `RNeeds` row one algorithm has to solve every
weight, which bounds only the supremum over the weight. -/
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_disk_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W →
    RNeedsOn M (fun w => M.realParam .weight w = W) (fun _ => 1 + Real.pi)

/-- The row at the variant's model. -/
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight_at_model : Prop :=
  obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight
    model_disk_weighted_wireless model_disk_weighted_wireless_assumptions

theorem obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight_at_model_iff :
    obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_0_per_weight_at_model ↔
      ∀ W : ℝ, 1 ≤ W →
        RNeedsOn model_disk_weighted_wireless
          (fun w => model_disk_weighted_wireless.realParam .weight w = W)
          (fun _ => 1 + Real.pi) :=
  Iff.rfl

/-- **Survey lower bound [Georgiou2025WeightedDisk]** on the measure `time`, on the variant
"Disk, weighted evacuation of two wireless robots", **one weight at a time**: at least
$\max\{1 + \pi,\ 1 + \pi/7 + 5\sin(\pi/7) + \tfrac{W}{W+1}\cos(3\pi/14)\}$ (Theorem 2).

Source: [Georgiou2025WeightedDisk], §5.2, p.17: "Theorem 2. For all $p \in [0, 1]$, no algorithm
for $WS\_DISK^g_p$ has evacuation cost less than
$\max\{1 + \pi,\ 1 + \pi/7 + \cos(3\pi/14)/(p+1) + 5\sin(\pi/7)\}$" (notation normalised). With
`W = 1/p`, `1/(p+1) = W/(W+1)`. The second term comes from a linear-programming relaxation over
exits at the vertices of a regular 7-gon (Lemmas 4, 8), computer-assisted: the paper computes it
on a grid of step 0.001 and reports that the Lemma 8 formula equals the relaxation minimum only for
`p ≤ 0.8`. The full maximum is stated, as the paper does.

Reading. As for lower bound 0: for each `W ≥ 1`, every algorithm that solves the slice `w = W`
has instances of that slice whose time comes arbitrarily close to the bound. -/
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight (M : Model)
    (hassumptions : M.assumptions = Claims.evacuation.assumptions_disk_weighted_wireless) : Prop :=
  ∀ W : ℝ, 1 ≤ W →
    RNeedsOn M (fun w => M.realParam .weight w = W)
      (fun _ => max (1 + Real.pi)
        (1 + Real.pi / 7 + 5 * Real.sin (Real.pi / 7) + W / (W + 1) * Real.cos (3 * Real.pi / 14)))

/-- The row at the variant's model. -/
def obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight_at_model : Prop :=
  obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight
    model_disk_weighted_wireless model_disk_weighted_wireless_assumptions

theorem obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight_at_model_iff :
    obligation_lb_Georgiou2025WeightedDisk_disk_weighted_wireless_1_per_weight_at_model ↔
      ∀ W : ℝ, 1 ≤ W →
        RNeedsOn model_disk_weighted_wireless
          (fun w => model_disk_weighted_wireless.realParam .weight w = W)
          (fun _ => max (1 + Real.pi)
            (1 + Real.pi / 7 + 5 * Real.sin (Real.pi / 7) +
              W / (W + 1) * Real.cos (3 * Real.pi / 14))) :=
  Iff.rfl

/-! ### The slices `w = W` are not vacuous -/

open MobilityMatters.Survey.Evacuation.RowsDiskWeightedWireless

/-- **Every slice `w = W`, `W ≥ 1`, has a two-robot instance**: the exit at `(1, 0)`
(`weightInstance W`), admitted by the (π,0)-Detour tuned to `W`. -/
theorem weightWorld_admits {W : ℝ} (hW : 1 ≤ W) :
    ∃ w, model_disk_weighted_wireless.admits (detourSolver W) w ∧
      model_disk_weighted_wireless.realParam .weight w = W :=
  ⟨⟨weightInstance W, weightInstance_wf hW⟩, rfl, rfl⟩

/-- **The (π,0)-Detour tuned to `W` solves the slice `w = W`** ([Georgiou2025WeightedDisk]
Lemma 6, `RowsDiskWeightedWireless.detour_solves`). -/
theorem detour_solves_slice {W : ℝ} (hW : 1 ≤ W) (w : model_disk_weighted_wireless.World)
    (_ : model_disk_weighted_wireless.admits (detourSolver W) w)
    (hwW : model_disk_weighted_wireless.realParam .weight w = W) :
    model_disk_weighted_wireless.Solves (detourSolver W) w :=
  detour_solves hW w hwW

/-- **The hypothesis of `RNeedsOn` is met on every slice `w = W`, `W ≥ 1`**: some algorithm solves
every admitted instance of the slice, and the slice has an instance that algorithm admits. So both
per-weight rows are not vacuous for any `W ≥ 1`. -/
theorem slice_nonvacuous {W : ℝ} (hW : 1 ≤ W) :
    ∃ alg : model_disk_weighted_wireless.Algo,
      (∀ w, model_disk_weighted_wireless.admits alg w →
        model_disk_weighted_wireless.realParam .weight w = W →
          model_disk_weighted_wireless.Solves alg w) ∧
      ∃ w, model_disk_weighted_wireless.admits alg w ∧
        model_disk_weighted_wireless.realParam .weight w = W :=
  ⟨detourSolver W, fun w hw hwW => detour_solves_slice hW w hw hwW, weightWorld_admits hW⟩

end evacuation.diskWeightedPerWeight

end Previews
