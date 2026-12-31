module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract
public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Pentagon
public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Assemble.Search.DiskInstances
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeWireless
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeWireless

@[expose] public section

/-!
# Three wireless robots in the disk: the lower bound row of `disk_three_wireless`

Hub task 433, over the generated model `Models.model_disk_three_wireless` (audit #223,
accepted at commit `d606be5d`; its rulings are the reading below). Source:
[Czyzowicz2014Evacuating] (papers/Czyzowicz2014Evacuating.pdf), Theorem 7 p. 8, proved in
Appendix C p. 15 as Lemma 6 (Appendix B p. 14) with `k = 3`, `x = (2/3) arccos (-1/3)`.

| Source | Lean name | Status |
|---|---|---|
| [Czyzowicz2014Evacuating] Thm 7, time `≥ 1 + (2/3) arccos(-1/3) + 4√2/3 ≈ 4.1594` (`RNeeds 4158/1000`) | `obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0` | PROVED |

**The proof.** Lemma 6 of the source, with Lemma 5 (an unexplored arc of length `u + ε`
contains two points at boundary distance `≥ u`) replaced by a finite argument, as in the
two-robot proof `EvacuationDiskWirelessLower/Abstract.lean` (which uses triangles):

* `5N` equally spaced exits form `N` inscribed regular pentagons (the residues mod `N`);
* `F l` is the first time the exit at grid point `l` is reached in its own run; the run of
  the exit found last agrees with every other run up to that run's first hit, so the
  points with `F ≤ 1 + x` are all visited by time `1 + x` in one run, and the packing bound
  `counting_bound` gives `|G| · 2 sin(π/5N) ≤ 3 (x + 2 sin(π/5N))`;
* if `x < (N - 1) · 2 sin (π/5N)`, more than `2N` grid points have `F > 1 + x`, so some
  pentagon has three of them, two of which are not adjacent: they are joined by a diagonal
  `√((5 + √5)/2) = 2 sin (2π/5)`; the robot that reaches the earlier of the two must still
  walk that diagonal (`adversary`), so `T > 1 + x + √((5+√5)/2)` (`key_three`);
* with `N = 10000` and `x = 1.2565`: `T > 1 + 1.2565 + 1.9021 > 4.158`.

The pentagon helpers (`diag`, `diag_gt`, `cos_two_pi_fifth`, `gridPt_pentagon`,
`three_of_five`, `key_three`) live in the lemma file
`EvacuationDiskWirelessLower/Pentagon.lean` (hub task 586).

This is Lemma 6 at the separation `2π/5` (x = 2π/5 in the limit), giving
`1 + 2π/5 + 2 sin(2π/5) ≈ 4.15875` instead of the source's optimum `≈ 4.15937` at
`x = (2/3) arccos(-1/3)`; both are above the generated (rounded-down) `4.158`, so the row is
proved exactly as generated. The source's closed form itself is not stated here.

The run family is the native instances `exitInstance p` (the disk instance of three robots
with its single exit at `p`); they have the same shape, so the generated causality condition
`CommOk` (faults none, wireless) compares them. Every solving strategy has deadline
`T > 4.158`, and its real cost is the expectation of the constant `T`, so the bound is
attained in every world (`lower_attained`).

**Declared deviations of audit #223 that the proof relies on.** None beyond the model's own
reading: the score is the absolute time `alg.T` (EF2); the team size and the domain are known
(EF1, as in the source); the survey's `≈ 4.159` is rounded down to `4.158`, as generated.
-/

namespace MobilityMatters.Survey.Evacuation.RowsDiskThreeWireless

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower
open MobilityMatters.Survey.EvacuationDiskWirelessLower.Pentagon

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The grid of `50000` points: `1.2565 < 9999 · 2 sin (π / 50000)`. -/
theorem grid_ok :
    (12565 : ℝ) / 10000 <
      (((10000 : ℕ) : ℝ) - 1) * (2 * Real.sin (Real.pi / ((5 * 10000 : ℕ) : ℝ))) := by
  have hcast : ((5 * 10000 : ℕ) : ℝ) = 50000 := by norm_num
  rw [hcast]
  set a : ℝ := Real.pi / 50000 with ha
  have hpi := Real.pi_gt_d6
  have hpi4 := Real.pi_lt_d2
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by rw [ha, div_le_one (by norm_num)]; linarith
  have hsin := Real.sin_gt_sub_cube ha0
  have ha' : a ≤ 1 / 10000 := by rw [ha]; linarith
  have hlow : (3141592 : ℝ) / 1000000 / 50000 < a := by rw [ha]; linarith
  have ha3 : a ^ 3 ≤ (1 / 10000) ^ 3 := pow_le_pow_left₀ ha0.le ha' 3
  have hc : (((10000 : ℕ) : ℝ) - 1) = 9999 := by norm_num
  rw [hc]
  nlinarith

/-- **[Czyzowicz2014Evacuating] Theorem 7 (Lemma 6, `k = 3`)**, for any family of runs of
at most three robots: the deadline exceeds `4.158`. -/
theorem lower_bound_three {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3) {run : E → Fin k → ℝ → E}
    {T : ℝ} (h : RunFamily k run T) : (4158 : ℝ) / 1000 < T := by
  have := key_three hk hk3 h (N := 10000) (by norm_num) (x := 12565 / 10000) (by norm_num)
    grid_ok
  linarith [diag_gt]

/-- A reference exit. -/
noncomputable def refExit : OneExit := ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩

/-- The native disk instance of three robots with its single exit at `p`. -/
noncomputable def exitInstance (p : E) : SearchInstance :=
  { SearchInstance.ofDisk refExit with k := 3, hidden := p, exits := {p} }

/-- The single-exit instance `exitInstance p` is well formed for the generated parts `parts_disk_three_wireless` whenever `p` lies on the unit circle: three robots, one exit at `p`, no faulty robots. -/
theorem exitInstance_wf {p : E} (hp : p ∈ S1) :
    Compose.WellFormed Models.parts_disk_three_wireless (exitInstance p) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, trivial, ?_⟩
  · change MobilityMatters.Problems.OneExit ({p} : Finset (EuclideanSpace ℝ (Fin 2)))
    simp [MobilityMatters.Problems.OneExit]
  · exact ⟨hp, rfl, rfl, by simp [exitInstance]⟩
  · change (0 : ℕ) < 3
    omega
  · change (0 : ℕ) < 3
    omega
  · change (∅ : Finset ℕ).card ≤ 0
    simp
  · intro h
    cases h

/-- Any two instances `exitInstance p` and `exitInstance q` have the same shape (same team size and domain, differing only in the hidden exit), so the causality condition `CommOk` compares them. -/
theorem exitInstance_sameShape (p q : E) : SameShape (exitInstance p) (exitInstance q) := by
  simp [SameShape, exitInstance]

/-- Every admissible solving strategy of the generated model has deadline above `4.158`. -/
theorem deadline_gt (A : Models.model_disk_three_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_three_wireless.admits A w →
      Models.model_disk_three_wireless.Solves A w) :
    (4158 : ℝ) / 1000 < A.val.T := by
  have hadm : Compose.Admissible Models.parts_disk_three_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  have hk3 : A.val.k = 3 := hk
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitInstance p) A.val.coins
  refine lower_bound_three (k := A.val.k) (by omega) (by omega) (run := run) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (exitInstance_wf hp) _ i
  · intro p hp i
    exact hspeed _ (exitInstance_wf hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found_of_none rfl (hcomm _ _ (exitInstance_wf hp) (exitInstance_wf hq))
        (exitInstance_sameShape p q) A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp i
    have h := hsol ⟨exitInstance p, exitInstance_wf hp⟩ (by
      change (exitInstance p).k = A.val.k
      rw [hk3]; rfl)
    have h' : ∀ i : Fin A.val.k, i.val ∉ (exitInstance p).faulty →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ A.val.T ∧
          ∃ e ∈ (exitInstance p).exits, A.val.γ (exitInstance p) A.val.coins i t = e := h
    obtain ⟨t, ht0, htT, e, he, het⟩ := h' i (by simp [exitInstance, SearchInstance.ofDisk])
    have : e = p := by simpa [exitInstance] using he
    refine ⟨t, ht0, htT, ?_⟩
    change A.val.γ (exitInstance p) A.val.coins i t = p
    exact het.trans this

/-- An admitted world of the model (the exit at angle `0`). -/
noncomputable def exampleWorld : Models.model_disk_three_wireless.World :=
  ⟨exitInstance (circlePoint 0), exitInstance_wf (circlePoint_mem_sphere 0)⟩

/-- The attained reading: every solving strategy costs at least `4.158` in a concrete world. -/
theorem lower_attained :
    RNeeds.attained Models.model_disk_three_wireless ((4158 : ℝ) / 1000) := by
  intro A hsol
  refine ⟨exampleWorld, ?_⟩
  change (4158 : ℝ) / 1000 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact (deadline_gt A hsol).le

/-- **[Czyzowicz2014Evacuating] Theorem 7**, exactly as generated: three wireless robots
need time at least `4.158` to evacuate the unit disk. -/
theorem obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_three_wireless_0
      Models.model_disk_three_wireless Models.model_disk_three_wireless_assumptions := by
  change RNeeds Models.model_disk_three_wireless ((4158 : ℝ) / 1000)
  exact RNeeds.of_attained lower_attained

end MobilityMatters.Survey.Evacuation.RowsDiskThreeWireless
