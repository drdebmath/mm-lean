module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskByzantineF2F
public import MobilityMatters.Survey.EvacuationRows.Discovery
public import MobilityMatters.Survey.EvacuationRows.DiskFaultFamily
public import MobilityMatters.Survey.EvacuationRows.DiskSearchByzantineLower

@[expose] public section

/-!
# One faulty robot: every algorithm needs `1 + 4π/k` on the disk

[Georgiou2023OptimalCircle] Theorem 1 at `f = 1` (the survey's `1 + 2π(f+1)/k`): with one
robot that may fail (crash or Byzantine), the search of the disk takes at least `1 + 4π/k`,
and so does every evacuation (every non-faulty robot must reach the exit).

**The adversary** (`fault_grid_bound`).  The runs `run p a` are those of the instances whose
exit is `p` and whose faulty robot is `a` (silent).  Two such runs agree until a robot that is
not faulty in one of them has found that run's exit (`FaultFamily.agree`, the found clause of
the generated causality condition `CommOkF` for crash faults, and for Byzantine faults with
silent liars).  For `M` equally spaced exits `p_l`, let `G(l, a)` be the first time a robot
other than `a` reaches `p_l` in the run `(p_l, a)` (it is at most `T`, since a non-faulty robot
must reach the exit); take the pair `(q, b)` with the **largest** `G`.  The run `(p_q, b)` agrees
with every run `(p_l, a)` up to `G(l, a)`, so in that single run, for every `l` and every
robot `a`, some robot other than `a` is at `p_l` by `T`: **every exit of the grid is reached by
two distinct robots** (first with `a = 0`, then with `a` the first visitor).  Each robot
reaches the circle at time `1` at the earliest and then visits at most `(T - 1)/d + 1` points
`d` apart (`EvacuationDisk.counting_bound` with one robot), so
`2M · d ≤ k(T - 1 + d)`, `d = 2 sin(π/M)`, and `M → ∞` gives `T ≥ 1 + 4π/k`
(`lower_of_grid`).
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskFaultLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationDisk.WirelessLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-! ## The deadlines of four fault models

The fifth, `search_byzantine_deadline`, is in `DiskSearchByzantineLower.lean`. -/

/-- **`disk_search_crash`: every solving algorithm of a team `k ≥ 2` has deadline at least `1 + 4π/k`.** -/
theorem search_crash_deadline (A : Models.model_disk_search_crash.Algo)
    (hsol : ∀ w, Models.model_disk_search_crash.admits A w → Models.model_disk_search_crash.Solves A w) (hk : 2 ≤ A.1.k) :
    1 + 4 * Real.pi / A.1.k ≤ A.1.T := by
  refine fault_lower hk (family_of (P := Models.parts_disk_search_crash) rfl rfl rfl rfl (Or.inl rfl) rfl rfl
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun _ _ h => nomatch h) A.1 A.2
    (by omega) ?_)
  intro p hp a
  have hS : ∃ (i : Fin A.1.k) (t : ℝ), i.val ∉ (fInst A.1.k p a.val).faulty ∧ 0 ≤ t ∧
      t ≤ A.1.T ∧ A.1.γ (fInst A.1.k p a.val) A.1.coins i t = p :=
    hsol ⟨fInst A.1.k p a.val, fInst_wf (P := Models.parts_disk_search_crash) rfl rfl rfl rfl (by omega) hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)⟩ rfl
  obtain ⟨i, t, hi, ht0, htT, hit⟩ := hS
  refine ⟨i, fun h => hi ?_, t, ht0, htT, hit⟩
  simp only [fInst, Finset.mem_singleton]
  exact congrArg Fin.val h

/-- **`disk_byzantine_wireless`: every solving algorithm of a team `k ≥ 2` has deadline at least `1 + 4π/k`.** -/
theorem byzantine_wireless_deadline (A : Models.model_disk_byzantine_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_byzantine_wireless.admits A w → Models.model_disk_byzantine_wireless.Solves A w) (hk : 2 ≤ A.1.k) :
    1 + 4 * Real.pi / A.1.k ≤ A.1.T := by
  refine fault_lower hk (family_of (P := Models.parts_disk_byzantine_wireless) rfl rfl rfl rfl (Or.inr rfl) rfl rfl
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun _ _ h => nomatch h) A.1 A.2
    (by omega) ?_)
  intro p hp a
  have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p a.val).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
      ∃ e ∈ (fInst A.1.k p a.val).exits, A.1.γ (fInst A.1.k p a.val) A.1.coins i t = e :=
    hsol ⟨fInst A.1.k p a.val, fInst_wf (P := Models.parts_disk_byzantine_wireless) rfl rfl rfl rfl (by omega) hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)⟩ rfl
  obtain ⟨j, hj⟩ := exists_other hk a
  obtain ⟨t, ht0, htT, e, he, het⟩ := hS j (by
    simp only [fInst, Finset.mem_singleton]
    exact fun h => hj (Fin.ext h))
  have hep : e = p := Finset.mem_singleton.mp he
  exact ⟨j, hj, t, ht0, htT, het.trans hep⟩

/-- **`disk_byzantine_f2f`: every solving algorithm of a team `k ≥ 2` has deadline at least `1 + 4π/k`.** -/
theorem byzantine_f2f_deadline (A : Models.model_disk_byzantine_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_byzantine_f2f.admits A w → Models.model_disk_byzantine_f2f.Solves A w) (hk : 2 ≤ A.1.k) :
    1 + 4 * Real.pi / A.1.k ≤ A.1.T := by
  refine fault_lower hk (family_of (P := Models.parts_disk_byzantine_f2f) rfl rfl rfl rfl (Or.inr rfl) rfl rfl
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun _ _ h => nomatch h) A.1 A.2
    (by omega) ?_)
  intro p hp a
  have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p a.val).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
      ∃ e ∈ (fInst A.1.k p a.val).exits, A.1.γ (fInst A.1.k p a.val) A.1.coins i t = e :=
    hsol ⟨fInst A.1.k p a.val, fInst_wf (P := Models.parts_disk_byzantine_f2f) rfl rfl rfl rfl (by omega) hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)⟩ rfl
  obtain ⟨j, hj⟩ := exists_other hk a
  obtain ⟨t, ht0, htT, e, he, het⟩ := hS j (by
    simp only [fInst, Finset.mem_singleton]
    exact fun h => hj (Fin.ext h))
  have hep : e = p := Finset.mem_singleton.mp he
  exact ⟨j, hj, t, ht0, htT, het.trans hep⟩

/-- **`disk_crash_f2f`: every solving algorithm of a team `k ≥ 2` has deadline at least `1 + 4π/k`.** -/
theorem crash_f2f_deadline (A : Models.model_disk_crash_f2f.Algo)
    (hsol : ∀ w, Models.model_disk_crash_f2f.admits A w → Models.model_disk_crash_f2f.Solves A w) (hk : 2 ≤ A.1.k) :
    1 + 4 * Real.pi / A.1.k ≤ A.1.T := by
  refine fault_lower hk (family_of (P := Models.parts_disk_crash_f2f) rfl rfl rfl rfl (Or.inl rfl) rfl rfl
    (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩)
    (fun _ _ h => nomatch h) A.1 A.2
    (by omega) ?_)
  intro p hp a
  have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p a.val).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
      ∃ e ∈ (fInst A.1.k p a.val).exits, A.1.γ (fInst A.1.k p a.val) A.1.coins i t = e :=
    hsol ⟨fInst A.1.k p a.val, fInst_wf (P := Models.parts_disk_crash_f2f) rfl rfl rfl rfl (by omega) hp _
      (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩) (fun h => nomatch h)⟩ rfl
  obtain ⟨j, hj⟩ := exists_other hk a
  obtain ⟨t, ht0, htT, e, he, het⟩ := hS j (by
    simp only [fInst, Finset.mem_singleton]
    exact fun h => hj (Fin.ext h))
  have hep : e = p := Finset.mem_singleton.mp he
  exact ⟨j, hj, t, ht0, htT, het.trans hep⟩

/-! ## The rows -/

/-- **`obligation_lb_Georgiou2023OptimalCircle_disk_search_crash_0`** ([Georgiou2023OptimalCircle] Theorem 1 at `f = 1`), over the
generated model: for every team `k ≥ 2`, `1 + 4π/k` (attained: the instance itself). -/
theorem lb_Georgiou2023OptimalCircle_disk_search_crash_0 :
    Claims.evacuation.obligation_lb_Georgiou2023OptimalCircle_disk_search_crash_0
      Models.model_disk_search_crash Models.model_disk_search_crash_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hD' : (2 : ℝ) ≤ (w₀.1.k : ℝ) := hD
  have hk : 2 ≤ A.1.k := by rw [← hk0]; exact_mod_cast hD'
  have hT := search_crash_deadline A hsol hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 1 + 2 * Real.pi * (1 + 1) / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  have e : 2 * Real.pi * (1 + 1) / (A.1.k : ℝ) = 4 * Real.pi / A.1.k := by ring
  linarith

/-- **`obligation_lb_Georgiou2023OptimalCircle_disk_byzantine_wireless_0`** ([Georgiou2023OptimalCircle] Theorem 1 at `f = 1`), over the
generated model: for every team `k ≥ 2`, `1 + 4π/k` (attained: the instance itself). -/
theorem lb_Georgiou2023OptimalCircle_disk_byzantine_wireless_0 :
    Claims.evacuation.obligation_lb_Georgiou2023OptimalCircle_disk_byzantine_wireless_0
      Models.model_disk_byzantine_wireless Models.model_disk_byzantine_wireless_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hD' : (2 : ℝ) ≤ (w₀.1.k : ℝ) := hD
  have hk : 2 ≤ A.1.k := by rw [← hk0]; exact_mod_cast hD'
  have hT := byzantine_wireless_deadline A hsol hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 1 + 2 * Real.pi * (1 + 1) / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  have e : 2 * Real.pi * (1 + 1) / (A.1.k : ℝ) = 4 * Real.pi / A.1.k := by ring
  linarith

/-- **`obligation_lb_Georgiou2023OptimalCircle_disk_byzantine_f2f_0`** ([Georgiou2023OptimalCircle] Theorem 1 at `f = 1`), over the
generated model: for every team `k ≥ 2`, `1 + 4π/k` (attained: the instance itself). -/
theorem lb_Georgiou2023OptimalCircle_disk_byzantine_f2f_0 :
    Claims.evacuation.obligation_lb_Georgiou2023OptimalCircle_disk_byzantine_f2f_0
      Models.model_disk_byzantine_f2f Models.model_disk_byzantine_f2f_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hD' : (2 : ℝ) ≤ (w₀.1.k : ℝ) := hD
  have hk : 2 ≤ A.1.k := by rw [← hk0]; exact_mod_cast hD'
  have hT := byzantine_f2f_deadline A hsol hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 1 + 2 * Real.pi * (1 + 1) / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  have e : 2 * Real.pi * (1 + 1) / (A.1.k : ℝ) = 4 * Real.pi / A.1.k := by ring
  linarith

/-- **`obligation_lb_Georgiou2023OptimalCircle_disk_crash_f2f_0`** ([Georgiou2023OptimalCircle] Theorem 1 at `f = 1`), over the
generated model: for every team `k ≥ 2`, `1 + 4π/k` (attained: the instance itself). -/
theorem lb_Georgiou2023OptimalCircle_disk_crash_f2f_0 :
    Claims.evacuation.obligation_lb_Georgiou2023OptimalCircle_disk_crash_f2f_0
      Models.model_disk_crash_f2f Models.model_disk_crash_f2f_assumptions := by
  intro A hsol w₀ hw₀ hD ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have hk0 : w₀.1.k = A.1.k := hw₀
  have hD' : (2 : ℝ) ≤ (w₀.1.k : ℝ) := hD
  have hk : 2 ≤ A.1.k := by rw [← hk0]; exact_mod_cast hD'
  have hT := crash_f2f_deadline A hsol hk
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  show 1 + 2 * Real.pi * (1 + 1) / ((w₀.1.k : ℕ) : ℝ) - ε ≤ A.1.T
  rw [hk0]
  have e : 2 * Real.pi * (1 + 1) / (A.1.k : ℝ) = 4 * Real.pi / A.1.k := by ring
  linarith

/-- **`obligation_optimal_time_disk_search_crash`**: the spread exploration
(`DiskSpread`) and the adversary above. -/
theorem optimal_time_disk_search_crash :
    Claims.evacuation.obligation_optimal_time_disk_search_crash
      Models.model_disk_search_crash Models.model_disk_search_crash_assumptions :=
  ⟨DiskSpread.Georgiou2023OptimalCircle_disk_search_crash_0,
    lb_Georgiou2023OptimalCircle_disk_search_crash_0⟩

end MobilityMatters.Survey.EvacuationRows.DiskFaultLower
