module

public import MobilityMatters.Assemble.Search.ComposeFacts
public import MobilityMatters.Survey.EvacuationRows.DiskFaultLower
public import MobilityMatters.Survey.EvacuationRows.Tour
public import MobilityMatters.Survey.Evacuation.Models.DiskThreeCrash
public import MobilityMatters.Survey.Evacuation.Models.Assumptions.DiskThreeCrash

@[expose] public section

/-!
# Three wireless robots, one crash fault: every algorithm needs `1 + 4π/3`

[Czyzowicz2017Faulty] Theorem 3(a) ("every boundary point must be visited by two robots, so
some robot explores an arc of length at least `4π/3`"), which is [Georgiou2023OptimalCircle]
Theorem 1 at `f = 1`, `k = 3`.  The adversary of `DiskFaultLower` (`fault_lower`) is written
for any team; only the well-formedness of its instances (`DiskFaultLower.fInst_wf`) was
stated for the variants with `robots = any`.  Here it is restated for `robots = three`
(`fInst_wf_three`), and the fault family of an admissible algorithm is rebuilt from it
(`family_of_three`, the proof of `DiskFaultLower.family_of`).

Non-vacuity: the tour of three robots (`Tour.tour`) solves every instance
(`three_crash_nonvacuous`), and the idle algorithm, of cost `0`, is admitted
(`three_crash_smaller_cost`).
-/

namespace MobilityMatters.Survey.EvacuationRows.DiskThreeCrashLower

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Assemble.Search.Compose
open MobilityMatters.Assemble.Search.Assumptions
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk
open MobilityMatters.Survey.EvacuationRows.DiskFaultLower

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The instance `(exit p, faulty robot a)` of a team of three is well formed in the
variant `disk-three-crash`. -/
theorem fInst_wf_three {k : ℕ} (hk : k = 3) {p : E} (hp : p ∈ S1) (a : ℕ) :
    WellFormed Models.parts_disk_three_crash (fInst k p a) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨?_, ?_, ?_, hk1, hk1, ?_, (by first | trivial | exact ⟨fun _ => one_pos, fun _ => rfl⟩ | exact ⟨fun _ => one_pos, rfl, le_rfl, fun _ _ => rfl⟩), fun h => nomatch h⟩
  · exact hk
  · show ({p} : Finset E).card = 1; simp
  · exact ⟨hp, rfl, rfl, Finset.mem_singleton_self _⟩
  · show ({a} : Finset ℕ).card ≤ 1; simp

/-- **The fault family of an admissible algorithm of `disk-three-crash`** (the proof of
`DiskFaultLower.family_of`, with the instances of a team of three). -/
theorem family_of_three (A : SearchStrategy) (hA : Admissible Models.parts_disk_three_crash A)
    (hk : A.k = 3)
    (hreach : ∀ p ∈ S1, ∀ a : Fin A.k, ∃ j, j ≠ a ∧ ∃ t, 0 ≤ t ∧ t ≤ A.T ∧
      A.γ (fInst A.k p a.val) A.coins j t = p) :
    FaultFamily A.k (fun p a => A.γ (fInst A.k p a.val) A.coins) A.T := by
  obtain ⟨-, hstart, hspeed, -, hcomm, -, -, -⟩ := hA
  have hwf : ∀ p ∈ S1, ∀ a : ℕ, WellFormed Models.parts_disk_three_crash (fInst A.k p a) :=
    fun p hp a => fInst_wf_three hk hp a
  refine ⟨?_, ?_, ?_, hreach⟩
  · intro p hp a i
    exact hstart _ (hwf p hp a.val) _ i
  · intro p hp a i
    exact hspeed _ (hwf p hp a.val) i
  · intro p q a b hp hq s hs0 hnp hnq i
    by_contra hne
    have hshape : Models.parts_disk_three_crash.faults.shape (fInst A.k p a.val)
        (fInst A.k q b.val) := fInst_shape _ _ _ _ _
    obtain ⟨j, u, hu0, hus, hnews⟩ :=
      hcomm _ _ (hwf p hp a.val) (hwf q hq b.val) hshape A.coins i s hne
    rcases news_found (Or.inl rfl) hu0 hnews with
      ⟨hja, u', hu'0, hu'u, hu'⟩ | ⟨hjb, u', hu'0, hu'u, hu'⟩
    · exact hnp j (fun h => hja (h ▸ rfl)) u' hu'0 (hu'u.trans hus) hu'
    · exact hnq j (fun h => hjb (h ▸ rfl)) u' hu'0 (hu'u.trans hus) hu'

/-- **`disk_three_crash`: every solving algorithm has deadline at least `1 + 4π/3`.** -/
theorem three_crash_deadline (A : Models.model_disk_three_crash.Algo)
    (hsol : ∀ w, Models.model_disk_three_crash.admits A w →
      Models.model_disk_three_crash.Solves A w) :
    1 + 4 * Real.pi / 3 ≤ A.1.T := by
  have hk : A.1.k = 3 := A.2.1
  have h := fault_lower (k := A.1.k) (by omega) (family_of_three A.1 A.2 hk ?_)
  · rw [hk] at h
    exact_mod_cast h
  intro p hp a
  have hS : ∀ i : Fin A.1.k, i.val ∉ (fInst A.1.k p a.val).faulty → ∃ t, 0 ≤ t ∧ t ≤ A.1.T ∧
      ∃ e ∈ (fInst A.1.k p a.val).exits, A.1.γ (fInst A.1.k p a.val) A.1.coins i t = e :=
    hsol ⟨fInst A.1.k p a.val, fInst_wf_three hk hp _⟩ rfl
  obtain ⟨j, hj⟩ := exists_other (show 2 ≤ A.1.k by omega) a
  obtain ⟨t, ht0, htT, e, he, het⟩ := hS j (by
    simp only [fInst, Finset.mem_singleton]
    exact fun h => hj (Fin.ext h))
  have hep : e = p := Finset.mem_singleton.mp he
  exact ⟨j, hj, t, ht0, htT, het.trans hep⟩

/-- The exit `(1, 0)`. -/
theorem one_mem_sphere : (!₂[1, 0] : E) ∈ S1 := diskExit_one

/-- **`obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0`** ([Czyzowicz2017Faulty]
Theorem 3(a)), over the generated model: `RNeeds (1 + 4π/3)` (attained on an admitted
instance). -/
theorem lb_Czyzowicz2017Faulty_disk_three_crash_0 :
    Claims.evacuation.obligation_lb_Czyzowicz2017Faulty_disk_three_crash_0
      Models.model_disk_three_crash Models.model_disk_three_crash_assumptions := by
  intro A hsol ε hε
  have hk : A.1.k = 3 := A.2.1
  refine ⟨⟨fInst A.1.k (!₂[1, 0]) 0, fInst_wf_three hk one_mem_sphere 0⟩, ?_⟩
  have hT := three_crash_deadline A hsol
  show _ ≤ A.1.dist.expect (fun _ => A.1.T)
  rw [SearchDistribution.expect_const]
  linarith

/-- **Non-vacuity**: the tour of three robots solves every instance of `disk-three-crash`. -/
theorem three_crash_nonvacuous :
    ∃ A : Models.model_disk_three_crash.Algo, Models.model_disk_three_crash.agents A = 3 ∧
      ∀ w, Models.model_disk_three_crash.admits A w ∧ Models.model_disk_three_crash.Solves A w :=
  ⟨⟨Tour.tour 3, Tour.tour_admissible (P := Models.parts_disk_three_crash) (k := 3) rfl rfl
    (show 3 = 3 from rfl) rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
    Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree⟩, rfl,
    fun w => ⟨w.2.1, Tour.tour_solves_all (P := Models.parts_disk_three_crash) rfl rfl rfl
      (show 3 = 3 from rfl) rfl rfl (by first | exact Or.inl rfl | exact Or.inr rfl) (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      Assemble.Search.Assumptions.Model.Algorithm.Deterministic.admitsCoinFree w⟩⟩

/-- **Smaller values exist**: the idle algorithm of three robots has cost `0` and is admitted
on every instance (it does not solve them). -/
theorem three_crash_smaller_cost :
    ∃ A : Models.model_disk_three_crash.Algo, ∀ w,
      Models.model_disk_three_crash.admits A w ∧ Models.model_disk_three_crash.cost A w = 0 :=
  ⟨⟨idleStrategy 3, idleStrategy_admissible Models.parts_disk_three_crash (show 3 = 3 from rfl) rfl
      (by first | exact Or.inl rfl | exact Or.inr rfl) disk_startIn
      (by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
      (by first | exact Model.Algorithm.Deterministic.admitsCoinFree | exact Model.Algorithm.Randomized.admitsCoinFree)⟩, fun w =>
    ⟨w.2.1, by
      change (idleStrategy 3).dist.expect (fun _ => (idleStrategy 3).T) = 0
      rw [SearchDistribution.expect_const]; rfl⟩⟩

#print axioms lb_Czyzowicz2017Faulty_disk_three_crash_0
#print axioms three_crash_nonvacuous
#print axioms three_crash_smaller_cost

end MobilityMatters.Survey.EvacuationRows.DiskThreeCrashLower
