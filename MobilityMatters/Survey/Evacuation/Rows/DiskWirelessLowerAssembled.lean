module

public import MobilityMatters.Survey.EvacuationDiskWirelessLower.Abstract
public import MobilityMatters.Survey.Evacuation.Rows.DiskTwoWirelessAssembled
public import MobilityMatters.Assemble.Search.ComposeFacts

@[expose] public section

/-!
# Two wireless robots in the disk: the lower bound and optimality, generated model

Czyzowicz et al. 2014, Theorem 4 (Appendix B, Lemma 6 with `k = 2`, `x = 2π/3`),
over the **unchanged generated model** `Models.model_disk_two_wireless`.

Every admissible strategy (two robots, start at the centre, unit speed, the
generated wireless causality condition `CommOk .wireless`) that solves every
admitted world has deadline `T ≥ 1 + 2π/3 + √3`. Its real cost is the
expectation of the constant `T`, hence the bound is attained in every world
(`lower_attained`). With the proved upper bound of Algorithm A2
(`TwoWireless.Assembled.upper_real_exact`) this discharges both the survey's
lower-bound row and its optimality row.

The runs used by the adversary are the native instances `exitInstance p` (the
`ofDisk` instance with exit `p`); they have the same shape, so the generated
causality condition compares them.
At each generated variant used here, the migrated helper statements over
parts are definitionally equal to the reference-engine statements. Generated
survey row statements and their statuses are unchanged.
-/

namespace MobilityMatters.Survey.EvacuationDisk.WirelessLower.Assembled

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.EvacuationDisk

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "S1" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- A reference exit. -/
noncomputable def refExit : OneExit := ⟨⟨circlePoint 0, circlePoint_mem_sphere 0⟩⟩

/-- The native disk instance with its single exit at `p`. -/
noncomputable def exitInstance (p : E) : SearchInstance :=
  { SearchInstance.ofDisk refExit with hidden := p, exits := {p} }

/-- On the unit circle, the native instance `exitInstance p` is definitionally the `ofDisk`
instance whose single exit is the point `p`. Used by `exitInstance_wf` to transfer
well-formedness of `ofDisk` instances to `exitInstance p`. -/
theorem exitInstance_eq {p : E} (hp : p ∈ S1) :
    exitInstance p = SearchInstance.ofDisk ⟨⟨p, hp⟩⟩ := rfl

/-- For an exit `p` on the unit circle, `exitInstance p` is well-formed for the generated parts of
the two-wireless disk model. Proved by rewriting with `exitInstance_eq` and applying
`ofDisk_wellFormed`. Used in `deadline_ge` to apply the admissibility conditions (start,
speed, causality) and the solving hypothesis to the runs of the adversary. -/
theorem exitInstance_wf {p : E} (hp : p ∈ S1) :
    Compose.WellFormed Models.parts_disk_two_wireless (exitInstance p) := by
  rw [exitInstance_eq hp]
  exact ofDisk_wellFormed _

/-- Any two native instances `exitInstance p` and `exitInstance q` have the same shape (they
differ only in the hidden exit). This is what lets the generated causality condition compare
the two runs; used in `deadline_ge` with `CommOk.found`. -/
theorem exitInstance_sameShape (p q : E) : SameShape (exitInstance p) (exitInstance q) := by
  simp [SameShape, exitInstance]

/-- Every admissible solving strategy of the generated model has deadline at least
`1 + 2π/3 + √3`. -/
theorem deadline_ge (A : Models.model_disk_two_wireless.Algo)
    (hsol : ∀ w, Models.model_disk_two_wireless.admits A w →
      Models.model_disk_two_wireless.Solves A w) :
    1 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ A.val.T := by
  have hadm : Compose.Admissible Models.parts_disk_two_wireless A.val := A.property
  obtain ⟨hk, hstart, hspeed, -, hcomm, -, -, -⟩ := hadm
  have hk2 : A.val.k = 2 := hk
  let run : E → Fin A.val.k → ℝ → E := fun p => A.val.γ (exitInstance p) A.val.coins
  refine lower_bound (k := A.val.k) (by omega) (by omega) (run := run) ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp i
    exact hstart _ (exitInstance_wf hp) _ i
  · intro p hp i
    exact hspeed _ (exitInstance_wf hp) i
  · intro p q hp hq s hs0 hnp hnq i
    by_contra hne
    obtain ⟨j, u, hu0, hus, hfound⟩ :=
      CommOk.found (c := .wireless) (hcomm _ _ (exitInstance_wf hp) (exitInstance_wf hq)) (exitInstance_sameShape p q)
        A.val.coins i s hne
    rcases hfound with ⟨s', hs'0, hs'u, hs'⟩ | ⟨s', hs'0, hs'u, hs'⟩
    · exact hnp j s' hs'0 (by linarith) hs'
    · exact hnq j s' hs'0 (by linarith) hs'
  · intro p hp i
    have h := hsol ⟨exitInstance p, exitInstance_wf hp⟩ (by
      change (exitInstance p).k = A.val.k
      rw [hk2]; rfl)
    have h' := (TwoWireless.Assembled.native_solves_iff A _).mp h
    obtain ⟨t, ht0, htT, e, he, het⟩ := h' i (by simp [exitInstance, SearchInstance.ofDisk])
    have : e = p := by simpa [exitInstance] using he
    refine ⟨t, ht0, htT, ?_⟩
    change A.val.γ (exitInstance p) A.val.coins i t = p
    exact het.trans this

/-- The attained reading: every solving strategy costs at least the bound in a
concrete admitted-or-not world (here the example world). -/
theorem lower_attained :
    RNeeds.attained Models.model_disk_two_wireless (1 + 2 * Real.pi / 3 + Real.sqrt 3) := by
  intro A hsol
  refine ⟨TwoWireless.Assembled.exampleWorld, ?_⟩
  change 1 + 2 * Real.pi / 3 + Real.sqrt 3 ≤ A.val.dist.expect (fun _ => A.val.T)
  rw [SearchDistribution.expect_const]
  exact deadline_ge A hsol

/-- **The survey's lower-bound row** (Czyzowicz 2014, Theorem 4), generated model. -/
theorem source_lower :
    Claims.evacuation.obligation_lb_Czyzowicz2014Evacuating_disk_two_wireless_0
      Models.model_disk_two_wireless Models.model_disk_two_wireless_assumptions := by
  change RNeeds Models.model_disk_two_wireless (1 + 2 * Real.pi / 3 + Real.sqrt 3)
  exact RNeeds.of_attained lower_attained

/-- **The survey's optimality row**: the exact upper bound of Algorithm A2 and the
matching lower bound. -/
theorem source_optimal :
    Claims.evacuation.obligation_optimal_time_disk_two_wireless
      Models.model_disk_two_wireless Models.model_disk_two_wireless_assumptions := by
  refine ⟨?_, ?_⟩
  · exact TwoWireless.Assembled.upper_real_exact
  · exact source_lower

/-- Non-vacuity of the lower bound: a solving strategy exists (A2), and an
admitted world exists. -/
theorem nonvacuous :
    (∃ A : Models.model_disk_two_wireless.Algo, ∀ w,
      Models.model_disk_two_wireless.admits A w ∧ Models.model_disk_two_wireless.Solves A w) :=
  ⟨TwoWireless.Assembled.solver, fun w =>
    ⟨TwoWireless.Assembled.solver_admits w, TwoWireless.Assembled.solver_solves w⟩⟩

end MobilityMatters.Survey.EvacuationDisk.WirelessLower.Assembled
