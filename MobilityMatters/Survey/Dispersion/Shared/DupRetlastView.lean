module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHist

@[expose] public section

/-!
# Shared helper of the Retrace `Run` files

One proof of the helper that `Run/MacroMoveRetLast.lean` (`retLast_view`),
`Run/MacroMoveRetPar.lean` (`retPar_view`) and `Run/MacroMoveRetStop.lean`
(`rs_view`) used to prove separately (hub task 7769). Those files import
this module and keep their old public names as thin applications, statements
unchanged.

| source | Lean name | status |
|---|---|---|
| (helper) a settled view at the node of a member is the light of a settled agent there | `retlast_view` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- A settled view co-located with a member `i` is the light of a settled agent `j` at the node of
`i`. -/
theorem retlast_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    (i : Fin k) (hmem : IsMember R t i) (o : View)
    (hin : o ∈ viewOf (R.lt t i) :: sh_osOf (coLights (R.pos t) (R.lt t) i)) (hrole : o.role = 1) :
    ∃ j : Fin k, viewOf (R.lt t j) = o ∧ R.pos t j = R.pos t i ∧ (R.lt t j).mem.data.val = 1 := by
  rcases List.mem_cons.mp hin with h | h
  · exfalso
    have : (viewOf (R.lt t i)).role = (R.lt t i).mem.data.val := rfl
    rw [← h, hrole] at this
    unfold IsMember at hmem
    omega
  · obtain ⟨m, hm, hmv⟩ := mem_os.mp h
    unfold coLights at hm
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.mp hm
    have hj' := (Finset.mem_filter.mp (Finset.mem_val.mp hj)).2
    refine ⟨j, hmv, hj'.2, ?_⟩
    have : (viewOf (R.lt t j)).role = (R.lt t j).mem.data.val := rfl
    rw [← this, hmv, hrole]

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
