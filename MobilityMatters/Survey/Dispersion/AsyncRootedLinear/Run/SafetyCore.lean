module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyUnique
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyForward
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyRetrace

@[expose] public section

/-!
# Runs of `rootedRule`: settling targets are free (hub task 3410 split)

A member is *designated* at round `t` when its light says: role `2`/`3`, stage `DEC` (`4`), a
decision kind other than `1` (re-probe) and `6` (stop), and `dnew = label + 1`. If such a member
is activated and `execute` fires, it becomes settled (role `1`) at its *target*, the node behind
its recorded port `dport`. `execute` is the only way a member becomes settled (proved in
`Run/Safety.lean`, `rootedRule_role_one`).

| source | Lean name | status |
|---|---|---|
| (definition) designated member, its target | `Designated`, `target`, `TargetsFree` | DEFINED |
| [Pattanayak2025OptimalAsync] Alg. 5/6: a forward move settles at an unvisited node, Retrace drops a helper at its vacated home | `targetsFree` | PROVED (from subtasks #3453 `designated_unique`, #3454 `forward_target_free`, #3455 `retrace_target_free`, all sorry-free; model: fair SSYNC atomic LCM, finding A1) |

Proof here: two designated members are equal (`designated_unique`), so targets are distinct;
the target of a designated member is free by `retrace_target_free` (kinds `4`/`5`) or
`forward_target_free` (the other kinds).  Statement checked by a scratch simulator of
`rootedRule` before the split (3000 runs, no violation).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- Agent `i` is a member designated to settle at round `t`. -/
def Designated {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Prop :=
  ((R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3) ∧
    (decode (R.lt t i).reg).stage = 4 ∧ (decode (R.lt t i).reg).dkind ≠ 1 ∧
    (decode (R.lt t i).reg).dkind ≠ 6 ∧ R.lab i + 1 = (decode (R.lt t i).reg).dnew

/-- The node a member reaches when it carries out its recorded move (`execute`). -/
def target {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (i : Fin k) :
    Fin n :=
  stepTo R.G (R.pos t i) (toAct D (some (decode (R.lt t i).reg).dport))

/-- At round `t`, no settled agent stands on the target of a designated member, and two
designated members have different targets. -/
def TargetsFree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  ∀ i, Designated R t i →
    (∀ j, (R.lt t j).mem.data.val = 1 → R.pos t j ≠ target R t i) ∧
      ∀ j, j ≠ i → Designated R t j → target R t j ≠ target R t i

/-- **Settling targets are free** on every run from a rooted start. -/
theorem targetsFree {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) : ∀ t, TargetsFree R t := by
  intro t i hi
  obtain ⟨hrole, hst, h1, h6, hnew⟩ := hi
  refine ⟨fun j hj => ?_, fun j hji hj =>
    absurd (designated_unique R hroot t j i hj ⟨hrole, hst, h1, h6, hnew⟩) hji⟩
  by_cases hk : (decode (R.lt t i).reg).dkind = 4 ∨ (decode (R.lt t i).reg).dkind = 5
  · exact retrace_target_free R hroot t i hrole hst hk hnew j hj
  · rw [not_or] at hk
    exact forward_target_free R hroot t i hrole hst h1 h6 hk.1 hk.2 hnew j hj

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
