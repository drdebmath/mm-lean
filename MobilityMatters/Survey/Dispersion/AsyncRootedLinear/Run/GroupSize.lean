module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.GroupRoles
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.GroupCharge

@[expose] public section

/-!
# Runs of `rootedRule`: the group stays large (hub task 3447 split)

Each non-root owner that stays at home charges a distinct helper anchored at it (Alg. 3 `Can_Vacate`, replaced by `vacOK`), so the group (unsettled agents and helpers) keeps at least `(k - 3)/2` members while an unsettled agent exists.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8 (group size), for `rootedRule`, graphs without self-loops | `rootedRule_group_large` | PROVED (from `rootedRule_role_cases`, #3544, and `rootedRule_settled_le_members`, #3545 via `rootedRule_chargeOk`, #4095; hub build PASSED, standard axioms) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only. Graphs: no self-loops
(hypothesis `hloop`; source p. 5 "We consider a simple, undirected, connected graph G"; coordinator
ruling 16 Dec 2026 on hub tasks 3507/3545/3723). Without `hloop` the statement is false:
`Run/ChargeWitness.lean` (`not_group_large`, hub task 3723). Parallel links are excluded by
`PortGraph.nbr_inj`; no further hypothesis is added.

Proof (hub task 3507): after the start phase every agent is settled or a member
(`rootedRule_role_cases`, subtask), and at a barrier with an unsettled member the settled agents
are at most the members plus `3` (`rootedRule_settled_le_members`, subtask), so
`k ≤ #settled + #members ≤ 2 #members + 3`. The per-agent charge of the first paragraph is false
as stated (a child whose port `0` is a loop and whose port `1` leads to its parent stays with no
helper anchored at it; simulation note on task 3507, compiled witness `Run/ChargeWitness.lean`);
the counting is done in the subtask, on graphs without self-loops.

-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

open Classical in
/-- **The group stays large**: at a barrier after the start phase with an unsettled member, the
group has at least `(k - 3) / 2` members, on a port graph without self-loops (`hloop`, source p. 5). -/
theorem rootedRule_group_large {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → Barrier R t → (∃ i, (R.lt t i).mem.data.val = 2) →
      k ≤ 2 * (Finset.univ.filter (fun i => IsMember R t i)).card + 3 := by
  intro t ht hb hu
  have hcases := rootedRule_role_cases R hroot hinit t ht
  have hle := rootedRule_settled_le_members R hloop hroot hinit t ht hb hu
  have hsub : (Finset.univ : Finset (Fin k)) ⊆
      Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1) ∪
        Finset.univ.filter (fun i => IsMember R t i) := by
    intro i _
    rcases hcases i with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hk := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_univ, Fintype.card_fin] at hk
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
