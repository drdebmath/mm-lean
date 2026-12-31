module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ProbePhase
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Decide
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.RetraceStep

@[expose] public section

/-!
# Runs of `rootedRule`: one macro-step in `O(1)` epochs (hub task 3412 split)

From a barrier after the start phase, within `E` epochs the group enters the next barrier or
every agent is settled: a probe batch (barrier stages, at most a constant number of
walk moves per scout, owner acknowledgement, execution) or one Retrace move takes `O(1)`
epochs, and the last Retrace step leaves every agent with role `1`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19 (time per probe batch / Retrace step), Alg. 4-6, for `rootedRule` | `rootedRule_progress` | PROVED here from `macroInv_run` (Run/MacroInv, #3456), `rootedRule_probePhase` (Run/ProbePhase, #3457), `rootedRule_decide` (Run/Decide, #3458), `rootedRule_retraceStep` (Run/RetraceStep, #3459), all sorry-free at the 21 Dec build |

Proof: by `macroInv_run` the members at the barrier share a mode `m ≤ 2` (clause C2 of
`MacroInv`). DFS (`m = 0`): `E₁` epochs bring the scouts back (`Returned`), then `E₂` epochs
decide, acknowledge and execute; the epochs are cut with `epochsBy_split` and moved to the
round of `Returned` with `epochsBy_start`. Retrace (`m ≠ 0`): `E₃` epochs. `E = E₁ + E₂ + E₃`.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- **One macro-step**: from a barrier `t` (after the start phase `t0`), within `E` epochs the
group is at the next barrier (entered at round `t' - 1`) or every agent is settled. -/
theorem rootedRule_progress : ∃ E : ℕ, ∀ (n D k : ℕ) (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 → ∀ t, t0 ≤ t → Barrier R t →
    ∀ r, EpochsBy (fun u => R.act (t + u)) E r →
      ∃ t', t < t' ∧ t' ≤ t + r ∧ (AllSettled R t' ∨ (¬ Barrier R (t' - 1) ∧ Barrier R t')) := by
  obtain ⟨E1, h1⟩ := rootedRule_probePhase
  obtain ⟨E2, h2⟩ := rootedRule_decide
  obtain ⟨E3, h3⟩ := rootedRule_retraceStep
  refine ⟨E1 + E2 + E3, fun n D k R hroot t0 hinit t ht hbar r hr => ?_⟩
  have hinv := macroInv_run R hroot hinit
  obtain ⟨G, m, -, -, hctx⟩ := (hinv t ht).2.2.1 hbar
  have hmode : ∀ i, IsMember R t i → (decode (R.lt t i).reg).mode = m :=
    fun i hi => (hctx i i hi hi).2.1
  by_cases hm : m = 0
  · have hr' : EpochsBy (fun u => R.act (t + u)) (E1 + E2) r :=
      epochsBy_le_j _ hr (by omega)
    obtain ⟨s, hs, hE1, hE2⟩ := epochsBy_split (fun u => R.act (t + u)) E1 E2 r hr'
    obtain ⟨t1, htt1, ht1, hret⟩ := h1 n D k R hroot t0 hinit hinv t ht hbar
      (fun i hi => (hmode i hi).trans hm) s hE1
    have hE2' : EpochsBy (fun u => R.act ((t + s) + u)) E2 (r - s) := by
      have : (fun u => (fun u => R.act (t + u)) (s + u)) = fun u => R.act ((t + s) + u) := by
        funext u; simp only [Nat.add_assoc]
      rwa [this] at hE2
    have hfrom := epochsBy_start R.act (a := t + s) (a' := t1) ht1 E2 (r - s) hE2'
    obtain ⟨t', hlt, hle, hcase⟩ := h2 n D k R hroot t0 hinit hinv t1 (by omega) hret _ hfrom
    exact ⟨t', by omega, by omega, hcase⟩
  · exact h3 n D k R hroot t0 hinit hinv t ht hbar (fun i hi => by rw [hmode i hi]; exact hm) r
      (epochsBy_le_j _ hr (by omega))

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run
