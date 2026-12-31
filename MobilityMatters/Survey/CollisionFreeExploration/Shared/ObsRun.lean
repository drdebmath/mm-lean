module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ActiveSucc
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.EntrySucc

@[expose] public section

/-!
# The five observation rounds of the radius-2 algorithm

One copy of the helper `obs_run` for the radius-2 algorithm `r2Algo`, shared by
`TwoRadius2BothCommon`, `TwoRadius2CycleACommon`, `TwoRadius2DepartCycleA`,
`TwoRadius2DepartCycleB` and `TwoRadius2Frozen` of the variant `two_radius_2`. Each of those files
keeps its old theorem name as a thin application of `ObsRun.obs_run`.

An active agent in mode 2 with counter 1 that has not moved spends the next four rounds
observing. It stays on its node, keeps its entry port, raises the counter by one per round and
appends what it sees of the other agent to `seen`.

| Source | Lean name | Status |
|---|---|---|
| `r2Algo` observation (`tr_obs`, `TwoRadius2Run.memAt_succ_active`, `pos_succ_active`) | `ObsRun.obs_run` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.ObsRun

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-- **The observation**: an agent in mode 2 with counter 1 that has not moved stays on its node
for four rounds. After `k ≤ 4` rounds it is active in mode 2 with counter `1 + k`, has not moved,
has appended the `k` observations `otherAt` of its views to `seen`, and keeps its node and entry
port. -/
theorem obs_run (w : CFInstance) (s : ℕ) (P : Fin w.k) (hact : Active w s P)
    (hm : (memAt w s P).mode = 2) (hc : (memAt w s P).cnt = 1) (hmv : (memAt w s P).moved = false) :
    ∀ k, k ≤ 4 → Active w (s + k) P ∧ (memAt w (s + k) P).mode = 2 ∧
      (memAt w (s + k) P).cnt = 1 + k ∧ (memAt w (s + k) P).moved = false ∧
      (memAt w (s + k) P).seen =
        (memAt w s P).seen ++ (List.range k).map (fun j => otherAt (viewOf w (s + j) P)) ∧
      (st w (s + k) P).pos = (st w s P).pos ∧ (st w (s + k) P).entry = (st w s P).entry
  | 0, _ => ⟨hact, hm, hc, hmv, by simp, rfl, rfl⟩
  | k + 1, hk => by
    obtain ⟨a, m2, c1, mv, se, ps, en⟩ := obs_run w s P hact hm hc hmv k (by omega)
    have htr := tr_obs w.bound (memAt w (s + k) P) (viewOf w (s + k) P) m2 (by omega) mv
    have hmem : memAt w (s + (k + 1)) P = _ :=
      (memAt_succ_active w (s + k) P a).trans (congrArg Prod.fst htr)
    refine ⟨ActiveSucc.active_succ w (s + k) P a (by rw [htr]; simp), by rw [hmem]; exact m2,
      by rw [hmem]; simp only [c1]; omega, by rw [hmem]; exact mv, ?_, ?_, ?_⟩
    · rw [hmem]
      simp only [se, List.range_succ, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc]
    · rw [← ps]
      exact (pos_succ_active w (s + k) P a).trans (by rw [htr]; rfl)
    · rw [← en]
      exact (EntrySucc.entry_succ w (s + k) P a).trans (by rw [htr])

end MobilityMatters.Survey.CollisionFreeExploration.ObsRun
