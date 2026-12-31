module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2PreJoint
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Route
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Joint

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the run without approach (hub task 537)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 537, coverage and stop of `TwoRadius2Algo.r2Algo`). If no agent ever leaves exploration,
wait or done (`TwoRadius2PreJoint.Low` at every round, i.e. no agent ever sees the other while in
mode 0 or 1), each agent runs the whole route in mode 0 (one cross per round), so it visits every
node (`TwoRadius2Route.route_covers`, `N = bound ≥ n`), then waits `waitLen` rounds and stops.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §4 phases 1-2 (independent exploration, wait, stop), for `r2Algo` | `solo_agent` | STATED (subtask) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Solo

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint

/-- An active agent in either of the first two modes would enter mode 2 if it saw the other
agent. The next round being Low rules this out. -/
private theorem other_absent (w : CFInstance) (t : ℕ) (i : Fin w.k) (ha : Active w t i)
    (hm : (memAt w t i).mode < 2) (hl : Low w (t + 1) i) :
    (otherAt (viewOf w t i)).isSome = false := by
  cases h : (otherAt (viewOf w t i)).isSome with
  | false => rfl
  | true =>
    have htr := (tr_low w.bound (memAt w t i) (viewOf w t i) (Or.inl hm)).2.1 h hm
    have hmode : (memAt w (t + 1) i).mode = 2 := by
      rw [memAt_succ_active w t i ha, htr]
      rfl
    rcases hl with hl | hl
    · rw [hmode] at hl
      exact (Nat.lt_irrefl _ hl).elim
    · rw [hmode] at hl
      exact ((by decide : ¬ 6 ≤ 2) hl).elim

/-- The route uses the memory after `upd`, which reads the new entry port after a move. -/
abbrev OnRoute (w : CFInstance) (t : ℕ) (i : Fin w.k) (r : Fin w.g.n × ℕ × ℕ × ℕ) :
    Prop :=
  Active w t i ∧ (memAt w t i).mode = 0 ∧ (st w t i).pos = r.1 ∧
    (upd (memAt w t i) (viewOf w t i)).rm = r.2.1 ∧
    (upd (memAt w t i) (viewOf w t i)).rk = r.2.2.1 ∧
    (upd (memAt w t i) (viewOf w t i)).re = r.2.2.2 ∧ r.2.2.2 < w.g.deg r.1

open TwoRadius2Route in
/-- For an agent in mode 0 whose memory and position match the route state `r` (`OnRoute`), when the agent is Low at the next round (it never saw the other agent), the transition `tr` is the route step. If `rNC` gives a next cross `(p, m, k)`, the agent moves through port `p` with the route counters set to `m` and `k` and `moved := true`. If the route has ended (`none`), it stays and switches to mode 1 (wait) with counter 1. -/
private theorem explore_transition (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (r : Fin w.g.n × ℕ × ℕ × ℕ) (hr : OnRoute w t i r) (hl : Low w (t + 1) i) :
    tr w.bound (memAt w t i) (viewOf w t i) =
      match rNC w.g w.bound r with
      | some (p, m, k) =>
        ({ upd (memAt w t i) (viewOf w t i) with rm := m, rk := k, moved := true }, .move p)
      | none => ({ upd (memAt w t i) (viewOf w t i) with mode := 1, cnt := 1 }, .stay) := by
  obtain ⟨ha, hmode, hpos, hrm, hrk, hre, -⟩ := hr
  have hnone := other_absent w t i ha (hmode ▸ (by decide : 0 < 2)) hl
  have hu : (upd (memAt w t i) (viewOf w t i)).mode = 0 :=
    (upd_mode _ _).trans hmode
  have hd : (viewOf w t i).deg = w.g.deg r.1 := hpos ▸ rfl
  simp only [tr, hu, hnone, Bool.false_eq_true, ite_false, routeStep, hd, hrm, hrk, hre, rNC]
  rcases nextCross w.bound (w.g.deg r.1) (fuel w.bound) r.2.1 r.2.2.1 r.2.2.2 with
    _ | ⟨p, m, k⟩ <;> rfl

open TwoRadius2Joint TwoRadius2Route in
/-- One cross of the route is followed by the agent. If the agent is `OnRoute` for `r` at round `t`, is Low at round `t + 1`, and `rNC` gives a next cross `(p, m, k)`, then at round `t + 1` it is `OnRoute` for `routeNext r`: it is active, in mode 0, at the neighbour of `r.1` through port `p`, with the route counters `m`, `k` and the entry port `back r.1 p`. The hypothesis `PortsOk` guarantees that the port is valid. -/
private theorem cross_follows_route (w : CFInstance) (hp : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (r : Fin w.g.n × ℕ × ℕ × ℕ) (hr : OnRoute w t i r) (hl : Low w (t + 1) i)
    (p m k : ℕ) (hnc : rNC w.g w.bound r = some (p, m, k)) :
    OnRoute w (t + 1) i (routeNext w.g w.bound r) := by
  have htr := explore_transition w t i r hr hl
  rw [hnc] at htr
  change nextCross w.bound (w.g.deg r.1) (fuel w.bound) r.2.1 r.2.2.1 r.2.2.2 =
    some (p, m, k) at hnc
  obtain ⟨ha, hmode, hpos, -, -, -, hre⟩ := hr
  have hport := nc_port_lt w.bound (w.g.deg r.1)
    (Nat.zero_lt_of_lt hre) _ _ _ _ hre p (m, k) hnc
  have hport' : p < w.g.deg (st w t i).pos := hpos ▸ hport
  have hstate := st_succ_active w t i ha
  have hmem := memAt_succ_active w t i ha
  rw [htr] at hstate hmem
  have hnext : routeNext w.g w.bound r = (w.g.nbr r.1 p, m, k, w.g.back r.1 p) := by
    simp only [routeNext, hnc]
  have hentry : (viewOf w (t + 1) i).entry = some (w.g.back r.1 p) := by
    change (st w (t + 1) i).entry = _
    rw [hstate]
    change (if p < w.g.deg (st w t i).pos then some (w.g.back (st w t i).pos p)
      else (st w t i).entry) = _
    rw [ite_eq_left hport', hpos]
  have hmov : (memAt w (t + 1) i).moved = true := by rw [hmem]
  obtain ⟨-, -, hRm, hRk, -⟩ := upd_field (memAt w (t + 1) i) (viewOf w (t + 1) i)
  rw [hnext]
  refine ⟨⟨ha.1.trans (Nat.le_succ t), by rw [hstate]; rfl⟩, ?_, ?_, ?_, ?_, ?_,
    (hp.1 r.1 p hport).1⟩
  · rw [hmem]
    exact (upd_mode _ _).trans hmode
  · rw [hstate]
    change (if p < w.g.deg (st w t i).pos then w.g.nbr (st w t i).pos p
      else (st w t i).pos) = _
    rw [ite_eq_left hport', hpos]
  · rw [hRm, hmem]
  · rw [hRk, hmem]
  · rw [upd_re_moved _ _ hmov, hentry]
    rfl

open TwoRadius2Joint in
/-- For an active agent in mode 1 (wait) that is Low at the next round, the transition `tr` depends only on the counter. If `waitLen` has been reached (`waitLen bound ≤ cnt`), the agent enters mode 6 and stops. Otherwise it stays and increments the counter `cnt`. -/
private theorem wait_transition (w : CFInstance) (t : ℕ) (i : Fin w.k) (ha : Active w t i)
    (hm : (memAt w t i).mode = 1) (hl : Low w (t + 1) i) :
    tr w.bound (memAt w t i) (viewOf w t i) =
      if waitLen w.bound ≤ (memAt w t i).cnt then
        ({ upd (memAt w t i) (viewOf w t i) with mode := 6 }, .stop)
      else
        ({ upd (memAt w t i) (viewOf w t i) with cnt := (memAt w t i).cnt + 1 }, .stay) := by
  have hnone := other_absent w t i ha (hm ▸ (by decide : 1 < 2)) hl
  obtain ⟨hmode, hcnt, -⟩ := upd_field (memAt w t i) (viewOf w t i)
  have hmode' := hmode.trans hm
  simp only [tr, hmode', hnone, Bool.false_eq_true, ite_false, hcnt]

/-- The wait begins with counter 1. Each stay increments it, and the next action once the
counter reaches `waitLen` is stop. -/
private theorem stops_from_wait (w : CFInstance) (i : Fin w.k)
    (hlow : ∀ t, Low w t i) (d t : ℕ) (ha : Active w t i)
    (hm : (memAt w t i).mode = 1) (hd : waitLen w.bound ≤ (memAt w t i).cnt + d) :
    ∃ s, (st w s i).stopped = true := by
  induction d using Nat.strong_induction_on generalizing t with
  | h d ih =>
    have htr := wait_transition w t i ha hm (hlow (t + 1))
    by_cases hstop : waitLen w.bound ≤ (memAt w t i).cnt
    · refine ⟨t + 1, ?_⟩
      rw [st_succ_active w t i ha, htr, ite_eq_left hstop]
      rfl
    · rw [ite_eq_right hstop] at htr
      have ha' : Active w (t + 1) i := ⟨ha.1.trans (Nat.le_succ t), by
        rw [st_succ_active w t i ha, htr]
        rfl⟩
      have hmem := memAt_succ_active w t i ha
      rw [htr] at hmem
      have hm' : (memAt w (t + 1) i).mode = 1 := by
        rw [hmem]
        exact (upd_mode _ _).trans hm
      have hcnt : (memAt w (t + 1) i).cnt = (memAt w t i).cnt + 1 := by rw [hmem]
      have hd' : 0 < d := Nat.pos_of_ne_zero (fun h => hstop (by simpa only [h, Nat.add_zero] using hd))
      refine ih (d - 1) (Nat.sub_lt hd' Nat.one_pos) (t + 1) ha' hm' ?_
      rw [hcnt, Nat.add_assoc, Nat.add_comm 1, Nat.sub_add_cancel hd']
      exact hd

/-- **The run without approach**: if both agents are in exploration, wait or done at every
round, each agent visits every node and stops. -/
theorem solo_agent (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (hlow : ∀ t i, Low w t i) (i : Fin w.k) :
    (∀ v : Fin w.g.n, ∃ t, (st w t i).pos = v) ∧ ∃ t, (st w t i).stopped = true := by
  classical
  obtain ⟨hp, hc, -, hteam, hbound, -⟩ := hw
  obtain ⟨-, hn⟩ : w.k = 2 ∧ 3 ≤ w.g.n := hteam
  have hdeg := TwoRadius2Joint.deg_pos' w.g hc (Nat.le_trans (by decide : 2 ≤ 3) hn)
  let route := fun s => TwoRadius2Route.routeIter w.g w.bound s (w.start i, 0, 0, 0)
  have hend : ∃ s, TwoRadius2Route.rNC w.g w.bound (route s) = none :=
    ⟨fuel w.bound, TwoRadius2Route.route_ends w.g w.bound (w.start i)⟩
  let routeEnd := Nat.find hend
  have hlast : TwoRadius2Route.rNC w.g w.bound (route routeEnd) = none := Nat.find_spec hend
  have hfollows : ∀ s ≤ routeEnd, OnRoute w (w.wake i + s) i (route s) := by
    intro s
    induction s with
    | zero =>
      intro _
      change OnRoute w (w.wake i) i (w.start i, 0, 0, 0)
      have hstate := st_of_le_wake w i (w.wake i) le_rfl
      have hmem := memAt_of_le_wake w i (w.wake i) le_rfl
      refine ⟨⟨le_rfl, ?_⟩, ?_, ?_, ?_, ?_, ?_, hdeg (w.start i)⟩
      · rw [hstate]
      · rw [hmem]; rfl
      · rw [hstate]
      · rw [hmem]; rfl
      · rw [hmem]; rfl
      · rw [hmem]; rfl
    | succ s ih =>
      intro hs
      have hlt : s < routeEnd := Nat.lt_of_succ_le hs
      have hr := ih (Nat.le_of_lt hlt)
      rcases hnc : TwoRadius2Route.rNC w.g w.bound (route s) with _ | ⟨p, m, k⟩
      · exact (Nat.find_min hend hlt hnc).elim
      · have hnext : route (s + 1) = TwoRadius2Route.routeNext w.g w.bound (route s) :=
          Function.iterate_succ_apply' _ _ _
        rw [hnext]
        exact cross_follows_route w hp (w.wake i + s) i _ hr (hlow _ i) p m k hnc
  have hr := hfollows routeEnd le_rfl
  refine ⟨?_, ?_⟩
  · intro v
    obtain ⟨s, -, hv⟩ := TwoRadius2Route.route_covers w.g hp hc w.bound (hbound rfl) (w.start i) v
    by_cases hs : s ≤ routeEnd
    · exact ⟨w.wake i + s, (hfollows s hs).2.2.1.trans hv⟩
    · have hfix : TwoRadius2Route.routeNext w.g w.bound (route routeEnd) = route routeEnd := by
        unfold TwoRadius2Route.routeNext
        simp only [TwoRadius2Route.rNC] at hlast
        rw [hlast]
      have htail : route s = route routeEnd := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hs))
        change (TwoRadius2Route.routeNext w.g w.bound)^[routeEnd + d] (w.start i, 0, 0, 0) = route routeEnd
        rw [Nat.add_comm routeEnd d, Function.iterate_add_apply]
        exact (Function.IsFixedPt.iterate hfix d)
      exact ⟨w.wake i + routeEnd, hr.2.2.1.trans ((congrArg Prod.fst htail).symm.trans hv)⟩
  · let t := w.wake i + routeEnd
    have htr := explore_transition w t i (route routeEnd) hr (hlow (t + 1) i)
    rw [hlast] at htr
    have ha : Active w (t + 1) i := ⟨hr.1.1.trans (Nat.le_succ t), by
      rw [st_succ_active w t i hr.1, htr]
      rfl⟩
    have hmem := memAt_succ_active w t i hr.1
    rw [htr] at hmem
    have hm : (memAt w (t + 1) i).mode = 1 := by rw [hmem]
    exact stops_from_wait w i (fun r => hlow r i) (waitLen w.bound) (t + 1) ha hm
      (Nat.le_add_left _ _)

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Solo
