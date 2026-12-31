module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2PreJoint
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Route

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: no agent has stopped at the first approach (hub task 557)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (proved; hub
tasks 557 and 635; used by `TwoRadius2Sync.first_sees_joint`). At the first round `T` with an agent `A` of
`TwoRadius2Algo.r2Algo` in a mode of the handshake or later (not `TwoRadius2PreJoint.Low`), the
other agent `B` has not stopped: a stopped agent ran its whole route (which passes every node, so
the other agent was awake before it ended) and waited `waitLen = 2 · fuel N` rounds, longer than
the other's route; after both routes both agents stay on their nodes, so the approach seen at
`T - 1` was already seen earlier, against the minimality of `T`.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] §4 phases 1-2 (route, wait `2 · fuel N`), for `r2Algo` | `no_stopped_at_approach` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2NoStop

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint

/-- If `nextCross` returns a port `p` from a current port `e` with `e < d` (and `0 < d`, with `f` the remaining fuel), then the returned port `p` is also `< d`. Segment and letter turns preserve this bound. -/
private theorem cross_port_lt (N d : ℕ) (hd : 0 < d) :
    ∀ f m k e p m' k' : ℕ, e < d →
      nextCross N d f m k e = some (p, m', k') → p < d := by
  intro f
  induction f with
  | zero =>
    intro m k e p m' k' he h
    simp [nextCross] at h
  | succ f ih =>
    intro m k e p m' k' he h
    by_cases hm : N < m
    · simp [nextCross, hm] at h
    · simp only [nextCross, hm, ↓reduceIte] at h
      cases hw : (word m)[k]? with
      | none =>
        simp only [hw] at h
        exact ih _ _ _ _ _ _ hd h
      | some c =>
        cases c with
        | none =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
          simpa only [← h.1] using he
        | some a =>
          simp only [hw] at h
          exact ih _ _ _ _ _ _ (Nat.mod_lt _ hd) h

/-- The route from `v` has an earliest cut `R ≤ fuel N`: `rNC` at `routeIter g N R (v, 0, 0, 0)` is `none`, and `rNC` is not `none` at any earlier `s < R`. Taken as the least such `R` witnessed by `route_ends`. -/
theorem route_cut (g : CFGraph) (N : ℕ) (v : Fin g.n) :
    ∃ R ≤ fuel N,
      TwoRadius2Route.rNC g N (TwoRadius2Route.routeIter g N R (v, 0, 0, 0)) = none ∧
        ∀ s < R,
          TwoRadius2Route.rNC g N (TwoRadius2Route.routeIter g N s (v, 0, 0, 0)) ≠ none := by
  classical
  have h : ∃ s,
      TwoRadius2Route.rNC g N (TwoRadius2Route.routeIter g N s (v, 0, 0, 0)) = none :=
    ⟨fuel N, TwoRadius2Route.route_ends g N v⟩
  exact ⟨Nat.find h, Nat.find_min' h (TwoRadius2Route.route_ends g N v), Nat.find_spec h,
    fun s hs => Nat.find_min h hs⟩

/-- If the route from `v` has ended by `R` (`rNC` at `routeIter g N R (v, 0, 0, 0)` is `none`), then every node `u` is visited at some `s ≤ R`: `route_covers` gives a visit within `fuel N`, and once `rNC` is `none` the route state is fixed, so a visit after `R` is already a visit at `R`. -/
private theorem covers_by_cut (g : CFGraph) (hg : g.PortsOk) (hc : g.Connected)
    (N : ℕ) (hN : g.n ≤ N) (v u : Fin g.n) (R : ℕ)
    (hR : TwoRadius2Route.rNC g N (TwoRadius2Route.routeIter g N R (v, 0, 0, 0)) = none) :
    ∃ s ≤ R, (TwoRadius2Route.routeIter g N s (v, 0, 0, 0)).1 = u := by
  obtain ⟨s, -, hs⟩ := TwoRadius2Route.route_covers g hg hc N hN v u
  by_cases h : s ≤ R
  · exact ⟨s, h, hs⟩
  · let x := TwoRadius2Route.routeIter g N R (v, 0, 0, 0)
    have hnext : nextCross N (g.deg x.1) (fuel N) x.2.1 x.2.2.1 x.2.2.2 = none := hR
    have hfixed : ∀ d, (TwoRadius2Route.routeNext g N)^[d] x = x := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [Function.iterate_succ_apply', ih]
        simp only [TwoRadius2Route.routeNext, hnext]
    have hsame : TwoRadius2Route.routeIter g N s (v, 0, 0, 0) = x := by
      calc
        _ = TwoRadius2Route.routeIter g N (s - R + R) (v, 0, 0, 0) := by
          rw [show s - R + R = s by omega]
        _ = x := by
          change (TwoRadius2Route.routeNext g N)^[s - R + R] (v, 0, 0, 0) = x
          rw [Function.iterate_add_apply]
          exact hfixed (s - R)
    exact ⟨R, le_rfl, (congrArg Prod.fst hsame).symm.trans hs⟩

/-- In exploration (`(memAt w t i).mode = 0`) with no other agent seen, `tr` follows the route encoded by the updated memory tuple `x`: if `rNC` of `x` is `none` it switches to mode `1` with `cnt = 1` and stays; if `rNC` of `x` is `some (p, m, k)` it updates `rm` and `rk` to `m` and `k`, sets `moved`, and moves along port `p`. -/
private theorem explore_tr (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (x : Fin w.g.n × ℕ × ℕ × ℕ)
    (hm : (memAt w t i).mode = 0) (ho : (otherAt (viewOf w t i)).isSome = false)
    (hx : ((st w t i).pos, (upd (memAt w t i) (viewOf w t i)).rm,
      (upd (memAt w t i) (viewOf w t i)).rk, (upd (memAt w t i) (viewOf w t i)).re) = x) :
    tr w.bound (memAt w t i) (viewOf w t i) =
      match TwoRadius2Route.rNC w.g w.bound x with
      | none => ({ upd (memAt w t i) (viewOf w t i) with mode := 1, cnt := 1 }, .stay)
      | some (p, m, k) =>
        ({ upd (memAt w t i) (viewOf w t i) with rm := m, rk := k, moved := true }, .move p) := by
  rw [← hx]
  have hmode := (upd_mode (memAt w t i) (viewOf w t i)).trans hm
  have hdeg : (viewOf w t i).deg = w.g.deg (st w t i).pos := by
    rfl
  cases hn : nextCross w.bound (w.g.deg (st w t i).pos) (fuel w.bound)
      (upd (memAt w t i) (viewOf w t i)).rm (upd (memAt w t i) (viewOf w t i)).rk
      (upd (memAt w t i) (viewOf w t i)).re with
  | none => simp [tr, hmode, ho, routeStep, TwoRadius2Route.rNC, hdeg, hn]
  | some z =>
    obtain ⟨p, m, k⟩ := z
    simp [tr, hmode, ho, routeStep, TwoRadius2Route.rNC, hdeg, hn]

/-- While no other agent is seen before `L` (for an active agent in mode `< 2`) and `rNC` is not `none` at every `s < R`, the agent starting at `w.start i` follows `routeIter` from its wake round: for `s ≤ R` with `w.wake i + s ≤ L` it is active, in mode `0`, its updated memory tuple equals `routeIter g N s (w.start i, 0, 0, 0)`, and the current port is `<` the degree of the current node. -/
theorem route_prefix (w : CFInstance) (hg : w.g.PortsOk)
    (hdeg : ∀ x, 0 < w.g.deg x) (L : ℕ) (i : Fin w.k) (R : ℕ)
    (hbefore : ∀ s < R, TwoRadius2Route.rNC w.g w.bound
      (TwoRadius2Route.routeIter w.g w.bound s (w.start i, 0, 0, 0)) ≠ none)
    (hno : ∀ t < L, Active w t i → (memAt w t i).mode < 2 →
      (otherAt (viewOf w t i)).isSome = false) :
    ∀ s ≤ R, w.wake i + s ≤ L →
      let x := TwoRadius2Route.routeIter w.g w.bound s (w.start i, 0, 0, 0)
      Active w (w.wake i + s) i ∧ (memAt w (w.wake i + s) i).mode = 0 ∧
        ((st w (w.wake i + s) i).pos,
          (upd (memAt w (w.wake i + s) i) (viewOf w (w.wake i + s) i)).rm,
          (upd (memAt w (w.wake i + s) i) (viewOf w (w.wake i + s) i)).rk,
          (upd (memAt w (w.wake i + s) i) (viewOf w (w.wake i + s) i)).re) = x ∧
        x.2.2.2 < w.g.deg x.1 := by
  intro s
  induction s with
  | zero =>
    intro _ _
    simp only [Nat.add_zero]
    have hs := st_of_le_wake w i (w.wake i) le_rfl
    have hm := memAt_of_le_wake w i (w.wake i) le_rfl
    refine ⟨⟨le_rfl, ?_⟩, ?_, ?_, hdeg (w.start i)⟩
    · rw [hs]
    · rw [hm]; rfl
    · rw [hs, hm]; rfl
  | succ s ih =>
    intro hs ht
    let q := w.wake i + s
    let x := TwoRadius2Route.routeIter w.g w.bound s (w.start i, 0, 0, 0)
    obtain ⟨ha, hm, hx, hport⟩ := ih (by omega) (by omega)
    change Active w q i at ha
    change (memAt w q i).mode = 0 at hm
    have hq : q < L := by dsimp [q]; omega
    have ho := hno q hq ha (by omega)
    cases hn : TwoRadius2Route.rNC w.g w.bound x with
    | none => exact (hbefore s (by omega) hn).elim
    | some z =>
      obtain ⟨p, m, k⟩ := z
      have hcross : nextCross w.bound (w.g.deg x.1) (fuel w.bound)
          x.2.1 x.2.2.1 x.2.2.2 = some (p, m, k) := hn
      have hp : p < w.g.deg x.1 :=
        cross_port_lt w.bound _ (hdeg x.1) _ _ _ _ _ _ _ hport hcross
      have hpos : (st w q i).pos = x.1 := congrArg Prod.fst hx
      have htr := explore_tr w q i x hm ho hx
      rw [hn] at htr
      change tr w.bound (memAt w q i) (viewOf w q i) =
        ({ upd (memAt w q i) (viewOf w q i) with rm := m, rk := k, moved := true },
          .move p) at htr
      have hst := st_succ_active w q i ha
      have hmem := memAt_succ_active w q i ha
      rw [htr] at hst hmem
      have hstate : (st w (q + 1) i).pos = w.g.nbr x.1 p ∧
          (st w (q + 1) i).entry = some (w.g.back x.1 p) ∧
          (st w (q + 1) i).stopped = false := by
        rw [hst]
        simp [applyAct, CFGraph.after, hpos, hp]
      have hentry : (viewOf w (q + 1) i).entry = some (w.g.back x.1 p) := hstate.2.1
      have hnext : TwoRadius2Route.routeIter w.g w.bound (s + 1) (w.start i, 0, 0, 0) =
          (w.g.nbr x.1 p, m, k, w.g.back x.1 p) := by
        unfold TwoRadius2Route.routeIter
        rw [Function.iterate_succ_apply']
        change TwoRadius2Route.routeNext w.g w.bound x = _
        simp only [TwoRadius2Route.routeNext, hcross]
      change Active w (q + 1) i ∧ (memAt w (q + 1) i).mode = 0 ∧
        ((st w (q + 1) i).pos,
          (upd (memAt w (q + 1) i) (viewOf w (q + 1) i)).rm,
          (upd (memAt w (q + 1) i) (viewOf w (q + 1) i)).rk,
          (upd (memAt w (q + 1) i) (viewOf w (q + 1) i)).re) =
          TwoRadius2Route.routeIter w.g w.bound (s + 1) (w.start i, 0, 0, 0) ∧
        (TwoRadius2Route.routeIter w.g w.bound (s + 1) (w.start i, 0, 0, 0)).2.2.2 <
          w.g.deg (TwoRadius2Route.routeIter w.g w.bound (s + 1) (w.start i, 0, 0, 0)).1
      rw [hnext]
      refine ⟨⟨?_, hstate.2.2⟩, ?_, ?_, (hg.1 x.1 p hp).1⟩
      · dsimp [q]
        omega
      · rw [hmem]
        exact (upd_mode (memAt w q i) (viewOf w q i)).trans hm
      · rw [hstate.1, hmem]
        simp [upd, hentry]

/-- `upd` never changes the counter: `(upd m v).cnt = m.cnt`. It only records the entry port and clears `moved` when `m.moved` holds. -/
private theorem upd_cnt_eq (m : Mem) (v : View) : (upd m v).cnt = m.cnt := by
  unfold upd
  split <;> rfl

/-- Starting active in mode `0` at round `e` with route tuple `x` and `rNC` of `x` equal to `none`, and with no other agent seen before `L` (for an active agent in mode `< 2`), the agent stays at its position at `e` through `e + d + 1 ≤ L`: either it is still active in mode `1` with `cnt = d + 1`, or the wait has outlasted `waitLen w.bound` (`waitLen w.bound < d + 1`) and it has stopped. -/
private theorem wait_run (w : CFInstance) (L : ℕ) (i : Fin w.k) (e : ℕ)
    (x : Fin w.g.n × ℕ × ℕ × ℕ)
    (hno : ∀ t < L, Active w t i → (memAt w t i).mode < 2 →
      (otherAt (viewOf w t i)).isSome = false)
    (ha : Active w e i) (hm : (memAt w e i).mode = 0)
    (hx : ((st w e i).pos, (upd (memAt w e i) (viewOf w e i)).rm,
      (upd (memAt w e i) (viewOf w e i)).rk, (upd (memAt w e i) (viewOf w e i)).re) = x)
    (hend : TwoRadius2Route.rNC w.g w.bound x = none) :
    ∀ d, e + d + 1 ≤ L →
      (st w (e + d + 1) i).pos = (st w e i).pos ∧
        ((Active w (e + d + 1) i ∧ (memAt w (e + d + 1) i).mode = 1 ∧
          (memAt w (e + d + 1) i).cnt = d + 1) ∨
          (waitLen w.bound < d + 1 ∧ (st w (e + d + 1) i).stopped = true)) := by
  intro d
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    intro he
    have htr := explore_tr w e i x hm (hno e (by omega) ha (by omega)) hx
    rw [hend] at htr
    have hst := st_succ_active w e i ha
    have hmem := memAt_succ_active w e i ha
    rw [htr] at hst hmem
    refine ⟨?_, Or.inl ⟨⟨ha.1.trans (Nat.le_succ _), ?_⟩, ?_, ?_⟩⟩
    · rw [hst]; rfl
    · rw [hst]; rfl
    · rw [hmem]
    · rw [hmem]
  | succ d ih =>
    intro hd
    let q := e + d + 1
    have hq : q < L := by dsimp [q]; omega
    obtain ⟨hpos, hphase⟩ := ih (Nat.le_of_lt hq)
    change (st w (q + 1) i).pos = (st w e i).pos ∧
      ((Active w (q + 1) i ∧ (memAt w (q + 1) i).mode = 1 ∧
        (memAt w (q + 1) i).cnt = d + 1 + 1) ∨
        (waitLen w.bound < d + 1 + 1 ∧ (st w (q + 1) i).stopped = true))
    rcases hphase with ⟨ha', hm', hc⟩ | ⟨hw, hs⟩
    · change Active w q i at ha'
      change (memAt w q i).mode = 1 at hm'
      have ho := hno q hq ha' (by omega)
      have hu := (upd_mode (memAt w q i) (viewOf w q i)).trans hm'
      have hc' : (upd (memAt w q i) (viewOf w q i)).cnt = d + 1 :=
        (upd_cnt_eq (memAt w q i) (viewOf w q i)).trans hc
      by_cases hw : waitLen w.bound ≤ d + 1
      · have hstop : (tr w.bound (memAt w q i) (viewOf w q i)).2 = .stop := by
          simp [tr, hu, ho, hc', hw]
        rw [st_succ_active w q i ha', hstop]
        exact ⟨hpos, Or.inr ⟨by omega, rfl⟩⟩
      · have htr : tr w.bound (memAt w q i) (viewOf w q i) =
            ({ upd (memAt w q i) (viewOf w q i) with cnt := d + 1 + 1 }, .stay) := by
          simp [tr, hu, ho, hc', hw]
        have hst := st_succ_active w q i ha'
        have hmem := memAt_succ_active w q i ha'
        rw [htr] at hst hmem
        refine ⟨?_, Or.inl ⟨⟨ha'.1.trans (Nat.le_succ _), ?_⟩, ?_, ?_⟩⟩
        · rw [hst]
          exact hpos
        · rw [hst]; rfl
        · rw [hmem]
          exact hu
        · rw [hmem]
    · have hi : ¬ Active w q i := by
        intro h
        have hfalse := h.2
        change (st w q i).stopped = true at hs
        rw [hs] at hfalse
        cases hfalse
      rw [st_succ_idle w q i hi]
      exact ⟨hpos, Or.inr ⟨by omega, hs⟩⟩

/-- After the route cut `R` (`rNC` not `none` before `R`, `none` at `R`) and with no other agent seen before `L`, at any `q` with `w.wake i + R ≤ q ≤ L` the agent is at the same position as at `w.wake i + R`, and either it is still active in mode `< 2` or the wait has outlasted `waitLen w.bound` (`w.wake i + R + waitLen w.bound < q`) and it has stopped. Combines `route_prefix` and `wait_run`. -/
theorem route_after (w : CFInstance) (hg : w.g.PortsOk)
    (hdeg : ∀ x, 0 < w.g.deg x) (L : ℕ) (i : Fin w.k) (R : ℕ)
    (hbefore : ∀ s < R, TwoRadius2Route.rNC w.g w.bound
      (TwoRadius2Route.routeIter w.g w.bound s (w.start i, 0, 0, 0)) ≠ none)
    (hend : TwoRadius2Route.rNC w.g w.bound
      (TwoRadius2Route.routeIter w.g w.bound R (w.start i, 0, 0, 0)) = none)
    (hno : ∀ t < L, Active w t i → (memAt w t i).mode < 2 →
      (otherAt (viewOf w t i)).isSome = false)
    (q : ℕ) (hq : w.wake i + R ≤ q) (hqL : q ≤ L) :
    (st w q i).pos = (st w (w.wake i + R) i).pos ∧
      ((Active w q i ∧ (memAt w q i).mode < 2) ∨
        (w.wake i + R + waitLen w.bound < q ∧ (st w q i).stopped = true)) := by
  obtain ⟨ha, hm, hx, -⟩ :=
    route_prefix w hg hdeg L i R hbefore hno R le_rfl (hq.trans hqL)
  by_cases he : q = w.wake i + R
  · subst q
    exact ⟨rfl, Or.inl ⟨ha, by omega⟩⟩
  · obtain ⟨d, hd⟩ : ∃ d, q = w.wake i + R + d + 1 :=
      ⟨q - (w.wake i + R) - 1, by omega⟩
    subst q
    obtain ⟨hpos, hphase⟩ := wait_run w L i (w.wake i + R) _ hno ha hm hx hend d hqL
    refine ⟨hpos, ?_⟩
    rcases hphase with ⟨ha', hm', -⟩ | ⟨hw, hs⟩
    · exact Or.inl ⟨ha', by omega⟩
    · exact Or.inr ⟨by omega, hs⟩

/-- Being stopped is monotone in time: if agent `i` is stopped at round `s`, it is stopped at every later round `t` with `s ≤ t`. -/
theorem stopped_later (w : CFInstance) (i : Fin w.k) (s : ℕ)
    (hs : (st w s i).stopped = true) (t : ℕ) (ht : s ≤ t) :
    (st w t i).stopped = true := by
  induction ht with
  | refl => exact hs
  | step _ ih => exact stopped_succ w _ i ih

/-- **No agent has stopped at the first approach**: if `T` is the first round with an agent `A`
not in exploration, wait or done, the other agent `B` has not stopped at round `T`. -/
theorem no_stopped_at_approach (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T : ℕ)
    (hmin : ∀ t' < T, ∀ i, Low w t' i) (A B : Fin w.k) (hAB : A ≠ B) (hA : ¬ Low w T A) :
    ¬ (st w T B).stopped = true := by
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := by
    cases T with
    | zero => exact (hA (low_zero w A)).elim
    | succ t => exact ⟨t, rfl⟩
  intro hstop
  have hg : w.g.PortsOk := hw.1
  have hc : w.g.Connected := hw.2.1
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hN : w.g.n ≤ w.bound := hw.2.2.2.2.1 rfl
  have hstart : w.start A ≠ w.start B := fun h => hAB (hw.2.2.1 h)
  have hdeg (x : Fin w.g.n) : 0 < w.g.deg x := by
    by_cases hx : x = w.start A
    · exact TwoRadius2Route.deg_pos w.g hc x (w.start B) (fun h => hstart (hx.symm.trans h))
    · exact TwoRadius2Route.deg_pos w.g hc x (w.start A) hx
  have hno (s : ℕ) (hs : s < t) (i : Fin w.k) (ha : Active w s i)
      (hm : (memAt w s i).mode < 2) : (otherAt (viewOf w s i)).isSome = false := by
    cases ho : (otherAt (viewOf w s i)).isSome with
    | false => rfl
    | true =>
      exfalso
      have htr := (tr_low w.bound (memAt w s i) (viewOf w s i) (Or.inl hm)).2.1 ho hm
      have hl := hmin (s + 1) (by omega) i
      unfold Low at hl
      rw [memAt_succ_active w s i ha, htr] at hl
      change 2 < 2 ∨ 6 ≤ 2 at hl
      rcases hl with hl | hl <;> omega
  have hlA := hmin t (by omega) A
  have haA : Active w t A := by
    by_contra hi
    apply hA
    unfold Low
    rw [memAt_succ_idle w t A hi]
    exact hlA
  have hoA : (otherAt (viewOf w t A)).isSome = true := by
    rcases (tr_low w.bound (memAt w t A) (viewOf w t A) hlA).2.2.2.2 with hm | hm | h
    · exfalso
      apply hA
      unfold Low
      rw [memAt_succ_active w t A haA]
      exact Or.inl hm
    · exfalso
      apply hA
      unfold Low
      rw [memAt_succ_active w t A haA]
      exact Or.inr hm
    · exact h.1
  have hnear := (otherAt_viewOf_isSome_iff w t A B hk hAB.symm).1 hoA
  have hBnot (ha : Active w t B) (hm : (memAt w t B).mode < 2) : False := by
    have ho := (otherAt_viewOf_isSome_iff w t B A hk hAB).2 (near_symm w.g hg hnear)
    have htr := (tr_low w.bound (memAt w t B) (viewOf w t B) (Or.inl hm)).2.1 ho hm
    have hs := hstop
    rw [st_succ_active w t B ha, htr] at hs
    change false = true at hs
    cases hs
  have hwB : w.wake B ≤ t := by
    by_contra hh
    have hs := hstop
    rw [st_of_le_wake w B (t + 1) (by omega)] at hs
    change false = true at hs
    cases hs
  obtain ⟨RB, -, hcutB, hbeforeB⟩ := route_cut w.g w.bound (w.start B)
  obtain ⟨RA, hRA, hcutA, hbeforeA⟩ := route_cut w.g w.bound (w.start A)
  have prefixB := route_prefix w hg hdeg t B RB hbeforeB (fun s hs => hno s hs B)
  have afterB := route_after w hg hdeg t B RB hbeforeB hcutB (fun s hs => hno s hs B)
  have afterA := route_after w hg hdeg t A RA hbeforeA hcutA (fun s hs => hno s hs A)
  have heB : w.wake B + RB < t := by
    by_contra hh
    have hsR : t - w.wake B ≤ RB := by omega
    have ht : w.wake B + (t - w.wake B) = t := by omega
    obtain ⟨ha, hm, -, -⟩ := prefixB (t - w.wake B) hsR ht.le
    rw [ht] at ha hm
    exact hBnot ha (by omega)
  have hwaitB : w.wake B + RB + waitLen w.bound < t := by
    rcases (afterB t heB.le le_rfl).2 with ⟨ha, hm⟩ | ⟨ht, -⟩
    · exact (hBnot ha hm).elim
    · exact ht
  have hwA : w.wake A < w.wake B + RB := by
    obtain ⟨s, hs, hvisit⟩ :=
      covers_by_cut w.g hg hc w.bound hN (w.start B) (w.start A) RB hcutB
    have hq : w.wake B + s < t := by omega
    obtain ⟨ha, hm, hx, -⟩ := prefixB s hs hq.le
    by_contra hh
    have hwake : w.wake B + s ≤ w.wake A := by omega
    have hpB : (st w (w.wake B + s) B).pos = w.start A :=
      (congrArg Prod.fst hx).trans hvisit
    have hpA : (st w (w.wake B + s) A).pos = w.start A := by
      rw [st_of_le_wake w A _ hwake]
    have hn := (near_iff w.g _ _).2 (Or.inl (hpB.trans hpA.symm))
    have ho := (otherAt_viewOf_isSome_iff w (w.wake B + s) B A hk hAB).2 hn
    rw [hno (w.wake B + s) hq B ha (by omega)] at ho
    cases ho
  have heA : w.wake A + RA < t := by
    change w.wake B + RB + 2 * fuel w.bound < t at hwaitB
    omega
  let q := max (w.wake A + RA) (w.wake B + RB)
  have hqA : w.wake A + RA ≤ q := le_max_left _ _
  have hqB : w.wake B + RB ≤ q := le_max_right _ _
  have hqt : q < t := by
    dsimp [q]
    rcases le_total (w.wake A + RA) (w.wake B + RB) with h | h
    · simpa only [max_eq_right h] using heB
    · simpa only [max_eq_left h] using heA
  obtain ⟨hqposA, hphaseA⟩ := afterA q hqA hqt.le
  have hqposB := (afterB q hqB hqt.le).1
  have htposA := (afterA t heA.le le_rfl).1
  have htposB := (afterB t heB.le le_rfl).1
  have hqLive : Active w q A ∧ (memAt w q A).mode < 2 := by
    rcases hphaseA with h | ⟨-, hs⟩
    · exact h
    · have hst := stopped_later w A q hs t hqt.le
      rw [haA.2] at hst
      cases hst
  have hqNear : Near w.g (st w q A).pos (st w q B).pos := by
    rw [hqposA, hqposB, ← htposA, ← htposB]
    exact hnear
  have hqSee := (otherAt_viewOf_isSome_iff w q A B hk hAB.symm).2 hqNear
  rw [hno q hqt A hqLive.1 hqLive.2] at hqSee
  cases hqSee

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2NoStop
