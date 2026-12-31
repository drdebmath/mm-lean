module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Joint
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Route

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the synchronised phase covers and stops (hub task 537)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 537, coverage and stop of `TwoRadius2Algo.r2Algo`). From a round `t0` in which both agents
start the synchronised phase (`TwoRadius2Run.JointStart`) on distinct nodes, each agent visits
every node and both stop ([Papin2026Deterministic] Alg. 2, procedure Progress): an agent is
blocked in a step only if the other entered its target in phase A, and then it moves in the next
step, so in `jointSteps = 2 · fuel N + 4` steps it makes enough route moves to finish the route
restarted from its node (`TwoRadius2Route.route_covers`); both stop at counter `2 · jointSteps`.

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] Alg. 2 (progress, common termination), for `r2Algo` | `joint_covers_stops` | PROVED (hub task 558) |

## Proof (hub task 558)

* `agent_route`: two rounds (phases A and B) of an agent whose route is not over, read like
  `TwoRadius2Joint.agent_block` but with the planned port equal to the next route cross `q` and
  the memory two rounds later: at the next route position after a cross, unchanged otherwise.
* `JR`: in round `t0 + 2m` the agent's node and route memory are `routeIter … s` from its node at
  `t0` (`startJoint` restarts the route). Progress (`joint_covers_stops'`): an agent that does not
  cross in a step was blocked (the other entered its target in phase A and stays there in phase
  B); in the next step it crosses in phase B (`OddMove` holds). Hence after `m` steps either the
  route is over or `m ≤ 2 s + 1`; with `m = jointSteps = 2 · fuel N + 4` and `s < fuel N` while
  the route runs (`route_pot`) the route is over, all its positions were visited, and
  `route_covers` (`N ≥ n`) gives every node (`rIter_done` past the end). Both agents stop at
  counter `2 · jointSteps` (`js_stop`), i.e. in round `t0 + 2 · jointSteps + 1`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2JointCover

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-! ## The route as an iteration -/

open TwoRadius2Route in
/-- The route iteration one step further is one `routeNext` applied to the state reached: the
unfolding lemma for `routeIter`. -/
theorem rIter_succ (g : CFGraph) (N s : ℕ) (x : Fin g.n × ℕ × ℕ × ℕ) :
    routeIter g N (s + 1) x = routeNext g N (routeIter g N s x) :=
  Function.iterate_succ_apply' _ _ _

open TwoRadius2Route in
/-- If the route state `r` has no next cross (`rNC g N r = none`), `routeNext` leaves it
unchanged. -/
theorem rNext_none (g : CFGraph) (N : ℕ) (r : Fin g.n × ℕ × ℕ × ℕ) (h : rNC g N r = none) :
    routeNext g N r = r := by
  unfold routeNext
  rw [show nextCross N (g.deg r.1) (fuel N) r.2.1 r.2.2.1 r.2.2.2 = none from h]

open TwoRadius2Route in
/-- If the next cross of the route state `r` is `(p, m, k)`, `routeNext` moves across port `p`
to the neighbouring node, with route memory `(m, k)` and the reverse port as the entry. -/
theorem rNext_some (g : CFGraph) (N : ℕ) (r : Fin g.n × ℕ × ℕ × ℕ) (p m k : ℕ)
    (h : rNC g N r = some (p, m, k)) :
    routeNext g N r = (g.nbr r.1 p, m, k, g.back r.1 p) := by
  unfold routeNext
  rw [show nextCross N (g.deg r.1) (fuel N) r.2.1 r.2.2.1 r.2.2.2 = some (p, m, k) from h]

open TwoRadius2Route in
/-- The current port of the route is a port of its node. -/
theorem rIter_re_lt (g : CFGraph) (hg : g.PortsOk) (N : ℕ) (hdeg : ∀ x, 0 < g.deg x)
    (v : Fin g.n) : ∀ s,
    (routeIter g N s (v, 0, 0, 0)).2.2.2 < g.deg (routeIter g N s (v, 0, 0, 0)).1 := by
  intro s
  induction s with
  | zero => exact hdeg v
  | succ s ih =>
    rw [rIter_succ]
    generalize routeIter g N s (v, 0, 0, 0) = r at ih ⊢
    rcases hnc : rNC g N r with _ | ⟨p, m', k'⟩
    · rw [rNext_none g N r hnc]; exact ih
    · rw [rNext_some g N r p m' k' hnc]
      have hp := TwoRadius2Joint.nc_port_lt N (g.deg r.1) (hdeg r.1) _ _ _ _ ih p (m', k') hnc
      exact (hg.1 r.1 p hp).1

open TwoRadius2Route in
/-- Once the route is over it stays put. -/
theorem rIter_done (g : CFGraph) (N : ℕ) (x : Fin g.n × ℕ × ℕ × ℕ) (s : ℕ)
    (h : rNC g N (routeIter g N s x) = none) : ∀ k, routeIter g N (s + k) x = routeIter g N s x
  | 0 => rfl
  | k + 1 => by
    rw [show s + (k + 1) = (s + k) + 1 by omega, rIter_succ, rIter_done g N x s h k]
    exact rNext_none g N _ h

/-! ## Two rounds of an agent on its route -/

open TwoRadius2Joint in
/-- **Two rounds of agent `i`** from an even round of the synchronised phase, while its route is
not over (next cross `q`, to the route position `m'`, `k'`): the decisions of `agent_block` for
the port `q`, and the memory two rounds later, at the next route position if it crossed. -/
theorem agent_route (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2)
    (hdeg : ∀ x, 0 < w.g.deg x) (t0 t : ℕ) (ht0 : t0 ≤ t) (hev : (t - t0) % 2 = 0)
    (hlt : t - t0 < 2 * jointSteps w.bound) (i j : Fin w.k) (hij : j ≠ i)
    (hact : Active w t i) (E : Mem)
    (hE : tr w.bound (memAt w t i) (viewOf w t i) = jointStep w.bound E (viewOf w t i))
    (hcnt : E.cnt = t - t0) (hmov : E.moved = false) (hmode : E.mode = 5)
    (hre : E.re < w.g.deg (st w t i).pos) (q m' k' : ℕ)
    (hnc : nextCross w.bound (w.g.deg (st w t i).pos) (fuel w.bound) E.rm E.rk E.re =
      some (q, m', k')) :
    q < w.g.deg (st w t i).pos ∧
      ((EvenMove w.g (st w t i).pos (st w t j).pos q ∧
          (st w (t + 1) i).pos = w.g.nbr (st w t i).pos q) ∨
        (¬ EvenMove w.g (st w t i).pos (st w t j).pos q ∧
          (st w (t + 1) i).pos = (st w t i).pos)) ∧
      ((OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos q ∧
          (st w (t + 2) i).pos = w.g.nbr (st w t i).pos q) ∨
        (¬ OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos q ∧
          (st w (t + 2) i).pos = (st w (t + 1) i).pos)) ∧
      Active w (t + 2) i ∧ ∃ E' : Mem,
        tr w.bound (memAt w (t + 2) i) (viewOf w (t + 2) i) =
          jointStep w.bound E' (viewOf w (t + 2) i) ∧
        E'.cnt = t + 2 - t0 ∧ E'.moved = false ∧ E'.mode = 5 ∧
        (((st w (t + 2) i).pos = w.g.nbr (st w t i).pos q ∧ E'.rm = m' ∧ E'.rk = k' ∧
            E'.re = w.g.back (st w t i).pos q) ∨
          ((st w (t + 2) i).pos = (st w t i).pos ∧ E'.rm = E.rm ∧ E'.rk = E.rk ∧
            E'.re = E.re)) := by
  have hq : q < w.g.deg (st w t i).pos :=
    nc_port_lt _ _ (hdeg _) _ _ _ _ hre q (m', k') hnc
  have hwake : w.wake i ≤ t := hact.1
  have hc : ¬ 2 * jointSteps w.bound ≤ E.cnt := by omega
  have he : E.cnt % 2 = 0 := by omega
  have hc1 : ¬ 2 * jointSteps w.bound ≤ E.cnt + 1 := by omega
  have ho1 : (E.cnt + 1) % 2 = 1 := by omega
  have hjt : jointTarget w.bound E (viewOf w t i) =
      (q, { E with rm := m', rk := k', moved := true }) := by
    have hnc0 : nextCross w.bound (viewOf w t i).deg (fuel w.bound) E.rm E.rk E.re =
        some (q, m', k') := hnc
    unfold jointTarget routeStep
    simp only [hnc0]
  have hpv : (jointTarget w.bound E (viewOf w t i)).1 < w.g.deg (st w t i).pos := by
    rw [hjt]; exact hq
  refine ⟨hq, ?_⟩
  have hst1 := st_succ_active w t i hact
  have hmem1 := memAt_succ_active w t i hact
  rw [hE] at hst1 hmem1
  rcases even_agent w hp hk t i j hij E hc he hpv with ⟨hEv, A, C, hjs⟩ | ⟨hEv, hN, hjs⟩
  · -- phase A: the agent crossed; in phase B it stays
    rw [hjt] at hEv hjs
    dsimp only at hEv hjs
    rw [hjs] at hst1 hmem1
    have hpos1 : (st w (t + 1) i).pos = w.g.nbr (st w t i).pos q := by
      rw [hst1]; simp [applyAct, CFGraph.after, hq]
    have hent1 : (st w (t + 1) i).entry = some (w.g.back (st w t i).pos q) := by
      rw [hst1]; simp [applyAct, hq]
    have hact1 : Active w (t + 1) i := ⟨le_trans hwake (Nat.le_succ t), by rw [hst1]; simp [applyAct]⟩
    have hM5 : (memAt w (t + 1) i).mode = 5 := by rw [hmem1]; exact hmode
    have hMc : (memAt w (t + 1) i).cnt = E.cnt + 1 := by rw [hmem1]
    have hMa : (memAt w (t + 1) i).movedA = true := by rw [hmem1]
    have hMmv : (memAt w (t + 1) i).moved = true := by rw [hmem1]
    have hMrm : (memAt w (t + 1) i).rm = m' := by rw [hmem1]
    have hMrk : (memAt w (t + 1) i).rk = k' := by rw [hmem1]
    obtain ⟨u1, u2, u3, u4, -, -, u7, -, u9⟩ :=
      upd_field (memAt w (t + 1) i) (viewOf w (t + 1) i)
    have ure : (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)).re =
        w.g.back (st w t i).pos q := by
      rw [upd_re_moved _ _ hMmv]
      show (st w (t + 1) i).entry.getD 0 = _
      rw [hent1]; rfl
    have hjs2 : jointStep w.bound (upd (memAt w (t + 1) i) (viewOf w (t + 1) i))
        (viewOf w (t + 1) i) =
        ({ upd (memAt w (t + 1) i) (viewOf w (t + 1) i) with
            cnt := (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)).cnt + 1 }, CFAction.stay) := by
      rw [js_odd w.bound (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)) (viewOf w (t + 1) i)
        (by rw [u2, hMc]; exact hc1) (by rw [u2, hMc]; exact ho1)]
      split
      · rename_i h
        exfalso
        simp [u7, hMa] at h
      · rfl
    have htr1 := tr_five w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) hM5
    have hst2 : st w (t + 2) i = _ := st_succ_active w (t + 1) i hact1
    have hmem2 : memAt w (t + 2) i = _ := memAt_succ_active w (t + 1) i hact1
    rw [htr1, hjs2] at hst2 hmem2
    have hpos2 : (st w (t + 2) i).pos = (st w (t + 1) i).pos := by rw [hst2]; rfl
    have hact2 : Active w (t + 2) i := ⟨le_trans hwake (Nat.le_add_right t 2), by rw [hst2]; rfl⟩
    have hN5 : (memAt w (t + 2) i).mode = 5 := by rw [hmem2]; exact u1.trans hM5
    have hNmv : (memAt w (t + 2) i).moved = false := by rw [hmem2]; exact u9
    refine ⟨Or.inl ⟨hEv, hpos1⟩, Or.inr ⟨fun h => h.2.1 hEv, hpos2⟩, hact2,
      memAt w (t + 2) i, ?_, ?_, hNmv, hN5, Or.inl ⟨hpos2.trans hpos1, ?_, ?_, ?_⟩⟩
    · rw [tr_five _ _ _ hN5, upd_not_moved _ _ hNmv]
    · rw [hmem2]; show (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)).cnt + 1 = _
      rw [u2, hMc, hcnt]; exact TwoRadius2Joint.cnt_two t0 t ht0
    · rw [hmem2]; exact u3.trans hMrm
    · rw [hmem2]; exact u4.trans hMrk
    · rw [hmem2]; exact ure
  · -- phase A: the agent stayed, the other in view
    rw [hjt] at hEv
    dsimp only at hEv
    rw [hjs] at hst1 hmem1
    have hpos1 : (st w (t + 1) i).pos = (st w t i).pos := by rw [hst1]; rfl
    have hentry1 : (st w (t + 1) i).entry = (st w t i).entry := by rw [hst1]; rfl
    have hact1 : Active w (t + 1) i := ⟨le_trans hwake (Nat.le_succ t), by rw [hst1]; rfl⟩
    have hM5 : (memAt w (t + 1) i).mode = 5 := by rw [hmem1]; exact hmode
    have hMc : (memAt w (t + 1) i).cnt = E.cnt + 1 := by rw [hmem1]
    have hMmov : (memAt w (t + 1) i).moved = false := by rw [hmem1]; exact hmov
    have hMa : (memAt w (t + 1) i).appr = true := by rw [hmem1]
    have hMm : (memAt w (t + 1) i).movedA = false := by rw [hmem1]
    have hMrm : (memAt w (t + 1) i).rm = E.rm := by rw [hmem1]
    have hMrk : (memAt w (t + 1) i).rk = E.rk := by rw [hmem1]
    have hMre : (memAt w (t + 1) i).re = E.re := by rw [hmem1]
    obtain ⟨o, ho⟩ : ∃ o, otherAt (viewOf w t i) = some o :=
      Option.isSome_iff_exists.1 ((otherAt_viewOf_isSome_iff w t i j hk hij).2 hN)
    have hMp : (memAt w (t + 1) i).p0 = some o := by rw [hmem1]; exact ho
    obtain ⟨hlen, hend⟩ := otherAt_viewOf_some w t i j hk hij o ho
    have htr1 : tr w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
        jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) := by
      rw [tr_five _ _ _ hM5, upd_not_moved _ _ hMmov]
    have hnc1 : nextCross w.bound (viewOf w (t + 1) i).deg (fuel w.bound) (memAt w (t + 1) i).rm
        (memAt w (t + 1) i).rk (memAt w (t + 1) i).re = some (q, m', k') := by
      rw [hMrm, hMrk, hMre]
      show nextCross _ (w.g.deg (st w (t + 1) i).pos) _ _ _ _ = _
      rw [hpos1]; exact hnc
    have hjt1 : jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
        (q, { (memAt w (t + 1) i) with rm := m', rk := k', moved := true }) := by
      unfold jointTarget routeStep
      simp only [hnc1]
    have hocc0 : occAt (viewOf w (t + 1) i) o = true ↔
        (st w (t + 1) j).pos = (st w t j).pos := by
      rw [occAt_viewOf_iff w (t + 1) i j hk hij o, hpos1, hend]
      constructor
      · rintro ⟨-, h⟩; exact (Option.some.inj h).symm
      · intro h; exact ⟨hlen, by rw [h]⟩
    have hocc1 : occAt (viewOf w (t + 1) i) [q] = true ↔
        w.g.nbr (st w t i).pos q = (st w (t + 1) j).pos := by
      rw [occAt_viewOf_iff w (t + 1) i j hk hij _, hpos1, endNode_one _ _ _ hq]
      constructor
      · rintro ⟨-, h⟩; exact Option.some.inj h
      · intro h; exact ⟨by simp, by rw [h]⟩
    have hOdd : OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos q ↔
        (occAt (viewOf w (t + 1) i) o = true ∨ occAt (viewOf w (t + 1) i) [q] = false) := by
      constructor
      · rintro ⟨-, -, h | h⟩
        · exact Or.inl (hocc0.2 h)
        · right
          cases hx : occAt (viewOf w (t + 1) i) [q] with
          | false => rfl
          | true => exact absurd (hocc1.1 hx) h
      · rintro (h | h)
        · exact ⟨hN, hEv, Or.inl (hocc0.1 h)⟩
        · refine ⟨hN, hEv, Or.inr (fun hx => ?_)⟩
          rw [hocc1.2 hx] at h
          cases h
    have hc_iff : ((memAt w (t + 1) i).appr && !(memAt w (t + 1) i).movedA &&
          (occAt (viewOf w (t + 1) i) ((memAt w (t + 1) i).p0.getD []) ||
            !(occAt (viewOf w (t + 1) i)
              [(jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).1]))) = true ↔
        OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos q := by
      rw [hMa, hMm, hMp, Option.getD_some, hjt1, hOdd]
      dsimp only
      cases occAt (viewOf w (t + 1) i) o <;> cases occAt (viewOf w (t + 1) i) [q] <;> simp
    have hjs2 := js_odd w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)
      (by rw [hMc]; exact hc1) (by rw [hMc]; exact ho1)
    have hst2 : st w (t + 2) i = _ := st_succ_active w (t + 1) i hact1
    have hmem2 : memAt w (t + 2) i = _ := memAt_succ_active w (t + 1) i hact1
    rw [htr1] at hst2 hmem2
    refine ⟨Or.inr ⟨hEv, hpos1⟩, ?_⟩
    by_cases hOM : OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos q
    · have hjs3 : jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
          ({ ({ (memAt w (t + 1) i) with rm := m', rk := k', moved := true } : Mem) with
              cnt := (memAt w (t + 1) i).cnt + 1 }, CFAction.move q) := by
        rw [hjs2]
        split
        · rw [hjt1]
        · rename_i h
          exact absurd (hc_iff.2 hOM) h
      rw [hjs3] at hst2 hmem2
      have hpos2 : (st w (t + 2) i).pos = w.g.nbr (st w t i).pos q := by
        rw [hst2]
        show w.g.after (st w (t + 1) i).pos (CFAction.move q) = _
        rw [hpos1]
        simp [CFGraph.after, hq]
      have hent2 : (st w (t + 2) i).entry = some (w.g.back (st w t i).pos q) := by
        rw [hst2]
        show (if q < w.g.deg (st w (t + 1) i).pos then some (w.g.back (st w (t + 1) i).pos q)
          else (st w (t + 1) i).entry) = _
        rw [hpos1]
        simp [hq]
      have hact2 : Active w (t + 2) i := ⟨le_trans hwake (Nat.le_add_right t 2), by rw [hst2]; rfl⟩
      have hN5 : (memAt w (t + 2) i).mode = 5 := by rw [hmem2]; exact hM5
      have hNmv : (memAt w (t + 2) i).moved = true := by rw [hmem2]
      obtain ⟨u1, u2, u3, u4, -, -, -, -, u9⟩ :=
        upd_field (memAt w (t + 2) i) (viewOf w (t + 2) i)
      refine ⟨Or.inl ⟨hOM, hpos2⟩, hact2, upd (memAt w (t + 2) i) (viewOf w (t + 2) i),
        tr_five _ _ _ hN5, ?_, u9, u1.trans hN5, Or.inl ⟨hpos2, ?_, ?_, ?_⟩⟩
      · have hNc : (memAt w (t + 2) i).cnt = (memAt w (t + 1) i).cnt + 1 := by rw [hmem2]
        rw [u2, hNc, hMc, hcnt]; exact TwoRadius2Joint.cnt_two t0 t ht0
      · rw [u3, hmem2]
      · rw [u4, hmem2]
      · rw [upd_re_moved _ _ hNmv]
        show (st w (t + 2) i).entry.getD 0 = _
        rw [hent2]; rfl
    · have hjs3 : jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
          ({ (memAt w (t + 1) i) with cnt := (memAt w (t + 1) i).cnt + 1 }, CFAction.stay) := by
        rw [hjs2]
        split
        · rename_i h
          exact absurd (hc_iff.1 h) hOM
        · rfl
      rw [hjs3] at hst2 hmem2
      have hpos2 : (st w (t + 2) i).pos = (st w (t + 1) i).pos := by rw [hst2]; rfl
      have hact2 : Active w (t + 2) i := ⟨le_trans hwake (Nat.le_add_right t 2), by rw [hst2]; rfl⟩
      have hN5 : (memAt w (t + 2) i).mode = 5 := by rw [hmem2]; exact hM5
      have hNmv : (memAt w (t + 2) i).moved = false := by rw [hmem2]; exact hMmov
      refine ⟨Or.inr ⟨hOM, hpos2⟩, hact2, memAt w (t + 2) i, ?_, ?_, hNmv, hN5,
        Or.inr ⟨hpos2.trans hpos1, ?_, ?_, ?_⟩⟩
      · rw [tr_five _ _ _ hN5, upd_not_moved _ _ hNmv]
      · rw [hmem2]; show (memAt w (t + 1) i).cnt + 1 = _
        rw [hMc, hcnt]; exact TwoRadius2Joint.cnt_two t0 t ht0
      · rw [hmem2]; exact hMrm
      · rw [hmem2]; exact hMrk
      · rw [hmem2]; exact hMre

/-! ## Progress along the route -/

open TwoRadius2Route in
/-- Agent `i` acts in round `t` of the synchronised phase (started in `t0`) at the route position
`s` from `v0`: node and route memory are those of `routeIter … s`. -/
abbrev JR (w : CFInstance) (t0 t : ℕ) (i : Fin w.k) (v0 : Fin w.g.n) (s : ℕ) : Prop :=
  Active w t i ∧ ∃ E : Mem,
    tr w.bound (memAt w t i) (viewOf w t i) = jointStep w.bound E (viewOf w t i) ∧
    E.cnt = t - t0 ∧ E.moved = false ∧ E.mode = 5 ∧
    (st w t i).pos = (routeIter w.g w.bound s (v0, 0, 0, 0)).1 ∧
    E.rm = (routeIter w.g w.bound s (v0, 0, 0, 0)).2.1 ∧
    E.rk = (routeIter w.g w.bound s (v0, 0, 0, 0)).2.2.1 ∧
    E.re = (routeIter w.g w.bound s (v0, 0, 0, 0)).2.2.2

open TwoRadius2Joint TwoRadius2Route in
/-- **Progress of the synchronised phase**: in a well-formed instance of the two-radius-2 model,
from a round `t0` in which both agents start the synchronised phase (`JointStart`) on distinct
nodes (`hd`), each agent visits every node and eventually stops. -/
theorem joint_covers_stops' (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t0 : ℕ)
    (h0 : JointStart w t0) (hd : ∀ i j : Fin w.k, i ≠ j → (st w t0 i).pos ≠ (st w t0 j).pos)
    (i : Fin w.k) :
    (∀ v : Fin w.g.n, ∃ t, (st w t i).pos = v) ∧ ∃ t, (st w t i).stopped = true := by
  obtain ⟨hp, hcon, -, hteam, hbound, -⟩ := hw
  obtain ⟨hk, h3n⟩ : w.k = 2 ∧ 3 ≤ w.g.n := hteam
  have hN : w.g.n ≤ w.bound := hbound rfl
  have hdeg : ∀ x, 0 < w.g.deg x := deg_pos' w.g hcon (by omega)
  have hI0 : ∀ i, JInvAt w t0 t0 i := jinv_start w hdeg t0 h0
  have hmain : ∀ m, m ≤ jointSteps w.bound →
      (∀ i, JInvAt w t0 (t0 + 2 * m) i) ∧ Dist w (t0 + 2 * m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero]
      exact ⟨hI0, hd⟩
    | succ m ih =>
      intro hm
      obtain ⟨hI, hD⟩ := ih (by omega)
      obtain ⟨-, hD2, hI2⟩ :=
        block w hp hk hdeg t0 (t0 + 2 * m) (by omega) (by omega) (by omega) hI hD
      rw [show t0 + 2 * (m + 1) = t0 + 2 * m + 2 by ring]
      exact ⟨hI2, hD2⟩
  obtain ⟨j, hji⟩ := other_exists w hk i
  have hJ : jointSteps w.bound = 2 * fuel w.bound + 4 := rfl
  -- progress: after `m` steps, the route position `s` is visited up to `s`, and either the route
  -- is over or `m ≤ 2 s`, or `m ≤ 2 s + 1` with the other agent on the next node of the route
  have hprog : ∀ m, m ≤ jointSteps w.bound → ∃ s,
      (∀ s' ≤ s, ∃ t, (st w t i).pos = (routeIter w.g w.bound s' ((st w t0 i).pos, 0, 0, 0)).1) ∧
      (rNC w.g w.bound (routeIter w.g w.bound s ((st w t0 i).pos, 0, 0, 0)) = none ∨
        (JR w t0 (t0 + 2 * m) i (st w t0 i).pos s ∧
          (m ≤ 2 * s ∨ (m ≤ 2 * s + 1 ∧ (st w (t0 + 2 * m) j).pos =
            (routeIter w.g w.bound (s + 1) ((st w t0 i).pos, 0, 0, 0)).1)))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, fun s' hs' => ⟨t0, ?_⟩, Or.inr ⟨?_, Or.inl le_rfl⟩⟩
      · obtain rfl : s' = 0 := by omega
        rfl
      · obtain ⟨hact, h4, h3⟩ := h0 i
        refine ⟨hact, startJoint (upd (memAt w t0 i) (viewOf w t0 i)), tr_four _ _ _ h4 h3,
          by simp [startJoint], rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨s, hvis, hcase⟩ := ih (by omega)
      rcases hcase with hdone | ⟨⟨hact, E, hE, hcnt, hmov, hmode, hpos, hrm, hrk, hre⟩, hpr⟩
      · exact ⟨s, hvis, Or.inl hdone⟩
      generalize hR : routeIter w.g w.bound s ((st w t0 i).pos, 0, 0, 0) = r at hpos hrm hrk hre
      rcases hnc : rNC w.g w.bound r with _ | ⟨q, m', k'⟩
      · exact ⟨s, hvis, Or.inl (hR ▸ hnc)⟩
      have hR1 : routeIter w.g w.bound (s + 1) ((st w t0 i).pos, 0, 0, 0) =
          (w.g.nbr r.1 q, m', k', w.g.back r.1 q) := by
        rw [rIter_succ, hR, rNext_some _ _ r q m' k' hnc]
      have hnc' : nextCross w.bound (w.g.deg (st w (t0 + 2 * m) i).pos) (fuel w.bound) E.rm E.rk
          E.re = some (q, m', k') := by
        rw [hpos, hrm, hrk, hre]; exact hnc
      have hre' : E.re < w.g.deg (st w (t0 + 2 * m) i).pos := by
        rw [hre, hpos, ← hR]; exact rIter_re_lt w.g hp w.bound hdeg _ s
      obtain ⟨hq, hA, hB, hact2, E', hE', hc', hmv', hmd', hfin⟩ :=
        agent_route w hp hk hdeg t0 (t0 + 2 * m) (by omega) (by omega) (by omega) i j hji
          hact E hE hcnt hmov hmode hre' q m' k' hnc'
      obtain ⟨hI, hD⟩ := hmain m (by omega)
      obtain ⟨pb, hpb, hb1, hb2, -⟩ :=
        agent_block w hp hk hdeg t0 (t0 + 2 * m) (by omega) (by omega) (by omega) j i
          (Ne.symm hji) (hI j)
      rw [show t0 + 2 * (m + 1) = t0 + 2 * m + 2 by ring]
      rw [hpos] at hq hA hB hfin
      rcases hfin with ⟨hp2, hrm', hrk', hre'⟩ | ⟨hp2, hrm', hrk', hre'⟩
      · -- the agent crossed: route position `s + 1`
        refine ⟨s + 1, fun s' hs' => ?_, Or.inr ⟨⟨hact2, E', hE', hc', hmv', hmd', ?_⟩, ?_⟩⟩
        · rcases Nat.lt_or_ge s' (s + 1) with h | h
          · exact hvis s' (by omega)
          · obtain rfl : s' = s + 1 := by omega
            exact ⟨t0 + 2 * m + 2, by rw [hR1, hp2]⟩
        · rw [hR1]; exact ⟨hp2, hrm', hrk', hre'⟩
        · left; rcases hpr with h | h <;> omega
      · -- the agent stayed: it was blocked, the other is on its next node
        have hne : w.g.nbr r.1 q ≠ r.1 := hp.2.1 _ q hq
        have hst1 : (st w (t0 + 2 * m + 1) i).pos = r.1 := by
          rcases hA with ⟨-, h1⟩ | ⟨-, h1⟩
          · exfalso
            rcases hB with ⟨-, h2⟩ | ⟨-, h2⟩
            · exact hne (h2.symm.trans hp2)
            · exact hne (h1.symm.trans (h2.symm.trans hp2))
          · exact h1
        have hEv : ¬ EvenMove w.g r.1 (st w (t0 + 2 * m) j).pos q := by
          rcases hA with ⟨-, h1⟩ | ⟨h, -⟩
          · exact absurd (h1.symm.trans hst1) hne
          · exact h
        have hOM : ¬ OddMove w.g r.1 (st w (t0 + 2 * m) j).pos (st w (t0 + 2 * m + 1) j).pos q := by
          rcases hB with ⟨-, h2⟩ | ⟨h, -⟩
          · exact absurd (h2.symm.trans hp2) hne
          · exact h
        have hNear : Near w.g r.1 (st w (t0 + 2 * m) j).pos := by
          by_contra h; exact hEv (Or.inl h)
        have hb1b : (st w (t0 + 2 * m + 1) j).pos ≠ (st w (t0 + 2 * m) j).pos := by
          intro h; exact hOM ⟨hNear, hEv, Or.inl h⟩
        have hx1 : w.g.nbr r.1 q = (st w (t0 + 2 * m + 1) j).pos := by
          by_contra h; exact hOM ⟨hNear, hEv, Or.inr h⟩
        have hEj : EvenMove w.g (st w (t0 + 2 * m) j).pos (st w (t0 + 2 * m) i).pos pb := by
          rcases hb1 with ⟨h, -⟩ | ⟨-, h⟩
          · exact h
          · exact absurd h hb1b
        have hb2' : (st w (t0 + 2 * m + 2) j).pos = (st w (t0 + 2 * m + 1) j).pos := by
          rcases hb2 with ⟨h, -⟩ | ⟨-, h⟩
          · exact absurd hEj h.2.1
          · exact h
        refine ⟨s, hvis, Or.inr ⟨⟨hact2, E', hE', hc', hmv', hmd', ?_⟩, Or.inr ⟨?_, ?_⟩⟩⟩
        · rw [hR]; exact ⟨hp2, hrm'.trans hrm, hrk'.trans hrk, hre'.trans hre⟩
        · rcases hpr with h | ⟨-, h⟩
          · omega
          · exfalso
            apply hOM
            refine ⟨hNear, hEv, ?_⟩
            by_cases hb : (st w (t0 + 2 * m + 1) j).pos = (st w (t0 + 2 * m) j).pos
            · exact Or.inl hb
            · right
              rw [hR1] at h
              exact fun h' => hb (h'.symm.trans h.symm)
        · rw [hb2', hR1, hx1]
  obtain ⟨s, hvis, hcase⟩ := hprog (jointSteps w.bound) le_rfl
  have hdone : rNC w.g w.bound (routeIter w.g w.bound s ((st w t0 i).pos, 0, 0, 0)) = none := by
    rcases hcase with h | ⟨-, hpr⟩
    · exact h
    · rcases route_pot w.g w.bound (st w t0 i).pos s with h | h
      · exact h
      · exfalso
        rcases hpr with h' | ⟨h', -⟩ <;> omega
  refine ⟨fun u => ?_, ?_⟩
  · obtain ⟨s'', -, hu⟩ := route_covers w.g hp hcon w.bound hN (st w t0 i).pos u
    rcases Nat.lt_or_ge s s'' with h | h
    · obtain ⟨t, ht⟩ := hvis s le_rfl
      refine ⟨t, ?_⟩
      rw [ht, ← hu, show s'' = s + (s'' - s) by omega, rIter_done _ _ _ s hdone]
    · obtain ⟨t, ht⟩ := hvis s'' h
      exact ⟨t, ht.trans hu⟩
  · obtain ⟨hact, E, hE, hcnt, -⟩ := (hmain (jointSteps w.bound) le_rfl).1 i
    refine ⟨t0 + 2 * jointSteps w.bound + 1, ?_⟩
    have hst := st_succ_active w _ i hact
    rw [hE, js_stop w.bound E _ (by omega)] at hst
    rw [hst]; rfl

/-- **The synchronised phase covers and stops**: from a `JointStart` on distinct nodes, each
agent visits every node and stops. -/
theorem joint_covers_stops (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t0 : ℕ)
    (h0 : JointStart w t0) (hd : ∀ i j : Fin w.k, i ≠ j → (st w t0 i).pos ≠ (st w t0 j).pos)
    (i : Fin w.k) :
    (∀ v : Fin w.g.n, ∃ t, (st w t i).pos = v) ∧ ∃ t, (st w t i).stopped = true :=
  joint_covers_stops' w hw t0 h0 hd i

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2JointCover
