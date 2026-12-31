module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Protocol

@[expose] public section

/-!
# Collision-free exploration, `two-radius-2`: the time of `r2Algo` (hub task 7347)

Two identical agents with vision of radius 2 on an anonymous connected port-labelled graph with
`n ≥ 3` nodes, told a bound `N ≥ n`, adversarial wake-up; the model is
`Models.model_two_radius_2` and the algorithm `TwoRadius2Algo.r2Algo` (hub task 495).

**How the sources count.** [Papin2026Deterministic] Definition 2.1 (PDF p. 4): "the number of LCE
rounds between the last wake-up and the last termination"; [Bhagat2025Deterministic] p. 2: "the
number of rounds since the wakeup of the later agent to the termination by both agents". So the
round is counted from the later wake-up (`lastWake`), and the bound below is on the round in which
both agents have *stopped* (`StoppedBy`). The time field of the model (`SettledBy`: no agent moves
any more) is at most that.

**The length `R(N)`.** [Papin2026Deterministic] §2.2 (PDF p. 4) writes `R(N)` for the time of one
robot running a black-box exploration `Exp`, `N` the known upper bound on the number of nodes. The
survey's `X(n)` is this `R`, and its `n` is the known bound (in [Bhagat2025Deterministic] p. 2 the
letter `n` is the upper bound that the agents know). Here `Exp` is the route of `r2Algo`: the
universal dart words `word 0, …, word N` in turn. `twoRadius2TimeR N` is the number of letters of
these words, plus one for the end of each word, plus one. One agent alone visits every node of
every graph with at most `N` nodes within `twoRadius2TimeR N` moves, and its route is over then
(`twoRadius2Time_exp_explores`). It counts letters, and a turn costs no move, so it is an upper
bound on the moves of the route and not their exact number.

| source | Lean name | status |
|---|---|---|
| a deterministic single-agent exploration and its time `R(N)` ([Papin2026Deterministic] §2.2, PDF p. 4) | `TwoRadius2TimeExp`, `TwoRadius2TimeExp.ExploresWithin` | DEFINED |
| the route of `r2Algo` is such a procedure, with `R = twoRadius2TimeR` | `twoRadius2Time_exp_explores` | PROVED (graphs with at least 2 nodes) |
| `R(N)` is polynomial in `N` | `twoRadius2TimeR_poly` | PROVED |
| phases 1 and 2: the first approach is at most `R(N)` rounds after the later wake-up ([Papin2026Deterministic] proof of Theorem 9.1, PDF p. 12) | `twoRadius2Time_approach` | PROVED for `r2Algo` |
| the synchronisation takes a constant number of rounds (same proof) | `twoRadius2Time_handshake`, `twoRadius2Time_jointStart` | PROVED for the handshake of `r2Algo` |
| phases 3 and 4: `4 R(N) + O(1)` rounds (same proof) | `twoRadius2Time_joint` | PROVED for `r2Algo` |
| [Papin2026Deterministic] Theorem 9.1 (PDF p. 12), `6 R(N) + O(1)`, for the route of `r2Algo` | `twoRadius2Time_stoppedBy` (`5 R(N) + 25`), `twoRadius2Time_time` (time field), `twoRadius2Time_six`, `twoRadius2Time_papin` | PROVED for this one `Exp` |
| [Bhagat2025Deterministic] Theorem 3.1 (p. 15), `O(R(N) log N)`, for the same route | `twoRadius2Time_bhagat` | PROVED for this one `Exp` (weaker than the line above) |
| the same two theorems for *every* black-box `Exp` ([Papin2026Deterministic] §2.2) | none | NOT STATED |

**Hypotheses.** Only `WellFormed axes_two_radius_2 w`, the instances that the variant admits, and
in the phase lemmas the phase they speak of. No hypothesis carries a part of the argument.

**What is missing.** Both sources take any single-agent exploration as a black box. `r2Algo` has
its route built in (`TwoRadius2Algo.word`), so the time is proved for that route only. In
`twoRadius2Time_papin` and `twoRadius2Time_bhagat` the procedure and its `R` are therefore
existential, and `R` is only an upper bound on the time of the procedure: the explicit value is in
`twoRadius2Time_stoppedBy`. The general theorem needs `r2Algo` with the procedure as a parameter.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2Time

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Route

/-! ## The exploration by one agent and its length -/

/-- A **deterministic single-agent exploration** on anonymous port-labelled graphs, told the
bound `N` ([Papin2026Deterministic] §2.2, PDF p. 4, `Exp`): from its state and the degree of its
node it takes a port, and its next state depends on the port by which it enters the next node, or
it is over (`none`). The state may hold the whole history. -/
structure TwoRadius2TimeExp where
  /-- the states of the agent -/
  State : Type
  /-- the state at the start, for the bound `N` -/
  init : ℕ → State
  /-- the port taken at a node of the given degree, and the state after the entry port is read -/
  step : ℕ → State → ℕ → Option (ℕ × (ℕ → State))

/-- One round of the single agent: node and state. -/
def TwoRadius2TimeExp.next (P : TwoRadius2TimeExp) (g : CFGraph) (N : ℕ)
    (x : Fin g.n × P.State) : Fin g.n × P.State :=
  match P.step N x.2 (g.deg x.1) with
  | some (p, f) => (g.nbr x.1 p, f (g.back x.1 p))
  | none => x

/-- The single agent after `s` rounds from the node `v`. -/
def TwoRadius2TimeExp.run (P : TwoRadius2TimeExp) (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ) :
    Fin g.n × P.State :=
  (P.next g N)^[s] (v, P.init N)

/-- **The procedure explores within `R`**: on every connected graph with at least two and at most
`N` nodes, from every node, the agent takes only ports of its node, has visited every node within
`R N` rounds, and is over by then. -/
def TwoRadius2TimeExp.ExploresWithin (P : TwoRadius2TimeExp) (R : ℕ → ℕ) : Prop :=
  ∀ g : CFGraph, g.PortsOk → g.Connected → 2 ≤ g.n → ∀ N, g.n ≤ N → ∀ v : Fin g.n,
    (∀ u, ∃ s ≤ R N, (P.run g N v s).1 = u) ∧
    P.step N (P.run g N v (R N)).2 (g.deg (P.run g N v (R N)).1) = none ∧
    ∀ s p f, P.step N (P.run g N v s).2 (g.deg (P.run g N v s).1) = some (p, f) →
      p < g.deg (P.run g N v s).1

/-- The **length `R(N)`** of the single-agent route of `r2Algo` for the bound `N`. -/
noncomputable abbrev twoRadius2TimeR (N : ℕ) : ℕ := fuel N

/-- `R(N)` explicitly: the letters of the universal dart words for `0, …, N` nodes, one more for
the end of each word, and one. -/
theorem twoRadius2TimeR_eq (N : ℕ) :
    twoRadius2TimeR N = (∑ m ∈ Finset.range (N + 1), ((word m).length + 1)) + 1 := rfl

/-- **`R(N)` is polynomial in `N`.** -/
theorem twoRadius2TimeR_poly : ∃ c q : ℕ, ∀ N, twoRadius2TimeR N ≤ c * (N + 1) ^ q := by
  obtain ⟨c, q, h, -⟩ := word_spec
  refine ⟨c + 2, q + 1, fun N => ?_⟩
  have h1 : ∑ m ∈ Finset.range (N + 1), ((word m).length + 1) ≤
      (N + 1) * (c * (N + 1) ^ q + 1) := by
    have := Finset.sum_le_card_nsmul (Finset.range (N + 1)) (fun m => (word m).length + 1)
      (c * (N + 1) ^ q + 1) (fun m hm => by
        have hm' : m < N + 1 := Finset.mem_range.1 hm
        have h2 : (m + 1) ^ q ≤ (N + 1) ^ q := Nat.pow_le_pow_left (by omega) q
        have h3 := Nat.mul_le_mul_left c h2
        have h4 := h m
        show (word m).length + 1 ≤ _
        omega)
    simpa using this
  rw [twoRadius2TimeR_eq]
  have h2 : 1 ≤ (N + 1) ^ q := Nat.one_le_pow _ _ (by omega)
  have h3 : (c + 2) * (N + 1) ^ (q + 1) =
      (N + 1) * (c * (N + 1) ^ q) + 2 * ((N + 1) * (N + 1) ^ q) := by ring
  have h4 : N + 1 ≤ (N + 1) * (N + 1) ^ q := Nat.le_mul_of_pos_right _ (by omega)
  have h5 : (N + 1) * (c * (N + 1) ^ q + 1) = (N + 1) * (c * (N + 1) ^ q) + (N + 1) := by ring
  omega

/-- The **route of `r2Algo`** as a single-agent exploration: segment, letter, current port. -/
noncomputable def twoRadius2TimeRoute : TwoRadius2TimeExp where
  State := ℕ × ℕ × ℕ
  init _ := (0, 0, 0)
  step N x d := (nextCross N d (fuel N) x.1 x.2.1 x.2.2).map
    (fun r => (r.1, fun e => (r.2.1, r.2.2, e)))

theorem twoRadius2TimeRoute_run (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ) :
    twoRadius2TimeRoute.run g N v s = routeIter g N s (v, 0, 0, 0) := by
  have hnext : twoRadius2TimeRoute.next g N = routeNext g N := by
    funext x
    unfold TwoRadius2TimeExp.next routeNext
    simp only [twoRadius2TimeRoute]
    cases nextCross N (g.deg x.1) (fuel N) x.2.1 x.2.2.1 x.2.2.2 <;> rfl
  unfold TwoRadius2TimeExp.run routeIter
  rw [hnext]
  rfl

/-- **One agent on the route of `r2Algo` explores within `R(N)` rounds.** -/
theorem twoRadius2Time_exp_explores : twoRadius2TimeRoute.ExploresWithin twoRadius2TimeR := by
  intro g hp hc hn N hN v
  have hdeg := TwoRadius2Joint.deg_pos' g hc hn
  refine ⟨fun u => ?_, ?_, fun s p f h => ?_⟩
  · obtain ⟨s, hs, hu⟩ := route_covers g hp hc N hN v u
    exact ⟨s, hs, by rw [twoRadius2TimeRoute_run]; exact hu⟩
  · rw [twoRadius2TimeRoute_run]
    exact Option.map_eq_none_iff.2 (route_ends g N v)
  · rw [twoRadius2TimeRoute_run] at h ⊢
    obtain ⟨⟨p', r⟩, hr, he⟩ := Option.map_eq_some_iff.1 h
    have hlt := TwoRadius2JointCover.rIter_re_lt g hp N hdeg v s
    have := TwoRadius2Joint.nc_port_lt N _ (hdeg _) _ _ _ _ hlt p' r hr
    have hpp : p' = p := congrArg Prod.fst he
    omega

/-! ## Before the first approach -/

/-- While every agent stays in exploration, wait or done up to round `L`, no agent in exploration
or wait sees the other before `L`. -/
theorem twoRadius2Time_unseen (w : CFInstance) (L : ℕ) (hlow : ∀ t ≤ L, ∀ i, Low w t i)
    (i : Fin w.k) : ∀ s < L, Active w s i → (memAt w s i).mode < 2 →
      (otherAt (viewOf w s i)).isSome = false := by
  intro s hs ha hm
  cases ho : (otherAt (viewOf w s i)).isSome with
  | false => rfl
  | true =>
    exfalso
    have htr := (tr_low w.bound (memAt w s i) (viewOf w s i) (Or.inl hm)).2.1 ho hm
    have hl := hlow (s + 1) (by omega) i
    unfold Low at hl
    rw [memAt_succ_active w s i ha, htr] at hl
    change 2 < 2 ∨ 6 ≤ 2 at hl
    rcases hl with hl | hl <;> omega

/-- **The run without approach**: every agent has stopped `3 R(N) + 2` rounds after the later
wake-up. -/
theorem twoRadius2Time_solo (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (hlow : ∀ t i, Low w t i) (i : Fin w.k) :
    (st w (lastWake w + 3 * twoRadius2TimeR w.bound + 2) i).stopped = true := by
  have hg : w.g.PortsOk := hw.1
  have hn : 3 ≤ w.g.n := hw.2.2.2.1.2
  have hdeg := TwoRadius2Joint.deg_pos' w.g hw.2.1 (by omega)
  have hno : ∀ s, Active w s i → (memAt w s i).mode < 2 →
      (otherAt (viewOf w s i)).isSome = false := fun s =>
    twoRadius2Time_unseen w (s + 1) (fun t _ => hlow t) i s (by omega)
  obtain ⟨R, hR, hcut, hbefore⟩ := TwoRadius2NoStop.route_cut w.g w.bound (w.start i)
  obtain ⟨ha, hm, hx, -⟩ := TwoRadius2NoStop.route_prefix w hg hdeg (w.wake i + R) i R hbefore
    (fun s _ => hno s) R le_rfl le_rfl
  obtain ⟨e, he⟩ : ∃ e, e = w.wake i + R := ⟨_, rfl⟩
  rw [← he] at ha hm hx
  have key : ∀ d, (Active w (e + d + 1) i ∧ (memAt w (e + d + 1) i).mode = 1 ∧
      (memAt w (e + d + 1) i).cnt = d + 1 ∧ d ≤ waitLen w.bound) ∨
      (st w (e + d + 1) i).stopped = true := by
    intro d
    induction d with
    | zero =>
      left
      have ho := hno e ha (by omega)
      have hu := (upd_mode (memAt w e i) (viewOf w e i)).trans hm
      rw [← hx] at hcut
      have hc : nextCross w.bound (viewOf w e i).deg (fuel w.bound)
          (upd (memAt w e i) (viewOf w e i)).rm (upd (memAt w e i) (viewOf w e i)).rk
          (upd (memAt w e i) (viewOf w e i)).re = none := hcut
      have htr : tr w.bound (memAt w e i) (viewOf w e i) =
          ({ upd (memAt w e i) (viewOf w e i) with mode := 1, cnt := 1 }, .stay) := by
        simp [tr, hu, ho, routeStep, hc]
      refine ⟨⟨ha.1.trans (Nat.le_succ _), ?_⟩, ?_, ?_, Nat.zero_le _⟩
      · rw [Nat.add_zero, st_succ_active w e i ha, htr]; rfl
      · rw [Nat.add_zero, memAt_succ_active w e i ha, htr]
      · rw [Nat.add_zero, memAt_succ_active w e i ha, htr]
    | succ d ih =>
      rw [show e + (d + 1) + 1 = (e + d + 1) + 1 by omega]
      rcases ih with ⟨ha', hm', hc, hdw⟩ | hs
      · have ho := hno (e + d + 1) ha' (by omega)
        obtain ⟨hu, huc, -⟩ := TwoRadius2Joint.upd_field (memAt w (e + d + 1) i)
          (viewOf w (e + d + 1) i)
        rw [hm'] at hu
        rw [hc] at huc
        by_cases hwl : waitLen w.bound ≤ d + 1
        · right
          have hstop : (tr w.bound (memAt w (e + d + 1) i) (viewOf w (e + d + 1) i)).2 =
              .stop := by simp [tr, hu, ho, huc, hwl]
          rw [st_succ_active w _ i ha', hstop]; rfl
        · left
          have htr : tr w.bound (memAt w (e + d + 1) i) (viewOf w (e + d + 1) i) =
              ({ upd (memAt w (e + d + 1) i) (viewOf w (e + d + 1) i) with
                cnt := d + 1 + 1 }, .stay) := by simp [tr, hu, ho, huc, hwl]
          refine ⟨⟨ha'.1.trans (Nat.le_succ _), ?_⟩, ?_, ?_, by omega⟩
          · rw [st_succ_active w _ i ha', htr]; rfl
          · rw [memAt_succ_active w _ i ha', htr]; exact hu
          · rw [memAt_succ_active w _ i ha', htr]
      · right
        exact stopped_succ w _ i hs
  have hwake : w.wake i ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ i)
  have hwl : waitLen w.bound = 2 * fuel w.bound := rfl
  rcases key (waitLen w.bound + 1) with ⟨-, -, -, h⟩ | h
  · omega
  · exact TwoRadius2NoStop.stopped_later w i _ h _ (by
      show _ ≤ lastWake w + 3 * fuel w.bound + 2
      omega)

/-- **The first approach is early**: if `T0 + 1` is the first round with an agent `A` not in
exploration, wait or done, the approach (round `T0`) is at most `R(N)` rounds after the later
wake-up. Later both agents are at the end of their routes and stay there, so the approach would
have been seen before. -/
theorem twoRadius2Time_approach (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T0 : ℕ)
    (hmin : ∀ t' < T0 + 1, ∀ i, Low w t' i) (A : Fin w.k) (hA : ¬ Low w (T0 + 1) A) :
    T0 ≤ lastWake w + twoRadius2TimeR w.bound := by
  by_contra hlate
  have hg : w.g.PortsOk := hw.1
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hn : 3 ≤ w.g.n := hw.2.2.2.1.2
  have hdeg := TwoRadius2Joint.deg_pos' w.g hw.2.1 (by omega)
  obtain ⟨B, hBA⟩ := TwoRadius2Joint.other_exists w hk A
  have hno := twoRadius2Time_unseen w T0 (fun t ht => hmin t (by omega))
  have hlA := hmin T0 (by omega) A
  have haA : Active w T0 A := by
    by_contra hi
    apply hA
    unfold Low
    rw [memAt_succ_idle w T0 A hi]
    exact hlA
  have hoA : (otherAt (viewOf w T0 A)).isSome = true := by
    rcases (tr_low w.bound (memAt w T0 A) (viewOf w T0 A) hlA).2.2.2.2 with hm | hm | h
    · exact absurd (Or.inl (by rw [memAt_succ_active w T0 A haA]; exact hm)) hA
    · exact absurd (Or.inr (by rw [memAt_succ_active w T0 A haA]; exact hm)) hA
    · exact h.1
  have hnear := (otherAt_viewOf_isSome_iff w T0 A B hk hBA).1 hoA
  obtain ⟨RA, hRA, hcutA, hbeforeA⟩ := TwoRadius2NoStop.route_cut w.g w.bound (w.start A)
  obtain ⟨RB, hRB, hcutB, hbeforeB⟩ := TwoRadius2NoStop.route_cut w.g w.bound (w.start B)
  have afterA := TwoRadius2NoStop.route_after w hg hdeg T0 A RA hbeforeA hcutA (hno A)
  have afterB := TwoRadius2NoStop.route_after w hg hdeg T0 B RB hbeforeB hcutB (hno B)
  have hwA : w.wake A ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ A)
  have hwB : w.wake B ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ B)
  obtain ⟨q, hq⟩ : ∃ q, q = lastWake w + fuel w.bound := ⟨_, rfl⟩
  have hqt : q < T0 := by
    change ¬ T0 ≤ lastWake w + fuel w.bound at hlate
    omega
  obtain ⟨hqA, hphase⟩ := afterA q (by omega) hqt.le
  have hqB := (afterB q (by omega) hqt.le).1
  have htA := (afterA T0 (by omega) le_rfl).1
  have htB := (afterB T0 (by omega) le_rfl).1
  have hlive : Active w q A ∧ (memAt w q A).mode < 2 := by
    rcases hphase with h | ⟨-, hs⟩
    · exact h
    · have hst := TwoRadius2NoStop.stopped_later w A q hs T0 hqt.le
      rw [haA.2] at hst
      cases hst
  have hqnear : Near w.g (st w q A).pos (st w q B).pos := by
    rw [hqA, hqB, ← htA, ← htB]
    exact hnear
  have hsee := (otherAt_viewOf_isSome_iff w q A B hk hBA).2 hqnear
  rw [hno A q hqt hlive.1 hlive.2] at hsee
  cases hsee

/-! ## The handshake takes a constant number of rounds -/

/-- **The handshake is short**: under the hypotheses of `TwoRadius2Live.handshake_live` the agents
are settled at most 13 rounds after the later start `TB` of the two observations. -/
theorem twoRadius2Time_handshake (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (T TB r0 : ℕ) (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos)
    (hA : (memAt w T A).mode = 2 ∧ (memAt w T A).cnt = 1 ∧
      (memAt w T A).seen = [otherAt (viewOf w T A)] ∧
      (memAt w T A).last = otherAt (viewOf w T A) ∧
      (memAt w T A).moved = false ∧ (memAt w T A).ox = none ∧ (memAt w T A).kind = .none)
    (hr0 : (r0 = T ∧ TB = T) ∨ (T ≤ r0 ∧ TB = r0 + 1))
    (hBpos : ∀ r, T ≤ r → r ≤ TB → (st w r B).pos = (st w T B).pos)
    (hB : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
      (memAt w TB B).seen = [otherAt (viewOf w r0 B)] ∧
      (memAt w TB B).last = otherAt (viewOf w r0 B) ∧
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none) :
    ∃ s, s ≤ TB + 13 ∧
      TwoRadius2Depart.Settled w s A B (st w T A).pos (st w T B).pos := by
  have hn : 3 ≤ w.g.n := hw.2.2.2.1.2
  by_cases hSA : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T A).pos (st w T B).pos x
  · by_cases hSB : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T B).pos (st w T A).pos x
    · exact ⟨TB + 8, by omega, (TwoRadius2BothCommon.both_safe_timeline w hw T TB r0 A B hAB hd
        hnear hA hr0 hBpos hB hSA hSB).2⟩
    · obtain ⟨s, -, hs, -, h⟩ := TwoRadius2CycleACommon.cycleA_settles_within w hw T TB r0 A B
        hAB hd hnear hA hr0 hBpos hB hSA (fun x hx => hSB ⟨x, hx⟩)
      exact ⟨s, hs, h⟩
  · by_cases hSB : ∃ x, TwoRadius2SafeSet.SafeNode w.g (st w T B).pos (st w T A).pos x
    · obtain ⟨s, -, hs, h⟩ := TwoRadius2LiveCycleB.live_cycleB_within w hw T TB r0 A B
        hAB hd hnear hA hr0 hBpos hB (fun x hx => hSA ⟨x, hx⟩) hSB
      exact ⟨s, by omega, h⟩
    · exact absurd (TwoRadius2SafeSet.safeNode_exists w.g hw.1 hw.2.1 hn hd hnear)
        (fun h => h.elim hSA hSB)

/-- **The synchronised phase starts early**: if `T0 + 1` is the first round with an agent `A` not
in exploration, wait or done, both agents start the synchronised phase at most `R(N) + 16` rounds
after the later wake-up. -/
theorem twoRadius2Time_jointStart (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T0 : ℕ)
    (hmin : ∀ t' < T0 + 1, ∀ i, Low w t' i) (A : Fin w.k) (hA : ¬ Low w (T0 + 1) A) :
    ∃ t1, t1 ≤ lastWake w + twoRadius2TimeR w.bound + 16 ∧ JointStart w t1 := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hT0 := twoRadius2Time_approach w hw T0 hmin A hA
  obtain ⟨B, hBA⟩ := TwoRadius2Joint.other_exists w hk A
  have hAB : A ≠ B := Ne.symm hBA
  obtain ⟨hd, hnear, hOA, hB⟩ := first_approach w hw T0 hmin A B hAB hA
  have hwB : w.wake B ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ B)
  have finish : ∀ s, s ≤ lastWake w + twoRadius2TimeR w.bound + 14 →
      TwoRadius2Depart.Settled w s A B (st w (T0 + 1) A).pos (st w (T0 + 1) B).pos →
      ∃ t1, t1 ≤ lastWake w + twoRadius2TimeR w.bound + 16 ∧ JointStart w t1 := fun s hs h =>
    ⟨s + 2, by omega, (TwoRadius2Handshake.settled_tail w hk s A B hAB _ _ h).2⟩
  rcases hB with hB | ⟨hwk, -⟩ | hB
  · obtain ⟨s, hs, h⟩ := twoRadius2Time_handshake w hw (T0 + 1) (T0 + 1) (T0 + 1) A B hAB hd
      hnear hOA (Or.inl ⟨rfl, rfl⟩) (fun r h1 h2 => by rw [show r = T0 + 1 by omega]) hB
    exact finish s (by omega) h
  · -- `B` sleeps: it starts its observation in its wake-up round
    have hpos : ∀ r, r ≤ w.wake B → (st w r B).pos = (st w (T0 + 1) B).pos := by
      intro r hr
      rw [st_of_le_wake w B r hr, st_of_le_wake w B (T0 + 1) hwk]
    have hnS : Near w.g (st w (w.wake B) B).pos (st w (w.wake B) A).pos := by
      rw [hpos _ le_rfl]
      apply near_symm w.g hp
      rcases TwoRadius2Frozen.frozen_cycle w hw (T0 + 1) A B hAB hd hnear hOA (w.wake B)
          (fun r _ h2 => hpos r h2) with ⟨-, hr⟩ | ⟨p, -, hsf, hr⟩
      · rw [hr _ hwk (by omega)]; exact hnear
      · rw [hr _ hwk (by omega)]
        split
        · exact hsf.2.2.1
        · exact hnear
    have haB : Active w (w.wake B) B := ⟨le_rfl, by rw [st_of_le_wake w B _ le_rfl]⟩
    have ho := (otherAt_viewOf_isSome_iff w (w.wake B) B A hk hAB).2 hnS
    have htr : tr w.bound (memAt w (w.wake B) B) (viewOf w (w.wake B) B) =
        startObs Mem.init (viewOf w (w.wake B) B) := by
      rw [memAt_of_le_wake w B _ le_rfl]
      simp only [tr, upd, Mem.init, ho]
      rfl
    have hm1 : memAt w (w.wake B + 1) B = (startObs Mem.init (viewOf w (w.wake B) B)).1 := by
      rw [memAt_succ_active w _ B haB, htr]
    have hp1 : (st w (w.wake B + 1) B).pos = (st w (w.wake B) B).pos := by
      rw [pos_succ_active w _ B haB, htr]; rfl
    obtain ⟨s, hs, h⟩ := twoRadius2Time_handshake w hw (T0 + 1) (w.wake B + 1) (w.wake B) A B
      hAB hd hnear hOA (Or.inr ⟨hwk, rfl⟩)
      (fun r _ h2 => by
        rcases (show r ≤ w.wake B ∨ r = w.wake B + 1 by omega) with h | rfl
        · exact hpos r h
        · rw [hp1]; exact hpos _ le_rfl)
      (by rw [hm1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    exact finish s (by omega) h
  · exact absurd hB (TwoRadius2NoStop.no_stopped_at_approach w hw (T0 + 1) hmin A B hAB hA)

/-! ## The synchronised phase -/

open TwoRadius2Joint in
/-- **The synchronised phase takes `4 R(N) + 9` rounds**: both agents, started in round `t0` on
distinct nodes, have stopped after them. -/
theorem twoRadius2Time_joint (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t0 : ℕ)
    (h0 : JointStart w t0) (hd : Dist w t0) (i : Fin w.k) :
    (st w (t0 + 4 * twoRadius2TimeR w.bound + 9) i).stopped = true := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hn : 3 ≤ w.g.n := hw.2.2.2.1.2
  have hdeg := deg_pos' w.g hw.2.1 (by omega)
  have hmain : ∀ m, m ≤ jointSteps w.bound →
      (∀ i, JInvAt w t0 (t0 + 2 * m) i) ∧ Dist w (t0 + 2 * m) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨jinv_start w hdeg t0 h0, hd⟩
    | succ m ih =>
      intro hm
      obtain ⟨hI, hD⟩ := ih (by omega)
      obtain ⟨-, hD2, hI2⟩ := block w hw.1 hk hdeg t0 (t0 + 2 * m) (by omega) (by omega)
        (by omega) hI hD
      exact ⟨hI2, hD2⟩
  obtain ⟨hact, E, hE, hcnt, -⟩ := (hmain (jointSteps w.bound) le_rfl).1 i
  have hst := st_succ_active w _ i hact
  rw [hE, js_stop w.bound E _ (by omega)] at hst
  have hj : jointSteps w.bound = 2 * fuel w.bound + 4 := rfl
  rw [show t0 + 4 * twoRadius2TimeR w.bound + 9 = t0 + 2 * jointSteps w.bound + 1 by
    show t0 + 4 * fuel w.bound + 9 = _
    omega, hst]
  rfl

/-! ## The time -/

/-- **[Papin2026Deterministic] Theorem 9.1 for the route of `r2Algo`**: both agents have stopped
`5 R(N) + 25` rounds after the later wake-up, in every instance that the variant admits. -/
theorem twoRadius2Time_stoppedBy (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) :
    StoppedBy axes_two_radius_2 r2Algo w (5 * twoRadius2TimeR w.bound + 25) := by
  classical
  intro i
  change (st w (lastWake w + (5 * twoRadius2TimeR w.bound + 25)) i).stopped = true
  by_cases hall : ∀ t i, Low w t i
  · exact TwoRadius2NoStop.stopped_later w i _ (twoRadius2Time_solo w hw hall i) _ (by omega)
  · have hE : ∃ s, ∃ j, ¬ Low w s j := by
      by_contra h
      exact hall fun t j => by_contra fun h' => h ⟨t, j, h'⟩
    obtain ⟨T, hT⟩ : ∃ T, T = Nat.find hE := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ := Nat.find_spec hE
    have hmin : ∀ t' < T, ∀ j, Low w t' j := fun t' ht' j =>
      by_contra fun h' => Nat.find_min hE (hT ▸ ht') ⟨j, h'⟩
    rw [← hT] at hA
    cases T with
    | zero => exact absurd (low_zero w A) hA
    | succ T0 =>
      obtain ⟨t1, ht1, h1⟩ := twoRadius2Time_jointStart w hw T0 hmin A hA
      have hJ : ∃ t, JointStart w t := ⟨t1, h1⟩
      have hle := Nat.find_min' hJ h1
      exact TwoRadius2NoStop.stopped_later w i _
        (twoRadius2Time_joint w hw _ (Nat.find_spec hJ)
          (r2_noCollision_preJoint w hw _ (fun t' ht' => Nat.find_min hJ ht')) i) _ (by omega)

/-- **The time field of the model**: the run is time-bounded and its time is at most
`5 R(N) + 25`. -/
theorem twoRadius2Time_time (w : model_two_radius_2.World) :
    model_two_radius_2.timeBounded ⟨r2Algo, r2Algo_admissible⟩ w ∧
      model_two_radius_2.time ⟨r2Algo, r2Algo_admissible⟩ w ≤
        5 * twoRadius2TimeR w.1.bound + 25 := by
  have h := settledBy_of_stoppedBy _ _ _ (twoRadius2Time_stoppedBy w.1 w.2)
  exact ⟨⟨_, h⟩, time_le_of_settledBy _ _ _ h⟩

/-- `r2Algo` solves every admitted instance. -/
theorem twoRadius2Time_solves (w : model_two_radius_2.World) :
    model_two_radius_2.Solves ⟨r2Algo, r2Algo_admissible⟩ w :=
  ⟨TwoRadius2Safety.r2_noCollision w.1 w.2, TwoRadius2Cover.r2_covers w.1 w.2,
    TwoRadius2Cover.r2_allStop w.1 w.2⟩

/-- **The constant 6 of [Papin2026Deterministic] Theorem 9.1** (proof, PDF p. 12: "at most
`6R(N) + c`"): one single-agent exploration with its time `R`, one constant and one algorithm that
solves every admitted instance in at most `6 R(N) + c` rounds. -/
theorem twoRadius2Time_six :
    ∃ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R ∧
      ∃ (c : ℕ) (alg : model_two_radius_2.Algo), ∀ w, model_two_radius_2.Solves alg w ∧
        model_two_radius_2.timeBounded alg w ∧
        model_two_radius_2.time alg w ≤ 6 * R w.1.bound + c :=
  ⟨twoRadius2TimeRoute, twoRadius2TimeR, twoRadius2Time_exp_explores, 25, _, fun w =>
    ⟨twoRadius2Time_solves w, (twoRadius2Time_time w).1,
      (twoRadius2Time_time w).2.trans (by omega)⟩⟩

/-- **The claim with a time bound**: for every `f` that is at least `R(N)` on the admitted
instances, the claim of the variant holds with time `O(f)`. -/
theorem twoRadius2Time_claim (f : model_two_radius_2.World → ℕ)
    (hf : ∀ w, twoRadius2TimeR w.1.bound ≤ f w) :
    ClaimT model_two_radius_2 .finite .finite .finite (.bigO f) := by
  refine ⟨⟨r2Algo, r2Algo_admissible⟩, 0,
    ⟨⟨TwoRadius2Protocol.p3Inst, TwoRadius2Protocol.p3Inst_wf⟩, trivial, trivial⟩, trivial,
    trivial, ⟨⟨25, fun w _ => ?_⟩, fun w _ => (twoRadius2Time_time w).1⟩,
    fun w _ => twoRadius2Time_solves w⟩
  have h1 := (twoRadius2Time_time w).2
  have h2 := hf w
  show model_two_radius_2.time _ w ≤ 25 * f w + 25
  omega

/-- **Proposed statement of the row `Papin2026Deterministic_two_radius_2_1`**, time `O(R(N))`:
there is a single-agent exploration, with a polynomial bound `R` on its time, such that the claim
holds with time `O(R(N))`, `N` the known bound. The source has it for every exploration. -/
theorem twoRadius2Time_papin :
    ∃ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R ∧
      (∃ c q : ℕ, ∀ N, R N ≤ c * (N + 1) ^ q) ∧
      ClaimT model_two_radius_2 .finite .finite .finite (.bigO fun w => R w.1.bound) :=
  ⟨twoRadius2TimeRoute, twoRadius2TimeR, twoRadius2Time_exp_explores, twoRadius2TimeR_poly,
    twoRadius2Time_claim _ fun _ => le_rfl⟩

/-- **Proposed statement of the row `Bhagat2025Deterministic_two_radius_2_0`**, time
`O(R(N) log N)`: it follows from the same bound, as `N ≥ n ≥ 3`. -/
theorem twoRadius2Time_bhagat :
    ∃ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R ∧
      (∃ c q : ℕ, ∀ N, R N ≤ c * (N + 1) ^ q) ∧
      ClaimT model_two_radius_2 .finite .finite .finite
        (.bigO fun w => R w.1.bound * Nat.log 2 w.1.bound) := by
  refine ⟨twoRadius2TimeRoute, twoRadius2TimeR, twoRadius2Time_exp_explores,
    twoRadius2TimeR_poly, twoRadius2Time_claim _ fun w => ?_⟩
  have hn : 3 ≤ w.1.g.n := w.2.2.2.2.1.2
  have hN : w.1.g.n ≤ w.1.bound := w.2.2.2.2.2.1 rfl
  exact Nat.le_mul_of_pos_right _ (Nat.log_pos (by omega) (by omega))

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2Time
