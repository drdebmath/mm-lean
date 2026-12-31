module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2DepartCycle


@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake settles, only `B` has a safe node (hub task 564)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 564, `TwoRadius2Depart.handshake_settles`, split by which bases have a safe node). Agent `A` of
`TwoRadius2Algo.r2Algo` starts the observation at round `T` on `u` (hypotheses `hA`), agent `B`
stays on `v` until round `TB` and starts its observation there (`hB`: in the same round as `A`,
`r0 = TB = T`, or one round after the round `r0 ≥ T` in which it saw `A`). The conclusion is
`TwoRadius2Depart.handshake_settles` with `TwoRadius2Depart.Settled` unfolded (the parent file
imports this one).

`B` has a safe node against `u`, `A` has none against `v`: `B` repeats the excursion from round
`TB + 4` (`TwoRadius2Frozen.frozen_cycle` with `s = TB`, `A` frozen on `u`), `A` stays on `u`,
records `B`'s excursion node and signals once (`free`, `intoBase` or `intoX`); at the round start `d`
after the signal both settle, and round `d + 1` is `Settled`.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (signal and settle, [Papin2026Deterministic] Def. 4.1 safe nodes), only `B` has a safe node | `settles_cycleB` | PROVED (hub task 569; CONDITIONAL on the `TwoRadius2SafeSet` stubs `safePort_viewOf_iff`, `walkFrom_viewOf`, `majority_eq` of hub task 552) |
| one signalling round of the agent without a safe node, and its settling | `bstep`, `settleB` (in `TwoRadius2DepartCycle`) | PROVED |

Proof: the mirror of `TwoRadius2DepartCycleA.settles_cycleA` with the roles of the agents
swapped; the shared helpers are in `TwoRadius2DepartCycle` (the names `bstep`, `settleB`, `BI`,
`PreB`, `BMoved` refer there to the agent without a safe node, here `A`). `A` observes while `B` is on `v` (`B` leaves `v` at round `TB + 7` at the earliest), so its
majority is `B`'s base and it has no safe port; `B`'s least safe port `pB` (node `xB`) is read off
its view at round `TB + 4` independently of `A`. While `A` stays on `u`, `B`'s observation has
majority `A`'s base and `B` repeats the excursion (`frozen_step`), and `A` runs `bstep` round after
round from `T + 4`. If `A` never moves the agents stay on distinct nodes; at the round start `d`
after `A`'s single signal they are on distinct nodes and both settle (`cyc_settle`, `settleB`):
round `d + 1` is `Settled`. `TwoRadius2Frozen.frozen_cycle` is not used.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycleB

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycle

/-- **The handshake settles safely, only `B` has a safe node**: at every round `t ≥ T` the agents are on distinct
nodes, or some round `s ∈ (T, t]` is `Settled` (both act, both in mode 4 with counter 1 and not
away, `A` on `u = pos A T`, `B` on `v = pos B T`). -/
theorem settles_cycleB (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (hSA : ∀ x, ¬ SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x)
    (t : ℕ) (hTt : T ≤ t) :
    (st w t A).pos ≠ (st w t B).pos ∨
      ∃ s, T < s ∧ s ≤ t ∧
        (Active w s A ∧ Active w s B ∧
          (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
          (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
          (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hBA : B ≠ A := Ne.symm hAB
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := hA
  obtain ⟨b1, b2, b3, -, b5, -, -⟩ := hB
  have hTB : T ≤ TB := by omega
  have hr0T : T ≤ r0 := by omega
  have hr0TB : r0 ≤ TB := by omega
  have hactA : Active w T A := active_of_mode w T A (by rw [a1]; decide) (by rw [a1]; decide)
  have hactB : Active w TB B := active_of_mode w TB B (by rw [b1]; decide) (by rw [b1]; decide)
  have obsA := obs_run w T A hactA a1 a2 a5
  have obsB := obs_run w TB B hactB b1 b2 b5
  set u := (st w T A).pos with hu
  set v := (st w T B).pos with hv
  have hposA4 : ∀ k, k ≤ 4 → (st w (T + k) A).pos = u := fun k hk4 => (obsA k hk4).2.2.2.2.2.1
  -- `B` on its base up to round `TB + 4`
  have hB4 : ∀ r, T ≤ r → r ≤ TB + 4 → (st w r B).pos = v := by
    intro r h1 h2
    by_cases h : r ≤ TB
    · exact hBpos r h1 h
    · have hps := (obsB (r - TB) (by omega)).2.2.2.2.2.1
      rw [show TB + (r - TB) = r by omega] at hps
      rw [hps]; exact hBpos TB hTB le_rfl
  -- the walks to the other base
  obtain ⟨wvA, hoA⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T A B hk hBA).2 hnear)
  obtain ⟨hwlA, hweA⟩ := otherAt_viewOf_some w T A B hk hBA wvA hoA
  obtain ⟨wvB, hoB⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T B A hk hAB).2 (near_symm w.g hp hnear))
  obtain ⟨hwlB, hweB⟩ := otherAt_viewOf_some w T B A hk hAB wvB hoB
  -- `A` ends its observation: the majority is `B`'s base
  have hseenA : ∀ o ∈ (memAt w (T + 4) A).seen, o = some wvA := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]
    intro o ho
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · exact hoA
    · rw [← hoA]
      apply otherAt_congr
      intro i
      by_cases hi : i = A
      · rw [hi, hposA4 j (by omega)]
      · rw [other_eq w hk hBA hi, hB4 (T + j) (by omega) (by omega)]
  have hlenA : (memAt w (T + 4) A).seen.length = 5 := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]; simp
  have hmajA : majority (memAt w (T + 4) A).seen = some wvA := by
    apply majority_eq _ _ (by omega)
    rw [List.count_eq_length.2 (fun b hb => (hseenA b hb).symm), hlenA]; omega
  -- `A` ends its observation: no safe port
  obtain ⟨oa1, oa2, oa3, oa4, -, -, -⟩ := obsA 4 le_rfl
  obtain ⟨ox1, ok1, ol1⟩ := obs_extra w T A hactA a1 a2 a5 4 le_rfl
  have hposA4' : (st w (T + 4) A).pos = u := hposA4 4 le_rfl
  have hsxA : (List.range (viewOf w (T + 4) A).deg).find? (safePort (viewOf w (T + 4) A) wvA)
      = none := by
    rw [List.find?_eq_none]
    intro q hq hsq
    have hqd : q < w.g.deg (st w (T + 4) A).pos := List.mem_range.1 hq
    have := (safePort_viewOf_iff w hp (T + 4) A wvA v hwlA (by rw [hposA4']; exact hweA) q
      hqd).1 hsq
    rw [hposA4'] at this
    exact hSA _ this
  have htr0 : tr w.bound (memAt w (T + 4) A) (viewOf w (T + 4) A) =
      signalStep w.bound (bEnd (memAt w (T + 4) A) wvA) (viewOf w (T + 4) A) := by
    rw [tr_end w.bound _ _ oa2 oa3 oa4]
    simp only [endObs, hmajA, Option.getD_some, hsxA]
    rfl
  -- `B`'s least safe port, read off its view at round `TB + 4`
  have hposB4 : (st w (TB + 4) B).pos = v := hB4 (TB + 4) (by omega) le_rfl
  have hdegB : (viewOf w (TB + 4) B).deg = w.g.deg v := by rw [← hposB4]; rfl
  have hweB4 : w.g.endNode (st w (TB + 4) B).pos wvB = some u := by rw [hposB4]; exact hweB
  obtain ⟨x0, hx0⟩ := hSB
  obtain ⟨q, hq, hqx⟩ := hx0.1
  have hsq : safePort (viewOf w (TB + 4) B) wvB q = true :=
    (safePort_viewOf_iff w hp (TB + 4) B wvB u hwlB hweB4 q (by rw [hposB4]; exact hq)).2
      (by rw [hposB4, hqx]; exact hx0)
  have hsome : ((List.range (viewOf w (TB + 4) B).deg).find?
      (safePort (viewOf w (TB + 4) B) wvB)).isSome :=
    List.find?_isSome.2 ⟨q, List.mem_range.2 (by rw [hdegB]; exact hq), hsq⟩
  obtain ⟨pB, hfindB⟩ := Option.isSome_iff_exists.1 hsome
  have hpdB : pB < w.g.deg v := by
    have := List.mem_of_find?_eq_some hfindB
    rw [List.mem_range, hdegB] at this; exact this
  have hsB : SafeNode w.g v u (w.g.nbr v pB) := by
    have := (safePort_viewOf_iff w hp (TB + 4) B wvB u hwlB hweB4 pB
      (by rw [hposB4]; exact hpdB)).1 (List.find?_some hfindB)
    rwa [hposB4] at this
  obtain ⟨wsB, hwsB, hxlB, hxeB⟩ := walkFrom_viewOf w hp (TB + 4) B wvB u hwlB hweB4 pB
    (by rw [hposB4]; exact hpdB) (by rw [hposB4]; exact hsB)
  rw [hposB4] at hxeB
  set xB := w.g.nbr v pB with hxB
  have hxBu : xB ≠ u := hsB.2.1
  have hxBv : xB ≠ v := hp.2.1 v pB hpdB
  -- `B` ends its observation and starts the excursion, while `A` is on `u`
  obtain ⟨ob1, ob2, ob3, ob4, -, -, -⟩ := obsB 4 le_rfl
  have Bcyc : (∀ r', T ≤ r' → r' ≤ TB + 4 → (st w r' A).pos = u) →
      CycInv w (TB + 4 + 1) B (0 + 1) v xB pB wvB wsB false := by
    intro hAu
    have key : ∀ r, T ≤ r → r ≤ TB + 3 → otherAt (viewOf w r B) = some wvB := by
      intro r h1 h2
      rw [← hoB]
      apply otherAt_congr
      intro i
      by_cases hi : i = A
      · rw [hi, hAu r h1 (by omega)]
      · rw [other_eq w hk hBA hi, hB4 r h1 (by omega)]
    have hseenB : ∀ o ∈ (memAt w (TB + 4) B).seen, o = some wvB := by
      rw [(obsB 4 le_rfl).2.2.2.2.1, b3]
      intro o ho
      simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ho
      rcases ho with rfl | ⟨j, hj, rfl⟩
      · exact key r0 hr0T (by omega)
      · exact key (TB + j) (by omega) (by omega)
    have hlenB : (memAt w (TB + 4) B).seen.length = 5 := by
      rw [(obsB 4 le_rfl).2.2.2.2.1, b3]; simp
    have hmajB : majority (memAt w (TB + 4) B).seen = some wvB := by
      apply majority_eq _ _ (by omega)
      rw [List.count_eq_length.2 (fun b hb => (hseenB b hb).symm), hlenB]; omega
    have htrB : tr w.bound (memAt w (TB + 4) B) (viewOf w (TB + 4) B) =
        signalStep w.bound { memAt w (TB + 4) B with
          mode := 3, cnt := 0, wv := wvB, sx := some pB, wvx := wsB,
          fOther := (memAt w (TB + 4) B).seen.any (fun o => o ≠ some wvB), fSelf := false,
          away := false } (viewOf w (TB + 4) B) := by
      rw [tr_end w.bound _ _ ob2 ob3 ob4]
      simp only [endObs, hmajB, Option.getD_some, hfindB, hwsB]
    have hfo : (memAt w (TB + 4) B).seen.any (fun o => o ≠ some wvB) = false := by
      simp only [List.any_eq_false]
      intro o ho
      simp [hseenB o ho]
    have C5 : CycInv w (TB + 4 + 1) B (0 + 1) v xB pB wvB wsB
        (false || !decide ((st w (TB + 4) A).pos = u)) :=
      cyc_core w hp (TB + 4) B _ ob1 htrB 0 v xB pB hpdB rfl wvB wsB false rfl rfl ob4 rfl rfl
        rfl rfl rfl hfo (by simp [hposB4]) (by intro h; simp at h) _
        (by rw [if_neg (by decide), occ_eq w hk (TB + 4) B A hAB wvB u hwlB
          (by rw [hposB4]; exact hweB)]) (by simp)
    rw [hAu (TB + 4) (by omega) le_rfl] at C5
    simp only [decide_true, Bool.not_true, Bool.or_false] at C5
    exact C5
  -- `B`'s excursion while `A` is on its base
  have Binv : ∀ n, (∀ r', T ≤ r' → r' ≤ TB + 4 + n → (st w r' A).pos = u) →
      CycInv w (TB + 5 + n) B (n + 1) v xB pB wvB wsB false := by
    intro n
    induction n with
    | zero => intro hAn; exact Bcyc (fun r' h1 h2 => hAn r' h1 (by omega))
    | succ n ih =>
      intro hAn
      exact frozen_step w hk hp (TB + 5 + n) B A hAB (n + 1) v xB u pB hpdB rfl wvB wsB hwlB
        hweB hxlB hxeB (ih (fun r h1 h2 => hAn r h1 (by omega))) (hAn _ (by omega) (by omega))
  have posB : ∀ r, T ≤ r → (∀ r', T ≤ r' → r' < r → (st w r' A).pos = u) →
      (st w r B).pos = if TB + 4 ≤ r ∧ 3 ≤ (r - (TB + 4)) % 5 then xB else v := by
    intro r h1 hAr
    by_cases h4 : r ≤ TB + 4
    · rw [if_neg (by omega)]; exact hB4 r h1 h4
    · have hI := (Binv (r - TB - 5) (fun r' h1 h2 => hAr r' h1 (by omega))).2.2.2.2.2.2.2.2.2.2.1
      rw [show TB + 5 + (r - TB - 5) = r by omega] at hI
      rw [hI]
      have e : 3 ≤ (r - TB - 5 + 1) % 5 ↔ (TB + 4 ≤ r ∧ 3 ≤ (r - (TB + 4)) % 5) := by
        constructor <;> intro h <;> omega
      simp only [e]
  -- `A` waits on `u` and signals once
  have hBI0 : BI w TB (T + 4) A (bEnd (memAt w (T + 4) A) wvA) wvA v u xB := by
    refine ⟨rfl, oa4, rfl, rfl, rfl, rfl, ol1 (by omega), ?_, ?_, ?_, ?_⟩
    · intro ws h; simp only [bEnd, ox1, a6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ox1, a6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ok1, a7] at h; exact absurd rfl h
    · simp only [bEnd, ok1, a7]; trivial
  have hu7 : ∀ r, (st w r B).pos =
      (if TB + 4 ≤ r ∧ 3 ≤ (r - (TB + 4)) % 5 then xB else v) →
      ((st w r B).pos = v ∨ ((st w r B).pos = xB ∧ TB + 7 ≤ r)) := by
    intro r h
    rw [h]; split_ifs with hc
    · right; exact ⟨rfl, by omega⟩
    · left; rfl
  have hAv0 : ∀ n, (∀ j, j ≤ n → PreB w TB (T + 4 + j) A wvA v u xB) →
      ∀ r', T ≤ r' → r' ≤ T + 4 + n → (st w r' A).pos = u := by
    intro n hall r' h1 h2
    by_cases h : r' ≤ T + 4
    · have := hposA4 (r' - T) (by omega)
      rwa [show T + (r' - T) = r' by omega] at this
    · have := (hall (r' - (T + 4)) (by omega)).2.1
      rwa [show T + 4 + (r' - (T + 4)) = r' by omega] at this
  have claim : ∀ n, (∀ j, j ≤ n → PreB w TB (T + 4 + j) A wvA v u xB) ∨
      ∃ j, j < n ∧ (∀ i, i ≤ j → PreB w TB (T + 4 + i) A wvA v u xB) ∧
        BMoved w TB (T + 4 + j) B A v u xB := by
    intro n
    induction n with
    | zero =>
      left; intro j hj
      rw [show j = 0 by omega]
      exact ⟨oa1, hposA4', _, htr0, hBI0⟩
    | succ n ih =>
      rcases ih with hall | ⟨j, hj, hpre, hmv⟩
      · have hAv := hAv0 n hall
        obtain ⟨hact, hAr, m, htr, hI⟩ := hall n le_rfl
        have hpB := posB (T + 4 + n) (by omega) (fun r' h1 h2 => hAv r' h1 (by omega))
        have hou : (st w (T + 4 + n) B).pos = v →
            otherAt (viewOf w (T + 4 + n) A) = some wvA := by
          intro hBv
          rw [← hoA]
          apply otherAt_congr
          intro i
          by_cases hi : i = B
          · rw [hi, hBv]
          · rw [other_eq w hk hAB hi, hAv (T + 4 + n) (by omega) le_rfl]
        rcases bstep w hk TB (T + 4 + n) B A hBA v u xB wvA hwlA hweA hact hAr
            (hAv _ (by omega) (by omega)) (hu7 _ hpB) hou m htr hI with
          ⟨c1, c2, c3⟩ | hm
        · left
          intro j hj
          by_cases hjn : j ≤ n
          · exact hall j hjn
          · rw [show T + 4 + j = T + 4 + n + 1 by omega]
            exact ⟨c1, c2, _, tr_sig w.bound _ _ c3.1 c3.2.1, c3⟩
        · right
          exact ⟨n, by omega, hall, hm⟩
      · right
        exact ⟨j, by omega, hpre, hmv⟩
  -- the conclusion
  by_cases ht : t ≤ T + 4
  · left
    have h1 := hposA4 (t - T) (by omega)
    rw [show T + (t - T) = t by omega] at h1
    rw [h1, hB4 t hTt (by omega)]; exact hd
  rcases claim (t - (T + 4)) with hall | ⟨j, hj, hpre, hmv⟩
  · left
    have hAv := hAv0 _ hall
    rw [hAv t hTt (by omega), posB t hTt (fun r' h1 h2 => hAv r' h1 (by omega))]
    split_ifs
    · exact fun h => hxBu h.symm
    · exact hd
  obtain ⟨p, hpd, hactd, hposd, hentd, h3, hmvd, hsxd, hawd, hfod, hT7, hcase⟩ := hmv
  have hAv := hAv0 j hpre
  set r := T + 4 + j with hr
  have posBd := posB (r + 1) (by omega) (fun r' h1 h2 => hAv r' h1 (by omega))
  have posBr := posB r (by omega) (fun r' h1 h2 => hAv r' h1 (by omega))
  have posBr1 := posB (r - 1) (by omega) (fun r' h1 h2 => hAv r' h1 (by omega))
  have hyu : w.g.nbr u p ≠ u := hp.2.1 u p hpd
  have hdist : (st w (r + 1) B).pos ≠ (st w (r + 1) A).pos := by
    rw [posBd, hposd]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · split_ifs
      · exact fun h => h2 h.symm
      · exact fun h => h1 h.symm
    · rw [posBr] at h2
      rw [posBr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h3 hxBv
      · rw [if_pos (by omega), h1]; exact hxBv
      · exact absurd h2.symm hxBv
      · exact absurd h2.symm hxBv
    · rw [posBr] at h2
      rw [posBr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h2 hxBv
      · exact absurd h2 hxBv
      · rw [if_neg (by omega), h1]; exact fun h => hxBv h.symm
      · exact absurd h3.symm hxBv
  by_cases htd : t = r + 1
  · left; rw [htd]; exact fun h => hdist h.symm
  right
  have CB := Binv (r + 1 - TB - 5) (fun r' h1 h2 => hAv r' h1 (by omega))
  rw [show TB + 5 + (r + 1 - TB - 5) = r + 1 by omega] at CB
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ := cyc_settle w hk hp (r + 1) B A hAB
    (r + 1 - TB - 5 + 1) v xB u pB hpdB rfl wvB wsB hwlB hweB hxlB hxeB false CB (by omega)
    (Or.inr (by rw [hposd]; exact hyu))
  obtain ⟨sA1, sA2, sA3, sA4, sA5⟩ :=
    settleB w hp (r + 1) A u p hpd hactd hposd hentd h3 hmvd hsxd hawd hfod
  exact ⟨r + 1 + 1, by omega, by omega, sA1, sB1, sA2, sA3, sA4, sB2, sB3, sB4, sA5, sB5⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycleB
