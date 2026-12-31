module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Frozen
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2CycleACommon

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake reaches the settling, only B has a safe node (hub task 566)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 566, `TwoRadius2Live.handshake_live`, split by which bases have a safe node; the liveness twin
of `TwoRadius2DepartCycleB` of hub task 564). Agent `A` of `TwoRadius2Algo.r2Algo` starts the
observation at round `T` on `u` (hypotheses `hA`), agent `B` stays on `v` until round `TB` and
starts its observation there (`hB`: in the same round as `A`, `r0 = TB = T`, or one round after the
round `r0 ≥ T` in which it saw `A`). The conclusion is `TwoRadius2Live.handshake_live` with
`TwoRadius2Depart.Settled` unfolded (the parent file imports this one).

Only `B` has a safe node ([Papin2026Deterministic] Def. 4.1): `A` stays on `u`; `B` observes
(it sees `A` on `u` five times) and repeats the excursion `stay, stay, go, stay, back` from round
`TB + 4`; `A` sees `B` off its base at `TB + 7`, records `ox`, chooses its signal (`free`, else
`intoBase`, else `intoX`) and leaves once, timed against `B`'s cycle; at the round start `d` just
after that both have been off their bases and see each other off, so round `d + 1` is settled.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (observe, signal, settle; [Papin2026Deterministic] Def. 4.1 safe nodes), liveness, only B has a safe node | `live_cycleB` (from `live_cycleB_aux`), and with the bound of 11 rounds `live_cycleB_within` | PROVED (hub task 572; the bound: hub task 7347) |

Proof: the setup of `TwoRadius2DepartCycleB.settles_cycleB` (hub task 569, not imported: `A`'s
majority is `B`'s base and it has no safe port; `B`'s least safe port `pB`, node `xB`, read off its
view at `TB + 4`; `B`'s excursion invariant while `A` is on `u`) with the shared helpers of
`TwoRadius2CycleACommon` (hub task 571: `bstep` with its `WaitRound` record, `BPrefix`,
`cannot_wait_excursion`, `cyc_settle`, `settleB`), the roles of the agents swapped (`A` is the agent
without a safe node, `B` the cycling one, the timing of `bstep` measured from `TB`). If `A` stayed on
`u` through round `TB + 10`, it would watch `B`'s complete excursion (`B` on `v` at `TB + 6`, on `xB`
at `TB + 7`, `TB + 8`, back on `v` at `TB + 9`) and wait in each of the rounds `TB + 7 .. TB + 9`,
which `cannot_wait_excursion` excludes; so `A` signals at some round `r ≥ TB + 7`, and at `r + 1`
both settle (`cyc_settle` for `B`, `settleB` for `A`): round `r + 2 > T` is settled. Both start
cases (`r0 = TB = T`, and `TB = r0 + 1`) are handled uniformly. `TwoRadius2Frozen.frozen_cycle` is
not used.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2LiveCycleB

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2CycleACommon in
/-- The proof of `live_cycleB`, with the shared helpers of `TwoRadius2CycleACommon` in scope and
the bound of 11 rounds after `TB`. -/
theorem live_cycleB_within (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧ s ≤ TB + 11 ∧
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
        (by rw [ite_eq_right (by decide), occ_eq w hk (TB + 4) B A hAB wvB u hwlB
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
    · rw [ite_eq_right (by omega)]; exact hB4 r h1 h4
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
  have baseViewA : ∀ z, (st w z A).pos = u → (st w z B).pos = v →
      otherAt (viewOf w z A) = some wvA := by
    intro z hzA hzB
    rw [← hoA]
    apply otherAt_congr
    intro i
    by_cases hi : i = A
    · rw [hi, hzA]
    · rw [other_eq w hk hBA hi, hzB]
  have prefixPosA : ∀ n, BPrefix w TB (T + 4) n A wvA v u xB →
      ∀ r', T ≤ r' → r' ≤ T + 4 + n → (st w r' A).pos = u := by
    intro n hpre r' h1 h2
    by_cases h : r' ≤ T + 4
    · have := hposA4 (r' - T) (by omega)
      rwa [show T + (r' - T) = r' by omega] at this
    · have := (hpre (r' - (T + 4)) (by omega)).1.2.1
      rwa [show T + 4 + (r' - (T + 4)) = r' by omega] at this
  have claim : ∀ n, BPrefix w TB (T + 4) n A wvA v u xB ∨
      ∃ j, j < n ∧ BPrefix w TB (T + 4) j A wvA v u xB ∧
        BMoved w TB (T + 4 + j) B A v u xB := by
    intro n
    induction n with
    | zero =>
      left
      intro j hj
      rw [show j = 0 by omega]
      exact ⟨⟨oa1, hposA4', _, htr0, hBI0⟩, by omega⟩
    | succ n ih =>
      rcases ih with hall | ⟨j, hj, hpre, hmv⟩
      · have hAv := prefixPosA n hall
        obtain ⟨hact, hAr, m, htr, hI⟩ := (hall n le_rfl).1
        have hpB := posB (T + 4 + n) (by omega) (fun r' h1 h2 => hAv r' h1 (by omega))
        rcases bstep w hk TB (T + 4 + n) B A hBA v u xB wvA hwlA hweA hact hAr
            (hAv _ (by omega) (by omega)) (hu7 _ hpB) (fun hBv => baseViewA _ hAr hBv)
            m htr hI with
          ⟨c1, c2, c3, -⟩ | hm
        · left
          intro j hj
          by_cases hjn : j ≤ n
          · exact hall j hjn
          · rw [show T + 4 + j = T + 4 + n + 1 by omega]
            exact ⟨⟨c1, c2, _, tr_sig w.bound _ _ c3.1 c3.2.1, c3⟩, fun _ => c3⟩
        · exact Or.inr ⟨n, by omega, hall, hm⟩
      · exact Or.inr ⟨j, by omega, hpre, hmv⟩
  -- the first complete excursion of `B` after `A` started signalling: `B` on `xB` at `TB + 7`, `TB + 8`
  have hxBnear : Near w.g u xB := near_symm w.g hp hsB.2.2.1
  have hleave : ∃ j, j < TB + 6 - T ∧ BPrefix w TB (T + 4) j A wvA v u xB ∧
      BMoved w TB (T + 4 + j) B A v u xB := by
    rcases claim (TB + 6 - T) with hpre | ⟨j, hj, hpre, hmv⟩
    · exfalso
      have hAu : ∀ z, T ≤ z → z ≤ TB + 10 → (st w z A).pos = u := by
        intro z h1 h2
        exact prefixPosA _ hpre z h1 (by omega)
      have hI : ∀ z, T + 5 ≤ z → z ≤ TB + 10 → BI w TB z A (memAt w z A) wvA v u xB := by
        intro z hz1 hz2
        have hIz := (hpre (z - (T + 4)) (by omega)).2 (by omega)
        rwa [show T + 4 + (z - (T + 4)) = z by omega] at hIz
      have hpos : ∀ z, T ≤ z → z ≤ TB + 10 → (st w z B).pos =
          if TB + 4 ≤ z ∧ 3 ≤ (z - (TB + 4)) % 5 then xB else v :=
        fun z hz1 hz2 => posB z hz1 (fun z' hz1' hz2' => hAu z' hz1' (by omega))
      have hBv6 : (st w (TB + 6) B).pos = v :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_right (by omega))
      have hBx7 : (st w (TB + 7) B).pos = xB :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_left (by omega))
      have hBx8 : (st w (TB + 8) B).pos = xB :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_left (by omega))
      have hBv9 : (st w (TB + 9) B).pos = v :=
        (hpos _ (by omega) (by omega)).trans (ite_eq_right (by omega))
      have hxNear : Near w.g (st w (TB + 7) A).pos (st w (TB + 7) B).pos := by
        rw [hAu _ (by omega) (by omega), hBx7]; exact hxBnear
      obtain ⟨ox, hxo⟩ := Option.isSome_iff_exists.1
        ((otherAt_viewOf_isSome_iff w (TB + 7) A B hk hBA).2 hxNear)
      have hxo' : otherAt (viewOf w (TB + 8) A) = some ox := by
        rw [← hxo]
        apply otherAt_congr
        intro i
        by_cases hi : i = A
        · rw [hi, hAu _ (by omega) (by omega), hAu _ (by omega) (by omega)]
        · rw [other_eq w hk hBA hi, hBx8, hBx7]
      have hne : ox ≠ wvA := by
        intro he
        have hend := (otherAt_viewOf_some w (TB + 7) A B hk hBA ox hxo).2
        rw [hAu _ (by omega) (by omega), he, hweA, hBx7] at hend
        exact hxBv (Option.some.inj hend).symm
      have hwait : ∀ z, TB + 7 ≤ z → z ≤ TB + 9 →
          WaitRound (memAt w z A) (memAt w (z + 1) A) (viewOf w z A) := by
        intro z hz1 hz2
        have hzA := hAu z (by omega) (by omega)
        have hi := hI z (by omega) (by omega)
        have hact := (hpre (z - (T + 4)) (by omega)).1.1
        rw [show T + 4 + (z - (T + 4)) = z by omega] at hact
        rcases bstep w hk TB z B A hBA v u xB wvA hwlA hweA hact hzA
            (hAu _ (by omega) (by omega)) (hu7 _ (hpos z (by omega) (by omega)))
            (fun hBv => baseViewA z hzA hBv) (memAt w z A) (tr_sig w.bound _ _ hi.1 hi.2.1) hi with
          ⟨-, -, -, hstay⟩ | ⟨p, hpd, -, hmove, -⟩
        · exact hstay
        · exact False.elim (hp.2.1 u p hpd (hmove.symm.trans (hAu _ (by omega) (by omega))))
      have hdeg : 0 < (viewOf w (TB + 7) A).deg := by
        change 0 < w.g.deg (st w (TB + 7) A).pos
        rw [hAu _ (by omega) (by omega)]
        by_contra hn
        have hdeg0 : w.g.deg u = 0 := by omega
        have key : ∀ ws : List ℕ, w.g.endNode u ws = some v → False := by
          intro ws h
          cases ws with
          | nil => rw [endNode_nil] at h; exact hd (Option.some.inj h)
          | cons p ws => simp [CFGraph.endNode, CFGraph.walkEnd, hdeg0] at h
        exact key wvA hweA
      have hI0 := hI (TB + 7) (by omega) (by omega)
      have hI1 := hI (TB + 8) (by omega) (by omega)
      have hI2 := hI (TB + 9) (by omega) (by omega)
      have hoff : occAt (viewOf w (TB + 7) A) (memAt w (TB + 7) A).wv = false := by
        rw [hI0.2.2.2.1, occ_eq w hk (TB + 7) A B hBA wvA v hwlA
          (by rw [hAu _ (by omega) (by omega)]; exact hweA), hBx7]
        simp [hxBv]
      have hlast : (memAt w (TB + 7) A).last = some wvA := by
        rw [hI0.2.2.2.2.2.2.1, show TB + 7 - 1 = TB + 6 by omega]
        exact baseViewA _ (hAu _ (by omega) (by omega)) hBv6
      have hlast' : (memAt w (TB + 9) A).last = some ox := by
        rw [hI2.2.2.2.2.2.2.1, show TB + 9 - 1 = TB + 8 by omega]
        exact hxo'
      exact cannot_wait_excursion _ _ _ _ _ _ _ wvA ox hdeg hoff hne
        hI0.2.2.2.1 hI1.2.2.2.1 hI2.2.2.2.1 hlast hlast' hxo hxo'
        (baseViewA _ (hAu _ (by omega) (by omega)) hBv9)
        (hwait (TB + 7) le_rfl (by omega)) (hwait (TB + 8) (by omega) (by omega))
        (hwait (TB + 9) (by omega) le_rfl)
    · exact ⟨j, hj, hpre, hmv⟩
  obtain ⟨j, hj, hpre, hmv⟩ := hleave
  obtain ⟨p, hpd, hactd, hposd, hentd, h3, hmvd, hsxd, hawd, hfod, hT7, -⟩ := hmv
  have hAv := prefixPosA j hpre
  set r := T + 4 + j with hr
  have hyu : w.g.nbr u p ≠ u := hp.2.1 u p hpd
  have CB := Binv (r + 1 - TB - 5) (fun r' h1 h2 => hAv r' h1 (by omega))
  rw [show TB + 5 + (r + 1 - TB - 5) = r + 1 by omega] at CB
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ := cyc_settle w hk hp (r + 1) B A hAB
    (r + 1 - TB - 5 + 1) v xB u pB hpdB rfl wvB wsB hwlB hweB hxlB hxeB false CB (by omega)
    (Or.inr (by rw [hposd]; exact hyu))
  obtain ⟨sA1, sA2, sA3, sA4, sA5⟩ :=
    settleB w hp (r + 1) A u p hpd hactd hposd hentd h3 hmvd hsxd hawd hfod
  exact ⟨r + 1 + 1, by omega, by omega, sA1, sB1, sA2, sA3, sA4, sB2, sB3, sB4, sA5, sB5⟩

/-- `live_cycleB_within` without the bound. -/
theorem live_cycleB_aux (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧
      (Active w s A ∧ Active w s B ∧
        (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
        (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
        (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) := by
  obtain ⟨s, h1, -, h2⟩ := live_cycleB_within w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB
  exact ⟨s, h1, h2⟩

/-- **The handshake reaches the settling, only B has a safe node**: some round `s > T` is settled (both act,
both in mode 4 with counter 1 and not away, `A` on `u = pos A T`, `B` on `v = pos B T`). -/
theorem live_cycleB (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x) :
    ∃ s, T < s ∧
      (Active w s A ∧ Active w s B ∧
        (memAt w s A).mode = 4 ∧ (memAt w s A).cnt = 1 ∧ (memAt w s A).away = false ∧
        (memAt w s B).mode = 4 ∧ (memAt w s B).cnt = 1 ∧ (memAt w s B).away = false ∧
        (st w s A).pos = (st w T A).pos ∧ (st w s B).pos = (st w T B).pos) :=
  live_cycleB_aux w hw T TB r0 A B hAB hd hnear hA hr0 hBpos hB hSA hSB

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2LiveCycleB
