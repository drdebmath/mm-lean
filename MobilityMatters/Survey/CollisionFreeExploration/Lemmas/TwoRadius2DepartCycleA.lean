module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2DepartCycle


@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake settles, only `A` has a safe node (hub task 564)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 564, `TwoRadius2Depart.handshake_settles`, split by which bases have a safe node). Agent `A` of
`TwoRadius2Algo.r2Algo` starts the observation at round `T` on `u` (hypotheses `hA`), agent `B`
stays on `v` until round `TB` and starts its observation there (`hB`: in the same round as `A`,
`r0 = TB = T`, or one round after the round `r0 ≥ T` in which it saw `A`). The conclusion is
`TwoRadius2Depart.handshake_settles` with `TwoRadius2Depart.Settled` unfolded (the parent file
imports this one).

`A` has a safe node against `v`, `B` has none against `u`: `A` repeats the excursion from round
`T + 4` (`TwoRadius2Frozen.frozen_cycle`, `B` frozen on `v`), `B` stays on `v`, records `A`'s
excursion node and signals once (`free`, `intoBase` or `intoX`); at the round start `d` after the
signal both settle, and round `d + 1` is `Settled`.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (signal and settle, [Papin2026Deterministic] Def. 4.1 safe nodes), only `A` has a safe node | `settles_cycleA` | PROVED (hub task 568; CONDITIONAL on the `TwoRadius2SafeSet` stubs `safePort_viewOf_iff`, `walkFrom_viewOf`, `majority_eq` of hub task 552) |
| one signalling round of `B` without a safe node on its base, and its settling | `bstep`, `settleB` (in `TwoRadius2DepartCycle`) | PROVED |

Proof: `A`'s observation and excursion are handled as in `TwoRadius2DepartBoth` (the shared helpers
are in `TwoRadius2DepartCycle`); `B`'s majority is `A`'s base,
`endObs` finds no safe port (`safePort_viewOf_iff`, `hSB`), and while `B` is on `v` the invariant
`BI` holds round after round (`bstep`): the recorded excursion node is `A`'s safe node `x`, a chosen
signal is `free` (a neighbour other than `u`, `x`), `intoBase` (`u`) or `intoX` (`x`), and `B`
moves only when the timing condition of its signal holds. At the round start `d` after `B`'s move
the agents are on distinct nodes, both have been away and seen the other away, and both settle
(`cyc_settle`, `settleB`): round `d + 1` is `Settled`. If `B` never moves, it stays on `v` and `A`
moves between `u` and `x ≠ v`.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycleA

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycle

/-- **The handshake settles safely, only `A` has a safe node**: at every round `t ≥ T` the agents are on distinct
nodes, or some round `s ∈ (T, t]` is `Settled` (both act, both in mode 4 with counter 1 and not
away, `A` on `u = pos A T`, `B` on `v = pos B T`). -/
theorem settles_cycleA (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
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
    (hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∀ x, ¬ SafeNode w.g (st w T B).pos (st w T A).pos x)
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
  obtain ⟨a1, a2, a3, -, a5, -, -⟩ := hA
  obtain ⟨b1, b2, b3, -, b5, b6, b7⟩ := hB
  have hTB : T ≤ TB := by omega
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
  -- `A` ends its observation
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
  obtain ⟨oa1, oa2, oa3, oa4, -, -, -⟩ := obsA 4 le_rfl
  obtain ⟨pA, hpdA, hsA, wvxA, hxlA, hxeA, mA, htrA, m3, m0, mmv, msx, mwv, mwvx, mfs, maw, mfo⟩ :=
    end_obs w hp (T + 4) A (memAt w (T + 4) A) oa2 oa3 oa4 u v (hposA4 4 le_rfl) wvA hmajA hwlA
      hweA hSA
  set xA := w.g.nbr u pA with hxA
  have C5 : CycInv w (T + 4 + 1) A (0 + 1) u xA pA wvA wvxA (false || !decide ((st w (T + 4) B).pos = v)) :=
    cyc_core w hp (T + 4) A mA oa1 htrA 0 u xA pA hpdA rfl wvA wvxA false m3 m0 mmv msx mwv mwvx
      (by rw [mfs]; decide) (by rw [maw]; decide) (mfo hseenA) (by simp [hposA4 4 le_rfl])
      (by intro h; simp at h) _
      (by rw [if_neg (by decide), occ_eq w hk (T + 4) A B hBA wvA v hwlA
        (by rw [hposA4 4 le_rfl]; exact hweA)]) (by simp)
  rw [hB4 (T + 4) (by omega) (by omega)] at C5
  simp only [decide_true, Bool.not_true, Bool.or_false] at C5
  -- `A`'s excursion while `B` is on its base
  have Ainv : ∀ n, (∀ r, T ≤ r → r ≤ T + 4 + n → (st w r B).pos = v) →
      CycInv w (T + 5 + n) A (n + 1) u xA pA wvA wvxA false := by
    intro n
    induction n with
    | zero => intro _; exact C5
    | succ n ih =>
      intro hBn
      exact frozen_step w hk hp (T + 5 + n) A B hBA (n + 1) u xA v pA hpdA rfl wvA wvxA hwlA
        hweA hxlA hxeA (ih (fun r h1 h2 => hBn r h1 (by omega))) (hBn _ (by omega) (by omega))
  have hxAu : xA ≠ u := hp.2.1 u pA hpdA
  have posA : ∀ r, T ≤ r → (∀ r', T ≤ r' → r' < r → (st w r' B).pos = v) →
      (st w r A).pos = if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u := by
    intro r h1 hBr
    by_cases h4 : r ≤ T + 4
    · rw [if_neg (by omega)]
      have := hposA4 (r - T) (by omega)
      rwa [show T + (r - T) = r by omega] at this
    · have hI := (Ainv (r - T - 5) (fun r' h1 h2 => hBr r' h1 (by omega))).2.2.2.2.2.2.2.2.2.2.1
      rw [show T + 5 + (r - T - 5) = r by omega] at hI
      rw [hI]
      have e : 3 ≤ (r - T - 5 + 1) % 5 ↔ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) := by
        constructor <;> intro h <;> omega
      simp only [e]
  -- `B` ends its observation: the majority is `A`'s base
  have goodB : ∀ r, T ≤ r → r ≤ TB + 3 → ¬ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) →
      otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2 hn
    rw [← hoB]
    apply otherAt_congr
    intro i
    by_cases hi : i = A
    · rw [hi, posA r h1 (fun r' h1' h2' => hB4 r' h1' (by omega)), if_neg hn]
    · rw [other_eq w hk hBA hi, hB4 r h1 (by omega)]
  have hseenB : (memAt w (TB + 4) B).seen = [otherAt (viewOf w r0 B), otherAt (viewOf w TB B),
      otherAt (viewOf w (TB + 1) B), otherAt (viewOf w (TB + 2) B),
      otherAt (viewOf w (TB + 3) B)] := by
    rw [(obsB 4 le_rfl).2.2.2.2.1, b3]; simp [List.range_succ]
  have hgood : ∀ r, T ≤ r → r ≤ TB + 3 →
      (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) ∨ otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2
    by_cases h : T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5
    · exact Or.inl h
    · exact Or.inr (goodB r h1 h2 h)
  have hmajB : majority (memAt w (TB + 4) B).seen = some wvB := by
    apply majority_eq _ _ (by rw [hseenB]; simp)
    rw [hseenB]
    apply count5 _ _ _ _ _ _ _ _ _ _ _ (hgood r0 (by omega) (by omega)) (hgood TB hTB (by omega))
      (hgood (TB + 1) (by omega) (by omega)) (hgood (TB + 2) (by omega) (by omega))
      (hgood (TB + 3) (by omega) (by omega))
    split_ifs <;> omega
  -- `B` ends its observation: no safe port
  obtain ⟨ob1, ob2, ob3, ob4, -, ob6, -⟩ := obsB 4 le_rfl
  obtain ⟨ox1, ok1, ol1⟩ := obs_extra w TB B hactB b1 b2 b5 4 le_rfl
  have hposB4 : (st w (TB + 4) B).pos = v := hB4 (TB + 4) (by omega) le_rfl
  have hsxB : (List.range (viewOf w (TB + 4) B).deg).find? (safePort (viewOf w (TB + 4) B) wvB)
      = none := by
    rw [List.find?_eq_none]
    intro q hq hsq
    have hqd : q < w.g.deg (st w (TB + 4) B).pos := List.mem_range.1 hq
    have := (safePort_viewOf_iff w hp (TB + 4) B wvB u hwlB (by rw [hposB4]; exact hweB) q
      hqd).1 hsq
    rw [hposB4] at this
    exact hSB _ this
  have htr0 : tr w.bound (memAt w (TB + 4) B) (viewOf w (TB + 4) B) =
      signalStep w.bound (bEnd (memAt w (TB + 4) B) wvB) (viewOf w (TB + 4) B) := by
    rw [tr_end w.bound _ _ ob2 ob3 ob4]
    simp only [endObs, hmajB, Option.getD_some, hsxB]
    rfl
  have hBI0 : BI w T (TB + 4) B (bEnd (memAt w (TB + 4) B) wvB) wvB u v xA := by
    refine ⟨rfl, ob4, rfl, rfl, rfl, rfl, ol1 (by omega), ?_, ?_, ?_, ?_⟩
    · intro ws h; simp only [bEnd, ox1, b6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ox1, b6] at h; exact absurd h (by simp)
    · intro h; simp only [bEnd, ok1, b7] at h; exact absurd rfl h
    · simp only [bEnd, ok1, b7]; trivial
  -- `B` waits on `v` and signals once
  have hu7 : ∀ r, T ≤ r → (st w r A).pos =
      (if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u) →
      ((st w r A).pos = u ∨ ((st w r A).pos = xA ∧ T + 7 ≤ r)) := by
    intro r _ h
    rw [h]; split_ifs with hc
    · right; exact ⟨rfl, by omega⟩
    · left; rfl
  have claim : ∀ n, (∀ j, j ≤ n → PreB w T (TB + 4 + j) B wvB u v xA) ∨
      ∃ j, j < n ∧ (∀ i, i ≤ j → PreB w T (TB + 4 + i) B wvB u v xA) ∧
        BMoved w T (TB + 4 + j) A B u v xA := by
    intro n
    induction n with
    | zero =>
      left; intro j hj
      rw [show j = 0 by omega]
      exact ⟨ob1, hposB4, _, htr0, hBI0⟩
    | succ n ih =>
      rcases ih with hall | ⟨j, hj, hpre, hmv⟩
      · have hBv : ∀ r', T ≤ r' → r' ≤ TB + 4 + n → (st w r' B).pos = v := by
          intro r' h1 h2
          by_cases h : r' ≤ TB + 4
          · exact hB4 r' h1 h
          · have := (hall (r' - (TB + 4)) (by omega)).2.1
            rwa [show TB + 4 + (r' - (TB + 4)) = r' by omega] at this
        obtain ⟨hact, hBr, m, htr, hI⟩ := hall n le_rfl
        have hpA := posA (TB + 4 + n) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
        have hou : (st w (TB + 4 + n) A).pos = u →
            otherAt (viewOf w (TB + 4 + n) B) = some wvB := by
          intro hAu
          rw [← hoB]
          apply otherAt_congr
          intro i
          by_cases hi : i = A
          · rw [hi, hAu]
          · rw [other_eq w hk hBA hi, hBv (TB + 4 + n) (by omega) le_rfl]
        rcases bstep w hk T (TB + 4 + n) A B hAB u v xA wvB hwlB hweB hact hBr
            (hBv _ (by omega) (by omega)) (hu7 _ (by omega) hpA) hou m htr hI with
          ⟨a1, a2, a3⟩ | hm
        · left
          intro j hj
          by_cases hjn : j ≤ n
          · exact hall j hjn
          · rw [show TB + 4 + j = TB + 4 + n + 1 by omega]
            exact ⟨a1, a2, _, tr_sig w.bound _ _ a3.1 a3.2.1, a3⟩
        · right
          exact ⟨n, by omega, hall, hm⟩
      · right
        exact ⟨j, by omega, hpre, hmv⟩
  have hxAv : xA ≠ v := hsA.2.1
  -- the conclusion
  by_cases ht : t ≤ TB + 4
  · left
    rw [posA t hTt (fun r' h1 h2 => hB4 r' h1 (by omega)), hB4 t hTt ht]
    split_ifs
    · exact hxAv
    · exact hd
  rcases claim (t - (TB + 4)) with hall | ⟨j, hj, hpre, hmv⟩
  · left
    have hBv : ∀ r', T ≤ r' → r' ≤ t → (st w r' B).pos = v := by
      intro r' h1 h2
      by_cases h : r' ≤ TB + 4
      · exact hB4 r' h1 h
      · have := (hall (r' - (TB + 4)) (by omega)).2.1
        rwa [show TB + 4 + (r' - (TB + 4)) = r' by omega] at this
    rw [posA t hTt (fun r' h1 h2 => hBv r' h1 (by omega)), hBv t hTt le_rfl]
    split_ifs
    · exact hxAv
    · exact hd
  obtain ⟨p, hpd, hactd, hposd, hentd, h3, hmvd, hsxd, hawd, hfod, hT7, hcase⟩ := hmv
  set r := TB + 4 + j with hr
  have hBv : ∀ r', T ≤ r' → r' ≤ r → (st w r' B).pos = v := by
    intro r' h1 h2
    by_cases h : r' ≤ TB + 4
    · exact hB4 r' h1 h
    · have := (hpre (r' - (TB + 4)) (by omega)).2.1
      rwa [show TB + 4 + (r' - (TB + 4)) = r' by omega] at this
  have posAd := posA (r + 1) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have posAr := posA r (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have posAr1 := posA (r - 1) (by omega) (fun r' h1 h2 => hBv r' h1 (by omega))
  have hyv : w.g.nbr v p ≠ v := hp.2.1 v p hpd
  have hdist : (st w (r + 1) A).pos ≠ (st w (r + 1) B).pos := by
    rw [posAd, hposd]
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · split_ifs
      · exact fun h => h2 h.symm
      · exact fun h => h1 h.symm
    · rw [posAr] at h2
      rw [posAr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h3 hxAu
      · rw [if_pos (by omega), h1]; exact hxAu
      · exact absurd h2.symm hxAu
      · exact absurd h2.symm hxAu
    · rw [posAr] at h2
      rw [posAr1] at h3
      split_ifs at h2 h3 with c1 c2
      · exact absurd h2 hxAu
      · exact absurd h2 hxAu
      · rw [if_neg (by omega), h1]; exact fun h => hxAu h.symm
      · exact absurd h3.symm hxAu
  by_cases htd : t = r + 1
  · left; rw [htd]; exact hdist
  right
  have CA := Ainv (r + 1 - T - 5) (fun r' h1 h2 => hBv r' h1 (by omega))
  rw [show T + 5 + (r + 1 - T - 5) = r + 1 by omega] at CA
  obtain ⟨sA1, sA2, sA3, sA4, sA5⟩ := cyc_settle w hk hp (r + 1) A B hBA
    (r + 1 - T - 5 + 1) u xA v pA hpdA rfl wvA wvxA hwlA hweA hxlA hxeA false CA (by omega)
    (Or.inr (by rw [hposd]; exact hyv))
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ :=
    settleB w hp (r + 1) B v p hpd hactd hposd hentd h3 hmvd hsxd hawd hfod
  exact ⟨r + 1 + 1, by omega, by omega, sA1, sB1, sA2, sA3, sA4, sB2, sB3, sB4, sA5, sB5⟩

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2DepartCycleA
