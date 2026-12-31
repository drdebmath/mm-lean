module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GLockstep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: TellN is sound (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

Proof (hub task #3495). Let the minor `i` be in mode `3` at round `t` with `nv = 0`.
* Going back (`minor_back`): the minor entered mode `2` at round `m + 1` after a meeting at
  round `m` (all `k` agents on its node `p`, minor in mode `0`/`1`), saw `2 ≤ count < k` at
  `m + 1`, stays on `p` from `m` on, keeps `lm = m` and `pc = count of the previous round`, and
  saw no drop before `t`.
* The majors are in mode `≤ 1` at `m` (`majors_low`): otherwise take the first round `m0 + 1`
  at which a major is in mode `≥ 2`; by the invariant `minor_majors` (a major's `mlp` is set iff
  the minor is in mode `2`, and the minor is in mode `≤ 2` while the majors are in mode `≤ 1`)
  the minor was in mode `0`/`1` at the meeting `m0`, so it saw `2 ≤ count < k` at `m0 + 1`
  (`count_first`) and stayed in modes `3`/`4` for good, contradicting mode `0`/`1` at `m`.
* With the majors in mode `≤ 1` at `m` and `2 ≤ count(m + 1) < k`, they all did `tellStart` at
  `m` (`count_lock`: majors in lockstep give count `1` or `k`; `all_tell`, `tell_first`), with
  `nv = n` by the hypothesis `ih`.
* TellN (`track3`, `track12`): ranks `≥ 3` stay on `p` until `τ = m + n + 2`; ranks `1`, `2`
  are on `p` or one node away, their `aw` bit records "away", they only move back; so the count
  on `p` does not decrease on `[m + 1, τ]`, some rank `1`/`2` is on `p` from `m + 2`, and in round
  `τ` rank `3` (clockwise) or that agent (counter-clockwise) leaves while nobody arrives: the
  count drops first at `τ + 1`. Hence `t = τ + 1` and `t - lm - 3 = n`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithm 6 (majors signal `n` by multiplicity; own variant) | `tell_sound` | PROVED (for the protocol `KnowsKT5GProtocol`, our own variant of Algorithms 4-6) |
| helper: the minor's history before a read-out | `minor_back` | PROVED |
| helper: minor/major invariant while the majors are uninformed or informed | `minor_majors`, `majors_low` | PROVED |
| helper: count `1` or `k` while the majors are in lockstep; the TellN pulse | `count_lock`, `tell_first`, `count_first` | PROVED |
| helper: TellN positions of ranks `≥ 3` and `1`, `2` | `track3`, `track12` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTell

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- One minor step (`wStep`, the rank `0` agent) preserves a learned ring size. If the current record `s` is in a mode `0` to `4` and already knows a nonzero `nv`, then the next record also has `nv ≠ 0`: the sweep branches and the receiving branch only replace `nv` when it is still `0`, and mode `4` is absorbing. -/
theorem wStep_nv (k : ℕ) (s : PSt) (v : View) (hmo : s.mode ≤ 4) (h : s.nv ≠ 0) :
    (wStep k s v).1.nv ≠ 0 := by
  obtain hm | hm | hm | hm | hm :
      s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ s.mode = 3 ∨ s.mode = 4 := by omega
  all_goals (simp only [wStep, hm]; (try dsimp only [tokStart, tokMove]); (try split_ifs) <;> simp_all)

/-- The minor's sweep modes `0` and `1`, while `nv = 0` (not yet learned). If the view sees all `k` agents (`v.agents = k`, a meeting), the minor enters mode `2` (listening after a meeting) and stays. If the count is not `k`, it remains in a sweep mode (`≤ 1`): a blocked move in mode `0` switches to mode `1`, while an unblocked sweep move keeps the current mode. -/
theorem wStep_01 (k : ℕ) (s : PSt) (v : View) (hn : s.nv = 0) (hm : s.mode = 0 ∨ s.mode = 1) :
    (v.agents = k → (wStep k s v).1.mode = 2 ∧ (wStep k s v).2 = .stay) ∧
    (v.agents ≠ k → (wStep k s v).1.mode ≤ 1) := by
  rcases hm with hm | hm <;> refine ⟨fun ha => ?_, fun ha => ?_⟩ <;>
    simp [wStep, hm, hn, ha, tokStart, tokMove] <;> split_ifs <;> simp

/-- The minor in mode `2` (listening after a meeting), with `nv = 0`. If the current count is intermediate, `2 ≤ v.agents < k`, it enters mode `3` (receiving), records `lm = s.t - 1` (the meeting round) and `pc = v.agents` (the current count), and stays. Otherwise it returns to mode `0` to restart the counter-clockwise sweep. -/
theorem wStep_2 (k : ℕ) (s : PSt) (v : View) (hn : s.nv = 0) (hm : s.mode = 2) :
    ((2 ≤ v.agents ∧ v.agents < k) → (wStep k s v).1.mode = 3 ∧ (wStep k s v).1.lm = s.t - 1 ∧
      (wStep k s v).1.pc = v.agents ∧ (wStep k s v).2 = .stay) ∧
    (¬ (2 ≤ v.agents ∧ v.agents < k) → (wStep k s v).1.mode = 0) := by
  by_cases h : 2 ≤ v.agents ∧ v.agents < k
  · refine ⟨fun _ => ?_, fun h' => absurd h h'⟩
    simp [wStep, hm, hn, h]
  · refine ⟨fun h' => absurd h' h, fun _ => ?_⟩
    simp [wStep, hm, hn, h, tokStart]

/-- The minor in mode `3` (receiving). It always stays. If the current count `v.agents` has dropped below the previously recorded count `s.pc`, it enters mode `4` (done; `wStep` itself sets `nv` from `s.t - s.lm - 3` when `nv` is still `0`). Otherwise it remains in mode `3`, updates `pc` to the current count, and keeps `lm` unchanged. -/
theorem wStep_3 (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 3) :
    (wStep k s v).2 = .stay ∧ (v.agents < s.pc → (wStep k s v).1.mode = 4) ∧
    (¬ v.agents < s.pc → (wStep k s v).1.mode = 3 ∧ (wStep k s v).1.pc = v.agents ∧
      (wStep k s v).1.lm = s.lm) := by
  by_cases h : v.agents < s.pc
  · simp [wStep, hm, h]
  · simp [wStep, hm, h]

/-- Mode `4` (done) is absorbing for the minor: a `wStep` from mode `4` keeps mode `4` and stays on the node, whatever the view. -/
theorem wStep_4 (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 4) :
    (wStep k s v).1.mode = 4 ∧ (wStep k s v).2 = .stay := by
  simp [wStep, hm]

set_option maxHeartbeats 4000000 in
/-- A major in modes `0` or `1` that enters TellN, i.e. whose next mode is at least `2` (hypothesis `h2`). Then the next record is exactly a `tellStart` record: mode `2`, `lm = s.t` (the meeting round), `aw = false`, and `nv ≠ 0` (for mode `1` this uses `h1`; for mode `0` the step itself must have learned `nv`). The view is a fresh meeting (`v.agents = k`) with no meeting in the previous round (`s.mlp = false`), and the move is clockwise for rank `1`, counter-clockwise for rank `2`, and staying for other ranks. -/
theorem mStep_tell (k : ℕ) (s : PSt) (v : View) (hm : s.mode ≤ 1) (h1 : s.mode = 1 → s.nv ≠ 0)
    (h2 : 2 ≤ (mStep k s v).1.mode) :
    (mStep k s v).1.mode = 2 ∧ (mStep k s v).1.lm = s.t ∧ (mStep k s v).1.aw = false ∧
      (mStep k s v).1.nv ≠ 0 ∧ v.agents = k ∧ s.mlp = false ∧
      (mStep k s v).2 = (if s.rk = 1 then .cw else if s.rk = 2 then .ccw else .stay) := by
  obtain hm | hm : s.mode = 0 ∨ s.mode = 1 := by omega
  · unfold mStep at h2 ⊢
    simp (config := {zeta := false}) only [hm] at h2 ⊢
    dsimp only [tokStart, tokMove, tellStart] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp_all
  · have h1 := h1 hm
    unfold mStep at h2 ⊢
    simp (config := {zeta := false}) only [hm] at h2 ⊢
    dsimp only [tellStart] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp_all

set_option maxHeartbeats 4000000 in
/-- The `mlp` flag update for a major in modes `0` or `1`: the next `mlp` is `decide (v.agents = k) && !s.mlp`, i.e. it records that this round was a meeting (`v.agents = k`) and the previous round was not, so `mlp` alternates while all `k` agents stay together. -/
theorem mStep_mlp (k : ℕ) (s : PSt) (v : View) (hm : s.mode ≤ 1) :
    (mStep k s v).1.mlp = (decide (v.agents = k) && !s.mlp) := by
  obtain hm | hm : s.mode = 0 ∨ s.mode = 1 := by omega
  · unfold mStep
    simp (config := {zeta := false}) only [hm]
    dsimp only [tokStart, tokMove, tellStart]
    split_ifs <;> rfl
  · unfold mStep
    simp (config := {zeta := false}) only [hm]
    dsimp only [tellStart]
    split_ifs <;> rfl

set_option maxHeartbeats 4000000 in
/-- A major step preserves a learned ring size once the next mode is at least `1`. If every mode `≥ 1` record has `nv ≠ 0` (hypothesis `h`) and `(mStep k s v).1.mode ≥ 1` (`h2`), then the next record also has `nv ≠ 0`: a mode `0` step reaching mode `≥ 1` has just learned `nv`, and higher modes (including `tellStep`) keep an existing nonzero `nv`. -/
theorem mStep_nv (k : ℕ) (s : PSt) (v : View) (h : 1 ≤ s.mode → s.nv ≠ 0)
    (h2 : 1 ≤ (mStep k s v).1.mode) : (mStep k s v).1.nv ≠ 0 := by
  obtain hm | hm | hm | hm : s.mode = 0 ∨ s.mode = 1 ∨ s.mode = 2 ∨ 3 ≤ s.mode := by omega
  · unfold mStep at h2 ⊢
    simp (config := {zeta := false}) only [hm] at h2 ⊢
    dsimp only [tokStart, tokMove, tellStart] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp_all
  · have h := h (by omega)
    unfold mStep at h2 ⊢
    simp (config := {zeta := false}) only [hm] at h2 ⊢
    dsimp only [tellStart] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp_all
  · have h := h (by omega)
    unfold mStep at h2 ⊢
    simp (config := {zeta := false}) only [hm] at h2 ⊢
    dsimp only [tellStep] at h2 ⊢
    split_ifs at h2 ⊢ <;> simp_all
  · have h := h (by omega)
    unfold mStep
    split
    · omega
    · omega
    · omega
    · exact h

/-- A major in mode `2` is in the TellN phase: `mStep` delegates to `tellStep` verbatim, with no extra `mStep` bookkeeping for `mlp`, `lm` or `nv`. -/
theorem mStep_two (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 2) : mStep k s v = tellStep s v := by
  unfold mStep
  simp (config := {zeta := false}) only [hm]

/-- `tellStep` always preserves `lm` and `nv`. Before the TellN deadline `τ = s.lm + s.nv + 2` (hypothesis `s.t < τ`), it also leaves the mode unchanged; at or after `τ` the mode is set to `3` (done) by `tellStep`. -/
theorem ts_fst (s : PSt) (v : View) : (tellStep s v).1.lm = s.lm ∧ (tellStep s v).1.nv = s.nv ∧
    (s.t < s.lm + s.nv + 2 → (tellStep s v).1.mode = s.mode) := by
  unfold tellStep
  dsimp only
  split_ifs <;> refine ⟨rfl, rfl, fun h => ?_⟩ <;> first | rfl | omega

/-- The `aw` (away) update for ranks `1` and `2` during TellN. In the first round after the TellN start (`s.t = s.lm + 1`), `aw` becomes `!v.blocked`: the agent is away exactly when its initial departure was not blocked. In later rounds `aw` becomes `s.aw && v.blocked`: it stays away only if it was already away and is blocked on the way back. The hypothesis restricts to the rank `1`/`2` branch of `tellStep` that computes `aw`. -/
theorem ts_aw (s : PSt) (v : View) (h : s.rk = 1 ∨ s.rk = 2) :
    (tellStep s v).1.aw = if s.t = s.lm + 1 then !v.blocked else (s.aw && v.blocked) := by
  unfold tellStep
  dsimp only
  rw [if_pos h]
  split_ifs <;> rfl

/-- The move of a rank `1` or `2` major before the TellN deadline `τ = s.lm + s.nv + 2`. It is determined by the new `aw` flag: if `aw` is true, rank `1` moves counter-clockwise and rank `2` moves clockwise (back toward the meeting node); if `aw` is false, the agent stays. -/
theorem ts_mv12_lt (s : PSt) (v : View) (h : s.rk = 1 ∨ s.rk = 2)
    (ht : s.t < s.lm + s.nv + 2) :
    (tellStep s v).2 = if (tellStep s v).1.aw = true then (if s.rk = 1 then .ccw else .cw)
      else .stay := by
  rw [ts_aw s v h]
  unfold tellStep
  dsimp only
  rw [if_pos h, if_pos ht]

/-- The move of a rank 1 or 2 major at the TellN deadline tau = s.lm + s.nv + 2 (hypothesis ht). It depends only on the new aw flag computed by tellStep: if aw is true the agent stays, and if aw is false it moves counter-clockwise, regardless of whether its rank is 1 or 2. -/
theorem ts_mv12_eq (s : PSt) (v : View) (h : s.rk = 1 ∨ s.rk = 2)
    (ht : s.t = s.lm + s.nv + 2) :
    (tellStep s v).2 = if (tellStep s v).1.aw = true then .stay else .ccw := by
  rw [ts_aw s v h]
  unfold tellStep
  dsimp only
  rw [if_pos h, if_neg (by omega)]
  generalize (if s.t = s.lm + 1 then !v.blocked else (s.aw && v.blocked)) = a
  cases a <;> simp [ht]

/-- Before the TellN deadline tau = s.lm + s.nv + 2 (hypothesis ht), a major of rank at least 3 (hypothesis h) stays: before the deadline tellStep only moves ranks 1 and 2 (rank 3 moves only at the deadline itself). -/
theorem ts_mv3_lt (s : PSt) (v : View) (h : 3 ≤ s.rk) (ht : s.t < s.lm + s.nv + 2) :
    (tellStep s v).2 = .stay := by
  unfold tellStep
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos ht]

/-- At the TellN deadline tau = s.lm + s.nv + 2 (hypothesis ht), a major of rank exactly 3 (hypothesis h) moves clockwise. This is the deadline step for rank 3; ranks >= 4 take the other branch of tellStep and stay. -/
theorem ts_mv3_eq (s : PSt) (v : View) (h : s.rk = 3) (ht : s.t = s.lm + s.nv + 2) :
    (tellStep s v).2 = .cw := by
  unfold tellStep
  dsimp only
  rw [if_neg (by omega), if_pos ⟨h, ht⟩]

/-- On a ring of size n >= 2 (hypothesis hn), the step 1 is nontrivial in ZMod n: 1 != 0, and stepping clockwise or counter-clockwise from any node p changes it, in both directions (p + 1 != p, p - 1 != p, and symmetrically p != p - 1, p != p + 1). -/
theorem zne {n : ℕ} (hn : 2 ≤ n) (p : ZMod n) :
    (1 : ZMod n) ≠ 0 ∧ p + 1 ≠ p ∧ p - 1 ≠ p ∧ p ≠ p - 1 ∧ p ≠ p + 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  refine ⟨one_ne_zero, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simpa using h
  · simpa using h
  · have := h.symm; simpa using this
  · have := h.symm; simpa using this

/-- A clockwise step from p under the excluded node eo: if the excluded node is p itself (eo = some p) the step is blocked and the agent stays at p; otherwise it moves to p + 1. Exactly one of the two cases holds. -/
theorem out1 {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    (moveResult .undirected eo p .cw = p ∧ eo = some p) ∨
      (moveResult .undirected eo p .cw = p + 1 ∧ eo ≠ some p) := by
  by_cases h : eo = some p <;> simp [moveResult, h]

/-- A counter-clockwise step from p under the excluded node eo: if the excluded node is the target p - 1 (eo = some (p - 1)) the step is blocked and the agent stays at p; otherwise it moves to p - 1. Exactly one of the two cases holds. -/
theorem out2 {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    (moveResult .undirected eo p .ccw = p ∧ eo = some (p - 1)) ∨
      (moveResult .undirected eo p .ccw = p - 1 ∧ eo ≠ some (p - 1)) := by
  by_cases h : eo = some (p - 1) <;> simp [moveResult, h]

/-- The return step from p + 1 counter-clockwise under the excluded node eo: if the excluded node is p (eo = some p) the step is blocked and the agent stays at p + 1; otherwise it moves back to p. Exactly one of the two cases holds. -/
theorem back1 {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    (moveResult .undirected eo (p + 1) .ccw = p + 1 ∧ eo = some p) ∨
      (moveResult .undirected eo (p + 1) .ccw = p ∧ eo ≠ some p) := by
  by_cases h : eo = some p <;> simp [moveResult, h]

/-- The return step from p - 1 clockwise under the excluded node eo: if the excluded node is the agent's own node p - 1 (eo = some (p - 1)) the step is blocked and the agent stays at p - 1; otherwise it moves back to p. Exactly one of the two cases holds. -/
theorem back2 {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    (moveResult .undirected eo (p - 1) .cw = p - 1 ∧ eo = some (p - 1)) ∨
      (moveResult .undirected eo (p - 1) .cw = p ∧ eo ≠ some (p - 1)) := by
  by_cases h : eo = some (p - 1) <;> simp [moveResult, h]

/-- The .stay move leaves the position unchanged: moveResult on an undirected ring returns p whatever the excluded node eo is. -/
theorem mr_stay {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    moveResult .undirected eo p .stay = p := rfl

/-- The .cw move from p under the excluded node eo: it stays at p if the excluded node is p itself (eo = some p), and moves to p + 1 otherwise. -/
theorem mr_cw {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    moveResult .undirected eo p .cw = if eo = some p then p else p + 1 := rfl

/-- The .ccw move from p under the excluded node eo: it stays at p if the excluded node is the target p - 1 (eo = some (p - 1)), and moves to p - 1 otherwise. -/
theorem mr_ccw {n : ℕ} (eo : Option (ZMod n)) (p : ZMod n) :
    moveResult .undirected eo p .ccw = if eo = some (p - 1) then p else p - 1 := by
  simp [moveResult]

/-- The record of agent `j` at round `t`. -/
def St {n k : ℕ} (c : ℕ → Conf n k ℕ) (t : ℕ) (j : Fin k) : PSt := PSt.dec ((c t).st j)

/-- The number of agents on node `p`. -/
def cnt {n k : ℕ} (C : Conf n k ℕ) (p : ZMod n) : ℕ :=
  (Finset.univ.filter fun j => C.pos j = p).card

/-- The agents field of agent i's view viewOf home C i is exactly the number of agents on i's own node: cnt C (C.pos i), the cardinality of the agents whose position equals C.pos i. This holds definitionally. -/
theorem agents_eq {n k : ℕ} (home : Fin k → ZMod n) (C : Conf n k ℕ) (i : Fin k) :
    (viewOf home C i).agents = cnt C (C.pos i) := rfl

/-- If agent `i` sees all `k` agents (`h`), then every agent `j` is on the node of `i`: the count in `agents_eq`/`cnt` is the full filter, so its cardinality forces the filter to be all agents. -/
theorem all_at {n k : ℕ} (home : Fin k → ZMod n) (C : Conf n k ℕ) (i : Fin k)
    (h : (viewOf home C i).agents = k) : ∀ j, C.pos j = C.pos i := by
  rw [agents_eq, cnt] at h
  have h' : (Finset.univ.filter fun j => C.pos j = C.pos i).card =
      (Finset.univ : Finset (Fin k)).card := by
    rw [h, Finset.card_univ, Fintype.card_fin]
  intro j
  exact Finset.card_filter_eq_iff.1 h' j (Finset.mem_univ _)

/-- Seeing all `k` agents does not depend on the observer: `j` sees `k` agents exactly when `i` does, since in either case all agents share one node by `all_at`. -/
theorem agents_k_iff {n k : ℕ} (home : Fin k → ZMod n) (C : Conf n k ℕ) (i j : Fin k) :
    (viewOf home C j).agents = k ↔ (viewOf home C i).agents = k := by
  constructor
  · intro h
    have hp := all_at home C j h i
    rw [agents_eq] at h ⊢
    rw [hp]; exact h
  · intro h
    have hp := all_at home C i h j
    rw [agents_eq] at h ⊢
    rw [hp]; exact h

/-- Under `hs : StartOk`, the rank function `rk` is injective and takes values below `k`; hence every rank `r < k` is realised by some agent `j`. -/
theorem rank_exists {n k : ℕ} {home : Fin k → ZMod n} {rk : Fin k → ℕ}
    (hs : StartOk n k home rk) (r : ℕ) (hr : r < k) : ∃ j, rk j = r := by
  have hsub : Finset.univ.image rk ⊆ Finset.range k := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    obtain ⟨j, rfl⟩ := ha
    exact Finset.mem_range.2 (hs.2.2.2.2.2 j)
  have hcard : (Finset.range k).card ≤ (Finset.univ.image rk).card := by
    rw [Finset.card_image_of_injective _ hs.2.2.2.2.1, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have : r ∈ Finset.univ.image rk := by rw [heq]; exact Finset.mem_range.2 hr
  simpa using this

/-- Under `hs : StartOk`, ranks are injective: `rk i = rk j` implies `i = j`. -/
theorem rk_inj {n k : ℕ} {home : Fin k → ZMod n} {rk : Fin k → ℕ}
    (hs : StartOk n k home rk) {i j : Fin k} (h : rk i = rk j) : i = j := hs.2.2.2.2.1 h

/-- The state of agent `i` at round `0` is the initial record given in the statement, determined by `rk i`: its `rk` field is `rk i`, its `mode` field is `1` if `rk i = 0` and `0` otherwise, and every other field is `0` or `false` (so `nv = 0`). -/
theorem init0 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hc : IsRun n k home x rk mm bl e c) (i : Fin k) : St c 0 i =
      ⟨rk i, 0, if rk i = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0, false, 0⟩ :=
  KnowsKT5GLockstep.init_rec hc i

/-- One lockstep step of agent `i` in a run `hc` satisfying `hs : StartOk`: the next state is the `pStepS` successor, the next position is the `moveResult` of that step's move with the edge `e t` missing, and the next `blocked` flag records a non-`stay` move that leaves the position unchanged. -/
theorem stepS {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    St c (t + 1) i = (pStepS k (St c t i) (viewOf home (c t) i)).1 ∧
    (c (t + 1)).pos i =
      moveResult .undirected (e t) ((c t).pos i) (pStepS k (St c t i) (viewOf home (c t) i)).2 ∧
    (c (t + 1)).blocked i = decide ((pStepS k (St c t i) (viewOf home (c t) i)).2 ≠ .stay ∧
      moveResult .undirected (e t) ((c t).pos i) (pStepS k (St c t i) (viewOf home (c t) i)).2 =
        (c t).pos i) := by
  obtain ⟨s, h1, -⟩ := run_inv hs hc t i
  have h2 : St c t i = s := by unfold St; rw [h1, dec_enc]
  rw [h2]
  exact KnowsKT5GLockstep.step_eqs hc t i s h1

/-- The state invariant `Inv k t` holds for agent `i` at round `t` in any run `hc` satisfying `hs : StartOk`. -/
theorem invS {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) : Inv k t (St c t i) := by
  obtain ⟨s, h1, h3⟩ := run_inv hs hc t i
  have h2 : St c t i = s := by unfold St; rw [h1, dec_enc]
  rw [h2]; exact h3

/-- Ranks never change during a run: for every round `t` and agent `j`, `(St c t j).rk = rk j`, by induction from `init0` and the rank preservation in `stepS`. -/
theorem rk_const {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) : ∀ t j, (St c t j).rk = rk j
  | 0, j => by rw [init0 hc j]
  | t + 1, j => by
    rw [(stepS hs hc t j).1, KnowsKT5GLockstep.pStepS_rk, rk_const hs hc t j]

/-- For a major `j` (`hj : rk j ≠ 0`), `pStepS` agrees with `mStep`, so the next state, position and `blocked` flag are given by `mStep` exactly as in `stepS`. -/
theorem stepM {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (j : Fin k) (hj : rk j ≠ 0) :
    St c (t + 1) j = (mStep k (St c t j) (viewOf home (c t) j)).1 ∧
    (c (t + 1)).pos j =
      moveResult .undirected (e t) ((c t).pos j) (mStep k (St c t j) (viewOf home (c t) j)).2 ∧
    (c (t + 1)).blocked j = decide ((mStep k (St c t j) (viewOf home (c t) j)).2 ≠ .stay ∧
      moveResult .undirected (e t) ((c t).pos j) (mStep k (St c t j) (viewOf home (c t) j)).2 =
        (c t).pos j) := by
  have h : pStepS k (St c t j) (viewOf home (c t) j) =
      mStep k (St c t j) (viewOf home (c t) j) := by
    have : (St c t j).rk ≠ 0 := by rw [rk_const hs hc]; exact hj
    simp only [pStepS, this, ↓reduceIte]
  rw [← h]; exact stepS hs hc t j

/-- For the minor `j` (`hj : rk j = 0`), `pStepS` agrees with `wStep`, so the next state and position are given by `wStep`; the conclusion states no `blocked` clause. -/
theorem stepW {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (j : Fin k) (hj : rk j = 0) :
    St c (t + 1) j = (wStep k (St c t j) (viewOf home (c t) j)).1 ∧
    (c (t + 1)).pos j =
      moveResult .undirected (e t) ((c t).pos j) (wStep k (St c t j) (viewOf home (c t) j)).2 := by
  have h : pStepS k (St c t j) (viewOf home (c t) j) =
      wStep k (St c t j) (viewOf home (c t) j) := by
    have : (St c t j).rk = 0 := by rw [rk_const hs hc]; exact hj
    simp only [pStepS, this, ↓reduceIte]
  rw [← h]; exact ⟨(stepS hs hc t j).1, (stepS hs hc t j).2.1⟩

/-- The mode of a major `j` (`hj : rk j ≠ 0`) never falls below `2` once it has reached `2`: if `(St c t j).mode ≥ 2` then `(St c (t + 1) j).mode ≥ 2`. -/
theorem maj_mode_mono {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (j : Fin k) (hj : rk j ≠ 0) (t : ℕ) (h : 2 ≤ (St c t j).mode) :
    2 ≤ (St c (t + 1) j).mode := by
  rw [(stepM hs hc t j hj).1]; exact KnowsKT5GLockstep.mStep_mode k _ _ h

/-- The backward form of `maj_mode_mono` for a major: if the next round's mode is at most `1`, then the current round's mode was already at most `1`. -/
theorem maj_low_back {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (j : Fin k) (hj : rk j ≠ 0) (t : ℕ) (h : (St c (t + 1) j).mode ≤ 1) :
    (St c t j).mode ≤ 1 := by
  by_contra h'
  have := maj_mode_mono hs hc j hj t (by omega)
  omega

theorem majors_nv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (j : Fin k) (hj : rk j ≠ 0) :
    ∀ t, 1 ≤ (St c t j).mode → (St c t j).nv ≠ 0
  | 0, h => by rw [init0 hc j] at h; simp [hj] at h
  | t + 1, h => by
    rw [(stepM hs hc t j hj).1] at h ⊢
    exact mStep_nv k _ _ (majors_nv hs hc j hj t) h

theorem minor_nv_back {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) (t : ℕ) (h : (St c t i).nv = 0) :
    ∀ r ≤ t, (St c r i).nv = 0 := by
  induction t with
  | zero => intro r hr; obtain rfl : r = 0 := by omega
            exact h
  | succ t ih =>
    intro r hr
    have h' : (St c t i).nv = 0 := by
      by_contra hne
      rw [(stepW hs hc t i hi).1] at h
      exact wStep_nv k _ _ (invS hs hc t i).2.2.1 hne h
    rcases Nat.lt_or_ge r (t + 1) with hlt | hge
    · exact ih h' r (by omega)
    · obtain rfl : r = t + 1 := by omega
      exact h

theorem minor_ge3 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) (r : ℕ) (h : 3 ≤ (St c r i).mode) :
    ∀ d, 3 ≤ (St c (r + d) i).mode
  | 0 => h
  | d + 1 => by
    have ih := minor_ge3 hs hc i hi r h d
    have hmo := (invS hs hc (r + d) i).2.2.1
    rw [show r + (d + 1) = r + d + 1 by omega, (stepW hs hc (r + d) i hi).1]
    obtain hm | hm : (St c (r + d) i).mode = 3 ∨ (St c (r + d) i).mode = 4 := by omega
    · have W := wStep_3 k (St c (r + d) i) (viewOf home (c (r + d)) i) hm
      by_cases hd : (viewOf home (c (r + d)) i).agents < (St c (r + d) i).pc
      · rw [W.2.1 hd]; omega
      · rw [(W.2.2 hd).1]
    · rw [(wStep_4 k _ _ hm).1]; omega

theorem minor_into2 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) (r : ℕ) (hn : (St c r i).nv = 0)
    (h : (St c (r + 1) i).mode = 2) :
    ((St c r i).mode = 0 ∨ (St c r i).mode = 1) ∧ (viewOf home (c r) i).agents = k ∧
      (c (r + 1)).pos i = (c r).pos i := by
  have st := stepW hs hc r i hi
  have hmo := (invS hs hc r i).2.2.1
  rw [st.1] at h
  rcases (by omega : ((St c r i).mode = 0 ∨ (St c r i).mode = 1) ∨ (St c r i).mode = 2 ∨
      (St c r i).mode = 3 ∨ (St c r i).mode = 4) with h01 | hm | hm | hm
  · have W := wStep_01 k _ (viewOf home (c r) i) hn h01
    by_cases ha : (viewOf home (c r) i).agents = k
    · refine ⟨h01, ha, ?_⟩
      rw [st.2, (W.1 ha).2, mr_stay]
    · have := W.2 ha; omega
  · have W := wStep_2 k _ (viewOf home (c r) i) hn hm
    by_cases hc2 : 2 ≤ (viewOf home (c r) i).agents ∧ (viewOf home (c r) i).agents < k
    · rw [(W.1 hc2).1] at h; omega
    · rw [W.2 hc2] at h; omega
  · have W := wStep_3 k _ (viewOf home (c r) i) hm
    by_cases hd : (viewOf home (c r) i).agents < (St c r i).pc
    · rw [W.2.1 hd] at h; omega
    · rw [(W.2.2 hd).1] at h; omega
  · rw [(wStep_4 k _ _ hm).1] at h; omega

theorem minor_back {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) : ∀ T, (∀ r ≤ T, (St c r i).nv = 0) →
    (St c T i).mode = 3 →
    ∃ m, m + 2 ≤ T ∧ ((St c m i).mode = 0 ∨ (St c m i).mode = 1) ∧
      (viewOf home (c m) i).agents = k ∧ (St c (m + 1) i).mode = 2 ∧
      2 ≤ (viewOf home (c (m + 1)) i).agents ∧ (viewOf home (c (m + 1)) i).agents < k ∧
      (∀ r, m ≤ r → r ≤ T → (c r).pos i = (c m).pos i) ∧
      (∀ r, m + 2 ≤ r → r ≤ T → (St c r i).mode = 3 ∧ (St c r i).lm = m ∧
        (St c r i).pc = (viewOf home (c (r - 1)) i).agents) ∧
      (∀ r, m + 2 ≤ r → r < T → ¬ (viewOf home (c r) i).agents < (St c r i).pc)
  | 0, _, hm => by rw [init0 hc i] at hm; simp [hi] at hm
  | T + 1, hnv, hm => by
    have st := stepW hs hc T i hi
    have hI := invS hs hc T i
    have hnT : (St c T i).nv = 0 := hnv T (by omega)
    have hmo := hI.2.2.1
    rw [st.1] at hm
    rcases (by omega : ((St c T i).mode = 0 ∨ (St c T i).mode = 1) ∨ (St c T i).mode = 2 ∨
      (St c T i).mode = 3 ∨ (St c T i).mode = 4) with h01 | h2 | h3 | h4
    · have W := wStep_01 k _ (viewOf home (c T) i) hnT h01
      by_cases ha : (viewOf home (c T) i).agents = k
      · rw [(W.1 ha).1] at hm; omega
      · have := W.2 ha; omega
    · have W := wStep_2 k _ (viewOf home (c T) i) hnT h2
      by_cases hc2 : 2 ≤ (viewOf home (c T) i).agents ∧ (viewOf home (c T) i).agents < k
      · obtain ⟨hmo3, hlm, hpc, hmv⟩ := W.1 hc2
        obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := by
          rcases T with _ | T'
          · rw [init0 hc i] at h2; simp [hi] at h2
          · exact ⟨T', rfl⟩
        obtain ⟨h01, hak, hpos⟩ := minor_into2 hs hc i hi T' (hnv T' (by omega)) h2
        refine ⟨T', by omega, h01, hak, h2, hc2.1, hc2.2, ?_, ?_, ?_⟩
        · intro r hr1 hr2
          rcases (by omega : r = T' ∨ r = T' + 1 ∨ r = T' + 1 + 1) with rfl | rfl | rfl
          · rfl
          · exact hpos
          · rw [st.2, hmv, mr_stay, hpos]
        · intro r hr1 hr2
          obtain rfl : r = T' + 1 + 1 := by omega
          rw [st.1]
          refine ⟨hmo3, ?_, ?_⟩
          · rw [hlm, hI.1]; omega
          · rw [hpc]; rfl
        · intro r hr1 hr2; omega
      · rw [W.2 hc2] at hm; omega
    · obtain ⟨m, hm2, h01, hak, hm1, ha1, ha2, hpos, h3r, hnd⟩ :=
        minor_back hs hc i hi T (fun r hr => hnv r (by omega)) h3
      have W := wStep_3 k _ (viewOf home (c T) i) h3
      by_cases hd : (viewOf home (c T) i).agents < (St c T i).pc
      · rw [W.2.1 hd] at hm; omega
      · obtain ⟨hmo3, hpc, hlm⟩ := W.2.2 hd
        refine ⟨m, by omega, h01, hak, hm1, ha1, ha2, ?_, ?_, ?_⟩
        · intro r hr1 hr2
          rcases Nat.lt_or_ge r (T + 1) with hlt | hge
          · exact hpos r hr1 (by omega)
          · obtain rfl : r = T + 1 := by omega
            rw [st.2, W.1, mr_stay]; exact hpos T (by omega) le_rfl
        · intro r hr1 hr2
          rcases Nat.lt_or_ge r (T + 1) with hlt | hge
          · exact h3r r hr1 (by omega)
          · obtain rfl : r = T + 1 := by omega
            rw [st.1]
            refine ⟨hmo3, ?_, ?_⟩
            · rw [hlm]; exact (h3r T (by omega) le_rfl).2.1
            · rw [hpc]; rfl
        · intro r hr1 hr2
          rcases Nat.lt_or_ge r T with hlt | hge
          · exact hnd r hr1 hlt
          · obtain rfl : r = T := by omega
            exact hd
    · rw [(wStep_4 k _ _ h4).1] at hm; omega

theorem count_lock {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) (hi : rk i = 0) (j : Fin k) (hj : rk j ≠ 0)
    (hm : (St c t j).mode ≤ 1) :
    (viewOf home (c t) i).agents = 1 ∨ (viewOf home (c t) i).agents = k := by
  have hmaj : ∀ j', j' ≠ i → (c t).pos j' = (c t).pos j := by
    intro j' hne
    have hj' : rk j' ≠ 0 := fun h => hne (rk_inj hs (h.trans hi.symm))
    exact (KnowsKT5GLockstep.majors_lockstep hs hc t j j'
      (by show (St c t j).rk ≠ 0; rw [rk_const hs hc]; exact hj)
      (by show (St c t j').rk ≠ 0; rw [rk_const hs hc]; exact hj') hm).1.symm
  rw [agents_eq]
  unfold cnt
  by_cases hp : (c t).pos j = (c t).pos i
  · right
    rw [Finset.filter_true_of_mem, Finset.card_univ, Fintype.card_fin]
    intro j' _
    by_cases hj' : j' = i
    · rw [hj']
    · rw [hmaj j' hj', hp]
  · left
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hne
      exact hp ((hmaj j' hne).symm.trans h)
    · rintro rfl; rfl

theorem minor_majors {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) (T : ℕ)
    (hnv : ∀ r ≤ T, (St c r i).nv = 0) :
    ∀ r ≤ T, ∀ j, rk j ≠ 0 → (St c r j).mode ≤ 1 →
      ((St c r j).mlp = true ↔ (St c r i).mode = 2) ∧ (St c r i).mode ≤ 2
  | 0, _, j, hj, _ => by rw [init0 hc j, init0 hc i]; simp [hi]
  | r + 1, hr, j, hj, hm => by
    have hm' := maj_low_back hs hc j hj r hm
    obtain ⟨ih1, ih2⟩ := minor_majors hs hc i hi T hnv r (by omega) j hj hm'
    have stj := stepM hs hc r j hj
    have sti := stepW hs hc r i hi
    have hnr := hnv r (by omega)
    rw [stj.1, mStep_mlp k _ _ hm', sti.1]
    rcases (by omega : (St c r i).mode = 2 ∨ ((St c r i).mode = 0 ∨ (St c r i).mode = 1))
      with h2 | h01
    · have hml := ih1.2 h2
      have hcnt := count_lock hs hc r i hi j hj hm'
      have W := wStep_2 k _ (viewOf home (c r) i) hnr h2
      rw [W.2 (by omega)]
      simp [hml]
    · have hml : (St c r j).mlp = false := by
        cases h : (St c r j).mlp
        · rfl
        · have := ih1.1 h; omega
      have W := wStep_01 k _ (viewOf home (c r) i) hnr h01
      have hiff := agents_k_iff home (c r) i j
      by_cases ha : (viewOf home (c r) i).agents = k
      · rw [(W.1 ha).1]; simp [hml, hiff.2 ha]
      · have := W.2 ha
        have hb : ¬ (viewOf home (c r) j).agents = k := fun h => ha (hiff.1 h)
        simp [hml, hb] <;> omega

theorem all_tell {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (m : ℕ) (j : Fin k) (hj : rk j ≠ 0) (hlo : (St c m j).mode ≤ 1)
    (hhi : 2 ≤ (St c (m + 1) j).mode) (j' : Fin k) (hj' : rk j' ≠ 0) :
    (St c m j').mode ≤ 1 ∧ 2 ≤ (St c (m + 1) j').mode := by
  obtain ⟨hpos, hbl, hrec⟩ := KnowsKT5GLockstep.majors_lockstep hs hc m j j'
    (by show (St c m j).rk ≠ 0; rw [rk_const hs hc]; exact hj)
    (by show (St c m j').rk ≠ 0; rw [rk_const hs hc]; exact hj') hlo
  change { St c m j with rk := 0 } = { St c m j' with rk := 0 } at hrec
  have hmo : (St c m j).mode = (St c m j').mode := by
    have := congrArg PSt.mode hrec
    dsimp only at this
    exact this
  refine ⟨by omega, ?_⟩
  by_contra hlt
  push_neg at hlt
  rw [(stepM hs hc m j' hj').1] at hlt
  have hb : (viewOf home (c m) j').blocked = (viewOf home (c m) j).blocked ∨
      ((St c m j').t = 0 ∧ (St c m j').mode = 0) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · right; subst h0; rw [init0 hc j']; simp [hj']
    · left; exact (hbl h0).symm
  have := KnowsKT5GLockstep.mStep_lock k (St c m j') (St c m j) (viewOf home (c m) j')
    (viewOf home (c m) j) hrec.symm (by omega) (by simp only [viewOf, hpos])
    (by simp only [viewOf, hpos]) hb (by omega)
  have h2 := congrArg PSt.mode this.2
  dsimp only at h2
  rw [(stepM hs hc m j hj).1] at hhi
  omega

theorem tell_first {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (m : ℕ) (j : Fin k) (hj : rk j ≠ 0) (hlo : (St c m j).mode ≤ 1)
    (hhi : 2 ≤ (St c (m + 1) j).mode) (j' : Fin k) (hj' : rk j' ≠ 0) :
    (St c (m + 1) j').mode = 2 ∧ (St c (m + 1) j').lm = m ∧ (St c (m + 1) j').aw = false ∧
      (St c (m + 1) j').nv ≠ 0 ∧ (viewOf home (c m) j').agents = k ∧
      (c (m + 1)).pos j' = moveResult .undirected (e m) ((c m).pos j')
        (if rk j' = 1 then .cw else if rk j' = 2 then .ccw else .stay) ∧
      (c (m + 1)).blocked j' =
        decide ((if rk j' = 1 then Move.cw else if rk j' = 2 then .ccw else .stay) ≠ .stay ∧
          moveResult .undirected (e m) ((c m).pos j')
            (if rk j' = 1 then .cw else if rk j' = 2 then .ccw else .stay) = (c m).pos j') := by
  obtain ⟨hlo', hhi'⟩ := all_tell hs hc m j hj hlo hhi j' hj'
  have st := stepM hs hc m j' hj'
  rw [st.1] at hhi'
  have T := mStep_tell k (St c m j') (viewOf home (c m) j') hlo'
    (fun h => majors_nv hs hc j' hj' m (by omega)) hhi'
  rw [rk_const hs hc, (invS hs hc m j').1] at T
  obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := T
  rw [st.1, st.2.1, st.2.2, h7]
  exact ⟨h1, h2, h3, h4, h5, rfl, rfl⟩

theorem count_first {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (m : ℕ) (j : Fin k) (hj : rk j ≠ 0) (hlo : (St c m j).mode ≤ 1)
    (hhi : 2 ≤ (St c (m + 1) j).mode) (i : Fin k) (hi : rk i = 0)
    (hp1 : (c (m + 1)).pos i = (c m).pos i) :
    2 ≤ (viewOf home (c (m + 1)) i).agents ∧ (viewOf home (c (m + 1)) i).agents < k := by
  have hn : 3 ≤ n := hs.1
  have hk : 4 ≤ k := hs.2.1
  obtain ⟨hone, hz1, hz2, hz3, hz4⟩ := zne (by omega : 2 ≤ n) ((c m).pos i)
  have TF := tell_first hs hc m j hj hlo hhi
  have hagk := (TF j hj).2.2.2.2.1
  have hall : ∀ j', (c m).pos j' = (c m).pos i := fun j' =>
    (all_at home (c m) j hagk j').trans (all_at home (c m) j hagk i).symm
  obtain ⟨j1, hj1⟩ := rank_exists hs 1 (by omega)
  obtain ⟨j2, hj2⟩ := rank_exists hs 2 (by omega)
  rw [agents_eq, hp1]
  unfold cnt
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j' => (c (m + 1)).pos j' = (c m).pos i)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hsub : (Finset.univ.filter fun j' => ¬ (c (m + 1)).pos j' = (c m).pos i) ⊆ {j1, j2} := by
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj'
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hne
    push_neg at hne
    apply hj'
    by_cases h0 : rk j' = 0
    · rw [rk_inj hs (h0.trans hi.symm), hp1]
    · have h3 : rk j' ≠ 1 ∧ rk j' ≠ 2 :=
        ⟨fun h => hne.1 (rk_inj hs (h.trans hj1.symm)),
          fun h => hne.2 (rk_inj hs (h.trans hj2.symm))⟩
      rw [(TF j' h0).2.2.2.2.2.1, if_neg h3.1, if_neg h3.2, mr_stay, hall j']
  have hle2 := (Finset.card_le_card hsub).trans Finset.card_le_two
  have hne : (Finset.univ.filter fun j' => ¬ (c (m + 1)).pos j' = (c m).pos i).Nonempty := by
    have P1 := (TF j1 (by omega)).2.2.2.2.2.1
    have P2 := (TF j2 (by omega)).2.2.2.2.2.1
    rw [hj1, if_pos rfl, hall j1] at P1
    rw [hj2, if_neg (by omega), if_pos rfl, hall j2] at P2
    by_cases he : e m = some ((c m).pos i)
    · refine ⟨j2, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [P2]
      rcases out2 (e m) ((c m).pos i) with ⟨-, he2⟩ | ⟨hv, -⟩
      · rw [he] at he2; exact absurd (Option.some.inj he2) hz3
      · rw [hv]; exact hz2
    · refine ⟨j1, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [P1]
      rcases out1 (e m) ((c m).pos i) with ⟨-, he1⟩ | ⟨hv, -⟩
      · exact absurd he1 he
      · rw [hv]; exact hz1
  have := hne.card_pos
  constructor <;> omega

theorem majors_low {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (i : Fin k) (hi : rk i = 0) (T : ℕ) (hnv : ∀ r ≤ T, (St c r i).nv = 0)
    (m : ℕ) (hmT : m + 1 ≤ T) (h01 : (St c m i).mode = 0 ∨ (St c m i).mode = 1)
    (j : Fin k) (hj : rk j ≠ 0) : (St c m j).mode ≤ 1 := by
  by_contra hcon
  have hex : ∃ r, 2 ≤ (St c r j).mode := ⟨m, by omega⟩
  obtain ⟨r1, hr1, hmin⟩ : ∃ r1, 2 ≤ (St c r1 j).mode ∧ ∀ r < r1, ¬ 2 ≤ (St c r j).mode :=
    ⟨Nat.find hex, Nat.find_spec hex, fun r h => Nat.find_min hex h⟩
  have hr1m : r1 ≤ m := by
    by_contra h
    exact hmin m (by omega) (by omega)
  obtain ⟨m0, rfl⟩ : ∃ m0, r1 = m0 + 1 := by
    rcases r1 with _ | m0
    · rw [init0 hc j] at hr1; simp [hj] at hr1
    · exact ⟨m0, rfl⟩
  have hlo0 : (St c m0 j).mode ≤ 1 := by
    have := hmin m0 (by omega); omega
  obtain ⟨hab1, hab2⟩ := minor_majors hs hc i hi T hnv m0 (by omega) j hj hlo0
  have stj := stepM hs hc m0 j hj
  have hr1' := hr1
  rw [stj.1] at hr1'
  obtain ⟨-, -, -, -, hagk, hmlp, -⟩ :=
    mStep_tell k _ _ hlo0 (fun h => majors_nv hs hc j hj m0 (by omega)) hr1'
  have hmi : (St c m0 i).mode ≠ 2 := fun h =>
    absurd ((hab1.2 h).symm.trans hmlp) (by decide)
  have h01' : (St c m0 i).mode = 0 ∨ (St c m0 i).mode = 1 := by omega
  have haki : (viewOf home (c m0) i).agents = k := (agents_k_iff home (c m0) i j).1 hagk
  have sti := stepW hs hc m0 i hi
  have W := wStep_01 k _ (viewOf home (c m0) i) (hnv m0 (by omega)) h01'
  have hm1 : (St c (m0 + 1) i).mode = 2 := by rw [sti.1]; exact (W.1 haki).1
  have hp1 : (c (m0 + 1)).pos i = (c m0).pos i := by rw [sti.2, (W.1 haki).2, mr_stay]
  have hcnt := count_first hs hc m0 j hj hlo0 hr1 i hi hp1
  have W2 := wStep_2 k _ (viewOf home (c (m0 + 1)) i) (hnv (m0 + 1) (by omega)) hm1
  have hm2' : 3 ≤ (St c (m0 + 1 + 1) i).mode := by
    rw [(stepW hs hc (m0 + 1) i hi).1, (W2.1 hcnt).1]
  rcases (by omega : m = m0 + 1 ∨ m0 + 1 + 1 ≤ m) with h | h
  · rw [h, hm1] at h01; omega
  · have := minor_ge3 hs hc i hi (m0 + 1 + 1) hm2' (m - (m0 + 1 + 1))
    rw [show m0 + 1 + 1 + (m - (m0 + 1 + 1)) = m by omega] at this
    omega

theorem track3 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (m : ℕ) (p : ZMod n)
    (hT1 : ∀ j', rk j' ≠ 0 → (St c (m + 1) j').mode = 2 ∧ (St c (m + 1) j').lm = m ∧
      (St c (m + 1) j').aw = false ∧ (St c (m + 1) j').nv = n)
    (hT3 : ∀ j', 3 ≤ rk j' → (c (m + 1)).pos j' = p) :
    ∀ r, m + 1 ≤ r → r ≤ m + n + 2 → ∀ j', 3 ≤ rk j' →
      (St c r j').mode = 2 ∧ (St c r j').lm = m ∧ (St c r j').nv = n ∧ (c r).pos j' = p := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro _ j' hj'
    obtain ⟨a, b, -, d⟩ := hT1 j' (by omega)
    exact ⟨a, b, d, hT3 j' hj'⟩
  | succ r hr ih =>
    intro hτ j' hj'
    obtain ⟨a, b, d, f⟩ := ih (by omega) j' hj'
    have st := stepM hs hc r j' (by omega)
    have ht := (invS hs hc r j').1
    have hrk := rk_const hs hc r j'
    rw [mStep_two k _ _ a] at st
    have F := ts_fst (St c r j') (viewOf home (c r) j')
    have hlt : (St c r j').t < (St c r j').lm + (St c r j').nv + 2 := by rw [ht, b, d]; omega
    rw [st.1, st.2.1, ts_mv3_lt _ _ (by omega) hlt, mr_stay, F.1, F.2.1, F.2.2 hlt]
    exact ⟨a, b, d, f⟩

theorem track12 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (m : ℕ) (p : ZMod n)
    (hT1 : ∀ j', rk j' ≠ 0 → (St c (m + 1) j').mode = 2 ∧ (St c (m + 1) j').lm = m ∧
      (St c (m + 1) j').aw = false ∧ (St c (m + 1) j').nv = n)
    (hT12 : ∀ j', (rk j' = 1 ∨ rk j' = 2) →
      ((c (m + 1)).pos j' = p ∨ (rk j' = 1 ∧ (c (m + 1)).pos j' = p + 1) ∨
        (rk j' = 2 ∧ (c (m + 1)).pos j' = p - 1)) ∧
      (c (m + 1)).blocked j' = decide ((c (m + 1)).pos j' = p)) :
    ∀ r, m + 1 ≤ r → r ≤ m + n + 2 → ∀ j', (rk j' = 1 ∨ rk j' = 2) →
      (St c r j').mode = 2 ∧ (St c r j').lm = m ∧ (St c r j').nv = n ∧
      ((c r).pos j' = p ∨ (rk j' = 1 ∧ (c r).pos j' = p + 1) ∨
        (rk j' = 2 ∧ (c r).pos j' = p - 1)) ∧
      (St c (r + 1) j').aw = decide ((c r).pos j' ≠ p) := by
  have hn : 3 ≤ n := hs.1
  obtain ⟨hone, hz1, hz2, hz3, hz4⟩ := zne (by omega : 2 ≤ n) p
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    intro _ j' h12
    obtain ⟨a, b, -, d⟩ := hT1 j' (by omega)
    refine ⟨a, b, d, (hT12 j' h12).1, ?_⟩
    have st := stepM hs hc (m + 1) j' (by omega)
    have ht := (invS hs hc (m + 1) j').1
    have hrk := rk_const hs hc (m + 1) j'
    rw [st.1, mStep_two k _ _ a, ts_aw _ _ (by omega), if_pos (by rw [ht, b])]
    show (!(c (m + 1)).blocked j') = _
    rw [(hT12 j' h12).2]
    simp
  | succ r hr ih =>
    intro hτ j' h12
    obtain ⟨a, b, d, hp, awr⟩ := ih (by omega) j' h12
    have st := stepM hs hc r j' (by omega)
    have ht := (invS hs hc r j').1
    have hrk := rk_const hs hc r j'
    rw [mStep_two k _ _ a] at st
    have F := ts_fst (St c r j') (viewOf home (c r) j')
    have hlt : (St c r j').t < (St c r j').lm + (St c r j').nv + 2 := by rw [ht, b, d]; omega
    have hmv := ts_mv12_lt _ (viewOf home (c r) j') (by omega) hlt
    rw [← st.1, awr, hrk] at hmv
    have a' : (St c (r + 1) j').mode = 2 := by rw [st.1, F.2.2 hlt, a]
    have b' : (St c (r + 1) j').lm = m := by rw [st.1, F.1, b]
    have d' : (St c (r + 1) j').nv = n := by rw [st.1, F.2.1, d]
    have st2 := stepM hs hc (r + 1) j' (by omega)
    have ht2 := (invS hs hc (r + 1) j').1
    have hrk2 := rk_const hs hc (r + 1) j'
    have haw : (St c (r + 1 + 1) j').aw = ((St c (r + 1) j').aw && (c (r + 1)).blocked j') := by
      rw [st2.1, mStep_two k _ _ a', ts_aw _ _ (by omega), if_neg (by rw [ht2, b']; omega)]
      rfl
    refine ⟨a', b', d', ?_⟩
    rw [haw, awr, st.2.2, st.2.1]
    rcases hp with hq | ⟨h1, hq⟩ | ⟨h2, hq⟩
    · have hm0 : (tellStep (St c r j') (viewOf home (c r) j')).2 = .stay := by
        rw [hmv, hq]; simp
      rw [hm0, mr_stay, hq]; simp
    · have hm0 : (tellStep (St c r j') (viewOf home (c r) j')).2 = .ccw := by
        rw [hmv, hq]; simp [hz1, h1]
      rw [hm0, hq]
      rcases back1 (e r) p with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> simp [hone, hz1, hz4, h1]
    · have hm0 : (tellStep (St c r j') (viewOf home (c r) j')).2 = .cw := by
        rw [hmv, hq]; simp [hz2, h2]
      rw [hm0, hq]
      rcases back2 (e r) p with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;> simp [hone, hz2, hz3, h2]

/-- **TellN**: if the ring sizes known up to round `t` are all correct, the receiving minor
(mode `3`) that sees the count on its node drop in round `t` reads `t - lm - 3 = n`. -/
theorem tell_sound {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (hr : (PSt.dec ((c t).st i)).rk = 0) (hm : (PSt.dec ((c t).st i)).mode = 3) (hnv : (PSt.dec ((c t).st i)).nv = 0) (hd : (viewOf home (c t) i).agents < (PSt.dec ((c t).st i)).pc)
    (ih : ∀ t' ≤ t, ∀ j, (PSt.dec ((c t').st j)).nv = 0 ∨ (PSt.dec ((c t').st j)).nv = n) :
    t - (PSt.dec ((c t).st i)).lm - 3 = n := by
  change (St c t i).rk = 0 at hr
  change (St c t i).mode = 3 at hm
  change (St c t i).nv = 0 at hnv
  change (viewOf home (c t) i).agents < (St c t i).pc at hd
  change t - (St c t i).lm - 3 = n
  have hn3 : 3 ≤ n := hs.1
  have hk4 : 4 ≤ k := hs.2.1
  have hi0 : rk i = 0 := by rw [← rk_const hs hc t i]; exact hr
  have hnvall := minor_nv_back hs hc i hi0 t hnv
  obtain ⟨m, hm2, h01, hak, hm1, ha1, ha2, hpos, h3r, hnd⟩ :=
    minor_back hs hc i hi0 t hnvall hm
  obtain ⟨hone, hz1, hz2, hz3, hz4⟩ := zne (by omega : 2 ≤ n) ((c m).pos i)
  obtain ⟨j1, hj1⟩ := rank_exists hs 1 (by omega)
  obtain ⟨j2, hj2⟩ := rank_exists hs 2 (by omega)
  obtain ⟨j3, hj3⟩ := rank_exists hs 3 (by omega)
  have hlo : (St c m j1).mode ≤ 1 := majors_low hs hc i hi0 t hnvall m (by omega) h01 j1 (by omega)
  have hhi : 2 ≤ (St c (m + 1) j1).mode := by
    by_contra h
    have := count_lock hs hc (m + 1) i hi0 j1 (by omega) (by omega)
    omega
  have TF := tell_first hs hc m j1 (by omega) hlo hhi
  have hall : ∀ j', (c m).pos j' = (c m).pos i := all_at home (c m) i hak
  have hT1 : ∀ j', rk j' ≠ 0 → (St c (m + 1) j').mode = 2 ∧ (St c (m + 1) j').lm = m ∧
      (St c (m + 1) j').aw = false ∧ (St c (m + 1) j').nv = n := by
    intro j' hj'
    obtain ⟨a, b, d, f, -⟩ := TF j' hj'
    refine ⟨a, b, d, ?_⟩
    rcases ih (m + 1) (by omega) j' with h | h
    · exact absurd h f
    · exact h
  have hT3 : ∀ j', 3 ≤ rk j' → (c (m + 1)).pos j' = (c m).pos i := by
    intro j' hj'
    rw [(TF j' (by omega)).2.2.2.2.2.1, if_neg (by omega), if_neg (by omega), mr_stay, hall j']
  have hT12 : ∀ j', (rk j' = 1 ∨ rk j' = 2) →
      ((c (m + 1)).pos j' = (c m).pos i ∨ (rk j' = 1 ∧ (c (m + 1)).pos j' = (c m).pos i + 1) ∨
        (rk j' = 2 ∧ (c (m + 1)).pos j' = (c m).pos i - 1)) ∧
      (c (m + 1)).blocked j' = decide ((c (m + 1)).pos j' = (c m).pos i) := by
    intro j' h12
    obtain ⟨-, -, -, -, -, hP, hB⟩ := TF j' (by omega)
    rw [hall j'] at hP hB
    rw [hB, hP]
    rcases h12 with h | h
    · rw [h, if_pos rfl]
      rcases out1 (e m) ((c m).pos i) with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;>
        simp [hone, hz1, hz4]
    · rw [h, if_neg (by omega), if_pos rfl]
      rcases out2 (e m) ((c m).pos i) with ⟨hv, -⟩ | ⟨hv, -⟩ <;> rw [hv] <;>
        simp [hone, hz2, hz3]
  have T3 := track3 hs hc m ((c m).pos i) hT1 hT3
  have T12 := track12 hs hc m ((c m).pos i) hT1 hT12
  -- one step of a rank 1/2 agent inside TellN
  have step12 : ∀ r, m + 1 ≤ r → r < m + n + 2 → ∀ j', (rk j' = 1 ∨ rk j' = 2) →
      (c (r + 1)).pos j' = moveResult .undirected (e r) ((c r).pos j')
        (if (c r).pos j' = (c m).pos i then .stay else if rk j' = 1 then .ccw else .cw) := by
    intro r hr1 hr2 j' h12
    obtain ⟨a, b, d, -, awr⟩ := T12 r hr1 (by omega) j' h12
    have st := stepM hs hc r j' (by omega)
    rw [mStep_two k _ _ a] at st
    have ht := (invS hs hc r j').1
    have hrk := rk_const hs hc r j'
    have hlt : (St c r j').t < (St c r j').lm + (St c r j').nv + 2 := by rw [ht, b, d]; omega
    have hmv := ts_mv12_lt _ (viewOf home (c r) j') (by omega) hlt
    rw [← st.1, awr, hrk] at hmv
    rw [st.2.1, hmv]
    by_cases hq : (c r).pos j' = (c m).pos i <;> simp [hq]
  have stepτ : ∀ j', (rk j' = 1 ∨ rk j' = 2) →
      (c (m + n + 2 + 1)).pos j' = moveResult .undirected (e (m + n + 2)) ((c (m + n + 2)).pos j')
        (if (c (m + n + 2)).pos j' = (c m).pos i then .ccw else .stay) := by
    intro j' h12
    obtain ⟨a, b, d, -, awr⟩ := T12 (m + n + 2) (by omega) le_rfl j' h12
    have st := stepM hs hc (m + n + 2) j' (by omega)
    rw [mStep_two k _ _ a] at st
    have ht := (invS hs hc (m + n + 2) j').1
    have hrk := rk_const hs hc (m + n + 2) j'
    have heq : (St c (m + n + 2) j').t =
        (St c (m + n + 2) j').lm + (St c (m + n + 2) j').nv + 2 := by rw [ht, b, d]
    have hmv := ts_mv12_eq _ (viewOf home (c (m + n + 2)) j') (by omega) heq
    rw [← st.1, awr] at hmv
    rw [st.2.1, hmv]
    by_cases hq : (c (m + n + 2)).pos j' = (c m).pos i <;> simp [hq]
  have step3 : (c (m + n + 2 + 1)).pos j3 =
      moveResult .undirected (e (m + n + 2)) ((c m).pos i) .cw := by
    obtain ⟨a, b, d, hq⟩ := T3 (m + n + 2) (by omega) le_rfl j3 (by omega)
    have st := stepM hs hc (m + n + 2) j3 (by omega)
    rw [mStep_two k _ _ a] at st
    have ht := (invS hs hc (m + n + 2) j3).1
    have hrk := rk_const hs hc (m + n + 2) j3
    have heq : (St c (m + n + 2) j3).t =
        (St c (m + n + 2) j3).lm + (St c (m + n + 2) j3).nv + 2 := by rw [ht, b, d]
    rw [st.2.1, ts_mv3_eq _ _ (by omega) heq, hq]
  -- some rank 1/2 agent is on the node from round m + 2 to round m + n + 2
  have ex2 : ∃ jj, (rk jj = 1 ∨ rk jj = 2) ∧ (c (m + 1 + 1)).pos jj = (c m).pos i := by
    obtain ⟨-, -, -, p1, -⟩ := T12 (m + 1) le_rfl (by omega) j1 (Or.inl hj1)
    obtain ⟨-, -, -, p2, -⟩ := T12 (m + 1) le_rfl (by omega) j2 (Or.inr hj2)
    have q1 := step12 (m + 1) le_rfl (by omega) j1 (Or.inl hj1)
    have q2 := step12 (m + 1) le_rfl (by omega) j2 (Or.inr hj2)
    rw [hj1] at q1 p1
    rw [hj2] at q2 p2
    by_cases h1 : (c (m + 1)).pos j1 = (c m).pos i
    · exact ⟨j1, Or.inl hj1, by rw [q1, if_pos h1, mr_stay, h1]⟩
    by_cases h2 : (c (m + 1)).pos j2 = (c m).pos i
    · exact ⟨j2, Or.inr hj2, by rw [q2, if_pos h2, mr_stay, h2]⟩
    have e1 : (c (m + 1)).pos j1 = (c m).pos i + 1 := by
      rcases p1 with h | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h h1
      · exact h
      · omega
    have e2 : (c (m + 1)).pos j2 = (c m).pos i - 1 := by
      rcases p2 with h | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h h2
      · omega
      · exact h
    rw [if_neg h1, if_pos rfl, e1] at q1
    rw [if_neg h2, if_neg (by omega), e2] at q2
    rcases back1 (e (m + 1)) ((c m).pos i) with ⟨-, he⟩ | ⟨hv, -⟩
    · refine ⟨j2, Or.inr hj2, ?_⟩
      rw [q2]
      rcases back2 (e (m + 1)) ((c m).pos i) with ⟨-, he2⟩ | ⟨hv2, -⟩
      · rw [he] at he2; exact absurd (Option.some.inj he2) hz3
      · exact hv2
    · exact ⟨j1, Or.inl hj1, by rw [q1, hv]⟩
  have exτ : ∃ jj, (rk jj = 1 ∨ rk jj = 2) ∧ (c (m + n + 2)).pos jj = (c m).pos i := by
    obtain ⟨jj, h12, hjp⟩ := ex2
    refine ⟨jj, h12, ?_⟩
    have key : ∀ d, d ≤ n → (c (m + 1 + 1 + d)).pos jj = (c m).pos i := by
      intro d
      induction d with
      | zero => intro _; simpa using hjp
      | succ d ihd =>
        intro hdn
        have h := ihd (by omega)
        rw [show m + 1 + 1 + (d + 1) = (m + 1 + 1 + d) + 1 by omega,
          step12 (m + 1 + 1 + d) (by omega) (by omega) jj h12, if_pos h, mr_stay, h]
    have := key n le_rfl
    rwa [show m + 1 + 1 + n = m + n + 2 by omega] at this
  -- the count on the node
  have mono : ∀ r, m + 1 ≤ r → r < m + n + 2 → (c (r + 1)).pos i = (c m).pos i →
      cnt (c r) ((c m).pos i) ≤ cnt (c (r + 1)) ((c m).pos i) := by
    intro r hr1 hr2 hpi
    apply Finset.card_le_card
    intro j' hj'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
    by_cases h0 : rk j' = 0
    · rw [rk_inj hs (h0.trans hi0.symm)]; exact hpi
    by_cases h3 : 3 ≤ rk j'
    · exact (T3 (r + 1) (by omega) (by omega) j' h3).2.2.2
    have h12 : rk j' = 1 ∨ rk j' = 2 := by omega
    rw [step12 r hr1 hr2 j' h12, if_pos hj', mr_stay, hj']
  have drop : (c (m + n + 2)).pos i = (c m).pos i →
      cnt (c (m + n + 2 + 1)) ((c m).pos i) < cnt (c (m + n + 2)) ((c m).pos i) := by
    intro hpi0
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · obtain ⟨jj, h12, hjp⟩ := exτ
      have qj := stepτ jj h12
      rw [if_pos hjp, hjp] at qj
      by_cases he : e (m + n + 2) = some ((c m).pos i)
      · refine ⟨jj, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hjp
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [qj]
          rcases out2 (e (m + n + 2)) ((c m).pos i) with ⟨-, he2⟩ | ⟨hv, -⟩
          · rw [he] at he2; exact absurd (Option.some.inj he2) hz3
          · rw [hv]; exact hz2
      · refine ⟨j3, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact (T3 (m + n + 2) (by omega) le_rfl j3 (by omega)).2.2.2
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [step3]
          rcases out1 (e (m + n + 2)) ((c m).pos i) with ⟨-, he1⟩ | ⟨hv, -⟩
          · exact absurd he1 he
          · rw [hv]; exact hz1
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj' ⊢
      by_cases h0 : rk j' = 0
      · rw [rk_inj hs (h0.trans hi0.symm)]; exact hpi0
      by_cases h3 : 3 ≤ rk j'
      · exact (T3 (m + n + 2) (by omega) le_rfl j' h3).2.2.2
      have h12 : rk j' = 1 ∨ rk j' = 2 := by omega
      by_contra hq
      have qj := stepτ j' h12
      rw [if_neg hq, mr_stay] at qj
      exact hq (by rw [← qj]; exact hj')
  have hagent : ∀ r, m ≤ r → r ≤ t →
      (viewOf home (c r) i).agents = cnt (c r) ((c m).pos i) := by
    intro r h1 h2; rw [agents_eq, hpos r h1 h2]
  have hdt : cnt (c t) ((c m).pos i) < cnt (c (t - 1)) ((c m).pos i) := by
    have h := hd
    rw [(h3r t hm2 le_rfl).2.2, hagent t (by omega) le_rfl,
      hagent (t - 1) (by omega) (by omega)] at h
    exact h
  rcases (by omega : t ≤ m + n + 2 ∨ t = m + n + 3 ∨ m + n + 4 ≤ t) with h | h | h
  · exfalso
    have hpt : (c (t - 1 + 1)).pos i = (c m).pos i := by
      rw [show t - 1 + 1 = t by omega]; exact hpos t (by omega) le_rfl
    have := mono (t - 1) (by omega) (by omega) hpt
    rw [show t - 1 + 1 = t by omega] at this
    omega
  · rw [(h3r t hm2 le_rfl).2.1]; omega
  · exfalso
    have hnd' := hnd (m + n + 3) (by omega) (by omega)
    rw [(h3r (m + n + 3) (by omega) (by omega)).2.2, hagent (m + n + 3) (by omega) (by omega),
      hagent (m + n + 3 - 1) (by omega) (by omega)] at hnd'
    have := drop (hpos (m + n + 2) (by omega) (by omega))
    rw [show m + n + 3 - 1 = m + n + 2 by omega, show m + n + 3 = m + n + 2 + 1 by omega] at hnd'
    exact hnd' this

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTell
