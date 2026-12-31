module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.Shared.RkPresStep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: lockstep of the majors (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

Proof (hub task #3491): induction on the round. At round `0` all agents are on `x` with the
records `pInit`, which differ only in the rank. In a step, two majors on one node with equal
records except the rank see the same token and the same number of agents; they also see the
same blocked flag after round `0`, and at round `0` a mode-`0` major ignores it. The major step
`mStep` reads the rank only in the move of `tellStart`, which leads to mode `2`; so equal records
give equal moves and equal records (`mStep_lock`). Ranks never change (`pStepS_rk`) and a major
in mode `≥ 2` stays there (`mStep_mode`), so mode `≤ 1` at round `t + 1` gives mode `≤ 1` at
round `t`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1 (the majors move together until TellN) | `majors_lockstep` | PROVED (for the protocol `KnowsKT5GProtocol`, our own variant of Algorithms 4-6) |
| helper: ranks are constant | `pStepS_rk` | PROVED |
| helper: one step of two majors in lockstep | `mStep_lock` | PROVED |
| helper: the rank lemmas of the two steps | `wStep_rk`, `mStep_rk` | PROVED |
| helper: a major in mode `2` or `3` stays there | `mStep_mode` | PROVED |
| helper: the disjunctive core of `mStep_lock` | `mStep_lock'` | PROVED |
| helper: one round of a run, and the start record | `step_eqs`, `init_rec` | PROVED |
| helper: the induction over the rounds | `lock_all` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GLockstep

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The minor's step keeps the rank: `wStep` rewrites the round counter `t`, the mode and the
sweep counters (`D`, `f`, `c`, `nv`, `lm`, `pc`) through `tokStart`/`tokMove`, and never
touches `rk`. With `mStep_rk` it gives `pStepS_rk`, so the rank an agent is given at round `0`
(`pInit`, see `init_rec`) is its rank at every round and the hypothesis `rk ≠ 0` of
`lock_all` does not change along a run. -/
theorem wStep_rk (k : ℕ) (s : PSt) (v : View) : (wStep k s v).1.rk = s.rk := by
  exact Shared.RkPresStep.wStep_rk k s v

/-- A major's step keeps the rank: each of the four mode branches of `mStep` (`0`, `1`, `2`,
`≥ 3`) rebuilds the record with `tokStart`, `tokMove`, `tellStart` or `tellStep`, and those
read `rk` only to choose the move (`tellStart`: rank `1` clockwise, rank `2`
counter-clockwise, every other rank `.stay`); none of them writes `rk`. -/
theorem mStep_rk (k : ℕ) (s : PSt) (v : View) : (mStep k s v).1.rk = s.rk := by
  exact Shared.RkPresStep.mStep_rk k s v

/-- The protocol step keeps the rank: `pStepS` sends rank `0` to the minor's `wStep` and every
other rank to the major's `mStep`, and both preserve `rk` (`wStep_rk`, `mStep_rk`). The rank
of the record at round `t` is therefore the one `pInit` gave the agent at round `0`
(`init_rec`). -/
theorem pStepS_rk (k : ℕ) (s : PSt) (v : View) : (pStepS k s v).1.rk = s.rk := by
  exact Shared.RkPresStep.pStepS_rk k s v

/-- Modes `2` and `3` of a major are absorbing: from `2 ≤ s.mode` one `mStep` gives a record
with mode `≥ 2`. The mode-`2` branch is `tellStep`, which ends in mode `3` on every path, and
modes `≥ 3` fall in the last branch `(s1, .stay)`. `lock_all` uses it in contrapositive form:
a major whose record at round `t + 1` has mode `≤ 1` had mode `≤ 1` at round `t`, so the
induction hypothesis of `lock_all` applies to that round. -/
theorem mStep_mode (k : ℕ) (s : PSt) (v : View) (h : 2 ≤ s.mode) :
    2 ≤ (mStep k s v).1.mode := by
  unfold mStep
  dsimp only [tellStep]
  split
  · omega
  · omega
  · split_ifs <;> simp_all
  · simpa using h

set_option maxHeartbeats 4000000 in
/-- The core of the lockstep step, in disjunctive form. The two records agree once the rank is
set to `0` (`hr`: equal `mode`, `t`, meetings and sweep counters; `mode ≤ 1` for both by
`hmo`), the two majors are on one node (`htok`: same token, `hag`: same number of agents) and
their blocked flags agree, except at round `0` in mode `0`, where the `t = 0` branch of mode
`0` in `mStep` (`tokStart`, `ab := s.ab && (decide (t = 0) || v.blocked)`) does not read
`v.blocked`. Then either
* the record reached by `s` enters TellN (mode `2` or `3`) — the only place a mode-`0`/`1`
  major reads the rank is `tellStart`, which sends rank `1` clockwise, rank `2`
  counter-clockwise and the other ranks nowhere, all of them into mode `2`; or
* the two majors make the same move and their next records are equal except the rank.

In modes `0` and `1` every other field of `mStep` is a function of the mode, `t`, the token,
the number of agents and the blocked flag, so the ranks cannot separate the two.
`mStep_lock` drops the first alternative under a mode bound; `lock_all` applies that form to
the majors of a run. -/
theorem mStep_lock' (k : ℕ) (s s' : PSt) (v v' : View)
    (hr : { s with rk := 0 } = { s' with rk := 0 }) (hmo : s.mode ≤ 1)
    (htok : v.token = v'.token) (hag : v.agents = v'.agents)
    (hbl : v.blocked = v'.blocked ∨ (s.t = 0 ∧ s.mode = 0)) :
    2 ≤ (mStep k s v).1.mode ∨ ((mStep k s v).2 = (mStep k s' v').2 ∧
      { (mStep k s v).1 with rk := 0 } = { (mStep k s' v').1 with rk := 0 }) := by
  obtain ⟨r, t, mode, D, f, c, mlp, lm, hl, ab, nv, s0, aw, pc⟩ := s
  obtain ⟨r', t', mode', D', f', c', mlp', lm', hl', ab', nv', s0', aw', pc'⟩ := s'
  simp only [PSt.mk.injEq, true_and] at hr
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hr
  obtain ⟨tok, ag, b⟩ := v
  obtain ⟨tok', ag', b'⟩ := v'
  simp only at htok hag hbl hmo
  subst htok hag
  obtain rfl | rfl : mode = 0 ∨ mode = 1 := by omega
  · have h0 : t = 0 ∨ (t ≠ 0 ∧ b = b') := by
      rcases hbl with h | h
      · by_cases ht : t = 0
        · exact Or.inl ht
        · exact Or.inr ⟨ht, h⟩
      · exact Or.inl h.1
    rcases h0 with rfl | ⟨ht, rfl⟩
    · unfold mStep
      simp (config := {zeta := false}) only
      dsimp only [tokStart, tellStart]
      simp only [decide_true, Bool.true_or, Bool.and_true, ↓reduceIte,
        Nat.zero_sub, Nat.not_lt_zero, and_false]
      split_ifs <;> first | exact Or.inr ⟨rfl, rfl⟩ | (left; simp)
    · cases b
      · unfold mStep
        simp (config := {zeta := false}) only
        dsimp only [tokStart, tokMove, tellStart]
        simp only [ht, ↓reduceIte, decide_false, Bool.or_false,
          Bool.and_false, Bool.false_eq_true]
        split_ifs <;> first | exact Or.inr ⟨rfl, rfl⟩ | (left; simp)
      · unfold mStep
        simp (config := {zeta := false}) only
        dsimp only [tokStart, tokMove, tellStart]
        simp only [ht, ↓reduceIte, decide_false, Bool.or_true, Bool.and_true]
        split_ifs <;> first | exact Or.inr ⟨rfl, rfl⟩ | (left; simp)
  · unfold mStep
    simp (config := {zeta := false}) only
    dsimp only [tellStart]
    split_ifs <;> first | exact Or.inr ⟨rfl, rfl⟩ | (left; simp)

/-- The lockstep step, conditional form: under the hypotheses of `mStep_lock'`, if the record
reached by `s` has mode `≤ 1` (no TellN pulse started), the two majors make the same move and
their next records are equal except the rank. In `lock_all` the extra hypothesis `hres` is the
mode bound `hm` of the round `t + 1`. -/
theorem mStep_lock (k : ℕ) (s s' : PSt) (v v' : View)
    (hr : { s with rk := 0 } = { s' with rk := 0 }) (hmo : s.mode ≤ 1)
    (htok : v.token = v'.token) (hag : v.agents = v'.agents)
    (hbl : v.blocked = v'.blocked ∨ (s.t = 0 ∧ s.mode = 0))
    (hres : (mStep k s v).1.mode ≤ 1) :
    (mStep k s v).2 = (mStep k s' v').2 ∧
      { (mStep k s v).1 with rk := 0 } = { (mStep k s' v').1 with rk := 0 } := by
  rcases mStep_lock' k s s' v v' hr hmo htok hag hbl with h | h
  · omega
  · exact h

/-- One round of a run, unfolded. If the record of agent `i` at round `t` is `s.enc`, then at
round `t + 1` its record is `(pStepS k s v).1` for the view `v = viewOf home (c t) i` read in
the old round, its node is `moveResult .undirected (e t)` applied to its old node and the move
`(pStepS k s v).2`, and it is blocked exactly when that move is not `.stay` and leaves it on
its old node (the missing edge `e t` stopped it). The three components come from
`Conf.nextN` with `pK`, whose step is `pStep`, the encoding of `pStepS` (`pStep_enc`); this is
the bridge from a round of the run to the protocol step used in `lock_all`. -/
theorem step_eqs {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) (s : PSt)
    (hs : (c t).st i = s.enc) :
    PSt.dec ((c (t + 1)).st i) = (pStepS k s (viewOf home (c t) i)).1 ∧
    (c (t + 1)).pos i =
      moveResult .undirected (e t) ((c t).pos i) (pStepS k s (viewOf home (c t) i)).2 ∧
    (c (t + 1)).blocked i = decide ((pStepS k s (viewOf home (c t) i)).2 ≠ .stay ∧
      moveResult .undirected (e t) ((c t).pos i) (pStepS k s (viewOf home (c t) i)).2 =
        (c t).pos i) := by
  have hp : pStep k ((c t).st i) (viewOf home (c t) i) =
      ((pStepS k s (viewOf home (c t) i)).1.enc, (pStepS k s (viewOf home (c t) i)).2) := by
    rw [hs]; simp only [pStep, dec_enc]
  rw [hc.2 t]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Conf.nextN, pK, hp, dec_enc]

/-- The record at round `0`: agent `i` starts from `pInit (rk i)`, i.e. with rank `rk i`, round
`0`, mode `1` for the minor (`rk i = 0`) and mode `0` for a major, and every counter and flag
at `0`/`false`. All agents are on `x` (`IsRun`), so these records differ in the rank only:
the base case of `lock_all`. -/
theorem init_rec {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n} {rk mm : Fin k → ℕ}
    {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hc : IsRun n k home x rk mm bl e c) (i : Fin k) :
    PSt.dec ((c 0).st i) =
      ⟨rk i, 0, if rk i = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0, false, 0⟩ := by
  rw [hc.1]; simp only [pInit, dec_enc]

/-- The lockstep statement for every round, by induction on `t`: two majors `i`, `j`
(`rk ≠ 0`) of which `i` is in mode `0` or `1` at round `t` are on the same node, have records
equal except the rank and, for `t > 0`, the same blocked flag. The blocked flag is claimed
only from round `1` on because the start flags `bl` of `IsRun` are arbitrary; afterwards
`step_eqs` computes it from equal moves on equal nodes.

Step: `run_inv` names the records `si`, `sj` with `si.enc = (c t).st i`; `step_eqs` unfolds
the round; `pStepS_rk` carries `rk ≠ 0` to round `t`, so both agents take the `mStep` branch
(`hPi`, `hPj`); the induction hypothesis gives equal nodes, blocked flags and records except
the rank. Since both are majors, mode `≥ 2` at round `t + 1` would give mode `≥ 2` at round
`t` (`mStep_mode`), so the mode bound `hm` at round `t + 1` yields `si.mode ≤ 1`; equal
records on one node give equal token and equal number of agents, and `mStep_lock` concludes
that the two agents make the same move and stay locked. The hypotheses are the well-formed
gathered start `StartOk n k home rk` and the run `IsRun` of `KnowsKT5GProtocol` from it. -/
theorem lock_all {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) :
    ∀ (t : ℕ) (i j : Fin k), (PSt.dec ((c t).st i)).rk ≠ 0 → (PSt.dec ((c t).st j)).rk ≠ 0 →
      (PSt.dec ((c t).st i)).mode ≤ 1 →
      (c t).pos i = (c t).pos j ∧ (0 < t → (c t).blocked i = (c t).blocked j) ∧
        { (PSt.dec ((c t).st i)) with rk := 0 } = { PSt.dec ((c t).st j) with rk := 0 }
  | 0, i, j, hi, hj, _ => by
    rw [init_rec hc i] at hi ⊢
    rw [init_rec hc j] at hj ⊢
    simp only at hi hj
    refine ⟨by rw [hc.1], fun h => absurd h (lt_irrefl 0), ?_⟩
    simp [hi, hj]
  | t + 1, i, j, hi, hj, hm => by
    obtain ⟨si, hsi, Ii⟩ := run_inv hs hc t i
    obtain ⟨sj, hsj, Ij⟩ := run_inv hs hc t j
    obtain ⟨hdi, hpi, hbi⟩ := step_eqs hc t i si hsi
    obtain ⟨hdj, hpj, hbj⟩ := step_eqs hc t j sj hsj
    rw [hdi, pStepS_rk] at hi
    rw [hdj, pStepS_rk] at hj
    have hPi : pStepS k si (viewOf home (c t) i) = mStep k si (viewOf home (c t) i) := by
      simp only [pStepS, hi, ↓reduceIte]
    have hPj : pStepS k sj (viewOf home (c t) j) = mStep k sj (viewOf home (c t) j) := by
      simp only [pStepS, hj, ↓reduceIte]
    rw [hdi, hPi] at hm
    have hmi : si.mode ≤ 1 := by
      by_contra h
      have := mStep_mode k si (viewOf home (c t) i) (by omega)
      omega
    obtain ⟨hpos, hbl, hrec⟩ := lock_all hs hc t i j (by rw [hsi, dec_enc]; exact hi)
      (by rw [hsj, dec_enc]; exact hj) (by rw [hsi, dec_enc]; exact hmi)
    rw [hsi, hsj, dec_enc, dec_enc] at hrec
    have hb : (viewOf home (c t) i).blocked = (viewOf home (c t) j).blocked ∨
        (si.t = 0 ∧ si.mode = 0) := by
      rcases Nat.eq_zero_or_pos t with h0 | h0
      · subst h0
        right
        have h1 := init_rec hc i
        rw [hsi, dec_enc] at h1
        subst h1
        simp only at hi ⊢
        simp [hi]
      · left; exact hbl h0
    obtain ⟨hmv, hst⟩ := mStep_lock k si sj (viewOf home (c t) i) (viewOf home (c t) j) hrec hmi
      (by simp only [viewOf, hpos]) (by simp only [viewOf, hpos]) hb hm
    rw [hPi] at hpi hbi
    rw [hPj] at hpj hbj
    refine ⟨?_, fun _ => ?_, ?_⟩
    · rw [hpi, hpj, hpos, hmv]
    · rw [hbi, hbj, hpos, hmv]
    · rw [hdi, hdj, hPi, hPj]; exact hst

/-- **Lockstep**: two majors (rank `≠ 0`) of which one is in mode `0` or `1` are on the same
node, have the same record except the rank, and (after round `0`, the start flags `bl` being
arbitrary) the same blocked flag. -/
theorem majors_lockstep {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) (j : Fin k)
    (hi : (PSt.dec ((c t).st i)).rk ≠ 0) (hj : (PSt.dec ((c t).st j)).rk ≠ 0) (hm : (PSt.dec ((c t).st i)).mode ≤ 1) :
    (c t).pos i = (c t).pos j ∧ (0 < t → (c t).blocked i = (c t).blocked j) ∧
      { (PSt.dec ((c t).st i)) with rk := 0 } = { PSt.dec ((c t).st j) with rk := 0 } := by
  exact lock_all hs hc t i j hi hj hm

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GLockstep
