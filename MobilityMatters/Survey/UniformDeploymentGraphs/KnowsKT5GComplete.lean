module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol
public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GTokens
public import MobilityMatters.Survey.UniformDeploymentGraphs.Shared.RkPresStep

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: completeness (hub task #3435 split)

Every agent of `KnowsKT5GProtocol` has learned `n` by round `16 n² + 40 n + 19`, against every
sequence of missing edges, given soundness (so an informed minor does not stop before `DW n`).
Phase A: uninformed majors move at most `2n - 2` times (tokens), and if they are blocked in all
rounds of `[s, s + 4n)` the minor meets them within `2n` rounds and makes the forced `2n`-round
trip, so they learn `n` by timing; hence they are informed by `8n² + 2n`. Phase B: informed
majors chase clockwise for `Ttell n = 10n + 10` rounds; within `7n + 2` rounds there is a
meeting (TellN: the minor knows `n` by `m + n + 3`) or the minor learns `n` by tokens (a
counter-clockwise sweep ends blocked within `2n` rounds; in a clockwise sweep minor and majors
are on different nodes and at most one is blocked per round, so the minor's blocked rounds are
at most `n - 1` plus its moves, and `2n - 1` moves give `n`).

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6, Lemma 3 (time part) | `protocol_complete` | PROVED |
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GComplete

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-! ## 1. Decoded state, step equations, ranks, and `nv` monotonicity -/

/-- The decoded state of agent `i` in the run `c` at round `t`: `PSt.dec` applied to the
encoded state `(c t).st i`. -/
def stOf {n k : ℕ} (c : ℕ → Conf n k ℕ) (t : ℕ) (i : Fin k) : PSt :=
  PSt.dec ((c t).st i)

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), the encoded state
`(c t).st i` of agent `i` at round `t` is the code `PSt.enc` of its decoded state
`stOf c t i`, and that decoded state satisfies the run invariant `Inv k t`. -/
private theorem stOf_enc_inv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (c t).st i = (stOf c t i).enc ∧ Inv k t (stOf c t i) := by
  obtain ⟨s, hst, hinv⟩ := run_inv hs hc t i
  have hdec : stOf c t i = s := by simp only [stOf, hst, dec_enc]
  rw [hdec]
  exact ⟨hst, hinv⟩

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), the `t` field of the
decoded state `stOf c t i` of agent `i` is the round `t` itself (the first part of
`Inv k t`). -/
private theorem stOf_t {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (stOf c t i).t = t :=
  (stOf_enc_inv hs hc t i).2.1

/-- At round `0`, the decoded state of agent `i` in a run `c` satisfying `IsRun` (`hc`)
is the initial record for rank `rk i`: round `0`, mode `1` for the minor (`rk i = 0`)
and mode `0` otherwise, with every other field `0` or `false`. This is the decoding
of `pInit`. -/
private theorem stOf_zero {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hc : IsRun n k home x rk mm bl e c) (i : Fin k) :
    stOf c 0 i = ⟨rk i, 0, if rk i = 0 then 1 else 0, 0, 0, 0, false, 0, false, false, 0, 0,
      false, 0⟩ := by
  simp only [stOf, hc.1, pInit, dec_enc]

/-- In a run `c` satisfying `IsRun` (`hc`), every agent `i` starts at round `0` on
the gathered start node `x`: `(c 0).pos i = x`. -/
private theorem pos_zero {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hc : IsRun n k home x rk mm bl e c) (i : Fin k) :
    (c 0).pos i = x := by
  rw [hc.1]

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), the decoded state
of agent `i` at round `t + 1` is the state component of one `pStepS` step from its
decoded state at round `t`, on the view `viewOf home (c t) i` of round `t`. -/
private theorem stOf_succ {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    stOf c (t + 1) i = (pStepS k (stOf c t i) (viewOf home (c t) i)).1 := by
  have henc := (stOf_enc_inv hs hc t i).1
  rw [stOf, hc.2 t]
  simp only [Conf.nextN, pK, Bool.not_false, Bool.and_self, ↓reduceIte, pStep]
  rw [henc, dec_enc, dec_enc]

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), the position of
agent `i` at round `t + 1` is the result of applying the move component of
`pStepS k (stOf c t i) (viewOf home (c t) i)` to its position at round `t`, in the
`.undirected` orientation with the edge `e t` missing. -/
private theorem pos_succ {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (c (t + 1)).pos i =
      moveResult .undirected (e t) ((c t).pos i)
        (pStepS k (stOf c t i) (viewOf home (c t) i)).2 := by
  have henc := (stOf_enc_inv hs hc t i).1
  rw [hc.2 t]
  simp only [Conf.nextN, pK, Bool.not_false, Bool.and_self, ↓reduceIte, pStep]
  rw [henc, dec_enc]

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), agent `i` is blocked
at round `t + 1` exactly when the move component of
`pStepS k (stOf c t i) (viewOf home (c t) i)` is not `.stay` and its position is
unchanged from round `t`. -/
private theorem blocked_succ {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (c (t + 1)).blocked i =
      decide ((pStepS k (stOf c t i) (viewOf home (c t) i)).2 ≠ .stay ∧
        (c (t + 1)).pos i = (c t).pos i) := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  rw [pos_succ hs hc t i, hc.2 t]
  simp only [Conf.nextN, pK, Bool.not_false, Bool.and_self, ↓reduceIte, pStep, stOf]
  by_cases h : (pStepS k (PSt.dec ((c t).st i)) (viewOf home (c t) i)).2 ≠ Move.stay ∧
      moveResult Direction.undirected (e t) ((c t).pos i)
        (pStepS k (PSt.dec ((c t).st i)) (viewOf home (c t) i)).2 = (c t).pos i
  · simp [h]
  · simp [h]

/-- The protocol output `pOut k ((c t).st i)` is `none` exactly when agent `i` has
learned nothing in the run `c` at round `t`: the `nv` field of its decoded state
`stOf c t i` is `0`. No run hypotheses are needed; this is unfolding `pOut` and
`stOf`. -/
private theorem pOut_ne_none_iff {n k : ℕ} (c : ℕ → Conf n k ℕ) (t : ℕ) (i : Fin k) :
    pOut k ((c t).st i) ≠ none ↔ (stOf c t i).nv ≠ 0 := by
  unfold pOut stOf
  split_ifs with h <;> simp [h]

/-- Under soundness (`hsound`: every output `pOut k ((c t).st i) = some v`, for any
round `t`, agent `i` and value `v`, satisfies `v = n`), a decoded state `stOf c t i`
with `nv ≠ 0` has learned the ring size: `(stOf c t i).nv = n`. -/
private theorem nv_eq_n {n k : ℕ} {c : ℕ → Conf n k ℕ}
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {t : ℕ} {i : Fin k} (h : (stOf c t i).nv ≠ 0) :
    (stOf c t i).nv = n := by
  apply hsound t i
  unfold pOut
  change (if (stOf c t i).nv = 0 then none else some (stOf c t i).nv) = some (stOf c t i).nv
  simp [h]

/-- The first phase of a mode-`0` major step (`mStep`): advance the round to `s.t + 1`
and record the meeting flag `decide (v.agents = k) && !s.mlp` in `mlp`; then, from
`s.t = 0` start a sweep with `tokStart v.token`, if `v.blocked` keep the advanced
state, and otherwise count a token sighting with `tokMove k v.token`. -/
def mStepS2 (k : ℕ) (s : PSt) (v : View) : PSt :=
  let s1 := { s with t := s.t + 1, mlp := decide (v.agents = k) && !s.mlp }
  if s.t = 0 then tokStart v.token s1
  else if v.blocked then s1 else tokMove k v.token s1

/-- Unfolding `mStep` for a major in mode `0` (`hm : s.mode = 0`): with `ml` the
meeting flag `decide (v.agents = k) && !s.mlp`, `s2` the first-phase state
`mStepS2 k s v`, `ab` the still-blocked flag, `nT` the side-count estimate
`(s.t - s.lm) / 2` when a meeting has been seen, all rounds since the last meeting
were blocked and `2 < s.t - s.lm`, and `nv` the learned size (`s2.nv` if nonzero,
else `nT`); the resulting state `s3` records the meeting (`lm := s.t`, `hl := true`,
`ab := true`) when `ml`, and moves clockwise, starting TellN when `ml` and `nv ≠ 0`,
or entering mode `1` with `s := s.t` when `nv ≠ 0` without a meeting. -/
private theorem mStep_mode0_unfold (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 0) :
    mStep k s v =
      (let ml : Bool := decide (v.agents = k) && !s.mlp
       let s2 := mStepS2 k s v
       let ab : Bool := s.ab && (decide (s.t = 0) || v.blocked)
       let nT := if ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm then (s.t - s.lm) / 2 else 0
       let nv := if s2.nv ≠ 0 then s2.nv else nT
       let s3 := if ml then { s2 with lm := s.t, hl := true, ab := true, nv := nv }
         else { s2 with ab := ab, nv := nv }
       if nv = 0 then (s3, .cw)
       else if ml then tellStart s3 s.t
       else ({ s3 with mode := 1, s := s.t }, .cw)) := by
  cases s with
  | mk rk t mode D f c mlp lm hl ab nv s aw pc =>
    simp only at hm; subst hm; rfl

/-- Unfolding `mStep` for a major in mode `1` (`hm : s.mode = 1`): with `ml` the
meeting flag `decide (v.agents = k) && !s.mlp` and `s1` the state advanced to
round `s.t + 1` with `mlp := ml`, a meeting starts TellN with `tellStart s1 s.t`;
otherwise the major moves clockwise while `s.t < s.s + Ttell s.nv` and stays
once that bound is reached. -/
private theorem mStep_mode1_unfold (k : ℕ) (s : PSt) (v : View) (hm : s.mode = 1) :
    mStep k s v =
      (let ml : Bool := decide (v.agents = k) && !s.mlp
       let s1 := { s with t := s.t + 1, mlp := ml }
       if ml then tellStart s1 s.t
       else if s.t < s.s + Ttell s.nv then (s1, .cw) else (s1, .stay)) := by
  cases s with
  | mk rk t mode D f c mlp lm hl ab nv s aw pc =>
    simp only at hm; subst hm; rfl

/-- The first phase of a mode-`0` major step preserves the rank: neither the
advance to round `s.t + 1` nor `tokStart` or `tokMove` changes `rk`. -/
private theorem mStepS2_rk (k : ℕ) (s : PSt) (v : View) : (mStepS2 k s v).rk = s.rk := by
  unfold mStepS2
  split_ifs <;> simp [tokStart, tokMove]

/-- The first phase of a mode-`0` major step preserves the mode: neither the
advance to round `s.t + 1` nor `tokStart` or `tokMove` changes `mode`. -/
private theorem mStepS2_mode (k : ℕ) (s : PSt) (v : View) : (mStepS2 k s v).mode = s.mode := by
  unfold mStepS2
  split_ifs <;> simp [tokStart, tokMove]

/-- The first phase of a mode-`0` major step sets `mlp` to the meeting flag
`decide (v.agents = k) && !s.mlp`, and `tokStart` or `tokMove` leave that
value unchanged. -/
private theorem mStepS2_mlp (k : ℕ) (s : PSt) (v : View) :
    (mStepS2 k s v).mlp = (decide (v.agents = k) && !s.mlp) := by
  unfold mStepS2
  split_ifs <;> simp [tokStart, tokMove]

/-- The first phase of a mode-`0` major step preserves a nonzero learned ring
size: under `h : s.nv ≠ 0`, `tokMove` only writes `nv` when `s.nv = 0`, and
`tokStart` does not touch `nv`. -/
private theorem mStepS2_nv_of_ne (k : ℕ) (s : PSt) (v : View) (h : s.nv ≠ 0) :
    (mStepS2 k s v).nv = s.nv := by
  unfold mStepS2
  split_ifs <;> simp [tokStart, tokMove, h]

/-- In the unblocked case `ht : s.t ≠ 0` and `hbl : v.blocked = false`, the
first phase of a mode-`0` major step is exactly `tokMove k v.token` applied
to the advanced state with round `s.t + 1` and the new meeting flag in `mlp`. -/
private theorem mStepS2_of_pos_unblocked (k : ℕ) (s : PSt) (v : View)
    (ht : s.t ≠ 0) (hbl : v.blocked = false) :
    mStepS2 k s v = tokMove k v.token { s with t := s.t + 1, mlp := decide (v.agents = k) && !s.mlp } := by
  unfold mStepS2
  rw [if_neg ht, if_neg (by simp [hbl])]

/-- One protocol step preserves the rank: the first component of
`pStepS k s v` has the same `rk` as `s`, whether the step is taken by `wStep`
(rank `0`) or by `mStep`. -/
private theorem rk_pres_step (k : ℕ) (s : PSt) (v : View) : (pStepS k s v).1.rk = s.rk :=
  Shared.RkPresStep.pStepS_rk k s v

/-- Under a valid start (`hs : StartOk n k home rk`) and a run
(`hc : IsRun n k home x rk mm bl e c`), the decoded state `stOf c t i` at
every round `t` still carries the initial rank `rk i`: the initial state does
by `stOf_zero`, and each step preserves `rk` by `rk_pres_step`. -/
private theorem stOf_rk {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    (stOf c t i).rk = rk i := by
  induction t with
  | zero => simp [stOf_zero hc]
  | succ t ih => rw [stOf_succ hs hc, rk_pres_step, ih]

/-- A minor step preserves a nonzero learned ring size: under `h : s.nv ≠ 0`,
the first component of `wStep k s v` keeps `nv = s.nv` in every branch, since
`tokMove` only writes `nv` when `s.nv = 0` and the mode-`3` branch keeps
`s.nv` when it is nonzero. -/
private theorem nv_mono_wStep (k : ℕ) (s : PSt) (v : View) (h : s.nv ≠ 0) :
    (wStep k s v).1.nv = s.nv := by
  unfold wStep
  by_cases hstop : s.nv ≠ 0 ∧ DW s.nv ≤ s.t ∧ s.mode ≤ 2
  · rw [if_pos hstop]
  · rw [if_neg hstop]
    cases hm : s.mode with
    | zero => dsimp only [tokStart, tokMove]; (try split_ifs) <;> simp_all
    | succ m =>
      cases m with
      | zero => dsimp only [tokStart, tokMove]; (try split_ifs) <;> simp_all
      | succ m =>
        cases m with
        | zero => dsimp only [tokStart, tokMove]; (try split_ifs) <;> rfl
        | succ m =>
          cases m with
          | zero => (try split_ifs) <;> simp_all
          | succ _ => rfl

/-- A major step preserves a nonzero learned ring size: under `h : s.nv ≠ 0`,
the first component of `mStep k s v` keeps `nv = s.nv` in every mode, since
`mStepS2` preserves it (`mStepS2_nv_of_ne`), `tellStart` does not touch `nv`,
and modes `0` and `1` keep the value already present in `s`. -/
private theorem nv_mono_mStep (k : ℕ) (s : PSt) (v : View) (h : s.nv ≠ 0) :
    (mStep k s v).1.nv = s.nv := by
  by_cases h0 : s.mode = 0
  · rw [mStep_mode0_unfold k s v h0]
    dsimp only
    have hs2 : (mStepS2 k s v).nv = s.nv := mStepS2_nv_of_ne k s v h
    simp only [hs2, h, ne_eq, not_false_eq_true, ↓reduceIte]
    split_ifs <;> simp [tellStart]
  · by_cases h1 : s.mode = 1
    · rw [mStep_mode1_unfold k s v h1]
      dsimp only
      split_ifs <;> simp [tellStart]
    · by_cases h2 : s.mode = 2
      · unfold mStep
        simp (config := {zeta := false}) only [h2]
        unfold tellStep
        by_cases h12 : s.rk = 1 ∨ s.rk = 2
        · rw [if_pos h12]; dsimp only
          split_ifs <;> rfl
        · rw [if_neg h12]
          split_ifs <;> rfl
      · unfold mStep
        cases hm : s.mode with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ _ => rfl

/-- One protocol step preserves a nonzero learned ring size: under
`h : s.nv ≠ 0`, the first component of `pStepS k s v` keeps `nv = s.nv`,
by `nv_mono_wStep` for rank `0` and by `nv_mono_mStep` for every other rank. -/
private theorem nv_mono_step (k : ℕ) (s : PSt) (v : View) (h : s.nv ≠ 0) :
    (pStepS k s v).1.nv = s.nv := by
  unfold pStepS
  split_ifs
  · exact nv_mono_wStep k s v h
  · exact nv_mono_mStep k s v h

/-- A learned ring size, once nonzero, never changes along a run: under a
valid start (`hs : StartOk n k home rk`) and a run
(`hc : IsRun n k home x rk mm bl e c`), if `t₁ ≤ t₂` and
`(stOf c t₁ i).nv ≠ 0`, then `(stOf c t₂ i).nv = (stOf c t₁ i).nv`, by
induction on `t₁ ≤ t₂` with one step given by `nv_mono_step`. -/
private theorem nv_mono {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {i : Fin k} (h : (stOf c t₁ i).nv ≠ 0) :
    (stOf c t₂ i).nv = (stOf c t₁ i).nv := by
  induction hle with
  | refl => rfl
  | @step m _ ih =>
    have h' : (stOf c m i).nv ≠ 0 := by rw [ih]; exact h
    rw [stOf_succ hs hc, nv_mono_step k _ _ h', ih]

/-- Under a valid start (`hs : StartOk n k home rk`, so `rk` is injective with every value below `k`), every rank `r < k` occurs: there is an agent `i : Fin k` with `rk i = r`. -/
private theorem exists_rk {n k : ℕ} {home : Fin k → ZMod n} {rk : Fin k → ℕ}
    (hs : StartOk n k home rk) (r : ℕ) (hr : r < k) : ∃ i : Fin k, rk i = r := by
  let f : Fin k → Fin k := fun i => ⟨rk i, hs.2.2.2.2.2 i⟩
  have hinj : Function.Injective f := fun i j h => hs.2.2.2.2.1 (congrArg Fin.val h)
  obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.1 hinj ⟨r, hr⟩
  exact ⟨i, congrArg Fin.val hi⟩

/-! ## 2. `ZMod n` helpers for `3 ≤ n` -/

/-- On a ring with at least three nodes (`hn : 3 ≤ n`), `1` is nonzero in `ZMod n`. -/
private theorem zmod_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_one, ZMod.val_zero] at this
  omega

/-- On a ring with at least three nodes (`hn : 3 ≤ n`), adding one moves any node `p : ZMod n` to a different node: `p + 1 ≠ p`. -/
private theorem zmod_add_one_ne {n : ℕ} (hn : 3 ≤ n) (p : ZMod n) : p + 1 ≠ p := by
  intro h
  have : (1 : ZMod n) = 0 := by
    have := congrArg (fun z => z - p) h
    simpa using this
  exact zmod_one_ne_zero hn this

/-- On a ring with at least three nodes (`hn : 3 ≤ n`), subtracting one moves any node `p : ZMod n` to a different node: `p - 1 ≠ p`. -/
private theorem zmod_sub_one_ne {n : ℕ} (hn : 3 ≤ n) (p : ZMod n) : p - 1 ≠ p := by
  intro h
  have := congrArg (fun z => z + 1) h
  simp only [sub_add_cancel] at this
  exact zmod_add_one_ne hn p this.symm

/-- On a ring with at least three nodes (`hn : 3 ≤ n`), the clockwise neighbour `p + 1` and the counter-clockwise neighbour `p - 1` of any node `p : ZMod n` are distinct. -/
private theorem zmod_add_one_ne_sub_one {n : ℕ} (hn : 3 ≤ n) (p : ZMod n) : p + 1 ≠ p - 1 := by
  haveI : NeZero n := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have := congrArg (fun z => z - p + 1) h
    push_cast
    ring_nf at this ⊢
    exact this
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at hv
  omega

/-- On a ring with at least three nodes (`hn : 3 ≤ n`), the representative of `-1 : ZMod n` is the last node `n - 1`. -/
private theorem zmod_neg_one_val {n : ℕ} (hn : 3 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  haveI : NeZero n := ⟨by omega⟩
  have h : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

/-- For `a : ZMod n` on a ring with at least three nodes (`hn : 3 ≤ n`) with `a ≠ -1` (so `a + 1` does not wrap around), the representative increases by one: `(a + 1).val = a.val + 1`. -/
private theorem zmod_val_add_one {n : ℕ} (hn : 3 ≤ n) {a : ZMod n} (ha : a ≠ -1) :
    (a + 1).val = a.val + 1 := by
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fact (1 < n) := ⟨by omega⟩
  have hlt : a.val < n := ZMod.val_lt a
  have hne : a.val + 1 ≠ n := by
    intro heq
    apply ha
    apply ZMod.val_injective
    rw [zmod_neg_one_val hn]
    omega
  rw [ZMod.val_add, ZMod.val_one, Nat.mod_eq_of_lt (by omega)]

/-- For `a : ZMod n` on a ring with at least three nodes (`hn : 3 ≤ n`) with `a ≠ 0` (so `a - 1` does not wrap around), the representative of `a - 1` is one less than that of `a`: `(a - 1).val + 1 = a.val`. -/
private theorem zmod_val_sub_one {n : ℕ} (hn : 3 ≤ n) {a : ZMod n} (ha : a ≠ 0) :
    (a - 1).val + 1 = a.val := by
  have hne : a - 1 ≠ -1 := by
    intro h
    apply ha
    have := congrArg (fun z => z + 1) h
    simpa using this
  have := zmod_val_add_one hn hne
  simpa using this.symm

/-- On an undirected ring with at least three nodes (`hn : 3 ≤ n`), a clockwise move from `p` under missing edge `m` stays at `p` exactly when the missing edge is the edge out of `p`, i.e. `m = some p`. -/
private theorem moveResult_cw_eq_self {n : ℕ} (hn : 3 ≤ n) (m : Option (ZMod n)) (p : ZMod n) :
    moveResult .undirected m p .cw = p ↔ m = some p := by
  simp only [moveResult]
  split_ifs with h
  · simp [h]
  · simp [h, zmod_add_one_ne hn]

/-- On an undirected ring with at least three nodes (`hn : 3 ≤ n`), a counter-clockwise move from `p` under missing edge `m` stays at `p` exactly when the missing edge is the edge into `p`, i.e. `m = some (p - 1)`. -/
private theorem moveResult_ccw_eq_self {n : ℕ} (hn : 3 ≤ n) (m : Option (ZMod n)) (p : ZMod n) :
    moveResult .undirected m p .ccw = p ↔ m = some (p - 1) := by
  simp only [moveResult, reduceCtorEq, false_or]
  split_ifs with h
  · simp [h]
  · simp [h, zmod_sub_one_ne hn]

/-! ## 3. Major mode monotonicity, lockstep, and minor-mode-2 invariant -/

/-- A major (rank `hrk : s.rk ≠ 0`) already in mode at least two (`hm : 2 ≤ s.mode`) stays in mode at least two after one protocol step `pStepS k s v`: `mStep` never lowers mode `2` or above. -/
private theorem mode_maj_ge_two_step (k : ℕ) (s : PSt) (v : View)
    (hrk : s.rk ≠ 0) (hm : 2 ≤ s.mode) : 2 ≤ (pStepS k s v).1.mode := by
  rw [show pStepS k s v = mStep k s v by simp only [pStepS, hrk, ↓reduceIte]]
  by_cases h2 : s.mode = 2
  · unfold mStep
    simp (config := {zeta := false}) only [h2]
    unfold tellStep
    by_cases h12 : s.rk = 1 ∨ s.rk = 2
    · rw [if_pos h12]; dsimp only
      split_ifs <;> simp [h2]
    · rw [if_neg h12]
      split_ifs <;> simp [h2]
  · unfold mStep
    cases h : s.mode with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ _ => simp

/-- A mode-`0` major step (`hmo : s.mode = 0`) whose result still has learned size `0` (`hnv : (mStep k s v).1.nv = 0`) stays in mode `0` and moves `.cw`. With `ml` the meeting flag `decide (v.agents = k) && !s.mlp`, `s2` the first-phase state `mStepS2 k s v` and `ab` the still-blocked flag `s.ab && (decide (s.t = 0) || v.blocked)`, the result keeps `s2`'s `D`, `f` and `c`, sets `mlp := ml` and `s2.nv = 0`; on a meeting (`ml = true`) it records `lm := s.t`, `hl := true` and `ab := true`, otherwise it keeps `s.lm` and `s.hl` and sets `ab` as above, and the token estimate is not triggered: not (`ml = true` and `s.hl = true` and `ab = true` and `2 < s.t - s.lm`). -/
private theorem mStep_mode0_nv0_all (k : ℕ) (s : PSt) (v : View)
    (hmo : s.mode = 0) (hnv : (mStep k s v).1.nv = 0) :
    let ml : Bool := decide (v.agents = k) && !s.mlp
    let s2 := mStepS2 k s v
    let ab : Bool := s.ab && (decide (s.t = 0) || v.blocked)
    (mStep k s v).1.mode = 0 ∧ (mStep k s v).2 = .cw ∧
    (mStep k s v).1.D = s2.D ∧ (mStep k s v).1.f = s2.f ∧ (mStep k s v).1.c = s2.c ∧
    (mStep k s v).1.mlp = ml ∧ s2.nv = 0 ∧
    (ml = true → (mStep k s v).1.lm = s.t ∧ (mStep k s v).1.hl = true ∧ (mStep k s v).1.ab = true) ∧
    (ml = false → (mStep k s v).1.lm = s.lm ∧ (mStep k s v).1.hl = s.hl ∧ (mStep k s v).1.ab = ab) ∧
    ¬(ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm) := by
  rw [mStep_mode0_unfold k s v hmo] at hnv ⊢
  dsimp only at hnv ⊢
  set ml : Bool := decide (v.agents = k) && !s.mlp
  set s2 := mStepS2 k s v
  set ab : Bool := s.ab && (decide (s.t = 0) || v.blocked)
  set nT := if ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm then (s.t - s.lm) / 2 else 0
  set nv := if s2.nv ≠ 0 then s2.nv else nT
  set s3 := if ml then { s2 with lm := s.t, hl := true, ab := true, nv := nv }
    else { s2 with ab := ab, nv := nv }
  have hnv0 : nv = 0 := by
    by_contra hne
    have h1 : (if nv = 0 then (s3, Move.cw) else if ml = true then tellStart s3 s.t
        else ({ s3 with mode := 1, s := s.t }, Move.cw)).1.nv = nv := by
      rw [if_neg hne]
      split_ifs <;> simp [tellStart, s3] <;> split_ifs <;> rfl
    rw [h1] at hnv; exact hne hnv
  have hs2nv : s2.nv = 0 := by
    by_contra hne
    have : nv = s2.nv := if_pos hne
    omega
  have hnT0 : nT = 0 := by
    have : nv = nT := by simp [nv, hs2nv]
    omega
  have hnoT : ¬(ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm) := by
    rintro ⟨h1, h2, h3, h4⟩
    have : nT = (s.t - s.lm) / 2 := if_pos ⟨h1, h2, h3, h4⟩
    omega
  rw [if_pos hnv0]
  have hs2_lm : s2.lm = s.lm := by unfold s2 mStepS2; split_ifs <;> simp [tokStart, tokMove]
  have hs2_hl : s2.hl = s.hl := by unfold s2 mStepS2; split_ifs <;> simp [tokStart, tokMove]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, hs2nv, ?_, ?_, hnoT⟩
  · cases hml : ml <;> simp [s3, hml, s2, mStepS2_mode, hmo]
  · cases hml : ml <;> simp [s3, hml]
  · cases hml : ml <;> simp [s3, hml]
  · cases hml : ml <;> simp [s3, hml]
  · cases hml : ml <;> simp [s3, hml, s2, mStepS2_mlp, ml]
  · intro hml; simp [s3, hml]
  · intro hml; simp [s3, hml, hs2_lm, hs2_hl]

/-- One step of a major in mode `0` (`hmo`) whose next state still has learned size `0` (`hnv`) stays in mode `0`: with rank `hrk : s.rk ≠ 0`, the step `pStepS k s v` is the major step `mStep`, and a mode-`0` step with next `nv = 0` does not move to mode `1` or enter TellN. -/
private theorem mode_maj_zero_of_nv_zero_step (k : ℕ) (s : PSt) (v : View)
    (hrk : s.rk ≠ 0) (hmo : s.mode = 0) (hnv : (pStepS k s v).1.nv = 0) :
    (pStepS k s v).1.mode = 0 := by
  rw [show pStepS k s v = mStep k s v by simp only [pStepS, hrk, ↓reduceIte]] at hnv ⊢
  exact (mStep_mode0_nv0_all k s v hmo hnv).1

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), a major (`hrk : rk i ≠ 0`) whose decoded state `stOf c t i` still has learned size `0` (`hnv`) is in mode `0`. This is by induction on `t`, using monotonicity of `nv` to carry `nv = 0` backwards and `mode_maj_zero_of_nv_zero_step` for the successor. -/
private theorem mode_maj_zero_of_nv_zero {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {t : ℕ} {i : Fin k} (hrk : rk i ≠ 0) (hnv : (stOf c t i).nv = 0) :
    (stOf c t i).mode = 0 := by
  induction t with
  | zero => simp [stOf_zero hc, hrk]
  | succ t ih =>
    have hnv0 : (stOf c t i).nv = 0 := by
      by_contra h
      exact h (nv_mono hs hc (Nat.le_succ t) h ▸ hnv)
    rw [stOf_succ hs hc] at hnv ⊢
    exact mode_maj_zero_of_nv_zero_step k _ _ (by rw [stOf_rk hs hc]; exact hrk) (ih hnv0) hnv

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), the mode of a major (`hrk : rk i ≠ 0`) is at most `1` at an earlier round `t₁` whenever it is at most `1` at a later round `t₂` (`hle : t₁ ≤ t₂`) and (`hm`) holds at `t₂`: once a major reaches mode at least `2`, `mode_maj_ge_two_step` keeps it there. -/
private theorem mode_maj_le_one_of_le {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) {i : Fin k} (hrk : rk i ≠ 0)
    (hm : (stOf c t₂ i).mode ≤ 1) : (stOf c t₁ i).mode ≤ 1 := by
  by_contra h
  push_neg at h
  have hge : ∀ t, t₁ ≤ t → 2 ≤ (stOf c t i).mode := by
    intro t ht
    induction ht with
    | refl => exact h
    | step _ ih =>
      rw [stOf_succ hs hc]
      exact mode_maj_ge_two_step k _ _ (by rw [stOf_rk hs hc]; exact hrk) ih
  exact absurd (hge t₂ hle) (by omega)

/-- Two decoded states `s₁` and `s₂` agree on every field that matters for a major's future major behaviour: `mode`, `D`, `f`, `c`, `mlp`, `lm`, `hl`, `ab`, `nv`, `s`, `aw` and `pc`. The fields `rk` and `t` are not compared here; callers supply rank and round separately when needed. -/
def SameMaj (s₁ s₂ : PSt) : Prop :=
  s₁.mode = s₂.mode ∧ s₁.D = s₂.D ∧ s₁.f = s₂.f ∧ s₁.c = s₂.c ∧
  s₁.mlp = s₂.mlp ∧ s₁.lm = s₂.lm ∧ s₁.hl = s₂.hl ∧ s₁.ab = s₂.ab ∧
  s₁.nv = s₂.nv ∧ s₁.s = s₂.s ∧ s₁.aw = s₂.aw ∧ s₁.pc = s₂.pc

/-- The first phase `mStepS2` preserves `SameMaj`: if `s₁` and `s₂` satisfy `SameMaj` (`hsame`), have the same round (`ht`), and the views agree on `token` (`htok`) and `agents` (`hag`), and either the round is `0` or the views agree on `blocked` (`hbl`), then `mStepS2 k s₁ v₁` and `mStepS2 k s₂ v₂` satisfy `SameMaj`. -/
private theorem mStepS2_sameMaj (k : ℕ) {s₁ s₂ : PSt} {v₁ v₂ : View}
    (hsame : SameMaj s₁ s₂) (ht : s₁.t = s₂.t)
    (htok : v₁.token = v₂.token) (hag : v₁.agents = v₂.agents)
    (hbl : s₁.t = 0 ∨ v₁.blocked = v₂.blocked) :
    SameMaj (mStepS2 k s₁ v₁) (mStepS2 k s₂ v₂) := by
  obtain ⟨hmode, hD, hf, hc, hmlp, hlm, hhl, hab, hnv, hs, haw, hpc⟩ := hsame
  unfold mStepS2
  rcases hbl with ht0 | hbl
  · have ht2 : s₂.t = 0 := by omega
    simp only [ht0, ht2, ↓reduceIte, htok, hag, hmode, hD, hf, hc, hmlp, hlm, hhl, hab, hnv, hs,
      haw, hpc, tokStart]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [ht, htok, hag, hbl, hmode, hD, hf, hc, hmlp, hlm, hhl, hab, hnv, hs, haw, hpc,
      tokStart, tokMove]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A full major step `mStep` preserves `SameMaj` and the move, provided both states start in mode at most `1` (`hmo`, with `hsame` giving the same mode for `s₂`) and the first step's result still has mode at most `1` (`hnext`). The views must agree on `token` (`htok`) and `agents` (`hag`), and either the round is `0` or they agree on `blocked` (`hbl`); the rounds agree by `ht`. -/
private theorem mStep_sameMaj (k : ℕ) {s₁ s₂ : PSt} {v₁ v₂ : View}
    (hsame : SameMaj s₁ s₂) (ht : s₁.t = s₂.t) (hmo : s₁.mode ≤ 1)
    (htok : v₁.token = v₂.token) (hag : v₁.agents = v₂.agents)
    (hbl : s₁.t = 0 ∨ v₁.blocked = v₂.blocked)
    (hnext : (mStep k s₁ v₁).1.mode ≤ 1) :
    SameMaj (mStep k s₁ v₁).1 (mStep k s₂ v₂).1 ∧ (mStep k s₁ v₁).2 = (mStep k s₂ v₂).2 := by
  obtain ⟨hmode, hD, hf, hc, hmlp, hlm, hhl, hab, hnv, hs, haw, hpc⟩ := hsame
  obtain hm0 | hm1 : s₁.mode = 0 ∨ s₁.mode = 1 := by omega
  · have hm0' : s₂.mode = 0 := by omega
    have hs2 := mStepS2_sameMaj k ⟨hmode, hD, hf, hc, hmlp, hlm, hhl, hab, hnv, hs, haw, hpc⟩ ht htok hag hbl
    rw [mStep_mode0_unfold k s₁ v₁ hm0] at hnext ⊢
    rw [mStep_mode0_unfold k s₂ v₂ hm0']
    dsimp only at hnext ⊢
    have hml_eq : (decide (v₁.agents = k) && !s₁.mlp) = (decide (v₂.agents = k) && !s₂.mlp) := by
      rw [hag, hmlp]
    have hab_eq : (s₁.ab && (decide (s₁.t = 0) || v₁.blocked)) =
        (s₂.ab && (decide (s₂.t = 0) || v₂.blocked)) := by
      rcases hbl with ht0 | hbl
      · have ht2 : s₂.t = 0 := by omega
        simp [ht0, ht2, hab]
      · simp [ht, hbl, hab]
    have hs2_nv : (mStepS2 k s₁ v₁).nv = (mStepS2 k s₂ v₂).nv := hs2.2.2.2.2.2.2.2.2.1
    rw [hml_eq, hab_eq, ht, hhl, hlm, hs2_nv] at hnext ⊢
    set ml : Bool := decide (v₂.agents = k) && !s₂.mlp
    set ab : Bool := s₂.ab && (decide (s₂.t = 0) || v₂.blocked)
    set nT := if ml = true ∧ s₂.hl = true ∧ ab = true ∧ 2 < s₂.t - s₂.lm then (s₂.t - s₂.lm) / 2 else 0
    set nv := if (mStepS2 k s₂ v₂).nv ≠ 0 then (mStepS2 k s₂ v₂).nv else nT
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := hs2
    by_cases hnv0 : nv = 0
    · simp only [hnv0, ↓reduceIte] at hnext ⊢
      cases hml : ml <;>
        simp [hml, SameMaj, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
    · simp only [hnv0, ↓reduceIte] at hnext ⊢
      cases hml : ml
      · simp only [hml, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
        simp [SameMaj, b2, b3, b4, b5, b6, b7, b8, b9, b11, b12]
      · simp [hml, tellStart] at hnext
  · have hm1' : s₂.mode = 1 := by omega
    rw [mStep_mode1_unfold k s₁ v₁ hm1] at hnext ⊢
    rw [mStep_mode1_unfold k s₂ v₂ hm1']
    dsimp only at hnext ⊢
    have hml_eq : (decide (v₁.agents = k) && !s₁.mlp) = (decide (v₂.agents = k) && !s₂.mlp) := by
      rw [hag, hmlp]
    rw [hml_eq, ht, hs, hnv] at hnext ⊢
    cases hml : (decide (v₂.agents = k) && !s₂.mlp)
    · simp only [hml, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
      by_cases hlt : s₂.t < s₂.s + Ttell s₂.nv
      · simp only [hlt, ↓reduceIte]
        simp [SameMaj, hmode, hD, hf, hc, hlm, hhl, hab, hnv, hs, haw, hpc, hml_eq, hml]
      · simp only [hlt, ↓reduceIte]
        simp [SameMaj, hmode, hD, hf, hc, hlm, hhl, hab, hnv, hs, haw, hpc, hml_eq, hml]
    · simp [hml, tellStart] at hnext

/-- Lockstep of the majors in a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`): fixing a reference major `i1` (`hrk1 : rk i1 ≠ 0`), whenever `(stOf c t i1).mode ≤ 1`, every other major `j` (`rk j ≠ 0`) is at the same position as `i1`, its decoded state satisfies `SameMaj` with that of `i1`, and for `1 ≤ t` the two agents have the same `blocked` flag at round `t`. -/
private theorem lockstep {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i1 : Fin k} (hrk1 : rk i1 ≠ 0) :
    ∀ t, (stOf c t i1).mode ≤ 1 →
      ∀ j : Fin k, rk j ≠ 0 →
        (c t).pos j = (c t).pos i1 ∧ SameMaj (stOf c t j) (stOf c t i1) ∧
          (1 ≤ t → (c t).blocked j = (c t).blocked i1) := by
  intro t
  induction t with
  | zero =>
    intro _ j hrkj
    refine ⟨by rw [pos_zero hc, pos_zero hc], ?_, by omega⟩
    simp [stOf_zero hc, hrkj, hrk1, SameMaj]
  | succ t ih =>
    intro hm1 j hrkj
    have hm0 : (stOf c t i1).mode ≤ 1 := mode_maj_le_one_of_le hs hc (Nat.le_succ t) hrk1 hm1
    obtain ⟨hpos, hsame, hbl⟩ := ih hm0 j hrkj
    have hstep1 : pStepS k (stOf c t i1) (viewOf home (c t) i1) =
        mStep k (stOf c t i1) (viewOf home (c t) i1) := by
      simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hstepj : pStepS k (stOf c t j) (viewOf home (c t) j) =
        mStep k (stOf c t j) (viewOf home (c t) j) := by
      simp only [pStepS, stOf_rk hs hc, hrkj, ↓reduceIte]
    have hnext : (mStep k (stOf c t i1) (viewOf home (c t) i1)).1.mode ≤ 1 := by
      rw [← hstep1, ← stOf_succ hs hc]; exact hm1
    have htok : (viewOf home (c t) i1).token = (viewOf home (c t) j).token := by
      simp [viewOf, hpos]
    have hag : (viewOf home (c t) i1).agents = (viewOf home (c t) j).agents := by
      simp [viewOf, hpos]
    have hbl' : (stOf c t i1).t = 0 ∨ (viewOf home (c t) i1).blocked = (viewOf home (c t) j).blocked := by
      rw [stOf_t hs hc]
      rcases Nat.eq_zero_or_pos t with rfl | htpos
      · exact Or.inl rfl
      · exact Or.inr (by simp [viewOf, hbl htpos])
    have hsame' : SameMaj (stOf c t i1) (stOf c t j) := by
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsame
      exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm,
        a10.symm, a11.symm, a12.symm⟩
    obtain ⟨hsame_next, hmv_next⟩ :=
      mStep_sameMaj k hsame' (by rw [stOf_t hs hc, stOf_t hs hc]) hm0 htok hag hbl' hnext
    have hpos_next : (c (t + 1)).pos j = (c (t + 1)).pos i1 := by
      rw [pos_succ hs hc, pos_succ hs hc, hstepj, hstep1, hpos, hmv_next]
    refine ⟨hpos_next, ?_, ?_⟩
    · rw [stOf_succ hs hc, stOf_succ hs hc, hstepj, hstep1]
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hsame_next
      exact ⟨a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm, a7.symm, a8.symm, a9.symm,
        a10.symm, a11.symm, a12.symm⟩
    · intro _
      rw [blocked_succ hs hc, blocked_succ hs hc, hstepj, hstep1, hmv_next, hpos_next, hpos]

/-- In a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`), with `i0` the unique minor (`hrk0 : rk i0 = 0`) and `i1` a major (`hrk1 : rk i1 ≠ 0`) whose mode is at most `1` (`hm`) at round `t`: the view of `i1` counts `k` agents (`(viewOf home (c t) i1).agents = k`) exactly when `i0` and `i1` are at the same position, and the same holds for the view of `i0`; if the two positions differ, the view of `i0` counts exactly `1` agent (only `i0` itself). -/
private theorem agents_eq_k_iff {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {t : ℕ} (hm : (stOf c t i1).mode ≤ 1) :
    ((viewOf home (c t) i1).agents = k ↔ (c t).pos i0 = (c t).pos i1) ∧
    ((viewOf home (c t) i0).agents = k ↔ (c t).pos i0 = (c t).pos i1) ∧
    ((c t).pos i0 ≠ (c t).pos i1 → (viewOf home (c t) i0).agents = 1) := by
  have hlock := lockstep hs hc hrk1 t hm
  have huniq : ∀ j : Fin k, rk j = 0 → j = i0 := fun j hj => hs.2.2.2.2.1 (hj.trans hrk0.symm)
  have hcard1 : (Finset.univ.filter fun j => (c t).pos j = (c t).pos i1).card = k ↔
      (c t).pos i0 = (c t).pos i1 := by
    constructor
    · intro hcard
      have hall : Finset.univ.filter (fun j => (c t).pos j = (c t).pos i1) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact hcard)
      have hmem : i0 ∈ Finset.univ.filter (fun j => (c t).pos j = (c t).pos i1) := by
        rw [hall]; exact Finset.mem_univ _
      exact (Finset.mem_filter.1 hmem).2
    · intro heq
      have hall : Finset.univ.filter (fun j => (c t).pos j = (c t).pos i1) = Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hj : rk j = 0
        · rw [huniq j hj]; exact heq
        · exact (hlock j hj).1
      rw [hall, Finset.card_univ, Fintype.card_fin]
  have hcard0_ne : (c t).pos i0 ≠ (c t).pos i1 →
      (Finset.univ.filter fun j => (c t).pos j = (c t).pos i0).card = 1 := by
    intro hne
    have hsing : (Finset.univ.filter fun j => (c t).pos j = (c t).pos i0) = {i0} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hp
        by_contra hji
        have hrkj : rk j ≠ 0 := fun h0 => hji (huniq j h0)
        exact hne (hp.symm.trans (hlock j hrkj).1)
      · rintro rfl; rfl
    rw [hsing, Finset.card_singleton]
  refine ⟨hcard1, ?_, hcard0_ne⟩
  constructor
  · intro hcard
    by_contra hne
    have h1 := hcard0_ne hne
    have hk4 : 4 ≤ k := hs.2.1
    change (Finset.univ.filter fun j => (c t).pos j = (c t).pos i0).card = k at hcard
    omega
  · intro heq
    change (Finset.univ.filter fun j => (c t).pos j = (c t).pos i0).card = k
    rw [heq]
    exact hcard1.2 heq

/-- Before the deadline `DW n`, no agent `i` in a run `c` satisfying `StartOk` (`hs`) and `IsRun` (`hc`) and soundness (`hsound`) can simultaneously have learned a nonzero size (`(stOf c t i).nv ≠ 0`), reached that size's deadline (`DW (stOf c t i).nv ≤ (stOf c t i).t`), and be in mode at most `2`: soundness forces `(stOf c t i).nv = n` and `stOf_t` gives `(stOf c t i).t = t`, contradicting `ht : t < DW n`. -/
private theorem minor_not_stopped {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {t : ℕ} (ht : t < DW n) (i : Fin k) :
    ¬((stOf c t i).nv ≠ 0 ∧ DW (stOf c t i).nv ≤ (stOf c t i).t ∧ (stOf c t i).mode ≤ 2) := by
  rintro ⟨hnv, hdw, _⟩
  rw [nv_eq_n hsound hnv, stOf_t hs hc] at hdw
  omega

/-- Minor/major mode invariant before `DW n`: for every `t` with `t < DW n` and `(stOf c t i1).mode ≤ 1` (where `i0` is the minor, `hrk0`, and `i1` a major, `hrk1`), in a run `c` satisfying `StartOk` (`hs`), `IsRun` (`hc`) and soundness (`hsound`), the minor's decoded mode is at most `2`; if the major's `mlp` flag is `true`, the minor is in mode `2`; and if the minor is in mode `2` and the two agents are at the same position, the major's `mlp` flag is `true`. -/
private theorem minor_mode_mlp_inv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0) :
    ∀ t, t < DW n → (stOf c t i1).mode ≤ 1 →
      (stOf c t i0).mode ≤ 2 ∧
      ((stOf c t i1).mlp = true → (stOf c t i0).mode = 2) ∧
      ((stOf c t i0).mode = 2 → (c t).pos i0 = (c t).pos i1 → (stOf c t i1).mlp = true) := by
  intro t
  induction t with
  | zero =>
    intro _ _
    simp [stOf_zero hc, hrk0, hrk1]
  | succ t ih =>
    intro ht1 hm1
    have ht0 : t < DW n := by omega
    have hm0 : (stOf c t i1).mode ≤ 1 := mode_maj_le_one_of_le hs hc (Nat.le_succ t) hrk1 hm1
    obtain ⟨hwm, hmlp_imp, hm2_imp⟩ := ih ht0 hm0
    have hnostop := minor_not_stopped hs hc hsound ht0 i0
    have hag := agents_eq_k_iff hs hc hrk0 hrk1 hm0
    have hstep0 : stOf c (t + 1) i0 = (wStep k (stOf c t i0) (viewOf home (c t) i0)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
    have hstep1 : stOf c (t + 1) i1 = (mStep k (stOf c t i1) (viewOf home (c t) i1)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hmlp_next : (stOf c (t + 1) i1).mlp =
        (decide ((viewOf home (c t) i1).agents = k) && !(stOf c t i1).mlp) := by
      rw [hstep1]
      have hmo' : (stOf c t i1).mode = 0 ∨ (stOf c t i1).mode = 1 := by omega
      rcases hmo' with h0 | h1
      · rw [mStep_mode0_unfold k _ _ h0]; dsimp only
        split_ifs <;> simp [tellStart, mStepS2_mlp]
      · rw [mStep_mode1_unfold k _ _ h1]; dsimp only
        split_ifs <;> simp [tellStart]
    have hnot_tell : ¬(2 ≤ (viewOf home (c t) i0).agents ∧ (viewOf home (c t) i0).agents < k) := by
      by_cases hp : (c t).pos i0 = (c t).pos i1
      · rw [hag.2.1.2 hp]; omega
      · rw [hag.2.2 hp]; omega
    have hwm_next : (stOf c (t + 1) i0).mode ≤ 2 := by
      rw [hstep0]; unfold wStep; rw [if_neg hnostop]
      obtain h0 | h1 | h2 : (stOf c t i0).mode = 0 ∨ (stOf c t i0).mode = 1 ∨
          (stOf c t i0).mode = 2 := by omega
      · simp only [h0]; split_ifs <;> simp [tokStart, tokMove]
      · simp only [h1]; split_ifs <;> simp [tokStart, tokMove]
      · simp only [h2, hnot_tell, ↓reduceIte, tokStart]; omega
    refine ⟨hwm_next, ?_, ?_⟩
    · intro hmlp
      rw [hmlp_next, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hmlp
      have hpos : (c t).pos i0 = (c t).pos i1 := hag.1.1 hmlp.1
      have hmlpf : (stOf c t i1).mlp = false := hmlp.2
      have hne2 : (stOf c t i0).mode ≠ 2 := fun h2 => by
        have := hm2_imp h2 hpos
        rw [this] at hmlpf; exact Bool.noConfusion hmlpf
      rw [hstep0]; unfold wStep; rw [if_neg hnostop]
      obtain h0 | h1 : (stOf c t i0).mode = 0 ∨ (stOf c t i0).mode = 1 := by omega
      · simp only [h0, hag.2.1.2 hpos, ↓reduceIte]
      · simp only [h1, hag.2.1.2 hpos, ↓reduceIte]
    · intro h2 _
      have hne2_prev : (stOf c t i0).mode ≠ 2 := by
        intro h2p
        rw [hstep0] at h2
        generalize hs0 : stOf c t i0 = s0 at h2 h2p hnostop
        unfold wStep at h2; rw [if_neg hnostop] at h2
        simp only [h2p, hnot_tell, ↓reduceIte, tokStart] at h2
        omega
      have hpos : (c t).pos i0 = (c t).pos i1 := by
        rw [hstep0] at h2
        generalize hs0 : stOf c t i0 = s0 at h2 hwm hne2_prev hnostop
        unfold wStep at h2; rw [if_neg hnostop] at h2
        obtain h0 | h1 : s0.mode = 0 ∨ s0.mode = 1 := by omega
        · simp only [h0] at h2
          by_cases hk : (viewOf home (c t) i0).agents = k
          · exact hag.2.1.1 hk
          · simp only [hk, ↓reduceIte] at h2
            cases hbl : (viewOf home (c t) i0).blocked
            · simp only [hbl, Bool.false_eq_true, ↓reduceIte, tokMove] at h2; omega
            · simp only [hbl, ↓reduceIte, tokStart] at h2; omega
        · simp only [h1] at h2
          by_cases hk : (viewOf home (c t) i0).agents = k
          · exact hag.2.1.1 hk
          · simp only [hk, ↓reduceIte] at h2
            cases hbl : (viewOf home (c t) i0).blocked
            · simp only [hbl, Bool.false_eq_true, ↓reduceIte, tokMove] at h2; omega
            · simp only [hbl, ↓reduceIte] at h2; omega
      have hmlpf : (stOf c t i1).mlp = false := by
        cases h : (stOf c t i1).mlp
        · rfl
        · exact absurd (hmlp_imp h) hne2_prev
      rw [hmlp_next, hag.1.2 hpos, hmlpf]
      simp

/-! ## 4. Unified token-sweep invariant (`TokInv`) and `D ≤ 2n - 2` bound -/

/-- Token-sweep invariant for a state `s` sweeping in direction `σ` from a start `y` to the current position `p`: `p = y + σ * (s.D : ZMod n)`, so `s.D` counts the steps taken; `s.c` is the number of sweep positions `y + σ * d` for `d < s.D + 1` that are homes of some agent; if `s.c = 0` then `s.f = 0`; if `s.c ≠ 0` then `s.f ≤ s.D`, the position `y + σ * (s.f : ZMod n)` is occupied by a home, and no earlier sweep position is; and if `s.nv = 0` then `s.c ≤ k`. -/
def TokInv {n k : ℕ} (home : Fin k → ZMod n) (σ : ZMod n) (p : ZMod n) (s : PSt) : Prop :=
  ∃ y : ZMod n,
    p = y + σ * (s.D : ZMod n) ∧
    s.c = ((Finset.range (s.D + 1)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n)).card ∧
    (s.c = 0 → s.f = 0) ∧
    (s.c ≠ 0 → s.f ≤ s.D ∧ (∃ j, home j = y + σ * (s.f : ZMod n)) ∧
      ∀ d < s.f, ¬∃ j, home j = y + σ * (d : ZMod n)) ∧
    (s.nv = 0 → s.c ≤ k)

/-- Transferring `TokInv home σ p` from `s₁` to `s₂`: if it holds for `s₁` (`h`), and `s₂` agrees with `s₁` on `D` (`hD`), `f` (`hf`) and `c` (`hc`), with the implication that `s₂.nv = 0` gives `s₁.nv = 0` (`hnv`), then it holds for `s₂` with the same witness `y`. -/
private theorem tokInv_congr {n k : ℕ} {home : Fin k → ZMod n} {σ p : ZMod n} {s₁ s₂ : PSt}
    (h : TokInv home σ p s₁) (hD : s₂.D = s₁.D) (hf : s₂.f = s₁.f) (hc : s₂.c = s₁.c)
    (hnv : s₂.nv = 0 → s₁.nv = 0) : TokInv home σ p s₂ := by
  obtain ⟨y, hp, hcc, hf0, hfne, hck⟩ := h
  exact ⟨y, by rwa [hD], by rwa [hc, hD], by rw [hc, hf]; exact hf0,
    by rw [hc, hf, hD]; exact hfne, fun h2 => by rw [hc]; exact hck (hnv h2)⟩

private theorem tokInv_start {n k : ℕ} {home : Fin k → ZMod n} (hk : 4 ≤ k)
    (σ p : ZMod n) (s : PSt) :
    TokInv home σ p (tokStart (decide (∃ j, home j = p)) s) := by
  refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
  · simp [tokStart]
  · simp only [tokStart, Finset.range_one]
    by_cases h : ∃ j, home j = p <;> simp [h, Finset.filter_singleton]
  · simp [tokStart]
  · simp only [tokStart]
    intro hc
    have h : ∃ j, home j = p := by by_contra h; simp [h] at hc
    exact ⟨le_rfl, by simpa using h, fun d hd => by omega⟩
  · simp only [tokStart]
    intro _
    split_ifs <;> omega

private theorem tokInv_move {n k : ℕ} {home : Fin k → ZMod n} (hk : 4 ≤ k)
    {σ p : ZMod n} {s : PSt} (hinv : TokInv home σ p s) (hnv : s.nv = 0) :
    TokInv home σ (p + σ) (tokMove k (decide (∃ j, home j = p + σ)) s) := by
  obtain ⟨y, hp, hc, hf0, hfne, hck⟩ := hinv
  have hp' : p + σ = y + σ * ((s.D + 1 : ℕ) : ZMod n) := by
    rw [hp]; push_cast; ring
  have hfilt : ((Finset.range (s.D + 2)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n)).card =
      if (∃ j, home j = p + σ) then s.c + 1 else s.c := by
    rw [Finset.range_add_one, Finset.filter_insert, ← hp']
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), hc]
    · exact hc.symm
  refine ⟨y, hp', ?_, ?_, ?_, ?_⟩
  · simp only [tokMove, hfilt]
    by_cases h : ∃ j, home j = p + σ <;> simp [h]
  · simp only [tokMove]
    intro hc'
    by_cases h : ∃ j, home j = p + σ
    · simp only [h, decide_true, ↓reduceIte] at hc'
      omega
    · simp only [h, decide_false, Bool.false_eq_true, false_and, ↓reduceIte] at hc' ⊢
      exact hf0 hc'
  · simp only [tokMove]
    intro hc'
    by_cases h0 : s.c = 0
    · have htok : ∃ j, home j = p + σ := by
        by_contra h; simp [h, h0] at hc'
      have hcond : (decide (∃ j, home j = p + σ) = true ∧ s.c = 0) := ⟨by simp [htok], h0⟩
      simp only [hcond, ↓reduceIte]
      refine ⟨le_rfl, hp' ▸ htok, ?_⟩
      intro d hd htokd
      have hmem : d ∈ (Finset.range (s.D + 1)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n) :=
        Finset.mem_filter.2 ⟨Finset.mem_range.2 hd, htokd⟩
      have hpos : 0 < ((Finset.range (s.D + 1)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n)).card :=
        Finset.card_pos.2 ⟨d, hmem⟩
      omega
    · obtain ⟨hfle, hftok, hfmin⟩ := hfne h0
      have hcond : ¬(decide (∃ j, home j = p + σ) = true ∧ s.c = 0) := by simp [h0]
      simp only [hcond, ↓reduceIte]
      exact ⟨by omega, hftok, hfmin⟩
  · simp only [tokMove]
    intro hnv'
    have hle := hck hnv
    by_cases h : ∃ j, home j = p + σ
    · simp only [h, decide_true, ↓reduceIte] at hnv' ⊢
      by_cases hck1 : s.c + 1 = k + 1
      · have hne0 : s.c ≠ 0 := by omega
        obtain ⟨hfle, _, _⟩ := hfne hne0
        simp only [hnv, true_and, hck1, ↓reduceIte] at hnv'
        omega
      · omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hle

private theorem tokInv_D_le {n k : ℕ} {home : Fin k → ZMod n} {rk : Fin k → ℕ}
    (hs : StartOk n k home rk) {σ : ZMod n} (hσ : σ = 1 ∨ σ = -1)
    {p : ZMod n} {s : PSt} (hinv : TokInv home σ p s) (hnv : s.nv = 0) :
    s.D ≤ 2 * n - 2 := by
  classical
  obtain ⟨hn, hk, hkn, hh, _, _⟩ := hs
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨y, _, hc, _, hfne, hck⟩ := hinv
  have hle : s.c ≤ k := hck hnv
  by_contra hD
  push_neg at hD
  have hDge : 2 * n - 1 ≤ s.D := by omega
  have hper0 := KnowsKT5GTokens.tok_period home hh y σ hσ 0
  have hsub0 : (Finset.range n).filter (fun d => ∃ j, home j = y + σ * ((0 + d : ℕ) : ZMod n)) ⊆
      (Finset.range (s.D + 1)).filter (fun d => ∃ j, home j = y + σ * (d : ZMod n)) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hd ⊢
    exact ⟨by omega, hd.2⟩
  have hcge : k ≤ s.c := by
    rw [hc]
    calc k = ((Finset.range n).filter fun d => ∃ j, home j = y + σ * ((0 + d : ℕ) : ZMod n)).card := hper0.symm
      _ ≤ ((Finset.range (s.D + 1)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n)).card := by
        convert Finset.card_le_card hsub0
  have hcne : s.c ≠ 0 := by omega
  obtain ⟨_, hftok, hfmin⟩ := hfne hcne
  have hflt : s.f < n := by
    have hpos : 0 < ((Finset.range n).filter fun d => ∃ j, home j = y + σ * ((0 + d : ℕ) : ZMod n)).card := by
      rw [hper0]; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.1 hpos
    simp only [Finset.mem_filter, Finset.mem_range, zero_add] at hd
    by_contra hge
    exact hfmin d (by omega) hd.2
  let S1 := ((Finset.range n).filter fun d => ∃ j, home j = y + σ * ((s.f + d : ℕ) : ZMod n)).image
    (fun d => s.f + d)
  have hS1_card : S1.card = k := by
    rw [Finset.card_image_of_injective _ (add_right_injective s.f),
      KnowsKT5GTokens.tok_period home hh y σ hσ s.f]
  have hnotmem : s.f + n ∉ S1 := by
    simp only [S1, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    rintro ⟨d, ⟨hd, _⟩, heq⟩
    omega
  have hsub1 : insert (s.f + n) S1 ⊆
      (Finset.range (s.D + 1)).filter (fun d => ∃ j, home j = y + σ * (d : ZMod n)) := by
    intro d hd
    simp only [Finset.mem_insert, S1, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hd ⊢
    rcases hd with rfl | ⟨d', ⟨hd', htok'⟩, rfl⟩
    · refine ⟨by omega, ?_⟩
      obtain ⟨j, hj⟩ := hftok
      refine ⟨j, ?_⟩
      rw [hj]; push_cast; rw [ZMod.natCast_self, add_zero]
    · exact ⟨by omega, htok'⟩
  have hcard1 : k + 1 ≤ s.c := by
    rw [hc]
    calc k + 1 = (insert (s.f + n) S1).card := by rw [Finset.card_insert_of_notMem hnotmem, hS1_card]
      _ ≤ ((Finset.range (s.D + 1)).filter fun (d : ℕ) => ∃ j, home j = y + σ * (d : ZMod n)).card := by
        convert Finset.card_le_card hsub1
  omega

private theorem maj_tokInv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i1 : Fin k} (hrk1 : rk i1 ≠ 0) :
    ∀ t, 1 ≤ t → (stOf c t i1).nv = 0 →
      TokInv home 1 (if (c t).blocked i1 then (c t).pos i1 else (c t).pos i1 - 1) (stOf c t i1) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro hnv1
    have hnv0 : (stOf c t i1).nv = 0 := by
      by_contra h; exact h (nv_mono hs hc (Nat.le_succ t) h ▸ hnv1)
    have hmo0 : (stOf c t i1).mode = 0 := mode_maj_zero_of_nv_zero hs hc hrk1 hnv0
    have hstep1 : pStepS k (stOf c t i1) (viewOf home (c t) i1) =
        mStep k (stOf c t i1) (viewOf home (c t) i1) := by
      simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hst : stOf c (t + 1) i1 = (mStep k (stOf c t i1) (viewOf home (c t) i1)).1 := by
      rw [stOf_succ hs hc, hstep1]
    have hall := mStep_mode0_nv0_all k (stOf c t i1) (viewOf home (c t) i1) hmo0 (hst ▸ hnv1)
    have hmv : (pStepS k (stOf c t i1) (viewOf home (c t) i1)).2 = .cw := by
      rw [hstep1]; exact hall.2.1
    have hpos_rel : (if (c (t + 1)).blocked i1 then (c (t + 1)).pos i1 else (c (t + 1)).pos i1 - 1) =
        (c t).pos i1 := by
      rw [blocked_succ hs hc, pos_succ hs hc, hmv]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, moveResult]
      by_cases he : e t = some ((c t).pos i1)
      · simp [he]
      · simp [he, zmod_add_one_ne hs.1]
    rw [hpos_rel]
    have hD : (stOf c (t + 1) i1).D = (mStepS2 k (stOf c t i1) (viewOf home (c t) i1)).D := hst ▸ hall.2.2.1
    have hf : (stOf c (t + 1) i1).f = (mStepS2 k (stOf c t i1) (viewOf home (c t) i1)).f := hst ▸ hall.2.2.2.1
    have hcc : (stOf c (t + 1) i1).c = (mStepS2 k (stOf c t i1) (viewOf home (c t) i1)).c := hst ▸ hall.2.2.2.2.1
    have hs2nv : (mStepS2 k (stOf c t i1) (viewOf home (c t) i1)).nv = 0 := hall.2.2.2.2.2.2.1
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hts := tokInv_start (home := home) hs.2.1 1 ((c 0).pos i1) (stOf c 0 i1)
      apply tokInv_congr hts
      · rw [hD]; unfold mStepS2; simp [stOf_t hs hc, tokStart]
      · rw [hf]; unfold mStepS2; simp [stOf_t hs hc, tokStart]
      · rw [hcc]; unfold mStepS2; simp [stOf_t hs hc, tokStart, viewOf]
      · intro _; simp [tokStart, hnv0]
    · have hprev := ih htpos hnv0
      have htne : (stOf c t i1).t ≠ 0 := by rw [stOf_t hs hc]; omega
      by_cases hbl : (c t).blocked i1 = true
      · have hprev' : TokInv home 1 ((c t).pos i1) (stOf c t i1) := by simpa [hbl] using hprev
        have hblv : (viewOf home (c t) i1).blocked = true := hbl
        apply tokInv_congr hprev'
        · rw [hD]; unfold mStepS2; simp [htne, hblv]
        · rw [hf]; unfold mStepS2; simp [htne, hblv]
        · rw [hcc]; unfold mStepS2; simp [htne, hblv]
        · intro _; exact hnv0
      · have hblf : (c t).blocked i1 = false := Bool.eq_false_iff.2 hbl
        have hblv : (viewOf home (c t) i1).blocked = false := hblf
        have hprev' : TokInv home 1 ((c t).pos i1 - 1) (stOf c t i1) := by simpa [hblf] using hprev
        have hmove := tokInv_move hs.2.1 hprev' hnv0
        rw [sub_add_cancel] at hmove
        have hs2_eq := mStepS2_of_pos_unblocked k (stOf c t i1) (viewOf home (c t) i1) htne hblv
        generalize hs_t : stOf c t i1 = s_t at hD hf hcc hs2nv hmove hs2_eq
        apply tokInv_congr hmove
        · rw [hD, hs2_eq]; rfl
        · rw [hf, hs2_eq]; rfl
        · rw [hcc, hs2_eq]; rfl
        · intro _
          rw [← hs2nv, hs2_eq]
          rfl

private theorem minor_tokInv {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0) :
    ∀ t, 1 ≤ t → t < DW n → (stOf c t i1).mode ≤ 1 → (stOf c t i0).nv = 0 →
      ((stOf c t i0).mode = 0 →
        TokInv home (-1) (if (c t).blocked i0 then (c t).pos i0 else (c t).pos i0 + 1) (stOf c t i0)) ∧
      ((stOf c t i0).mode = 1 →
        TokInv home 1 (if (c t).blocked i0 then (c t).pos i0 else (c t).pos i0 - 1) (stOf c t i0)) := by
  intro t ht
  induction t with
  | zero => omega
  | succ t ih =>
    intro htdw hm1 hnv1
    have ht0dw : t < DW n := by omega
    have hm0 : (stOf c t i1).mode ≤ 1 := mode_maj_le_one_of_le hs hc (Nat.le_succ t) hrk1 hm1
    have hnv0 : (stOf c t i0).nv = 0 := by
      by_contra h; exact h (nv_mono hs hc (Nat.le_succ t) h ▸ hnv1)
    have hnostop := minor_not_stopped hs hc hsound ht0dw i0
    have hstep0 : pStepS k (stOf c t i0) (viewOf home (c t) i0) =
        wStep k (stOf c t i0) (viewOf home (c t) i0) := by
      simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
    have hst : stOf c (t + 1) i0 = (wStep k (stOf c t i0) (viewOf home (c t) i0)).1 := by
      rw [stOf_succ hs hc, hstep0]
    have hwm := (minor_mode_mlp_inv hs hc hsound hrk0 hrk1 t ht0dw hm0).1
    have hag := agents_eq_k_iff hs hc hrk0 hrk1 hm0
    have hnot_tell : ¬(2 ≤ (viewOf home (c t) i0).agents ∧ (viewOf home (c t) i0).agents < k) := by
      by_cases hp : (c t).pos i0 = (c t).pos i1
      · rw [hag.2.1.2 hp]; omega
      · rw [hag.2.2 hp]; omega
    have hpos_ccw : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .ccw →
        (if (c (t + 1)).blocked i0 then (c (t + 1)).pos i0 else (c (t + 1)).pos i0 + 1) = (c t).pos i0 := by
      intro hmv
      rw [blocked_succ hs hc, pos_succ hs hc, hmv]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, moveResult, false_or]
      by_cases he : e t = some ((c t).pos i0 - 1)
      · simp [he]
      · simp [he, zmod_sub_one_ne hs.1]
    have hpos_cw : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .cw →
        (if (c (t + 1)).blocked i0 then (c (t + 1)).pos i0 else (c (t + 1)).pos i0 - 1) = (c t).pos i0 := by
      intro hmv
      rw [blocked_succ hs hc, pos_succ hs hc, hmv]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, moveResult]
      by_cases he : e t = some ((c t).pos i0)
      · simp [he]
      · simp [he, zmod_add_one_ne hs.1]
    rcases Nat.eq_zero_or_pos t with rfl | htpos
    · have hmode1 : (stOf c (0 + 1) i0).mode = 2 := by
        rw [hst]; unfold wStep; rw [if_neg hnostop]
        have h0 : (stOf c 0 i0).mode = 1 := by simp [stOf_zero hc, hrk0]
        have hp0 : (c 0).pos i0 = (c 0).pos i1 := by rw [pos_zero hc, pos_zero hc]
        have hag0 : (viewOf home (c 0) i0).agents = k := hag.2.1.2 hp0
        simp (config := {zeta := false}) only [h0, hag0, ↓reduceIte]
      exact ⟨fun h => by rw [hmode1] at h; omega, fun h => by rw [hmode1] at h; omega⟩
    · obtain ⟨ih0, ih1⟩ := ih htpos ht0dw hm0 hnv0
      generalize hs0 : stOf c t i0 = s0 at hst hstep0 hwm hnostop hnv0 ih0 ih1 hpos_ccw hpos_cw
      constructor
      · intro hmo_next
        obtain h0 | h1 | h2 : s0.mode = 0 ∨ s0.mode = 1 ∨ s0.mode = 2 := by omega
        · have hagnk : (viewOf home (c t) i0).agents ≠ k := by
            intro hk; rw [hst] at hmo_next
            unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
            simp only [h0, hk, ↓reduceIte] at hmo_next; omega
          have hblf : (c t).blocked i0 = false := by
            cases hbl : (c t).blocked i0
            · rfl
            · have hblv : (viewOf home (c t) i0).blocked = true := hbl
              rw [hst] at hmo_next
              unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
              simp only [h0, hagnk, ↓reduceIte, hblv, tokStart] at hmo_next; omega
          have hblv : (viewOf home (c t) i0).blocked = false := hblf
          have hmv : (pStepS k s0 (viewOf home (c t) i0)).2 = .ccw := by
            rw [hstep0]; unfold wStep; rw [if_neg hnostop]
            simp only [h0, hagnk, ↓reduceIte, hblv, Bool.false_eq_true]
          rw [hpos_ccw hmv]
          have hprev' : TokInv home (-1) ((c t).pos i0 + 1) s0 := by
            simpa [hblf] using ih0 h0
          have hmove := tokInv_move hs.2.1 hprev' hnv0
          have hadd : (c t).pos i0 + 1 + -1 = (c t).pos i0 := by ring
          rw [hadd] at hmove
          let s1 : PSt := { s0 with t := s0.t + 1 }
          have hst_eq : stOf c (t + 1) i0 = tokMove k (viewOf home (c t) i0).token s1 := by
            rw [hst]; unfold wStep; rw [if_neg hnostop]
            simp only [h0, hagnk, ↓reduceIte, hblv, Bool.false_eq_true, s1]
          apply tokInv_congr hmove
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · intro h; rw [hst_eq] at h; exact h
        · rw [hst] at hmo_next
          unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
          simp only [h1] at hmo_next
          by_cases hk : (viewOf home (c t) i0).agents = k
          · simp only [hk, ↓reduceIte] at hmo_next; omega
          · simp only [hk, ↓reduceIte] at hmo_next
            cases hbl : (viewOf home (c t) i0).blocked
            · simp only [hbl, Bool.false_eq_true, ↓reduceIte, tokMove] at hmo_next; omega
            · simp only [hbl, ↓reduceIte] at hmo_next; omega
        · have hmv : (pStepS k s0 (viewOf home (c t) i0)).2 = .ccw := by
            rw [hstep0]; unfold wStep; rw [if_neg hnostop]
            simp only [h2, hnot_tell, ↓reduceIte]
          rw [hpos_ccw hmv]
          have hts := tokInv_start (home := home) hs.2.1 (-1) ((c t).pos i0) s0
          let s1 : PSt := { s0 with t := s0.t + 1 }
          let s2 : PSt := tokStart (viewOf home (c t) i0).token s1
          have hst_eq : stOf c (t + 1) i0 = { s2 with mode := 0 } := by
            rw [hst]; unfold wStep; rw [if_neg hnostop]
            simp only [h2, hnot_tell, ↓reduceIte, s2, s1]
          apply tokInv_congr hts
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · intro _; exact hnv0
      · intro hmo_next
        obtain h0 | h1 | h2 : s0.mode = 0 ∨ s0.mode = 1 ∨ s0.mode = 2 := by omega
        · have hagnk : (viewOf home (c t) i0).agents ≠ k := by
            intro hk; rw [hst] at hmo_next
            unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
            simp only [h0, hk, ↓reduceIte] at hmo_next; omega
          have hblt : (c t).blocked i0 = true := by
            cases hbl : (c t).blocked i0
            · have hblv : (viewOf home (c t) i0).blocked = false := hbl
              rw [hst] at hmo_next
              unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
              simp only [h0, hagnk, ↓reduceIte, hblv, Bool.false_eq_true, tokMove] at hmo_next
              omega
            · rfl
          have hblv : (viewOf home (c t) i0).blocked = true := hblt
          have hmv : (pStepS k s0 (viewOf home (c t) i0)).2 = .cw := by
            rw [hstep0]; unfold wStep; rw [if_neg hnostop]
            simp only [h0, hagnk, ↓reduceIte, hblv]
          rw [hpos_cw hmv]
          have hts := tokInv_start (home := home) hs.2.1 1 ((c t).pos i0) s0
          let s1 : PSt := { s0 with t := s0.t + 1 }
          let s2 : PSt := tokStart (viewOf home (c t) i0).token s1
          have hst_eq : stOf c (t + 1) i0 = { s2 with mode := 1 } := by
            rw [hst]; unfold wStep; rw [if_neg hnostop]
            simp only [h0, hagnk, ↓reduceIte, hblv, s2, s1]
          apply tokInv_congr hts
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · rw [hst_eq]; rfl
          · intro _; exact hnv0
        · have hagnk : (viewOf home (c t) i0).agents ≠ k := by
            intro hk; rw [hst] at hmo_next
            unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
            simp only [h1, hk, ↓reduceIte] at hmo_next; omega
          have hmv : (pStepS k s0 (viewOf home (c t) i0)).2 = .cw := by
            rw [hstep0]; unfold wStep; rw [if_neg hnostop]
            simp only [h1, hagnk, ↓reduceIte]; split_ifs <;> rfl
          rw [hpos_cw hmv]
          cases hbl : (c t).blocked i0
          · have hblv : (viewOf home (c t) i0).blocked = false := hbl
            have hprev' : TokInv home 1 ((c t).pos i0 - 1) s0 := by
              simpa [hbl] using ih1 h1
            have hmove := tokInv_move hs.2.1 hprev' hnv0
            rw [sub_add_cancel] at hmove
            let s1 : PSt := { s0 with t := s0.t + 1 }
            have hst_eq : stOf c (t + 1) i0 = tokMove k (viewOf home (c t) i0).token s1 := by
              rw [hst]; unfold wStep; rw [if_neg hnostop]
              simp only [h1, hagnk, ↓reduceIte, hblv, Bool.false_eq_true, s1]
            apply tokInv_congr hmove
            · rw [hst_eq]; rfl
            · rw [hst_eq]; rfl
            · rw [hst_eq]; rfl
            · intro h; rw [hst_eq] at h; exact h
          · have hblv : (viewOf home (c t) i0).blocked = true := hbl
            have hprev' : TokInv home 1 ((c t).pos i0) s0 := by
              simpa [hbl] using ih1 h1
            have hst_eq : stOf c (t + 1) i0 = { s0 with t := s0.t + 1 } := by
              rw [hst]; unfold wStep; rw [if_neg hnostop]
              simp only [h1, hagnk, ↓reduceIte, hblv]
            apply tokInv_congr hprev'
            · rw [hst_eq]
            · rw [hst_eq]
            · rw [hst_eq]
            · intro _; exact hnv0
        · rw [hst] at hmo_next
          unfold wStep at hmo_next; rw [if_neg hnostop] at hmo_next
          simp only [h2, hnot_tell, ↓reduceIte, tokStart] at hmo_next; omega

/-! ## 5. Counting unblocked steps of uninformed majors -/

private theorem maj_D_succ {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i1 : Fin k} (hrk1 : rk i1 ≠ 0) {t : ℕ} (ht : 1 ≤ t) (hnv : (stOf c (t + 1) i1).nv = 0) :
    (stOf c (t + 1) i1).D = (stOf c t i1).D + (if (c t).blocked i1 then 0 else 1) := by
  have hnv0 : (stOf c t i1).nv = 0 := by
    by_contra h; exact h (nv_mono hs hc (Nat.le_succ t) h ▸ hnv)
  have hmo0 : (stOf c t i1).mode = 0 := mode_maj_zero_of_nv_zero hs hc hrk1 hnv0
  have hstep1 : stOf c (t + 1) i1 = (mStep k (stOf c t i1) (viewOf home (c t) i1)).1 := by
    rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
  have hD := (mStep_mode0_nv0_all k _ _ hmo0 (hstep1 ▸ hnv)).2.2.1
  rw [hstep1, hD]
  have htne : (stOf c t i1).t ≠ 0 := by rw [stOf_t hs hc]; omega
  unfold mStepS2
  rw [if_neg htne]
  cases hbl : (c t).blocked i1
  · have hblv : (viewOf home (c t) i1).blocked = false := hbl
    simp [hblv, tokMove]
  · have hblv : (viewOf home (c t) i1).blocked = true := hbl
    simp [hblv]

private theorem maj_unblocked_count_le {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i1 : Fin k} (hrk1 : rk i1 ≠ 0) {T : ℕ} (hnv : (stOf c (T + 1) i1).nv = 0) :
    ((Finset.range T).filter fun t => (c (t + 1)).blocked i1 = false).card ≤ 2 * n - 2 := by
  have hsum : ∀ m ≤ T,
      ((Finset.range m).filter fun t => (c (t + 1)).blocked i1 = false).card = (stOf c (m + 1) i1).D := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      have hstep1 : stOf c 1 i1 = (mStep k (stOf c 0 i1) (viewOf home (c 0) i1)).1 := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
      have hnv1 : (stOf c 1 i1).nv = 0 := by
        by_contra h
        have hle : 1 ≤ T + 1 := Nat.le_add_left 1 T
        exact h (nv_mono hs hc hle h ▸ hnv)
      have hmo0 : (stOf c 0 i1).mode = 0 := by simp [stOf_zero hc, hrk1]
      have hD := (mStep_mode0_nv0_all k _ _ hmo0 (hstep1 ▸ hnv1)).2.2.1
      rw [hstep1, hD]
      unfold mStepS2
      simp [stOf_t hs hc, tokStart]
    | succ m ih =>
      have hnv' : (stOf c (m + 2) i1).nv = 0 := by
        by_contra h
        have hle : m + 2 ≤ T + 1 := by omega
        exact h (nv_mono hs hc hle h ▸ hnv)
      rw [Finset.range_add_one, Finset.filter_insert, maj_D_succ hs hc hrk1 (by omega) hnv',
        ← ih (by omega)]
      cases hbl : (c (m + 1)).blocked i1 <;> simp [hbl]
  rw [hsum T le_rfl]
  exact tokInv_D_le hs (Or.inl rfl) (maj_tokInv hs hc hrk1 (T + 1) (by omega) hnv) hnv

/-! ## 6. Phase A: 4n consecutive blocked steps -> majors learn n by timing -/

private theorem maj_blocked_step_props {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    {i1 : Fin k} (hrk1 : rk i1 ≠ 0) {t : ℕ} (hnv : (stOf c (t + 1) i1).nv = 0)
    (hbl : (c (t + 1)).blocked i1 = true) :
    (c (t + 1)).pos i1 = (c t).pos i1 ∧ e t = some ((c t).pos i1) := by
  have hnv0 : (stOf c t i1).nv = 0 := by
    by_contra h; exact h (nv_mono hs hc (Nat.le_succ t) h ▸ hnv)
  have hmo0 : (stOf c t i1).mode = 0 := mode_maj_zero_of_nv_zero hs hc hrk1 hnv0
  have hstep1 : pStepS k (stOf c t i1) (viewOf home (c t) i1) =
      mStep k (stOf c t i1) (viewOf home (c t) i1) := by
    simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
  have hst : stOf c (t + 1) i1 = (mStep k (stOf c t i1) (viewOf home (c t) i1)).1 := by
    rw [stOf_succ hs hc, hstep1]
  have hmv : (pStepS k (stOf c t i1) (viewOf home (c t) i1)).2 = .cw := by
    rw [hstep1]; exact (mStep_mode0_nv0_all k _ _ hmo0 (hst ▸ hnv)).2.1
  rw [blocked_succ hs hc, hmv] at hbl
  have hpos : (c (t + 1)).pos i1 = (c t).pos i1 := by
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, decide_eq_true_eq] at hbl
    exact hbl
  refine ⟨hpos, ?_⟩
  rw [pos_succ hs hc, hmv] at hpos
  exact (moveResult_cw_eq_self hs.1 _ _).1 hpos

private theorem minor_cw_to_p {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {t_start t_end : ℕ} (htend : t_end ≤ DW n)
    (hconst : ∀ t, t_start ≤ t → t < t_end → (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p) :
    ∀ d, ∀ t, t_start ≤ t → t + d ≤ t_end → (stOf c t i0).mode = 1 →
      (p - (c t).pos i0).val = d →
      (c (t + d)).pos i0 = p ∧ (stOf c (t + d) i0).mode = 1 ∧
        ∀ j < d, (c (t + j)).pos i0 ≠ p := by
  have : NeZero n := ⟨by have := hs.1; omega⟩
  intro d
  induction d with
  | zero =>
    intro t _ _ hmo hval
    have hsub : p - (c t).pos i0 = 0 := ZMod.val_injective n (by simpa using hval)
    exact ⟨(sub_eq_zero.1 hsub).symm, hmo, fun j hj => by omega⟩
  | succ d ih =>
    intro t hts hte hmo hval
    have hne : (c t).pos i0 ≠ p := by
      intro heq; rw [heq, sub_self, ZMod.val_zero] at hval; omega
    obtain ⟨hm1, hpos1, het⟩ := hconst t hts (by omega)
    have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hm1).2.2 (by rw [hpos1]; exact hne)
    have hnostop := minor_not_stopped hs hc hsound (by omega : t < DW n) i0
    have hstep0 : pStepS k (stOf c t i0) (viewOf home (c t) i0) =
        wStep k (stOf c t i0) (viewOf home (c t) i0) := by
      simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
    have hagnk : (viewOf home (c t) i0).agents ≠ k := by have := hs.2.1; omega
    have hmv : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .cw := by
      rw [hstep0]; unfold wStep; rw [if_neg hnostop]
      simp only [hmo, hagnk, ↓reduceIte]
      split_ifs <;> rfl
    have hmo' : (stOf c (t + 1) i0).mode = 1 := by
      rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
      simp only [hmo, hagnk, ↓reduceIte]
      split_ifs <;> simp [tokMove, hmo]
    have hpos' : (c (t + 1)).pos i0 = (c t).pos i0 + 1 := by
      rw [pos_succ hs hc, hmv, het]
      simp only [moveResult, Option.some.injEq, hne.symm, ↓reduceIte]
    have hval' : (p - (c (t + 1)).pos i0).val = d := by
      have hsub : p - (c (t + 1)).pos i0 = (p - (c t).pos i0) - 1 := by rw [hpos']; ring
      have hne0 : p - (c t).pos i0 ≠ 0 := sub_ne_zero.2 hne.symm
      have := zmod_val_sub_one hs.1 hne0
      rw [hsub]; omega
    obtain ⟨hp, hm, hfor⟩ := ih (t + 1) (by omega) (by omega) hmo' hval'
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hp,
      by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hm, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hne
    | succ j =>
      have := hfor j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem minor_ccw_to_p1 {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {t_start t_end : ℕ} (htend : t_end ≤ DW n)
    (hconst : ∀ t, t_start ≤ t → t < t_end → (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p) :
    ∀ d, ∀ t, t_start ≤ t → t + d ≤ t_end → (stOf c t i0).mode = 0 → (c t).blocked i0 = false →
      ((c t).pos i0 - (p + 1)).val = d → d ≤ n - 2 →
      (c (t + d)).pos i0 = p + 1 ∧ (stOf c (t + d) i0).mode = 0 ∧ (c (t + d)).blocked i0 = false ∧
        ∀ j < d, (c (t + j)).pos i0 ≠ p := by
  have : NeZero n := ⟨by have := hs.1; omega⟩
  intro d
  induction d with
  | zero =>
    intro t _ _ hmo hbl hval _
    have hsub : (c t).pos i0 - (p + 1) = 0 := ZMod.val_injective n (by simpa using hval)
    exact ⟨sub_eq_zero.1 hsub, hmo, hbl, fun j hj => by omega⟩
  | succ d ih =>
    intro t hts hte hmo hbl hval hdle
    haveI : NeZero n := ⟨by omega⟩
    have hne_p1 : (c t).pos i0 ≠ p + 1 := by
      intro heq; rw [heq, sub_self, ZMod.val_zero] at hval; omega
    have hne_p : (c t).pos i0 ≠ p := by
      intro heq
      have hneg1 : (p - (p + 1) : ZMod n) = -1 := by ring
      rw [heq, hneg1, zmod_neg_one_val hs.1] at hval
      omega
    obtain ⟨hm1, hpos1, het⟩ := hconst t hts (by omega)
    have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hm1).2.2 (by rw [hpos1]; exact hne_p)
    have hnostop := minor_not_stopped hs hc hsound (by omega : t < DW n) i0
    have hstep0 : pStepS k (stOf c t i0) (viewOf home (c t) i0) =
        wStep k (stOf c t i0) (viewOf home (c t) i0) := by
      simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
    have hblv : (viewOf home (c t) i0).blocked = false := hbl
    have hagnk : (viewOf home (c t) i0).agents ≠ k := by have := hs.2.1; omega
    have hmv : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .ccw := by
      rw [hstep0]; unfold wStep; rw [if_neg hnostop]
      simp only [hmo, hagnk, ↓reduceIte, hblv, Bool.false_eq_true]
    have hmo' : (stOf c (t + 1) i0).mode = 0 := by
      rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
      simp only [hmo, hagnk, ↓reduceIte, hblv, Bool.false_eq_true, tokMove]
    have hne_sub : p ≠ (c t).pos i0 - 1 := by
      intro heq; apply hne_p1; rw [heq]; ring
    have hpos' : (c (t + 1)).pos i0 = (c t).pos i0 - 1 := by
      rw [pos_succ hs hc, hmv, het]
      simp only [moveResult, reduceCtorEq, Option.some.injEq, false_or, hne_sub, ↓reduceIte]
    have hbl' : (c (t + 1)).blocked i0 = false := by
      rw [blocked_succ hs hc, hmv, hpos']
      simp [zmod_sub_one_ne hs.1]
    have hval' : ((c (t + 1)).pos i0 - (p + 1)).val = d := by
      have hsub : (c (t + 1)).pos i0 - (p + 1) = ((c t).pos i0 - (p + 1)) - 1 := by rw [hpos']; ring
      have hne0 : (c t).pos i0 - (p + 1) ≠ 0 := sub_ne_zero.2 hne_p1
      have := zmod_val_sub_one hs.1 hne0
      rw [hsub]; omega
    obtain ⟨hp, hm, hbb, hfor⟩ := ih (t + 1) (by omega) (by omega) hmo' hbl' hval' (by omega)
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hp,
      by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hm,
      by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hbb, ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hne_p
    | succ j =>
      have := hfor j (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem minor_from_p1_blocked_to_p {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {t_start t_end : ℕ} (htend : t_end ≤ DW n)
    (hconst : ∀ t, t_start ≤ t → t < t_end → (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p)
    {t : ℕ} (hts : t_start ≤ t) (hte : t + (n - 1) ≤ t_end)
    (hpos : (c t).pos i0 = p + 1) (hmo : (stOf c t i0).mode = 0) (hbl : (c t).blocked i0 = true) :
    (c (t + (n - 1))).pos i0 = p ∧ (stOf c (t + (n - 1)) i0).mode = 1 ∧
      ∀ j < n - 1, (c (t + j)).pos i0 ≠ p := by
  have hn := hs.1
  haveI : NeZero n := ⟨by omega⟩
  have hne : (c t).pos i0 ≠ p := by rw [hpos]; exact zmod_add_one_ne hn p
  obtain ⟨hm1, hpos1, het⟩ := hconst t hts (by omega)
  have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hm1).2.2 (by rw [hpos1]; exact hne)
  have hagnk : (viewOf home (c t) i0).agents ≠ k := by have := hs.2.1; omega
  have hnostop := minor_not_stopped hs hc hsound (by omega : t < DW n) i0
  have hstep0 : pStepS k (stOf c t i0) (viewOf home (c t) i0) =
      wStep k (stOf c t i0) (viewOf home (c t) i0) := by
    simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
  have hblv : (viewOf home (c t) i0).blocked = true := hbl
  have hmv : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .cw := by
    rw [hstep0]; unfold wStep; rw [if_neg hnostop]
    simp only [hmo, hagnk, ↓reduceIte, hblv]
  have hmo1 : (stOf c (t + 1) i0).mode = 1 := by
    rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
    simp only [hmo, hagnk, ↓reduceIte, hblv, tokStart]
  have hpos1' : (c (t + 1)).pos i0 = p + 2 := by
    rw [pos_succ hs hc, hmv, het]
    simp only [moveResult, Option.some.injEq, hne.symm, ↓reduceIte]
    rw [hpos]; ring
  have hval : (p - (c (t + 1)).pos i0).val = n - 2 := by
    rw [hpos1']
    have h1 : (p - (p + 2) : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      push_cast; ring
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hp, hm, hfor⟩ := minor_cw_to_p hs hc hsound hrk0 hrk1 htend hconst (n - 2) (t + 1)
    (by omega) (by omega) hmo1 hval
  have heq : t + 1 + (n - 2) = t + (n - 1) := by omega
  refine ⟨heq ▸ hp, heq ▸ hm, ?_⟩
  intro j hj
  cases j with
  | zero => simpa using hne
  | succ j =>
    have := hfor j (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private theorem minor_ccw_from_unblocked_to_p {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {t_start t_end : ℕ} (htend : t_end ≤ DW n)
    (hconst : ∀ t, t_start ≤ t → t < t_end → (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p)
    {t : ℕ} (hts : t_start ≤ t) (hmo : (stOf c t i0).mode = 0) (hbl : (c t).blocked i0 = false)
    (hne : (c t).pos i0 ≠ p) (hte : t + ((c t).pos i0 - (p + 1)).val + n ≤ t_end) :
    let d := ((c t).pos i0 - (p + 1)).val
    (c (t + d + n)).pos i0 = p ∧ (stOf c (t + d + n) i0).mode = 1 ∧
      ∀ j < d + n, (c (t + j)).pos i0 ≠ p := by
  have hn := hs.1
  haveI : NeZero n := ⟨by omega⟩
  set d := ((c t).pos i0 - (p + 1)).val
  have hdle : d ≤ n - 2 := by
    have hlt := ZMod.val_lt ((c t).pos i0 - (p + 1))
    have hne_neg1 : (c t).pos i0 - (p + 1) ≠ -1 := by
      intro h; apply hne
      have := congrArg (fun z => z + (p + 1)) h
      simpa [sub_add_cancel] using this
    have hvalne : d ≠ n - 1 := by
      intro hv; apply hne_neg1; apply ZMod.val_injective; rw [zmod_neg_one_val hn]; exact hv
    omega
  obtain ⟨hp1, hm1, hbl1, hfor1⟩ := minor_ccw_to_p1 hs hc hsound hrk0 hrk1 htend hconst d t
    hts (by omega) hmo hbl rfl hdle
  -- At t + d, minor is at p + 1, mode 0, blocked = false, tries .ccw, blocked by e = some p
  obtain ⟨hmaj, hpos1, het⟩ := hconst (t + d) (by omega) (by omega)
  have hnep1 : (c (t + d)).pos i0 ≠ p := by rw [hp1]; exact zmod_add_one_ne hn p
  have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hmaj).2.2 (by rw [hpos1]; exact hnep1)
  have hagnk : (viewOf home (c (t + d)) i0).agents ≠ k := by have := hs.2.1; omega
  have hnostop := minor_not_stopped hs hc hsound (by omega : t + d < DW n) i0
  have hstep0 : pStepS k (stOf c (t + d) i0) (viewOf home (c (t + d)) i0) =
      wStep k (stOf c (t + d) i0) (viewOf home (c (t + d)) i0) := by
    simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
  have hblv1 : (viewOf home (c (t + d)) i0).blocked = false := hbl1
  have hmv : (pStepS k (stOf c (t + d) i0) (viewOf home (c (t + d)) i0)).2 = .ccw := by
    rw [hstep0]; unfold wStep; rw [if_neg hnostop]
    simp only [hm1, hagnk, ↓reduceIte, hblv1, Bool.false_eq_true]
  have hmo_b : (stOf c (t + d + 1) i0).mode = 0 := by
    rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
    simp only [hm1, hagnk, ↓reduceIte, hblv1, Bool.false_eq_true, tokMove]
  have hpos_b : (c (t + d + 1)).pos i0 = p + 1 := by
    rw [pos_succ hs hc, hmv, het, hp1]
    simp [moveResult]
  have hbl_b : (c (t + d + 1)).blocked i0 = true := by
    rw [blocked_succ hs hc, hmv, hpos_b, hp1]
    simp
  obtain ⟨hp2, hm2, hfor2⟩ := minor_from_p1_blocked_to_p hs hc hsound hrk0 hrk1 htend hconst
    (by omega : t_start ≤ t + d + 1) (by omega : t + d + 1 + (n - 1) ≤ t_end) hpos_b hmo_b hbl_b
  have heq : t + d + 1 + (n - 1) = t + d + n := by omega
  refine ⟨heq ▸ hp2, heq ▸ hm2, ?_⟩
  intro j hj
  by_cases hjd : j < d
  · exact hfor1 j hjd
  · by_cases hjeq : j = d
    · subst hjeq; exact hnep1
    · have := hfor2 (j - (d + 1)) (by omega)
      have hj' : t + d + 1 + (j - (d + 1)) = t + j := by omega
      rwa [hj'] at this

private theorem minor_forced_trip {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {m0 : ℕ} (hm0_dw : m0 + 2 * n - 1 ≤ DW n)
    (hconst : ∀ t, m0 ≤ t → t < m0 + 2 * n - 1 →
      (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p)
    (hpos0 : (c m0).pos i0 = p) (hmode0 : (stOf c m0 i0).mode = 2) :
    (c (m0 + 2 * n - 1)).pos i0 = p ∧ (stOf c (m0 + 2 * n - 1) i0).mode = 1 ∧
      ∀ t, m0 < t → t < m0 + 2 * n - 1 → (c t).pos i0 ≠ p := by
  have hn := hs.1
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨hm1_0, hpos1_0, het_0⟩ := hconst m0 le_rfl (by omega)
  have hag_0 := (agents_eq_k_iff hs hc hrk0 hrk1 hm1_0).2.1.2 (by rw [hpos0, hpos1_0])
  have hnostop_0 := minor_not_stopped hs hc hsound (by omega : m0 < DW n) i0
  have hstep0_0 : pStepS k (stOf c m0 i0) (viewOf home (c m0) i0) =
      wStep k (stOf c m0 i0) (viewOf home (c m0) i0) := by
    simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
  have hmv_0 : (pStepS k (stOf c m0 i0) (viewOf home (c m0) i0)).2 = .ccw := by
    rw [hstep0_0]; unfold wStep; rw [if_neg hnostop_0]
    simp only [hmode0, hag_0, lt_self_iff_false, and_false, ↓reduceIte]
  have hmo_1 : (stOf c (m0 + 1) i0).mode = 0 := by
    rw [stOf_succ hs hc, hstep0_0]; unfold wStep; rw [if_neg hnostop_0]
    simp only [hmode0, hag_0, lt_self_iff_false, and_false, ↓reduceIte, tokStart]
  have hpos_1 : (c (m0 + 1)).pos i0 = p - 1 := by
    rw [pos_succ hs hc, hmv_0, hpos0, het_0]
    simp only [moveResult, reduceCtorEq, Option.some.injEq, false_or, (zmod_sub_one_ne hn p).symm,
      ↓reduceIte]
  have hbl_1 : (c (m0 + 1)).blocked i0 = false := by
    rw [blocked_succ hs hc, hmv_0, hpos_1, hpos0]
    simp [zmod_sub_one_ne hn]
  have hne_1 : (c (m0 + 1)).pos i0 ≠ p := by rw [hpos_1]; exact zmod_sub_one_ne hn p
  have hval_1 : ((c (m0 + 1)).pos i0 - (p + 1)).val = n - 2 := by
    rw [hpos_1]
    have h1 : (p - 1 - (p + 1) : ZMod n) = ((n - 2 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      push_cast; ring
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have htrip := minor_ccw_from_unblocked_to_p hs hc hsound hrk0 hrk1 hm0_dw hconst
    (by omega : m0 ≤ m0 + 1) hmo_1 hbl_1 hne_1 (by rw [hval_1]; omega)
  rw [hval_1] at htrip
  have heq : m0 + 1 + (n - 2) + n = m0 + 2 * n - 1 := by omega
  refine ⟨heq ▸ htrip.1, heq ▸ htrip.2.1, ?_⟩
  intro t ht1 ht2
  have := htrip.2.2 (t - (m0 + 1)) (by omega)
  have ht' : m0 + 1 + (t - (m0 + 1)) = t := by omega
  rwa [ht'] at this

private theorem minor_meets_majors {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {p : ZMod n} {s : ℕ} (hsdw : s + 4 * n ≤ DW n)
    (hconst : ∀ t, s ≤ t → t < s + 4 * n →
      (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = p ∧ e t = some p) :
    ∃ m, s ≤ m ∧ m ≤ s + 2 * n ∧ (c m).pos i0 = p ∧ (stOf c m i0).mode ≤ 1 ∧
      (stOf c m i1).mlp = false := by
  have hn := hs.1
  haveI : NeZero n := ⟨by omega⟩
  have hwm := (minor_mode_mlp_inv hs hc hsound hrk0 hrk1 s (by omega) (hconst s le_rfl (by omega)).1).1
  have hmlp_of_le1 : ∀ m, s ≤ m → m ≤ s + 2 * n → (stOf c m i0).mode ≤ 1 →
      (stOf c m i1).mlp = false := by
    intro m hms hme hmo
    cases h : (stOf c m i1).mlp
    · rfl
    · have := (minor_mode_mlp_inv hs hc hsound hrk0 hrk1 m (by omega)
        (hconst m hms (by omega)).1).2.1 h
      omega
  obtain h0 | h1 | h2 : (stOf c s i0).mode = 0 ∨ (stOf c s i0).mode = 1 ∨
      (stOf c s i0).mode = 2 := by omega
  · -- mode 0 at s
    by_cases hp : (c s).pos i0 = p
    · exact ⟨s, le_rfl, by omega, hp, by omega, hmlp_of_le1 s le_rfl (by omega) (by omega)⟩
    · cases hbl : (c s).blocked i0
      · have hval_le : ((c s).pos i0 - (p + 1)).val ≤ n - 2 := by
          have hlt := ZMod.val_lt ((c s).pos i0 - (p + 1))
          have hne_neg1 : (c s).pos i0 - (p + 1) ≠ -1 := by
            intro h; apply hp
            have := congrArg (fun z => z + (p + 1)) h
            simpa [sub_add_cancel] using this
          have hvalne : ((c s).pos i0 - (p + 1)).val ≠ n - 1 := by
            intro hv; apply hne_neg1; apply ZMod.val_injective; rw [zmod_neg_one_val hn]; exact hv
          omega
        have htrip := minor_ccw_from_unblocked_to_p hs hc hsound hrk0 hrk1 hsdw hconst
          le_rfl h0 hbl hp (by omega)
        refine ⟨s + ((c s).pos i0 - (p + 1)).val + n, by omega, by omega, htrip.1, by omega,
          hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩
      · -- blocked at s in mode 0 -> switches to mode 1 at s + 1
        obtain ⟨hmaj, hpos1, het⟩ := hconst s le_rfl (by omega)
        have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hmaj).2.2 (by rw [hpos1]; exact hp)
        have hagnk : (viewOf home (c s) i0).agents ≠ k := by have := hs.2.1; omega
        have hnostop := minor_not_stopped hs hc hsound (by omega : s < DW n) i0
        have hstep0 : stOf c (s + 1) i0 = (wStep k (stOf c s i0) (viewOf home (c s) i0)).1 := by
          rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        have hblv : (viewOf home (c s) i0).blocked = true := hbl
        have hmo1 : (stOf c (s + 1) i0).mode = 1 := by
          rw [hstep0]; unfold wStep; rw [if_neg hnostop]
          simp only [h0, hagnk, ↓reduceIte, hblv, tokStart]
        have hdlt := ZMod.val_lt (p - (c (s + 1)).pos i0)
        obtain ⟨hp', hm', _⟩ := minor_cw_to_p hs hc hsound hrk0 hrk1 hsdw hconst
          (p - (c (s + 1)).pos i0).val (s + 1) (by omega) (by omega) hmo1 rfl
        exact ⟨s + 1 + (p - (c (s + 1)).pos i0).val, by omega, by omega, hp', by omega,
          hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩
  · -- mode 1 at s
    have hdlt := ZMod.val_lt (p - (c s).pos i0)
    obtain ⟨hp', hm', _⟩ := minor_cw_to_p hs hc hsound hrk0 hrk1 hsdw hconst
      (p - (c s).pos i0).val s le_rfl (by omega) h1 rfl
    exact ⟨s + (p - (c s).pos i0).val, by omega, by omega, hp', by omega,
      hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩
  · -- mode 2 at s
    by_cases hp : (c s).pos i0 = p
    · obtain ⟨hp', hm', _⟩ := minor_forced_trip hs hc hsound hrk0 hrk1 (by omega)
        (fun t ht1 ht2 => hconst t ht1 (by omega)) hp h2
      exact ⟨s + 2 * n - 1, by omega, by omega, hp', by omega,
        hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩
    · obtain ⟨hmaj, hpos1, het⟩ := hconst s le_rfl (by omega)
      have hag := (agents_eq_k_iff hs hc hrk0 hrk1 hmaj).2.2 (by rw [hpos1]; exact hp)
      have hnostop := minor_not_stopped hs hc hsound (by omega : s < DW n) i0
      have hstep0 : pStepS k (stOf c s i0) (viewOf home (c s) i0) =
          wStep k (stOf c s i0) (viewOf home (c s) i0) := by
        simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
      have hnot_tell : ¬(2 ≤ (viewOf home (c s) i0).agents ∧ (viewOf home (c s) i0).agents < k) := by
        rw [hag]; omega
      have hmv : (pStepS k (stOf c s i0) (viewOf home (c s) i0)).2 = .ccw := by
        rw [hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h2, hnot_tell, ↓reduceIte]
      have hmo1 : (stOf c (s + 1) i0).mode = 0 := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h2, hnot_tell, ↓reduceIte, tokStart]
      by_cases hp1 : (c s).pos i0 = p + 1
      · have hpos_1 : (c (s + 1)).pos i0 = p + 1 := by
          rw [pos_succ hs hc, hmv, het, hp1]; simp [moveResult]
        have hbl_1 : (c (s + 1)).blocked i0 = true := by
          rw [blocked_succ hs hc, hmv, hpos_1, hp1]; simp
        obtain ⟨hp', hm', _⟩ := minor_from_p1_blocked_to_p hs hc hsound hrk0 hrk1 hsdw hconst
          (by omega : s ≤ s + 1) (by omega) hpos_1 hmo1 hbl_1
        exact ⟨s + 1 + (n - 1), by omega, by omega, hp', by omega,
          hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩
      · have hne_sub : p ≠ (c s).pos i0 - 1 := by
          intro h; apply hp1; rw [h]; ring
        have hpos_1 : (c (s + 1)).pos i0 = (c s).pos i0 - 1 := by
          rw [pos_succ hs hc, hmv, het]
          simp only [moveResult, reduceCtorEq, Option.some.injEq, false_or, hne_sub, ↓reduceIte]
        have hbl_1 : (c (s + 1)).blocked i0 = false := by
          rw [blocked_succ hs hc, hmv, hpos_1]
          simp [zmod_sub_one_ne hn]
        have hne_1 : (c (s + 1)).pos i0 ≠ p := by rw [hpos_1]; exact hne_sub.symm
        have hval_le : ((c (s + 1)).pos i0 - (p + 1)).val ≤ n - 2 := by
          have hlt := ZMod.val_lt ((c (s + 1)).pos i0 - (p + 1))
          have hne_neg1 : (c (s + 1)).pos i0 - (p + 1) ≠ -1 := by
            intro h; apply hne_1
            have := congrArg (fun z => z + (p + 1)) h
            simpa [sub_add_cancel] using this
          have hvalne : ((c (s + 1)).pos i0 - (p + 1)).val ≠ n - 1 := by
            intro hv; apply hne_neg1; apply ZMod.val_injective; rw [zmod_neg_one_val hn]; exact hv
          omega
        have htrip := minor_ccw_from_unblocked_to_p hs hc hsound hrk0 hrk1 hsdw hconst
          (by omega) hmo1 hbl_1 hne_1 (by omega)
        exact ⟨s + 1 + ((c (s + 1)).pos i0 - (p + 1)).val + n, by omega, by omega, htrip.1,
          by omega, hmlp_of_le1 _ (by omega) (by omega) (by omega)⟩

private theorem blocked_interval_informs_majors {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {s : ℕ} (hsdw : s + 4 * n + 1 ≤ DW n)
    (hbl : ∀ t, s ≤ t → t < s + 4 * n → (c (t + 1)).blocked i1 = true) :
    (stOf c (s + 4 * n + 1) i1).nv ≠ 0 := by
  have hn := hs.1
  by_contra hnv_end
  have hnv_le : ∀ t ≤ s + 4 * n + 1, (stOf c t i1).nv = 0 := by
    intro t ht; by_contra h; exact h (nv_mono hs hc ht h ▸ hnv_end)
  have hpos_const : ∀ t, s ≤ t → t ≤ s + 4 * n → (c t).pos i1 = (c s).pos i1 := by
    intro t hts hte
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hts
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := (maj_blocked_step_props hs hc hrk1 (hnv_le _ (by omega)) (hbl (s + d) (by omega) (by omega))).1
      rw [← Nat.add_assoc, h1, ih (by omega) (by omega)]
  have hconst : ∀ t, s ≤ t → t < s + 4 * n →
      (stOf c t i1).mode ≤ 1 ∧ (c t).pos i1 = (c s).pos i1 ∧ e t = some ((c s).pos i1) := by
    intro t hts hte
    have hmo := mode_maj_zero_of_nv_zero hs hc hrk1 (hnv_le t (by omega))
    have hp := hpos_const t hts (by omega)
    have he := (maj_blocked_step_props hs hc hrk1 (hnv_le _ (by omega)) (hbl t hts hte)).2
    exact ⟨by omega, hp, hp ▸ he⟩
  obtain ⟨m, hms, hme, hposm, hmom, hmlpm⟩ :=
    minor_meets_majors hs hc hsound hrk0 hrk1 (by omega) hconst
  -- At m: ml = true for majors, so majors set lm = m, hl = true, ab = true, mlp = true;
  -- minor stays at p and enters mode 2 at m + 1.
  have hm_mode0 : (stOf c m i1).mode = 0 := mode_maj_zero_of_nv_zero hs hc hrk1 (hnv_le m (by omega))
  have hag_m := agents_eq_k_iff hs hc hrk0 hrk1 (by omega : (stOf c m i1).mode ≤ 1)
  have hposm1 : (c m).pos i0 = (c m).pos i1 := by rw [hposm, (hconst m hms (by omega)).2.1]
  have hnostop_m := minor_not_stopped hs hc hsound (by omega : m < DW n) i0
  have hstep0_m : pStepS k (stOf c m i0) (viewOf home (c m) i0) =
      wStep k (stOf c m i0) (viewOf home (c m) i0) := by
    simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
  have hpos_m1_0 : (c (m + 1)).pos i0 = (c s).pos i1 := by
    rw [pos_succ hs hc, hstep0_m]; unfold wStep; rw [if_neg hnostop_m]
    obtain h0 | h1 : (stOf c m i0).mode = 0 ∨ (stOf c m i0).mode = 1 := by omega
    · simp only [h0, hag_m.2.1.2 hposm1, ↓reduceIte, moveResult, hposm]
    · simp only [h1, hag_m.2.1.2 hposm1, ↓reduceIte, moveResult, hposm]
  have hmo_m1_0 : (stOf c (m + 1) i0).mode = 2 := by
    rw [stOf_succ hs hc, hstep0_m]; unfold wStep; rw [if_neg hnostop_m]
    obtain h0 | h1 : (stOf c m i0).mode = 0 ∨ (stOf c m i0).mode = 1 := by omega
    · simp only [h0, hag_m.2.1.2 hposm1, ↓reduceIte]
    · simp only [h1, hag_m.2.1.2 hposm1, ↓reduceIte]
  -- Forced trip from m + 1 to m + 2 * n
  have htrip := minor_forced_trip hs hc hsound hrk0 hrk1 (by omega : m + 1 + 2 * n - 1 ≤ DW n)
    (fun t ht1 ht2 => hconst t (by omega) (by omega)) hpos_m1_0 hmo_m1_0
  have heq_trip : m + 1 + 2 * n - 1 = m + 2 * n := by omega
  have hpos_end : (c (m + 2 * n)).pos i0 = (c s).pos i1 := heq_trip ▸ htrip.1
  -- Track majors' (lm, hl, ab, mlp) from m + 1 to m + 2 * n
  have hmaj_m1 : (stOf c (m + 1) i1).lm = m ∧ (stOf c (m + 1) i1).hl = true ∧
      (stOf c (m + 1) i1).ab = true ∧ (stOf c (m + 1) i1).mlp = true := by
    have hnv_m1 := hnv_le (m + 1) (by omega)
    have hst : stOf c (m + 1) i1 = (mStep k (stOf c m i1) (viewOf home (c m) i1)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hall := mStep_mode0_nv0_all k _ _ hm_mode0 (hst ▸ hnv_m1)
    have hml : (decide ((viewOf home (c m) i1).agents = k) && !(stOf c m i1).mlp) = true := by
      simp [hag_m.1.2 hposm1, hmlpm]
    obtain ⟨hlm, hhl, hab⟩ := hall.2.2.2.2.2.2.2.1 hml
    rw [hst]
    exact ⟨hlm.trans (stOf_t hs hc m i1), hhl, hab, hall.2.2.2.2.2.1.trans hml⟩
  have hmaj_track : ∀ d, 1 ≤ d → d ≤ 2 * n →
      (stOf c (m + d) i1).lm = m ∧ (stOf c (m + d) i1).hl = true ∧
      (stOf c (m + d) i1).ab = true ∧
      (2 ≤ d → (stOf c (m + d) i1).mlp = false) := by
    intro d hd1 hd2
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · exact ⟨hmaj_m1.1, hmaj_m1.2.1, hmaj_m1.2.2.1, by omega⟩
      · obtain ⟨hlm_p, hhl_p, hab_p, hmlp_p⟩ := ih hdpos (by omega)
        have hnv_cur := hnv_le (m + d + 1) (by omega)
        have hmo_p : (stOf c (m + d) i1).mode = 0 :=
          mode_maj_zero_of_nv_zero hs hc hrk1 (hnv_le (m + d) (by omega))
        have hbl_p : (c (m + d)).blocked i1 = true := by
          simpa [show m + d - 1 + 1 = m + d by omega] using hbl (m + d - 1) (by omega) (by omega)
        have hblv_p : (viewOf home (c (m + d)) i1).blocked = true := hbl_p
        have hml_false : (decide ((viewOf home (c (m + d)) i1).agents = k) &&
            !(stOf c (m + d) i1).mlp) = false := by
          rcases Nat.eq_or_lt_of_le hdpos with rfl | hd2'
          · simp [hmaj_m1.2.2.2]
          · have hne_p : (c (m + d)).pos i0 ≠ (c s).pos i1 := htrip.2.2 (m + d) (by omega) (by omega)
            have hne_i1 : (c (m + d)).pos i0 ≠ (c (m + d)).pos i1 := by
              rw [(hconst (m + d) (by omega) (by omega)).2.1]; exact hne_p
            have hagnk : (viewOf home (c (m + d)) i1).agents ≠ k :=
              fun hk => hne_i1 ((agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).1.1 hk)
            simp [hagnk]
        have hst : stOf c (m + d + 1) i1 =
            (mStep k (stOf c (m + d) i1) (viewOf home (c (m + d)) i1)).1 := by
          rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
        have hall := mStep_mode0_nv0_all k _ _ hmo_p (hst ▸ hnv_cur)
        obtain ⟨hlm', hhl', hab'⟩ := hall.2.2.2.2.2.2.2.2.1 hml_false
        have heq_md : m + (d + 1) = m + d + 1 := by omega
        rw [heq_md, hst]
        refine ⟨hlm'.trans hlm_p, hhl'.trans hhl_p, ?_, fun _ => hall.2.2.2.2.2.1.trans hml_false⟩
        rw [hab', hab_p, hblv_p]; simp
  -- At m + 2 * n, ml = true, hl = true, ab = true, lm = m, (m + 2 * n) - m = 2 * n > 2 -> nv = n ≠ 0!
  obtain ⟨hlm_e, hhl_e, hab_e, hmlp_e⟩ := hmaj_track (2 * n) (by omega) le_rfl
  have hmlp_ef : (stOf c (m + 2 * n) i1).mlp = false := hmlp_e (by omega)
  have hmo_e : (stOf c (m + 2 * n) i1).mode = 0 :=
    mode_maj_zero_of_nv_zero hs hc hrk1 (hnv_le (m + 2 * n) (by omega))
  have hbl_e : (c (m + 2 * n)).blocked i1 = true := by
    simpa [show m + 2 * n - 1 + 1 = m + 2 * n by omega] using hbl (m + 2 * n - 1) (by omega) (by omega)
  have hblv_e : (viewOf home (c (m + 2 * n)) i1).blocked = true := hbl_e
  have hpos_e1 : (c (m + 2 * n)).pos i0 = (c (m + 2 * n)).pos i1 := by
    rw [hpos_end, hpos_const (m + 2 * n) (by omega) (by omega)]
  have hag_e : (viewOf home (c (m + 2 * n)) i1).agents = k :=
    (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).1.2 hpos_e1
  have hnv_e1 := hnv_le (m + 2 * n + 1) (by omega)
  have hst_e : stOf c (m + 2 * n + 1) i1 =
      (mStep k (stOf c (m + 2 * n) i1) (viewOf home (c (m + 2 * n)) i1)).1 := by
    rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
  have hnoT := (mStep_mode0_nv0_all k _ _ hmo_e (hst_e ▸ hnv_e1)).2.2.2.2.2.2.2.2.2
  apply hnoT
  refine ⟨by simp [hag_e, hmlp_ef], hhl_e, by simp [hab_e, hblv_e], ?_⟩
  rw [stOf_t hs hc, hlm_e]; omega

private theorem phaseA_majors_informed {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0) :
    (stOf c (8 * n ^ 2 - 4 * n + 2) i1).nv ≠ 0 := by
  have hn := hs.1
  by_cases hnv : (stOf c (8 * n ^ 2 - 4 * n + 2) i1).nv = 0
  swap; exact hnv
  exfalso
  set T := (2 * n - 1) * (4 * n)
  have hT_eq : T = 8 * n ^ 2 - 4 * n := by
    dsimp only [T]
    rw [Nat.sub_mul, one_mul]
    have h24 : 2 * n * (4 * n) = 8 * n ^ 2 := by ring
    rw [h24]
  have hT2 : T + 2 = 8 * n ^ 2 - 4 * n + 2 := by rw [hT_eq]
  have hnvT : (stOf c (T + 2) i1).nv = 0 := (congrArg (fun u => (stOf c u i1).nv) hT2).trans hnv
  have hblock : ∀ b < 2 * n - 1, ∃ t, b * (4 * n) ≤ t ∧ t < (b + 1) * (4 * n) ∧
      (c (t + 1)).blocked i1 = false := by
    intro b hb
    by_contra hall
    push_neg at hall
    have hbl : ∀ t, b * (4 * n) ≤ t → t < b * (4 * n) + 4 * n → (c (t + 1)).blocked i1 = true := by
      intro t ht1 ht2
      have hne := hall t ht1 (by linarith)
      exact Bool.eq_true_of_not_eq_false hne
    have hdw : b * (4 * n) + 4 * n + 1 ≤ DW n := by
      unfold DW
      have h4 : 4 * n ≤ 8 * n ^ 2 := by nlinarith
      have hleT : (b + 1) * (4 * n) ≤ T := Nat.mul_le_mul_right (4 * n) (by omega)
      have hmul : b * (4 * n) + 4 * n = (b + 1) * (4 * n) := by ring
      omega
    have hinf := blocked_interval_informs_majors hs hc hsound hrk0 hrk1 hdw hbl
    have hle : b * (4 * n) + 4 * n + 1 ≤ T + 2 := by
      have : (b + 1) * (4 * n) ≤ T := Nat.mul_le_mul_right (4 * n) (by omega)
      have hmul : b * (4 * n) + 4 * n = (b + 1) * (4 * n) := by ring
      omega
    have hmon := nv_mono hs hc hle hinf
    rw [hnvT] at hmon
    exact hinf hmon.symm
  classical
  choose f hf1 hf2 hf3 using hblock
  let S := (Finset.range (2 * n - 1)).attach.image fun b => f b.1 (Finset.mem_range.1 b.2)
  have hinj : Function.Injective (fun b : {x // x ∈ Finset.range (2 * n - 1)} =>
      f b.1 (Finset.mem_range.1 b.2)) := by
    intro b₁ b₂ heq
    apply Subtype.ext
    have h1a := hf1 b₁.1 (Finset.mem_range.1 b₁.2)
    have h1b := hf2 b₁.1 (Finset.mem_range.1 b₁.2)
    have h2a := hf1 b₂.1 (Finset.mem_range.1 b₂.2)
    have h2b := hf2 b₂.1 (Finset.mem_range.1 b₂.2)
    dsimp only at heq
    rw [heq] at h1a h1b
    nlinarith
  have hScard : S.card = 2 * n - 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_range]
  have hSsub : S ⊆ (Finset.range (T + 1)).filter fun t => (c (t + 1)).blocked i1 = false := by
    intro t ht
    simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at ht
    obtain ⟨b, hb, rfl⟩ := ht
    have hb' := Finset.mem_range.1 hb
    have hlt : f b hb' < T := by
      have h2 := hf2 b hb'
      have : (b + 1) * (4 * n) ≤ T := Nat.mul_le_mul_right (4 * n) (by omega)
      omega
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hf3 b hb'⟩
  have hle := maj_unblocked_count_le hs hc hrk1 (T := T + 1) hnvT
  have hcard_le : S.card ≤ ((Finset.range (T + 1)).filter fun t => (c (t + 1)).blocked i1 = false).card :=
    Finset.card_le_card hSsub
  omega

/-! ## 7. Phase B1: TellN delivers `n` to the minor by `m + n + 4` -/

private theorem mStep_mode2_inv {k : ℕ} {s : PSt} {v : View} (hmo : s.mode ≤ 1)
    (h1nv : s.mode = 1 → s.nv ≠ 0) (hnext : (mStep k s v).1.mode = 2) :
    (decide (v.agents = k) && !s.mlp) = true ∧
    (mStep k s v).1.lm = s.t ∧ (mStep k s v).1.aw = false ∧
    (mStep k s v).1.nv ≠ 0 ∧
    (mStep k s v).2 = (if s.rk = 1 then .cw else if s.rk = 2 then .ccw else .stay) := by
  obtain h0 | h1 : s.mode = 0 ∨ s.mode = 1 := by omega
  · rw [mStep_mode0_unfold k s v h0] at hnext ⊢
    dsimp only at hnext ⊢
    set ml : Bool := decide (v.agents = k) && !s.mlp
    set s2 := mStepS2 k s v
    set ab : Bool := s.ab && (decide (s.t = 0) || v.blocked)
    set nT := if ml = true ∧ s.hl = true ∧ ab = true ∧ 2 < s.t - s.lm then (s.t - s.lm) / 2 else 0
    set nv := if s2.nv ≠ 0 then s2.nv else nT
    set s3 := if ml then { s2 with lm := s.t, hl := true, ab := true, nv := nv }
      else { s2 with ab := ab, nv := nv }
    by_cases hnv0 : nv = 0
    · rw [if_pos hnv0] at hnext
      have hs2m : s2.mode = 0 := by rw [mStepS2_mode, h0]
      cases hml : ml <;> simp [s3, hml, hs2m] at hnext
    · rw [if_neg hnv0] at hnext ⊢
      cases hml : ml
      · simp [hml] at hnext
      · simp only [hml, ↓reduceIte, tellStart] at hnext ⊢
        have hrk : s3.rk = s.rk := by simp [s3, hml, s2, mStepS2_rk]
        have hnv3 : s3.nv = nv := by simp [s3, hml]
        rw [hrk, hnv3]
        simp [hnv0]
  · rw [mStep_mode1_unfold k s v h1] at hnext ⊢
    dsimp only at hnext ⊢
    cases hml : (decide (v.agents = k) && !s.mlp)
    · simp only [hml, Bool.false_eq_true, ↓reduceIte] at hnext
      by_cases hlt : s.t < s.s + Ttell s.nv
      · rw [if_pos hlt] at hnext; simp [h1] at hnext
      · rw [if_neg hlt] at hnext; simp [h1] at hnext
    · simp only [hml, ↓reduceIte, tellStart] at hnext ⊢
      simp [h1nv h1]

private theorem phaseB1_tellN {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {m : ℕ} (hmdw : m + n + 4 ≤ DW n)
    (hm_le1 : (stOf c m i1).mode ≤ 1) (hm_next2 : (stOf c (m + 1) i1).mode = 2) :
    (stOf c (m + n + 4) i0).nv ≠ 0 := by
  have hn := hs.1
  have hk4 := hs.2.1
  obtain ⟨r1, hr1⟩ := exists_rk hs 1 (by omega)
  obtain ⟨r2, hr2⟩ := exists_rk hs 2 (by omega)
  obtain ⟨r3, hr3⟩ := exists_rk hs 3 (by omega)
  have hlock := lockstep hs hc hrk1 m hm_le1
  set p := (c m).pos i1
  set τ := m + n + 2
  -- Step 1: at m, ml = true and all majors enter mode 2 via tellStart
  have hstep1_m : stOf c (m + 1) i1 = (mStep k (stOf c m i1) (viewOf home (c m) i1)).1 := by
    rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
  have h1nv_i1 : (stOf c m i1).mode = 1 → (stOf c m i1).nv ≠ 0 := fun h1 h0 => by
    have := mode_maj_zero_of_nv_zero hs hc hrk1 h0; omega
  obtain ⟨hml_m, _, _, hnv_m1, _⟩ := mStep_mode2_inv hm_le1 h1nv_i1 (hstep1_m ▸ hm_next2)
  have hnv_m1_eq : (stOf c (m + 1) i1).nv = n := nv_eq_n hsound (hstep1_m ▸ hnv_m1)
  have hag_m_eq : (viewOf home (c m) i1).agents = k := by simp_all
  have hmlp_mf : (stOf c m i1).mlp = false := by simp_all
  have hpos0_m : (c m).pos i0 = p := (agents_eq_k_iff hs hc hrk0 hrk1 hm_le1).1.1 hag_m_eq
  -- Every major j executes tellStart at m
  have hmaj_m1 : ∀ j : Fin k, rk j ≠ 0 →
      (stOf c (m + 1) j).mode = 2 ∧ (stOf c (m + 1) j).lm = m ∧
      (stOf c (m + 1) j).nv = n ∧ (stOf c (m + 1) j).aw = false ∧
      (c (m + 1)).pos j =
        moveResult .undirected (e m) p (if rk j = 1 then .cw else if rk j = 2 then .ccw else .stay) ∧
      (c (m + 1)).blocked j =
        decide ((if rk j = 1 then Move.cw else if rk j = 2 then Move.ccw else Move.stay) ≠ Move.stay ∧
          (c (m + 1)).pos j = p) := by
    intro j hrkj
    obtain ⟨hposj, hsamej, hblj⟩ := hlock j hrkj
    have hstepj : pStepS k (stOf c m j) (viewOf home (c m) j) =
        mStep k (stOf c m j) (viewOf home (c m) j) := by
      simp only [pStepS, stOf_rk hs hc, hrkj, ↓reduceIte]
    have hmode2_j : (mStep k (stOf c m j) (viewOf home (c m) j)).1.mode = 2 := by
      have htok : (viewOf home (c m) j).token = (viewOf home (c m) i1).token := by simp [viewOf, hposj, p]
      have hag : (viewOf home (c m) j).agents = (viewOf home (c m) i1).agents := by simp [viewOf, hposj, p]
      have htm : (stOf c m j).t = (stOf c m i1).t := by rw [stOf_t hs hc, stOf_t hs hc]
      have hbl' : (stOf c m j).t = 0 ∨ (viewOf home (c m) j).blocked = (viewOf home (c m) i1).blocked := by
        rw [stOf_t hs hc]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · exact Or.inl rfl
        · exact Or.inr (by simp [viewOf, hblj hmpos])
      have hstep1' : (mStep k (stOf c m i1) (viewOf home (c m) i1)).1.mode = 2 := by
        rw [← hstep1_m]; exact hm_next2
      obtain h0 | h1 : (stOf c m i1).mode = 0 ∨ (stOf c m i1).mode = 1 := by omega
      · have h0j : (stOf c m j).mode = 0 := hsamej.1.trans h0
        have hs2 := mStepS2_sameMaj k hsamej htm htok hag hbl'
        rw [mStep_mode0_unfold k _ _ h0] at hstep1'
        rw [mStep_mode0_unfold k _ _ h0j]
        dsimp only at hstep1' ⊢
        have hml_eq : (decide ((viewOf home (c m) j).agents = k) && !(stOf c m j).mlp) =
            (decide ((viewOf home (c m) i1).agents = k) && !(stOf c m i1).mlp) := by
          rw [hag, hsamej.2.2.2.2.1]
        have hab_eq : ((stOf c m j).ab && (decide ((stOf c m j).t = 0) || (viewOf home (c m) j).blocked)) =
            ((stOf c m i1).ab && (decide ((stOf c m i1).t = 0) || (viewOf home (c m) i1).blocked)) := by
          rcases hbl' with ht0 | hbl'
          · have ht0' : (stOf c m i1).t = 0 := htm ▸ ht0
            simp [ht0, ht0', hsamej.2.2.2.2.2.2.2.1]
          · simp [htm, hbl', hsamej.2.2.2.2.2.2.2.1]
        rw [hml_eq, hab_eq, htm, hsamej.2.2.2.2.2.2.1, hsamej.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]
        set ml : Bool := decide ((viewOf home (c m) i1).agents = k) && !(stOf c m i1).mlp
        set ab : Bool := (stOf c m i1).ab && (decide ((stOf c m i1).t = 0) || (viewOf home (c m) i1).blocked)
        set nT := if ml = true ∧ (stOf c m i1).hl = true ∧ ab = true ∧
            2 < (stOf c m i1).t - (stOf c m i1).lm then ((stOf c m i1).t - (stOf c m i1).lm) / 2 else 0
        set nv := if (mStepS2 k (stOf c m i1) (viewOf home (c m) i1)).nv ≠ 0
            then (mStepS2 k (stOf c m i1) (viewOf home (c m) i1)).nv else nT
        by_cases hnv0 : nv = 0
        · simp only [hnv0, ↓reduceIte] at hstep1'
          have hs2m : (mStepS2 k (stOf c m i1) (viewOf home (c m) i1)).mode = 0 := by
            rw [mStepS2_mode, h0]
          cases hml : ml <;> simp [hml, hs2m] at hstep1'
        · simp only [hnv0, ↓reduceIte] at hstep1' ⊢
          cases hml : ml
          · simp [hml] at hstep1'
          · simp [hml, tellStart]
      · have h1j : (stOf c m j).mode = 1 := hsamej.1.trans h1
        rw [mStep_mode1_unfold k _ _ h1] at hstep1'
        rw [mStep_mode1_unfold k _ _ h1j]
        dsimp only at hstep1' ⊢
        have hml_eq : (decide ((viewOf home (c m) j).agents = k) && !(stOf c m j).mlp) =
            (decide ((viewOf home (c m) i1).agents = k) && !(stOf c m i1).mlp) := by
          rw [hag, hsamej.2.2.2.2.1]
        rw [hml_eq]
        cases hml : (decide ((viewOf home (c m) i1).agents = k) && !(stOf c m i1).mlp)
        · simp only [hml, Bool.false_eq_true, ↓reduceIte] at hstep1'
          by_cases hlt : (stOf c m i1).t < (stOf c m i1).s + Ttell (stOf c m i1).nv
          · simp only [hlt, ↓reduceIte] at hstep1'; omega
          · simp only [hlt, ↓reduceIte] at hstep1'; omega
        · simp [hml, tellStart]
    have h1nv_j : (stOf c m j).mode = 1 → (stOf c m j).nv ≠ 0 := fun h1 h0 => by
      have := mode_maj_zero_of_nv_zero hs hc hrkj h0; omega
    obtain ⟨_, hlmj, hawj, hnvj, hmvj⟩ := mStep_mode2_inv (by rw [hsamej.1]; exact hm_le1) h1nv_j hmode2_j
    rw [stOf_rk hs hc] at hmvj
    have hpos_next : (c (m + 1)).pos j =
        moveResult .undirected (e m) p (if rk j = 1 then .cw else if rk j = 2 then .ccw else .stay) := by
      rw [pos_succ hs hc, hstepj, hmvj, hposj]
    have hst_next : stOf c (m + 1) j = (mStep k (stOf c m j) (viewOf home (c m) j)).1 := by
      rw [stOf_succ hs hc, hstepj]
    refine ⟨hst_next ▸ hmode2_j, hst_next ▸ (hlmj.trans (stOf_t hs hc m j)),
      nv_eq_n hsound (hst_next ▸ hnvj), hst_next ▸ hawj, hpos_next, ?_⟩
    rw [blocked_succ hs hc, hstepj, hmvj, hposj]
  -- Minor at m + 1 is at p in mode 2
  have hminor_m_le1 : (stOf c m i0).mode ≤ 1 := by
    have hinv := minor_mode_mlp_inv hs hc hsound hrk0 hrk1 m (by omega) hm_le1
    have hne2 : (stOf c m i0).mode ≠ 2 := fun h2 => by
      have := hinv.2.2 h2 hpos0_m; simp_all
    omega
  have hminor_m1 : (c (m + 1)).pos i0 = p ∧ (stOf c (m + 1) i0).mode = 2 := by
    have hnostop := minor_not_stopped hs hc hsound (by omega : m < DW n) i0
    have hag0 := (agents_eq_k_iff hs hc hrk0 hrk1 hm_le1).2.1.2 hpos0_m
    have hstep0 : pStepS k (stOf c m i0) (viewOf home (c m) i0) =
        wStep k (stOf c m i0) (viewOf home (c m) i0) := by
      simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
    obtain h0 | h1 : (stOf c m i0).mode = 0 ∨ (stOf c m i0).mode = 1 := by omega
    · constructor
      · rw [pos_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h0, hag0, ↓reduceIte, moveResult, hpos0_m]
      · rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h0, hag0, ↓reduceIte]
    · constructor
      · rw [pos_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h1, hag0, ↓reduceIte, moveResult, hpos0_m]
      · rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [h1, hag0, ↓reduceIte]
  -- Define count at p
  let cnt : ℕ → ℕ := fun t => (Finset.univ.filter fun j => (c t).pos j = p).card
  -- At m + 1: 2 ≤ cnt (m + 1) < k
  have hcnt_m1_ge2 : 2 ≤ cnt (m + 1) := by
    have hsub : ({i0, r3} : Finset (Fin k)) ⊆ Finset.univ.filter (fun j => (c (m + 1)).pos j = p) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hj with hji0 | hjr3
      · rw [hji0]; exact hminor_m1.1
      · rw [hjr3]
        have h3 := (hmaj_m1 r3 (by omega)).2.2.2.2.1
        simp only [hr3, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff, moveResult] at h3
        exact h3
    have hne : i0 ≠ r3 := fun h => by rw [h] at hrk0; omega
    calc 2 = ({i0, r3} : Finset (Fin k)).card := by rw [Finset.card_pair hne]
      _ ≤ cnt (m + 1) := Finset.card_le_card hsub
  have hcnt_m1_ltk : cnt (m + 1) < k := by
    have hex_away : ∃ j : Fin k, (c (m + 1)).pos j ≠ p := by
      by_cases he : e m = some p
      · refine ⟨r2, ?_⟩
        have h2 := (hmaj_m1 r2 (by omega)).2.2.2.2.1
        simp only [hr2, Nat.reduceEqDiff, ↓reduceIte, he, moveResult, reduceCtorEq,
          Option.some.injEq, false_or] at h2
        rw [h2, if_neg (zmod_sub_one_ne hn p).symm]
        exact zmod_sub_one_ne hn p
      · refine ⟨r1, ?_⟩
        have h1 := (hmaj_m1 r1 (by omega)).2.2.2.2.1
        simp only [hr1, ↓reduceIte, moveResult, he] at h1
        rw [h1]
        exact zmod_add_one_ne hn p
    obtain ⟨j, hj⟩ := hex_away
    have hssub : Finset.univ.filter (fun i => (c (m + 1)).pos i = p) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => hj ?_⟩
      have hmem : j ∈ Finset.univ.filter (fun i => (c (m + 1)).pos i = p) := by
        rw [heq]; exact Finset.mem_univ _
      exact (Finset.mem_filter.1 hmem).2
    simpa [cnt, Fintype.card_fin] using Finset.card_lt_card hssub
  -- Helper: aw_eff for r1, r2 during [m + 1, τ]
  let awEff : ℕ → Fin k → Bool := fun t j =>
    if t = m + 1 then !(c t).blocked j else ((stOf c t j).aw && (c t).blocked j)
  -- Step 2: Majors-only induction for t = m + 1 + d ≤ τ (tellStep never reads minor's position!)
  have hmaj_tell : ∀ d, m + 1 + d ≤ τ →
      let t := m + 1 + d
      (∀ j : Fin k, rk j ≠ 0 →
        (stOf c t j).mode = 2 ∧ (stOf c t j).lm = m ∧ (stOf c t j).nv = n) ∧
      (∀ j : Fin k, 3 ≤ rk j → (c t).pos j = p) ∧
      (awEff t r1 = false ↔ (c t).pos r1 = p) ∧
      (awEff t r1 = true → (c t).pos r1 = p + 1) ∧
      (awEff t r2 = false ↔ (c t).pos r2 = p) ∧
      (awEff t r2 = true → (c t).pos r2 = p - 1) ∧
      (1 ≤ d → (c t).pos r1 = p ∨ (c t).pos r2 = p) ∧
      (1 ≤ d → ∀ j : Fin k, rk j ≠ 0 → (c (t - 1)).pos j = p → (c t).pos j = p) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      refine ⟨fun j hj => ⟨(hmaj_m1 j hj).1, (hmaj_m1 j hj).2.1, (hmaj_m1 j hj).2.2.1⟩,
        fun j hj3 => ?_, ?_, ?_, ?_, ?_, by omega, by omega⟩
      · have h := (hmaj_m1 j (by omega)).2.2.2.2.1
        have h1 : rk j ≠ 1 := by omega
        have h2 : rk j ≠ 2 := by omega
        simp only [h1, h2, ↓reduceIte, moveResult] at h
        exact h
      · have hp1 := (hmaj_m1 r1 (by omega)).2.2.2.2.1
        have hb1 := (hmaj_m1 r1 (by omega)).2.2.2.2.2
        simp only [hr1, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and] at hp1 hb1
        simp only [awEff, ↓reduceIte, hb1, Bool.not_eq_false', decide_eq_true_eq]
      · have hp1 := (hmaj_m1 r1 (by omega)).2.2.2.2.1
        have hb1 := (hmaj_m1 r1 (by omega)).2.2.2.2.2
        simp only [hr1, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and] at hp1 hb1
        simp only [awEff, ↓reduceIte, hb1, Bool.not_eq_true', decide_eq_false_iff_not]
        intro hne
        rw [hp1] at hne ⊢
        simp only [moveResult] at hne ⊢
        split_ifs at hne ⊢ <;> simp_all
      · have hp2 := (hmaj_m1 r2 (by omega)).2.2.2.2.1
        have hb2 := (hmaj_m1 r2 (by omega)).2.2.2.2.2
        simp only [hr2, Nat.reduceEqDiff, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and] at hp2 hb2
        simp only [awEff, ↓reduceIte, hb2, Bool.not_eq_false', decide_eq_true_eq]
      · have hp2 := (hmaj_m1 r2 (by omega)).2.2.2.2.1
        have hb2 := (hmaj_m1 r2 (by omega)).2.2.2.2.2
        simp only [hr2, Nat.reduceEqDiff, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
          true_and] at hp2 hb2
        simp only [awEff, ↓reduceIte, hb2, Bool.not_eq_true', decide_eq_false_iff_not]
        intro hne
        rw [hp2] at hne ⊢
        simp only [moveResult, reduceCtorEq, false_or] at hne ⊢
        split_ifs at hne ⊢ <;> simp_all
    | succ d ih =>
      intro hle
      obtain ⟨hmaj_p, hge3_p, haw1f, haw1t, haw2f, haw2t, _, _⟩ := ih (by omega)
      set t := m + 1 + d
      have htlt : t < τ := by omega
      have htell_step : ∀ j : Fin k, rk j ≠ 0 →
          stOf c (t + 1) j = (tellStep (stOf c t j) (viewOf home (c t) j)).1 ∧
          (c (t + 1)).pos j =
            moveResult .undirected (e t) ((c t).pos j)
              (tellStep (stOf c t j) (viewOf home (c t) j)).2 ∧
          (c (t + 1)).blocked j =
            decide ((tellStep (stOf c t j) (viewOf home (c t) j)).2 ≠ .stay ∧
              (c (t + 1)).pos j = (c t).pos j) := by
        intro j hrkj
        have hmo2 := (hmaj_p j hrkj).1
        have hsp : pStepS k (stOf c t j) (viewOf home (c t) j) =
            tellStep (stOf c t j) (viewOf home (c t) j) := by
          simp only [pStepS, stOf_rk hs hc, hrkj, ↓reduceIte, mStep, hmo2]
        exact ⟨by rw [stOf_succ hs hc, hsp], by rw [pos_succ hs hc, hsp],
          by rw [blocked_succ hs hc, hsp]⟩
      have hr1_next : (stOf c (t + 1) r1).aw = awEff t r1 ∧
          (c (t + 1)).pos r1 =
            moveResult .undirected (e t) ((c t).pos r1) (if awEff t r1 then .ccw else .stay) ∧
          (c (t + 1)).blocked r1 =
            decide ((if awEff t r1 then Move.ccw else Move.stay) ≠ Move.stay ∧ (c (t + 1)).pos r1 = (c t).pos r1) := by
        obtain ⟨hst1, hpos1, hbl1⟩ := htell_step r1 (by omega)
        obtain ⟨hmo, hlm, hnv⟩ := hmaj_p r1 (by omega)
        have hτ : (stOf c t r1).lm + (stOf c t r1).nv + 2 = τ := by omega
        have ht_eq : (stOf c t r1).t = t := stOf_t hs hc t r1
        have hrk_eq : (stOf c t r1).rk = 1 := by rw [stOf_rk hs hc, hr1]
        have hts : tellStep (stOf c t r1) (viewOf home (c t) r1) =
            ({ stOf c t r1 with t := t + 1, aw := awEff t r1 },
              if awEff t r1 then .ccw else .stay) := by
          unfold tellStep
          simp only [ht_eq, hτ, hrk_eq, true_or, ↓reduceIte, htlt, viewOf, awEff, hlm, hnv, τ]
        rw [hts] at hst1 hpos1 hbl1
        exact ⟨by rw [hst1], hpos1, hbl1⟩
      have hr2_next : (stOf c (t + 1) r2).aw = awEff t r2 ∧
          (c (t + 1)).pos r2 =
            moveResult .undirected (e t) ((c t).pos r2) (if awEff t r2 then .cw else .stay) ∧
          (c (t + 1)).blocked r2 =
            decide ((if awEff t r2 then Move.cw else Move.stay) ≠ Move.stay ∧ (c (t + 1)).pos r2 = (c t).pos r2) := by
        obtain ⟨hst2, hpos2, hbl2⟩ := htell_step r2 (by omega)
        obtain ⟨hmo, hlm, hnv⟩ := hmaj_p r2 (by omega)
        have hτ : (stOf c t r2).lm + (stOf c t r2).nv + 2 = τ := by omega
        have ht_eq : (stOf c t r2).t = t := stOf_t hs hc t r2
        have hrk_eq : (stOf c t r2).rk = 2 := by rw [stOf_rk hs hc, hr2]
        have hts : tellStep (stOf c t r2) (viewOf home (c t) r2) =
            ({ stOf c t r2 with t := t + 1, aw := awEff t r2 },
              if awEff t r2 then .cw else .stay) := by
          unfold tellStep
          simp only [ht_eq, hτ, hrk_eq, or_true, ↓reduceIte, htlt, Nat.reduceEqDiff, viewOf, awEff, hlm, hnv, τ]
        rw [hts] at hst2 hpos2 hbl2
        exact ⟨by rw [hst2], hpos2, hbl2⟩
      have hmaj_next : ∀ j : Fin k, rk j ≠ 0 →
          (stOf c (t + 1) j).mode = 2 ∧ (stOf c (t + 1) j).lm = m ∧ (stOf c (t + 1) j).nv = n := by
        intro j hrkj
        obtain ⟨hstj, _, _⟩ := htell_step j hrkj
        obtain ⟨hmo, hlm, hnv⟩ := hmaj_p j hrkj
        have hτ : (stOf c t j).lm + (stOf c t j).nv + 2 = τ := by omega
        have ht_eq : (stOf c t j).t = t := stOf_t hs hc t j
        rw [hstj]
        generalize hs_j : stOf c t j = s_j at hmo hlm hnv hτ ht_eq
        unfold tellStep
        simp only [ht_eq, hτ, htlt, ↓reduceIte, Nat.ne_of_lt htlt, and_false]
        by_cases h12 : s_j.rk = 1 ∨ s_j.rk = 2
        · simp only [h12, ↓reduceIte, hmo, hlm, hnv, and_self]
        · simp only [h12, ↓reduceIte, hmo, hlm, hnv, and_self]
      have hge3_next : ∀ j : Fin k, 3 ≤ rk j → (c (t + 1)).pos j = p := by
        intro j hj3
        obtain ⟨_, hposj, _⟩ := htell_step j (by omega)
        obtain ⟨_, hlm, hnv⟩ := hmaj_p j (by omega)
        have hτ : (stOf c t j).lm + (stOf c t j).nv + 2 = τ := by omega
        have ht_eq : (stOf c t j).t = t := stOf_t hs hc t j
        have hrk_eq : (stOf c t j).rk = rk j := stOf_rk hs hc t j
        have h12 : ¬((stOf c t j).rk = 1 ∨ (stOf c t j).rk = 2) := by omega
        rw [hposj]; unfold tellStep
        simp only [ht_eq, hτ, h12, ↓reduceIte, htlt, Nat.ne_of_lt htlt, and_false, moveResult]
        exact hge3_p j hj3
      have hne_m1 : t + 1 ≠ m + 1 := by omega
      have haw1_next : (awEff (t + 1) r1 = false ↔ (c (t + 1)).pos r1 = p) ∧
          (awEff (t + 1) r1 = true → (c (t + 1)).pos r1 = p + 1) := by
        cases h1 : awEff t r1
        · have hp1 := haw1f.1 h1
          have hpos' : (c (t + 1)).pos r1 = p := by
            rw [hr1_next.2.1, h1]; simpa [moveResult] using hp1
          simp only [awEff, hne_m1, ↓reduceIte, hr1_next.1, h1, Bool.false_and, hpos']
          simp
        · have hp1 := haw1t h1
          have hpos' : (c (t + 1)).pos r1 = if e t = some p then p + 1 else p := by
            rw [hr1_next.2.1, h1, hp1]
            simp only [↓reduceIte, moveResult, reduceCtorEq, false_or, add_sub_cancel_right]
          have hbl' : (c (t + 1)).blocked r1 = decide (e t = some p) := by
            rw [hr1_next.2.2, h1, hpos', hp1]
            simp only [↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
            by_cases he : e t = some p <;> simp [he, (zmod_add_one_ne hn p).symm]
          simp only [awEff, hne_m1, ↓reduceIte, hr1_next.1, h1, Bool.true_and, hbl', hpos']
          by_cases he : e t = some p <;> simp [he, zmod_add_one_ne hn]
      have haw2_next : (awEff (t + 1) r2 = false ↔ (c (t + 1)).pos r2 = p) ∧
          (awEff (t + 1) r2 = true → (c (t + 1)).pos r2 = p - 1) := by
        cases h2 : awEff t r2
        · have hp2 := haw2f.1 h2
          have hpos' : (c (t + 1)).pos r2 = p := by
            rw [hr2_next.2.1, h2]; simpa [moveResult] using hp2
          simp only [awEff, hne_m1, ↓reduceIte, hr2_next.1, h2, Bool.false_and, hpos']
          simp
        · have hp2 := haw2t h2
          have hpos' : (c (t + 1)).pos r2 = if e t = some (p - 1) then p - 1 else p := by
            rw [hr2_next.2.1, h2, hp2]
            simp only [↓reduceIte, moveResult, sub_add_cancel]
          have hbl' : (c (t + 1)).blocked r2 = decide (e t = some (p - 1)) := by
            rw [hr2_next.2.2, h2, hpos', hp2]
            simp only [↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
            by_cases he : e t = some (p - 1) <;> simp [he, (zmod_sub_one_ne hn p).symm]
          simp only [awEff, hne_m1, ↓reduceIte, hr2_next.1, h2, Bool.true_and, hbl', hpos']
          by_cases he : e t = some (p - 1) <;> simp [he, zmod_sub_one_ne hn]
      have hone_next : (c (t + 1)).pos r1 = p ∨ (c (t + 1)).pos r2 = p := by
        cases h1 : awEff t r1
        · left; rw [hr1_next.2.1, h1]; simpa [moveResult] using haw1f.1 h1
        · cases h2 : awEff t r2
          · right; rw [hr2_next.2.1, h2]; simpa [moveResult] using haw2f.1 h2
          · by_cases he : e t = some p
            · right
              rw [hr2_next.2.1, h2, haw2t h2]
              simp only [↓reduceIte, moveResult, he, Option.some.injEq, (zmod_sub_one_ne hn p).symm,
                sub_add_cancel]
            · left
              rw [hr1_next.2.1, h1, haw1t h1]
              simp only [↓reduceIte, moveResult, reduceCtorEq, false_or, add_sub_cancel_right, he]
      have hstay_p : ∀ j : Fin k, rk j ≠ 0 → (c t).pos j = p → (c (t + 1)).pos j = p := by
        intro j hrkj hjp
        by_cases hj3 : 3 ≤ rk j
        · exact hge3_next j hj3
        · obtain hj1 | hj2 : rk j = 1 ∨ rk j = 2 := by omega
          · have heqj : j = r1 := hs.2.2.2.2.1 (hj1.trans hr1.symm)
            rw [heqj] at hjp ⊢
            have h1 : awEff t r1 = false := haw1f.2 hjp
            rw [hr1_next.2.1, h1]; simpa [moveResult] using hjp
          · have heqj : j = r2 := hs.2.2.2.2.1 (hj2.trans hr2.symm)
            rw [heqj] at hjp ⊢
            have h2 : awEff t r2 = false := haw2f.2 hjp
            rw [hr2_next.2.1, h2]; simpa [moveResult] using hjp
      have hsucc : m + 1 + (d + 1) = t + 1 := by omega
      rw [hsucc]
      refine ⟨hmaj_next, hge3_next, haw1_next.1, haw1_next.2, haw2_next.1, haw2_next.2,
        fun _ => hone_next, fun _ j hrkj hjp => hstay_p j hrkj (by simpa [Nat.add_sub_cancel] using hjp)⟩
  -- Step 3: Minor stays in mode 3 at p with pc = cnt (t - 1) for all t ∈ [m + 2, τ + 1]
  have hmin_tell : ∀ d, m + 1 + d ≤ τ →
      (c (m + 1 + d + 1)).pos i0 = p ∧ (stOf c (m + 1 + d + 1) i0).mode = 3 ∧
      (stOf c (m + 1 + d + 1) i0).lm = m ∧ (stOf c (m + 1 + d + 1) i0).pc = cnt (m + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      have hnostop := minor_not_stopped hs hc hsound (by omega : m + 1 < DW n) i0
      have hstep0 : pStepS k (stOf c (m + 1) i0) (viewOf home (c (m + 1)) i0) =
          wStep k (stOf c (m + 1) i0) (viewOf home (c (m + 1)) i0) := by
        simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
      have hag_eq : (viewOf home (c (m + 1)) i0).agents = cnt (m + 1) := by
        simp [viewOf, cnt, hminor_m1.1]
      have hcond : 2 ≤ (viewOf home (c (m + 1)) i0).agents ∧ (viewOf home (c (m + 1)) i0).agents < k := by
        rw [hag_eq]; exact ⟨hcnt_m1_ge2, hcnt_m1_ltk⟩
      have hp_next : (c (m + 1 + 1)).pos i0 = p := by
        rw [pos_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hminor_m1.2, hcond, and_self, ↓reduceIte, moveResult, hminor_m1.1]
      have hm_next : (stOf c (m + 1 + 1) i0).mode = 3 := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hminor_m1.2, hcond, and_self, ↓reduceIte]
      have hl_next : (stOf c (m + 1 + 1) i0).lm = m := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hminor_m1.2, hcond, and_self, ↓reduceIte, stOf_t hs hc]; omega
      have hpc_next : (stOf c (m + 1 + 1) i0).pc = cnt (m + 1) := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hminor_m1.2, hcond, and_self, ↓reduceIte]
        exact hag_eq
      exact ⟨hp_next, hm_next, hl_next, hpc_next⟩
    | succ d ih =>
      intro hle
      obtain ⟨hpos0, hmo0, hlm0, hpc0⟩ := ih (by omega)
      set t := m + 1 + (d + 1)
      have htm1 : m + 1 + d + 1 = t := by omega
      rw [htm1] at hpos0 hmo0 hlm0 hpc0
      have hstay := (hmaj_tell (d + 1) hle).2.2.2.2.2.2.2 (by omega)
      have hsub : Finset.univ.filter (fun j => (c (m + 1 + d)).pos j = p) ⊆
          Finset.univ.filter (fun j => (c t).pos j = p) := by
        intro j hj
        have hjp : (c (m + 1 + d)).pos j = p := (Finset.mem_filter.1 hj).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        by_cases hj0 : rk j = 0
        · have heqj : j = i0 := hs.2.2.2.2.1 (hj0.trans hrk0.symm)
          subst heqj; exact hpos0
        · exact hstay j hj0 (by simpa [t, show m + 1 + (d + 1) - 1 = m + 1 + d by omega] using hjp)
      have hcnt_le : cnt (m + 1 + d) ≤ cnt t := Finset.card_le_card hsub
      have hnostop := minor_not_stopped hs hc hsound (by omega : t < DW n) i0
      have hstep0 : pStepS k (stOf c t i0) (viewOf home (c t) i0) =
          wStep k (stOf c t i0) (viewOf home (c t) i0) := by
        simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
      have hag_eq : (viewOf home (c t) i0).agents = cnt t := by simp [viewOf, cnt, hpos0]
      have hnotlt : ¬((viewOf home (c t) i0).agents < (stOf c t i0).pc) := by
        rw [hag_eq, hpc0]; omega
      have hp_next : (c (t + 1)).pos i0 = p := by
        rw [pos_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hmo0, hnotlt, ↓reduceIte, moveResult, hpos0]
      have hm_next : (stOf c (t + 1) i0).mode = 3 := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hmo0, hnotlt, ↓reduceIte]
      have hl_next : (stOf c (t + 1) i0).lm = m := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hmo0, hnotlt, ↓reduceIte, hlm0]
      have hpc_next : (stOf c (t + 1) i0).pc = cnt t := by
        rw [stOf_succ hs hc, hstep0]; unfold wStep; rw [if_neg hnostop]
        simp only [hmo0, hnotlt, ↓reduceIte]
        exact hag_eq
      exact ⟨hp_next, hm_next, hl_next, hpc_next⟩
  -- Step 4: At t = τ = m + 1 + (n + 1): cnt (τ + 1) < cnt τ!
  have hd_tau : m + 1 + (n + 1) = τ := by omega
  obtain ⟨hmaj_τ, hge3_τ, haw1f_τ, _, haw2f_τ, _, hone_τ, _⟩ := hmaj_tell (n + 1) (by omega)
  rw [hd_tau] at hmaj_τ hge3_τ haw1f_τ haw2f_τ hone_τ
  obtain ⟨hpos_τ1, hmo_τ1, hlm_τ1, hpc_τ1⟩ := hmin_tell (n + 1) (by omega)
  rw [hd_tau] at hpos_τ1 hmo_τ1 hlm_τ1 hpc_τ1
  have hτ_ne_m1 : τ ≠ m + 1 := by omega
  have htell_τ : ∀ j : Fin k, rk j ≠ 0 →
      (c (τ + 1)).pos j =
        moveResult .undirected (e τ) ((c τ).pos j)
          (tellStep (stOf c τ j) (viewOf home (c τ) j)).2 := by
    intro j hrkj
    have hmo2 := (hmaj_τ j hrkj).1
    rw [pos_succ hs hc]
    simp only [pStepS, stOf_rk hs hc, hrkj, ↓reduceIte, mStep, hmo2]
  have hsub_τ : Finset.univ.filter (fun j => (c (τ + 1)).pos j = p) ⊆
      Finset.univ.filter (fun j => (c τ).pos j = p) := by
    intro j hj
    have hjp : (c (τ + 1)).pos j = p := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hne
    by_cases hj0 : rk j = 0
    · have heqj : j = i0 := hs.2.2.2.2.1 (hj0.trans hrk0.symm)
      subst heqj
      have hmin_τ := (hmin_tell n (by omega)).1
      have htau' : m + 1 + n + 1 = τ := by omega
      exact hne (htau' ▸ hmin_τ)
    · by_cases hj3 : 3 ≤ rk j
      · exact hne (hge3_τ j hj3)
      · obtain hj1 | hj2 : rk j = 1 ∨ rk j = 2 := by omega
        · have heqj : j = r1 := hs.2.2.2.2.1 (hj1.trans hr1.symm)
          rw [heqj] at hne hjp
          have haw1t : awEff τ r1 = true := by
            generalize haw : awEff τ r1 = b at haw1f_τ
            cases b
            · exact absurd (haw1f_τ.1 rfl) hne
            · rfl
          have hmv : (tellStep (stOf c τ r1) (viewOf home (c τ) r1)).2 = .stay := by
            obtain ⟨_, hlm, hnv⟩ := hmaj_τ r1 (by omega)
            have hτeq : (stOf c τ r1).lm + (stOf c τ r1).nv + 2 = τ := by omega
            have ht_eq : (stOf c τ r1).t = τ := stOf_t hs hc τ r1
            have hrk_eq : (stOf c τ r1).rk = 1 := by rw [stOf_rk hs hc, hr1]
            simp only [awEff, hτ_ne_m1, ↓reduceIte] at haw1t
            generalize hs_r1 : stOf c τ r1 = s_r1 at hlm hnv hτeq ht_eq hrk_eq haw1t
            unfold tellStep
            simp only [ht_eq, hτeq, hrk_eq, true_or, ↓reduceIte, lt_self_iff_false,
              viewOf, hlm, hτ_ne_m1, haw1t, Bool.true_eq_false, and_false, hnv, τ]
          rw [htell_τ r1 (by omega), hmv, moveResult] at hjp
          exact hne hjp
        · have heqj : j = r2 := hs.2.2.2.2.1 (hj2.trans hr2.symm)
          rw [heqj] at hne hjp
          have haw2t : awEff τ r2 = true := by
            generalize haw : awEff τ r2 = b at haw2f_τ
            cases b
            · exact absurd (haw2f_τ.1 rfl) hne
            · rfl
          have hmv : (tellStep (stOf c τ r2) (viewOf home (c τ) r2)).2 = .stay := by
            obtain ⟨_, hlm, hnv⟩ := hmaj_τ r2 (by omega)
            have hτeq : (stOf c τ r2).lm + (stOf c τ r2).nv + 2 = τ := by omega
            have ht_eq : (stOf c τ r2).t = τ := stOf_t hs hc τ r2
            have hrk_eq : (stOf c τ r2).rk = 2 := by rw [stOf_rk hs hc, hr2]
            simp only [awEff, hτ_ne_m1, ↓reduceIte] at haw2t
            generalize hs_r2 : stOf c τ r2 = s_r2 at hlm hnv hτeq ht_eq hrk_eq haw2t
            unfold tellStep
            simp only [ht_eq, hτeq, hrk_eq, or_true, ↓reduceIte, lt_self_iff_false,
              viewOf, hlm, hτ_ne_m1, haw2t, Bool.true_eq_false, and_false, hnv, τ]
          rw [htell_τ r2 (by omega), hmv, moveResult] at hjp
          exact hne hjp
  have hex_leave : ∃ j : Fin k, (c τ).pos j = p ∧ (c (τ + 1)).pos j ≠ p := by
    by_cases he : e τ = some p
    · -- At least one of r1, r2 is at p, has awEff = false, tries .ccw, leaves p!
      rcases hone_τ (by omega) with hp1 | hp2
      · refine ⟨r1, hp1, ?_⟩
        have haw1f : awEff τ r1 = false := haw1f_τ.2 hp1
        have hmv : (tellStep (stOf c τ r1) (viewOf home (c τ) r1)).2 = .ccw := by
          obtain ⟨_, hlm, hnv⟩ := hmaj_τ r1 (by omega)
          have hτeq : (stOf c τ r1).lm + (stOf c τ r1).nv + 2 = τ := by omega
          have ht_eq : (stOf c τ r1).t = τ := stOf_t hs hc τ r1
          have hrk_eq : (stOf c τ r1).rk = 1 := by rw [stOf_rk hs hc, hr1]
          simp only [awEff, hτ_ne_m1, ↓reduceIte] at haw1f
          generalize hs_r1 : stOf c τ r1 = s_r1 at hlm hnv hτeq ht_eq hrk_eq haw1f
          unfold tellStep
          simp only [ht_eq, hτeq, hrk_eq, true_or, ↓reduceIte, lt_self_iff_false,
            viewOf, hlm, hnv, hτ_ne_m1, haw1f, and_self, τ]
        rw [htell_τ r1 (by omega), hmv, hp1, he]
        simp only [moveResult, reduceCtorEq, Option.some.injEq, false_or, (zmod_sub_one_ne hn p).symm,
          ↓reduceIte]
        exact zmod_sub_one_ne hn p
      · refine ⟨r2, hp2, ?_⟩
        have haw2f : awEff τ r2 = false := haw2f_τ.2 hp2
        have hmv : (tellStep (stOf c τ r2) (viewOf home (c τ) r2)).2 = .ccw := by
          obtain ⟨_, hlm, hnv⟩ := hmaj_τ r2 (by omega)
          have hτeq : (stOf c τ r2).lm + (stOf c τ r2).nv + 2 = τ := by omega
          have ht_eq : (stOf c τ r2).t = τ := stOf_t hs hc τ r2
          have hrk_eq : (stOf c τ r2).rk = 2 := by rw [stOf_rk hs hc, hr2]
          simp only [awEff, hτ_ne_m1, ↓reduceIte] at haw2f
          generalize hs_r2 : stOf c τ r2 = s_r2 at hlm hnv hτeq ht_eq hrk_eq haw2f
          unfold tellStep
          simp only [ht_eq, hτeq, hrk_eq, or_true, ↓reduceIte, lt_self_iff_false,
            viewOf, hlm, hnv, hτ_ne_m1, haw2f, and_self, τ]
        rw [htell_τ r2 (by omega), hmv, hp2, he]
        simp only [moveResult, reduceCtorEq, Option.some.injEq, false_or, (zmod_sub_one_ne hn p).symm,
          ↓reduceIte]
        exact zmod_sub_one_ne hn p
    · -- r3 is at p, tries .cw, leaves p!
      refine ⟨r3, hge3_τ r3 (by omega), ?_⟩
      have hmv : (tellStep (stOf c τ r3) (viewOf home (c τ) r3)).2 = .cw := by
        obtain ⟨_, hlm, hnv⟩ := hmaj_τ r3 (by omega)
        have hτeq : (stOf c τ r3).lm + (stOf c τ r3).nv + 2 = τ := by omega
        unfold tellStep
        simp only [stOf_t hs hc, hτeq, stOf_rk hs hc, hr3, OfNat.ofNat_ne_one, Nat.reduceEqDiff,
          or_self, ↓reduceIte, and_self]
      rw [htell_τ r3 (by omega), hmv, hge3_τ r3 (by omega)]
      simp only [moveResult, he, ↓reduceIte]
      exact zmod_add_one_ne hn p
  have hcnt_lt : cnt (τ + 1) < cnt τ := by
    obtain ⟨j, hj1, hj2⟩ := hex_leave
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_τ, fun heq => hj2 ?_⟩
    have hmem : j ∈ Finset.univ.filter (fun i => (c (τ + 1)).pos i = p) := by
      rw [heq]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1⟩
    exact (Finset.mem_filter.1 hmem).2
  -- Step 5: At τ + 1, minor sees agents = cnt (τ + 1) < pc = cnt τ -> nv := n ≠ 0 at τ + 2 = m + n + 4!
  have hnostop_τ1 := minor_not_stopped hs hc hsound (by omega : τ + 1 < DW n) i0
  have hstep0_τ1 : stOf c (τ + 2) i0 = (wStep k (stOf c (τ + 1) i0) (viewOf home (c (τ + 1)) i0)).1 := by
    rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
  have hag_τ1 : (viewOf home (c (τ + 1)) i0).agents = cnt (τ + 1) := by
    simp [viewOf, cnt, hpos_τ1]
  have hlt_pc : (viewOf home (c (τ + 1)) i0).agents < (stOf c (τ + 1) i0).pc := by
    rw [hag_τ1, hpc_τ1]; exact hcnt_lt
  have hnv_fin : (stOf c (τ + 2) i0).nv ≠ 0 := by
    rw [hstep0_τ1]; unfold wStep; rw [if_neg hnostop_τ1]
    simp only [hmo_τ1, hlt_pc, ↓reduceIte, stOf_t hs hc, hlm_τ1]
    split_ifs with h0
    · omega
    · exact h0
  have htau2 : τ + 2 = m + n + 4 := by omega
  rwa [htau2] at hnv_fin

/-! ## 8. Phase B2: no meeting during `[t0 + 1, t0 + 7n + 3]` -> minor learns `n` by tokens -/

private theorem phaseB2_minor_informed {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n)
    {i0 i1 : Fin k} (hrk0 : rk i0 = 0) (hrk1 : rk i1 ≠ 0)
    {t0 : ℕ} (ht0_le : t0 + 1 ≤ 8 * n ^ 2 - 4 * n + 2)
    (hmode1 : (stOf c (t0 + 1) i1).mode = 1) (hs_eq : (stOf c (t0 + 1) i1).s = t0)
    (hnv_eq : (stOf c (t0 + 1) i1).nv = n) (hmlp_f : (stOf c (t0 + 1) i1).mlp = false)
    (hno_tell : ∀ m, t0 + 1 ≤ m → m ≤ t0 + 7 * n + 3 → (stOf c (m + 1) i1).mode ≠ 2) :
    (stOf c (t0 + 7 * n + 4) i0).nv ≠ 0 := by
  have hn := hs.1
  haveI : NeZero n := ⟨by omega⟩
  have hdw_bound : t0 + 7 * n + 4 < DW n := by
    unfold DW
    have h4 : 4 * n ≤ 8 * n ^ 2 := by nlinarith
    omega
  -- Track majors in mode 1 for all t ∈ [t0 + 1, t0 + 7n + 4]
  have hmaj_m1 : ∀ d, d ≤ 7 * n + 3 →
      (stOf c (t0 + 1 + d) i1).mode = 1 ∧ (stOf c (t0 + 1 + d) i1).s = t0 ∧
      (stOf c (t0 + 1 + d) i1).nv = n ∧ (stOf c (t0 + 1 + d) i1).mlp = false := by
    intro d
    induction d with
    | zero => intro _; simpa using ⟨hmode1, hs_eq, hnv_eq, hmlp_f⟩
    | succ d ih =>
      intro hd
      obtain ⟨hmo, hs', hnv', hmlp'⟩ := ih (by omega)
      set t := t0 + 1 + d
      have hne2 := hno_tell t (by omega) (by omega)
      have hstep1 : stOf c (t + 1) i1 = (mStep k (stOf c t i1) (viewOf home (c t) i1)).1 := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
      have hml_f : (decide ((viewOf home (c t) i1).agents = k) && !(stOf c t i1).mlp) = false := by
        by_contra hml
        have hmlt : (decide ((viewOf home (c t) i1).agents = k) && !(stOf c t i1).mlp) = true :=
          Bool.eq_true_of_not_eq_false hml
        have hm2 : (stOf c (t + 1) i1).mode = 2 := by
          generalize hs_t : stOf c t i1 = s_t at hmo hstep1 hmlt
          rw [hstep1, mStep_mode1_unfold k _ _ hmo]; dsimp only
          rw [if_pos hmlt]; simp only [tellStart]
        exact hne2 hm2
      have heq : t0 + 1 + (d + 1) = t + 1 := by omega
      rw [heq]
      generalize hs_t : stOf c t i1 = s_t at hmo hs' hnv' hstep1 hml_f
      rw [hstep1, mStep_mode1_unfold k _ _ hmo]; dsimp only
      rw [if_neg (by rw [hml_f]; exact Bool.false_ne_true)]
      by_cases hlt : s_t.t < s_t.s + Ttell s_t.nv
      · rw [if_pos hlt]; exact ⟨hmo, hs', hnv', hml_f⟩
      · rw [if_neg hlt]; exact ⟨hmo, hs', hnv', hml_f⟩
  -- For all t ∈ [t0 + 1, t0 + 7n + 3]: pos i0 ≠ pos i1 and majors try .cw!
  have hsep : ∀ t, t0 + 1 ≤ t → t ≤ t0 + 7 * n + 3 →
      (c t).pos i0 ≠ (c t).pos i1 ∧
      (pStepS k (stOf c t i1) (viewOf home (c t) i1)).2 = .cw := by
    intro t ht1 ht2
    have hm := hmaj_m1 (t - (t0 + 1)) (by omega)
    have hteq : t0 + 1 + (t - (t0 + 1)) = t := by omega
    rw [hteq] at hm
    obtain ⟨hmo, hs', hnv', hmlp'⟩ := hm
    have hne2 := hno_tell t ht1 ht2
    have hstep1 : pStepS k (stOf c t i1) (viewOf home (c t) i1) =
        mStep k (stOf c t i1) (viewOf home (c t) i1) := by
      simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hne : (c t).pos i0 ≠ (c t).pos i1 := by
      intro heq
      have hag := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega : (stOf c t i1).mode ≤ 1)).1.2 heq
      apply hne2
      rw [stOf_succ hs hc, hstep1, mStep_mode1_unfold k _ _ hmo]; dsimp only
      rw [if_pos (by simp [hag, hmlp'])]; rfl
    refine ⟨hne, ?_⟩
    have hagnk : (viewOf home (c t) i1).agents ≠ k :=
      fun hk => hne ((agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).1.1 hk)
    have htlt : t < t0 + Ttell n := by unfold Ttell; omega
    rw [hstep1, mStep_mode1_unfold k _ _ hmo]; dsimp only
    rw [if_neg (by simp [hagnk]), if_pos (by rw [stOf_t hs hc, hs', hnv']; exact htlt)]
  -- Now suppose for contradiction minor is still uninformed at t0 + 7n + 4
  by_contra hnv_end
  have hnv_le : ∀ t ≤ t0 + 7 * n + 4, (stOf c t i0).nv = 0 := by
    intro t ht; by_contra h; exact h (nv_mono hs hc ht h ▸ hnv_end)
  -- Step 1: minor reaches mode 1 by t0 + 2n + 2
  have hex_m1 : ∃ t2, t0 + 1 ≤ t2 ∧ t2 ≤ t0 + 2 * n + 2 ∧ (stOf c t2 i0).mode = 1 := by
    have hwm := (minor_mode_mlp_inv hs hc hsound hrk0 hrk1 (t0 + 1) (by omega) (by omega)).1
    have hfrom0 : ∀ t1, t0 + 1 ≤ t1 → t1 ≤ t0 + 2 → (stOf c t1 i0).mode = 0 →
        ∃ t2, t1 ≤ t2 ∧ t2 ≤ t1 + 2 * n ∧ (stOf c t2 i0).mode = 1 := by
      intro t1 ht1a ht1b hmo0
      by_contra hno1
      push_neg at hno1
      -- Prove by induction on d ≤ 2n that minor stays in mode 0 and D ≥ d!
      have hccw : ∀ d, d ≤ 2 * n →
          (stOf c (t1 + d) i0).mode = 0 ∧ d ≤ (stOf c (t1 + d) i0).D := by
        intro d
        induction d with
        | zero => intro _; exact ⟨by simpa using hmo0, Nat.zero_le _⟩
        | succ d ih =>
          intro hd
          obtain ⟨hmo_d, hD_d⟩ := ih (by omega)
          have hne_d := (hsep (t1 + d) (by omega) (by omega)).1
          have hmaj_d := (hmaj_m1 (t1 + d - (t0 + 1)) (by omega)).1
          have hteq : t0 + 1 + (t1 + d - (t0 + 1)) = t1 + d := by omega
          rw [hteq] at hmaj_d
          have hag_d := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).2.2 hne_d
          have hagnk : (viewOf home (c (t1 + d)) i0).agents ≠ k := by have := hs.2.1; omega
          have hnostop := minor_not_stopped hs hc hsound (by omega : t1 + d < DW n) i0
          have hstep0 : stOf c (t1 + d + 1) i0 =
              (wStep k (stOf c (t1 + d) i0) (viewOf home (c (t1 + d)) i0)).1 := by
            rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
          have hblf : (c (t1 + d)).blocked i0 = false := by
            cases hbl : (c (t1 + d)).blocked i0
            · rfl
            · have hblv : (viewOf home (c (t1 + d)) i0).blocked = true := hbl
              exfalso; apply hno1 (t1 + d + 1) (by omega) (by omega)
              rw [hstep0]; unfold wStep; rw [if_neg hnostop]
              simp only [hmo_d, hagnk, ↓reduceIte, hblv, tokStart]
          have hblv : (viewOf home (c (t1 + d)) i0).blocked = false := hblf
          have heq' : t1 + (d + 1) = t1 + d + 1 := by omega
          rw [heq', hstep0]; unfold wStep; rw [if_neg hnostop]
          simp only [hmo_d, hagnk, ↓reduceIte, hblv, Bool.false_eq_true, tokMove]
          exact ⟨trivial, by omega⟩
      obtain ⟨hmo_2n, hD_2n⟩ := hccw (2 * n) le_rfl
      have hmaj_2n := (hmaj_m1 (t1 + 2 * n - (t0 + 1)) (by omega)).1
      have hteq : t0 + 1 + (t1 + 2 * n - (t0 + 1)) = t1 + 2 * n := by omega
      rw [hteq] at hmaj_2n
      have htok := (minor_tokInv hs hc hsound hrk0 hrk1 (t1 + 2 * n) (by omega) (by omega)
        (by omega) (hnv_le _ (by omega))).1 hmo_2n
      have hDle := tokInv_D_le hs (Or.inr rfl) htok (hnv_le _ (by omega))
      omega
    obtain h0 | h1 | h2 : (stOf c (t0 + 1) i0).mode = 0 ∨ (stOf c (t0 + 1) i0).mode = 1 ∨
        (stOf c (t0 + 1) i0).mode = 2 := by omega
    · obtain ⟨t2, ht2a, ht2b, hm2⟩ := hfrom0 (t0 + 1) le_rfl (by omega) h0
      exact ⟨t2, ht2a, by omega, hm2⟩
    · exact ⟨t0 + 1, le_rfl, by omega, h1⟩
    · -- mode 2 at t0 + 1 -> switches to mode 0 at t0 + 2
      have hne := (hsep (t0 + 1) le_rfl (by omega)).1
      have hag := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).2.2 hne
      have hnot_tell : ¬(2 ≤ (viewOf home (c (t0 + 1)) i0).agents ∧
          (viewOf home (c (t0 + 1)) i0).agents < k) := by rw [hag]; omega
      have hnostop := minor_not_stopped hs hc hsound (by omega : t0 + 1 < DW n) i0
      have hmo0 : (stOf c (t0 + 2) i0).mode = 0 := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        unfold wStep; rw [if_neg hnostop]
        simp only [h2, hnot_tell, ↓reduceIte, tokStart]
      obtain ⟨t2, ht2a, ht2b, hm2⟩ := hfrom0 (t0 + 2) (by omega) le_rfl hmo0
      exact ⟨t2, by omega, by omega, hm2⟩
  obtain ⟨t2, ht2a, ht2b, hmo_t2⟩ := hex_m1
  -- Step 2: From t2 to t3 = t0 + 7n + 3, minor stays in mode 1, tries .cw, and
  -- t + gap t ≤ t2 + gap t2 + 2 * (stOf c (t + 1) i0).D!
  let gap : ℕ → ℕ := fun t => ((c t).pos i0 - (c t).pos i1).val
  have hcw_inv : ∀ d, t2 + d ≤ t0 + 7 * n + 3 →
      (stOf c (t2 + d) i0).mode = 1 ∧
      (stOf c (t2 + d + 1) i0).mode = 1 ∧
      t2 + d + gap (t2 + d) ≤ t2 + gap t2 + 2 * (stOf c (t2 + d + 1) i0).D := by
    intro d
    induction d with
    | zero =>
      intro hd
      simp only [Nat.add_zero]
      have hne := (hsep t2 ht2a (by omega)).1
      have hmaj_t2 := (hmaj_m1 (t2 - (t0 + 1)) (by omega)).1
      have hteq : t0 + 1 + (t2 - (t0 + 1)) = t2 := by omega
      rw [hteq] at hmaj_t2
      have hag := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).2.2 hne
      have hagnk : (viewOf home (c t2) i0).agents ≠ k := by have := hs.2.1; omega
      have hnostop := minor_not_stopped hs hc hsound (by omega : t2 < DW n) i0
      have hmo1 : (stOf c (t2 + 1) i0).mode = 1 := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        unfold wStep; rw [if_neg hnostop]
        simp only [hmo_t2, hagnk, ↓reduceIte]
        split_ifs <;> simp [tokMove, hmo_t2]
      exact ⟨hmo_t2, hmo1, by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨hmo_t, hmo_t1, hpot_t⟩ := ih (by omega)
      set t := t2 + d
      have ht_ge : t0 + 1 ≤ t := by omega
      have ht_le : t ≤ t0 + 7 * n + 3 := by omega
      obtain ⟨hne_t, hmv1_t⟩ := hsep t ht_ge ht_le
      have hne_t1 := (hsep (t + 1) (by omega) (by omega)).1
      have hmaj_t := (hmaj_m1 (t - (t0 + 1)) (by omega)).1
      have hteq : t0 + 1 + (t - (t0 + 1)) = t := by omega
      rw [hteq] at hmaj_t
      have hmaj_t1 := (hmaj_m1 (t + 1 - (t0 + 1)) (by omega)).1
      have hteq1 : t0 + 1 + (t + 1 - (t0 + 1)) = t + 1 := by omega
      rw [hteq1] at hmaj_t1
      have hag_t := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).2.2 hne_t
      have hagnk_t : (viewOf home (c t) i0).agents ≠ k := by have := hs.2.1; omega
      have hag_t1 := (agents_eq_k_iff hs hc hrk0 hrk1 (by omega)).2.2 hne_t1
      have hagnk_t1 : (viewOf home (c (t + 1)) i0).agents ≠ k := by have := hs.2.1; omega
      have hnostop_t := minor_not_stopped hs hc hsound (by omega : t < DW n) i0
      have hnostop_t1 := minor_not_stopped hs hc hsound (by omega : t + 1 < DW n) i0
      have hmv0_t : (pStepS k (stOf c t i0) (viewOf home (c t) i0)).2 = .cw := by
        simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        unfold wStep; rw [if_neg hnostop_t]
        simp only [hmo_t, hagnk_t, ↓reduceIte]; split_ifs <;> rfl
      have hmo_t2' : (stOf c (t + 2) i0).mode = 1 := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        unfold wStep; rw [if_neg hnostop_t1]
        simp only [hmo_t1, hagnk_t1, ↓reduceIte]; split_ifs <;> simp [tokMove, hmo_t1]
      have hD_step : (stOf c (t + 2) i0).D =
          (stOf c (t + 1) i0).D + (if (c (t + 1)).blocked i0 then 0 else 1) := by
        rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk0, ↓reduceIte]
        unfold wStep; rw [if_neg hnostop_t1]
        simp only [hmo_t1, hagnk_t1, ↓reduceIte]
        cases hbl : (c (t + 1)).blocked i0
        · have hblv : (viewOf home (c (t + 1)) i0).blocked = false := hbl
          simp [hblv, tokMove]
        · have hblv : (viewOf home (c (t + 1)) i0).blocked = true := hbl
          simp [hblv]
      have hpos0_t1 : (c (t + 1)).pos i0 = moveResult .undirected (e t) ((c t).pos i0) .cw := by
        rw [pos_succ hs hc, hmv0_t]
      have hpos1_t1 : (c (t + 1)).pos i1 = moveResult .undirected (e t) ((c t).pos i1) .cw := by
        rw [pos_succ hs hc, hmv1_t]
      have hbl0_t1 : (c (t + 1)).blocked i0 = decide (e t = some ((c t).pos i0)) := by
        rw [blocked_succ hs hc, hmv0_t, hpos0_t1]
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, moveResult_cw_eq_self hs.1]
      have hpot_step :
          (t + 1) + gap (t + 1) ≤ t + gap t + 2 * (if (c (t + 1)).blocked i0 then 0 else 1) := by
        rw [hbl0_t1]
        by_cases he0 : e t = some ((c t).pos i0)
        · -- minor blocked, majors move +1 (since pos i0 ≠ pos i1)
          have he1 : e t ≠ some ((c t).pos i1) := by rw [he0]; simp [hne_t]
          have hp0 : (c (t + 1)).pos i0 = (c t).pos i0 := by rw [hpos0_t1, moveResult, if_pos he0]
          have hp1 : (c (t + 1)).pos i1 = (c t).pos i1 + 1 := by rw [hpos1_t1, moveResult, if_neg he1]
          have hsub : (c (t + 1)).pos i0 - (c (t + 1)).pos i1 = ((c t).pos i0 - (c t).pos i1) - 1 := by
            rw [hp0, hp1]; ring
          have hne0 : (c t).pos i0 - (c t).pos i1 ≠ 0 := sub_ne_zero.2 hne_t
          have hval := zmod_val_sub_one hs.1 hne0
          simp only [he0, decide_true, ↓reduceIte, gap, hsub]
          omega
        · by_cases he1 : e t = some ((c t).pos i1)
          · -- majors blocked, minor moves +1
            have hp0 : (c (t + 1)).pos i0 = (c t).pos i0 + 1 := by rw [hpos0_t1, moveResult, if_neg he0]
            have hp1 : (c (t + 1)).pos i1 = (c t).pos i1 := by rw [hpos1_t1, moveResult, if_pos he1]
            have hsub : (c (t + 1)).pos i0 - (c (t + 1)).pos i1 = ((c t).pos i0 - (c t).pos i1) + 1 := by
              rw [hp0, hp1]; ring
            have hne_neg1 : (c t).pos i0 - (c t).pos i1 ≠ -1 := by
              intro h; apply hne_t1
              rw [hp0, hp1]
              have := congrArg (fun z => z + (c t).pos i1 + 1) h
              simpa [sub_add_cancel] using this
            have hval := zmod_val_add_one hs.1 hne_neg1
            simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte, gap, hsub, hval]
            omega
          · -- neither blocked, both move +1, gap unchanged
            have hp0 : (c (t + 1)).pos i0 = (c t).pos i0 + 1 := by rw [hpos0_t1, moveResult, if_neg he0]
            have hp1 : (c (t + 1)).pos i1 = (c t).pos i1 + 1 := by rw [hpos1_t1, moveResult, if_neg he1]
            have hsub : (c (t + 1)).pos i0 - (c (t + 1)).pos i1 = (c t).pos i0 - (c t).pos i1 := by
              rw [hp0, hp1]; ring
            simp only [he0, decide_false, Bool.false_eq_true, ↓reduceIte, gap, hsub]
            omega
      have heq_s : t2 + (d + 1) = t + 1 := by omega
      rw [heq_s]
      refine ⟨hmo_t1, hmo_t2', ?_⟩
      change t + 1 + gap (t + 1) ≤ t2 + gap t2 + 2 * (stOf c (t + 2) i0).D
      have hpot_t' : t + gap t ≤ t2 + gap t2 + 2 * (stOf c (t + 1) i0).D := hpot_t
      have hD_s' : (stOf c (t + 2) i0).D =
          (stOf c (t + 1) i0).D + (if (c (t + 1)).blocked i0 then 0 else 1) := hD_step
      have h1 : t + 1 + gap (t + 1) ≤ t + gap t + 2 * (if (c (t + 1)).blocked i0 then 0 else 1) := hpot_step
      omega
  -- Evaluate at t3 = t0 + 7n + 3
  set t3 := t0 + 7 * n + 3
  obtain ⟨_, hmo_t31, hpot_t3⟩ := hcw_inv (t3 - t2) (by omega)
  have heq_t3 : t2 + (t3 - t2) = t3 := by omega
  rw [heq_t3] at hmo_t31 hpot_t3
  have hmaj_t31 := (hmaj_m1 (t3 + 1 - (t0 + 1)) (by omega)).1
  have hteq31 : t0 + 1 + (t3 + 1 - (t0 + 1)) = t3 + 1 := by omega
  rw [hteq31] at hmaj_t31
  have htok31 := (minor_tokInv hs hc hsound hrk0 hrk1 (t3 + 1) (by omega) (by omega)
    (by omega) (hnv_le _ (by omega))).2 hmo_t31
  have hDle : (stOf c (t3 + 1) i0).D ≤ 2 * n - 2 :=
    tokInv_D_le hs (Or.inl rfl) htok31 (hnv_le _ (by omega))
  have hgap3_pos : 1 ≤ gap t3 := by
    have hne := (hsep t3 (by omega) le_rfl).1
    have hne0 : (c t3).pos i0 - (c t3).pos i1 ≠ 0 := sub_ne_zero.2 hne
    have hval0 : gap t3 ≠ 0 := by
      intro hv; apply hne0; exact ZMod.val_injective n (by simpa [gap] using hv)
    omega
  have hgap2_le : gap t2 ≤ n - 1 := by
    change ((c t2).pos i0 - (c t2).pos i1).val ≤ n - 1
    have := ZMod.val_lt ((c t2).pos i0 - (c t2).pos i1)
    omega
  have ht3_eq : t3 = t0 + 7 * n + 3 := rfl
  have hpot_t3' : t3 + gap t3 ≤ t2 + gap t2 + 2 * (stOf c (t3 + 1) i0).D := hpot_t3
  omega

/-! ## 9. Main theorem: `protocol_complete` -/

/-- **Completeness**: from round `16 n² + 40 n + 19` every agent reports a ring size. -/
theorem protocol_complete {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c)
    (hsound : ∀ t i v, pOut k ((c t).st i) = some v → v = n) :
    ∀ t, 16 * n ^ 2 + 40 * n + 19 ≤ t → ∀ i, pOut k ((c t).st i) ≠ none := by
  have hn := hs.1
  have hk4 := hs.2.1
  obtain ⟨i0, hrk0⟩ := exists_rk hs 0 (by omega)
  obtain ⟨i1, hrk1'⟩ := exists_rk hs 1 (by omega)
  have hrk1 : rk i1 ≠ 0 := by omega
  -- Phase A: majors are informed by T_A = 8n^2 - 4n + 2
  have hA := phaseA_majors_informed hs hc hsound hrk0 hrk1
  -- Let t_inf be the first round where (stOf c t_inf i1).nv ≠ 0
  classical
  have hex_inf : ∃ t, (stOf c t i1).nv ≠ 0 := ⟨8 * n ^ 2 - 4 * n + 2, hA⟩
  set t_inf := Nat.find hex_inf
  have ht_inf_spec : (stOf c t_inf i1).nv ≠ 0 := Nat.find_spec hex_inf
  have ht_inf_le : t_inf ≤ 8 * n ^ 2 - 4 * n + 2 := Nat.find_min' hex_inf hA
  have ht_inf_pos : 1 ≤ t_inf := by
    by_contra h0
    have hz : t_inf = 0 := by omega
    rw [hz] at ht_inf_spec
    simp [stOf_zero hc] at ht_inf_spec
  set t0 := t_inf - 1
  have ht0_succ : t0 + 1 = t_inf := by omega
  have hnv_t0 : (stOf c t0 i1).nv = 0 := by
    by_contra h
    exact Nat.find_min hex_inf (by omega : t0 < t_inf) h
  have hmo_t0 : (stOf c t0 i1).mode = 0 := mode_maj_zero_of_nv_zero hs hc hrk1 hnv_t0
  -- All majors are informed at t_inf (by lockstep at t0!)
  have hall_maj : ∀ j : Fin k, rk j ≠ 0 → (stOf c t_inf j).nv ≠ 0 := by
    intro j hrkj
    have hlock := lockstep hs hc hrk1 t0 (by omega : (stOf c t0 i1).mode ≤ 1) j hrkj
    obtain ⟨hposj, hsamej, hblj⟩ := hlock
    have hstep1 : stOf c (t0 + 1) i1 = (mStep k (stOf c t0 i1) (viewOf home (c t0) i1)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hstepj : stOf c (t0 + 1) j = (mStep k (stOf c t0 j) (viewOf home (c t0) j)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrkj, ↓reduceIte]
    have hnv_eq : (stOf c (t0 + 1) j).nv = (stOf c (t0 + 1) i1).nv := by
      have htok : (viewOf home (c t0) j).token = (viewOf home (c t0) i1).token := by simp [viewOf, hposj]
      have hag : (viewOf home (c t0) j).agents = (viewOf home (c t0) i1).agents := by simp [viewOf, hposj]
      have htm : (stOf c t0 j).t = (stOf c t0 i1).t := by rw [stOf_t hs hc, stOf_t hs hc]
      have hbl' : (stOf c t0 j).t = 0 ∨ (viewOf home (c t0) j).blocked = (viewOf home (c t0) i1).blocked := by
        rw [stOf_t hs hc]
        rcases Nat.eq_zero_or_pos t0 with ht0_0 | ht0pos
        · exact Or.inl ht0_0
        · exact Or.inr (by simp [viewOf, hblj ht0pos])
      have h0j : (stOf c t0 j).mode = 0 := hsamej.1.trans hmo_t0
      have hs2 := mStepS2_sameMaj k hsamej htm htok hag hbl'
      rw [hstepj, hstep1, mStep_mode0_unfold k _ _ h0j, mStep_mode0_unfold k _ _ hmo_t0]
      dsimp only
      have hml_eq : (decide ((viewOf home (c t0) j).agents = k) && !(stOf c t0 j).mlp) =
          (decide ((viewOf home (c t0) i1).agents = k) && !(stOf c t0 i1).mlp) := by
        rw [hag, hsamej.2.2.2.2.1]
      have hab_eq : ((stOf c t0 j).ab && (decide ((stOf c t0 j).t = 0) || (viewOf home (c t0) j).blocked)) =
          ((stOf c t0 i1).ab && (decide ((stOf c t0 i1).t = 0) || (viewOf home (c t0) i1).blocked)) := by
        rcases hbl' with ht0 | hbl'
        · have ht0' : (stOf c t0 i1).t = 0 := htm ▸ ht0
          simp [ht0, ht0', hsamej.2.2.2.2.2.2.2.1]
        · simp [htm, hbl', hsamej.2.2.2.2.2.2.2.1]
      rw [hml_eq, hab_eq, htm, hsamej.2.2.2.2.2.2.1, hsamej.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]
      split_ifs <;> simp [tellStart]
    rw [← ht0_succ, hnv_eq, ht0_succ]
    exact ht_inf_spec
  -- Phase B: minor is informed by 16n^2 + 40n + 19
  have hminor_inf : (stOf c (16 * n ^ 2 + 40 * n + 19) i0).nv ≠ 0 := by
    have hstep1 : stOf c (t0 + 1) i1 = (mStep k (stOf c t0 i1) (viewOf home (c t0) i1)).1 := by
      rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
    have hcases : (stOf c (t0 + 1) i1).mode = 2 ∨
        ((stOf c (t0 + 1) i1).mode = 1 ∧ (stOf c (t0 + 1) i1).s = t0 ∧
          (stOf c (t0 + 1) i1).mlp = false) := by
      have hnv1 : (stOf c (t0 + 1) i1).nv ≠ 0 := by rw [ht0_succ]; exact ht_inf_spec
      rw [hstep1, mStep_mode0_unfold k _ _ hmo_t0] at hnv1 ⊢
      dsimp only at hnv1 ⊢
      set ml : Bool := decide ((viewOf home (c t0) i1).agents = k) && !(stOf c t0 i1).mlp
      set s2 := mStepS2 k (stOf c t0 i1) (viewOf home (c t0) i1)
      set ab : Bool := (stOf c t0 i1).ab && (decide ((stOf c t0 i1).t = 0) || (viewOf home (c t0) i1).blocked)
      set nT := if ml = true ∧ (stOf c t0 i1).hl = true ∧ ab = true ∧ 2 < (stOf c t0 i1).t - (stOf c t0 i1).lm
        then ((stOf c t0 i1).t - (stOf c t0 i1).lm) / 2 else 0
      set nv := if s2.nv ≠ 0 then s2.nv else nT
      by_cases hnv0 : nv = 0
      · rw [if_pos hnv0] at hnv1
        cases hml : ml <;> simp [hml, hnv0] at hnv1
      · rw [if_neg hnv0] at hnv1 ⊢
        cases hml : ml
        · simp only [hml, Bool.false_eq_true, ↓reduceIte]
          right
          exact ⟨trivial, stOf_t hs hc t0 i1, by simp [s2, mStepS2_mlp, ml, hml]⟩
        · simp only [hml, ↓reduceIte, tellStart]
          left; trivial
    rcases hcases with hm2 | ⟨hm1, hs1, hmlp1⟩
    · -- TellN starts immediately at t0
      have h4 : 4 * n ≤ 8 * n ^ 2 := by nlinarith
      have h1 := phaseB1_tellN hs hc hsound hrk0 hrk1 (by unfold DW; omega)
        (by omega : (stOf c t0 i1).mode ≤ 1) hm2
      have hle : t0 + n + 4 ≤ 16 * n ^ 2 + 40 * n + 19 := by omega
      have hmon := nv_mono hs hc hle h1
      rw [hmon]; exact h1
    · -- Majors enter mode 1 at t0 + 1
      have h4 : 4 * n ≤ 8 * n ^ 2 := by nlinarith
      by_cases hex2 : ∃ m, t0 + 1 ≤ m ∧ m ≤ t0 + 7 * n + 3 ∧ (stOf c (m + 1) i1).mode = 2
      · -- Take the least m in [t0 + 1, t0 + 7n + 3] where mode becomes 2
        set m := Nat.find hex2
        obtain ⟨hm1', hm2', hm_eq2⟩ := Nat.find_spec hex2
        have hm_le1 : (stOf c m i1).mode ≤ 1 := by
          have hstay1 : ∀ d, t0 + 1 + d ≤ m → (stOf c (t0 + 1 + d) i1).mode = 1 := by
            intro d
            induction d with
            | zero => intro _; simpa using hm1
            | succ d ih =>
              intro hd
              have hmo_d := ih (by omega)
              have hne2_d : (stOf c (t0 + 1 + d + 1) i1).mode ≠ 2 := by
                intro h2
                exact Nat.find_min hex2 (by omega : t0 + 1 + d < m) ⟨by omega, by omega, h2⟩
              have heq : t0 + 1 + (d + 1) = t0 + 1 + d + 1 := by omega
              rw [heq]
              have hst : stOf c (t0 + 1 + d + 1) i1 =
                  (mStep k (stOf c (t0 + 1 + d) i1) (viewOf home (c (t0 + 1 + d)) i1)).1 := by
                rw [stOf_succ hs hc]; simp only [pStepS, stOf_rk hs hc, hrk1, ↓reduceIte]
              generalize hs_d : stOf c (t0 + 1 + d) i1 = s_d at hmo_d hst
              rw [hst, mStep_mode1_unfold k _ _ hmo_d] at hne2_d ⊢
              dsimp only at hne2_d ⊢
              split_ifs at hne2_d ⊢
              · simp [tellStart] at hne2_d
              · exact hmo_d
              · exact hmo_d
          have := hstay1 (m - (t0 + 1)) (by omega)
          rw [show t0 + 1 + (m - (t0 + 1)) = m by omega] at this
          omega
        have h1 := phaseB1_tellN hs hc hsound hrk0 hrk1 (by unfold DW; omega) hm_le1 hm_eq2
        have hle : m + n + 4 ≤ 16 * n ^ 2 + 40 * n + 19 := by omega
        have hmon := nv_mono hs hc hle h1
        rw [hmon]; exact h1
      · push_neg at hex2
        have hnv1 : (stOf c (t0 + 1) i1).nv = n := nv_eq_n hsound (by rw [ht0_succ]; exact ht_inf_spec)
        have h1 := phaseB2_minor_informed hs hc hsound hrk0 hrk1 (by omega) hm1 hs1 hnv1 hmlp1 hex2
        have hle : t0 + 7 * n + 4 ≤ 16 * n ^ 2 + 40 * n + 19 := by omega
        have hmon := nv_mono hs hc hle h1
        rw [hmon]; exact h1
  -- Combine for all t ≥ 16n^2 + 40n + 19 and all i : Fin k
  intro t ht i
  rw [pOut_ne_none_iff]
  by_cases hi : rk i = 0
  · have heqi : i = i0 := hs.2.2.2.2.1 (hi.trans hrk0.symm)
    rw [heqi]
    have hmon := nv_mono hs hc ht hminor_inf
    rw [hmon]; exact hminor_inf
  · have h4 : 4 * n ≤ 8 * n ^ 2 := by nlinarith
    have hle : t_inf ≤ t := by omega
    have hinf := hall_maj i hi
    have hmon := nv_mono hs hc hle hinf
    rw [hmon]; exact hinf

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GComplete

