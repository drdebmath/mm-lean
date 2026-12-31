module

public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyForm
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArrivePend
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyLost

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 11 (p. 41): one computational step inside Verify lowers the rank

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 4
(p. 36) and Lemma 11 (p. 41). The rank `vRank` of a memory with a Verify segment (`VShape`) is
lexicographic in six natural numbers: phase (`vStart` 7, `home` before `vH` 6, `vSrWait` with an
empty centre 5, `vH` 4, `vSr` 3, `vSrWait` with a token at the centre 2, the `vLoop` cycle 1, no
segment 0), the budget flag `pos < K ∧ neg < K`, the budget `2((K-pos)+(K-neg)) + [vBack]`, the stage
inside one `vLoop` iteration, the frame counter (route length, `β.length - j` in `vFwd`, `j` in
`vBack`) and the trace length after the pending arrival. One run of `coreRule` from such a memory
that keeps `exAfter` never stops the agent, never raises the rank, and lowers it at a move.

| Source | Lean name | Status |
|---|---|---|
| Lemma 11 (p. 41), the rank | `vTop`, `vStage`, `isBack`, `traceLen`, `vRank` | DEFINED |
| Lemma 11 (p. 41), one core step | `coreRule_verify_rank` | PROVED |
| Alg. 4 (p. 36), one Verify frame | `step_rank` | PROVED |
| Alg. 4 (p. 36), the frame interpreter from a Verify stack | `exec_rank` | PROVED |
| arrival and the rank | `vRank_arrive`, `vRank_pend`, `vRank_eq`, `arrive_pending` | PROVED |

Proof: `arrive` keeps the stack and the registers, clears the pending port, and leaves the trace
length that `traceLen` reads from the entry port (`vRank_arrive`). If `r4auto` fires, the stack is
`[r4go _, r4fin]` (`LostStk`) and `TokensLivelockVerifyLost.exec_lost` contradicts `exAfter` in the
result. Otherwise `exec_rank` (induction on the fuel) applies `step_rank` frame by frame: each of
the fifteen Verify segments either takes a control step to another segment of no larger rank, drops
the continuation (`exAfter` popped with `V = []`, or `vBack 0` on an empty centre), or yields an atomic
step whose memory is no larger and which, at a move, is strictly smaller after the arrival (`home`:
the trace shrinks since the move is through the head of the trace; `route`, `vFwd`, `vBack`: the
counter; `vH`, `vSr`, `vSrWait`, `vH13`: the phase or stage). No Verify frame terminates. The fuel
running out returns the current memory, reached by non-increasing control steps.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyStepRank
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensLivelockVerifyForm

/-- **The Verify segment on top of a stack**: the frames of `s` above its first `exAfter`
(`List.takeWhile`), or all of `s` if it has none. When `VShape s` holds
(`s = V ++ exAfter :: mainLoop :: R` with `VForm V`), `vTop s = V`, one of the fifteen segments of
`TokensLivelockVerifyForm.VForm` (Alg. 4, p. 36); `vTop (exAfter :: s) = []` (`vTop_ex`). -/
def vTop (s : List Fr) : List Fr := s.takeWhile (fun f => decide (f ≠ Fr.exAfter))

/-- **Phase, stage and frame counter of a Verify segment** (Lemma 11, p. 41; Alg. 4, p. 36),
for a β of length `n`. The first component is the phase, ordered so that Verify only moves to a
lower phase: `[vStart]` 7 (l. 1–2), `[home, vH]` 6 (walk to H), `[vSrWait]` 5 (at the primary storeroom,
waiting while its centre holds a token; `vRank` lowers it to 2 when the centre holds a token), `[vH]` 4, `[vSr]` 3
(l. 3–10), and 1 for every segment of the `vLoop` cycle (l. 11–27). Inside phase 1 the second
component is the stage of one loop iteration, in the order the frames run: `route ps, vLoop` 9,
`vLoop` 8, the walk through port 1 of H to the other storeroom 7 and 6 (`home` before `route`,
then the route), `vOther` 5, `home, vH13` 4, `vH13` 3 (l. 11–13), `vFwd j` 2, `vBack j` 1
(l. 14–27). The third component is the frame counter that a move lowers: the remaining route
length `ps.length`, `n - j` for `vFwd j` (`j` steps of β done) and `j` for `vBack j` (steps left back
to H). The empty segment (`exAfter` on top) and every non-segment get `(0, 0, 0)`. -/
def vStage (n : ℕ) : List Fr → ℕ × ℕ × ℕ
  | [.vStart] => (7, 0, 0)
  | [.home, .vH] => (6, 0, 0)
  | [.vSrWait] => (5, 0, 0)
  | [.vH] => (4, 0, 0)
  | [.vSr] => (3, 0, 0)
  | [.route ps, .vLoop] => (1, 9, ps.length)
  | [.vLoop] => (1, 8, 0)
  | [.home, .route _, .vOther, .home, .vH13] => (1, 7, 0)
  | [.route ps, .vOther, .home, .vH13] => (1, 6, ps.length)
  | [.vOther, .home, .vH13] => (1, 5, 0)
  | [.home, .vH13] => (1, 4, 0)
  | [.vH13] => (1, 3, 0)
  | [.vFwd j] => (1, 2, n - j)
  | [.vBack j] => (1, 1, j)
  | _ => (0, 0, 0)

/-- `1` for the segment `[vBack j]` (walking back along β, Alg. 4 l. 20–27), `0` otherwise.
It is the last unit of the budget component of `vRank`: `vFwd n` at the end of β raises `pos` or
`neg` (budget `-2`) and pushes `vBack n` (`+1`), and `vBack 0` with a centre token and budget left
pushes `vLoop` (`-1`), so both control steps lower the budget although the stage rises. -/
def isBack : List Fr → ℕ
  | [.vBack _] => 1
  | _ => 0

/-- **Trace length after the pending arrival**: the length of the trace of `m` once `arrive`
has processed a pending move with entry port `e` (the view has degree 0 and no tokens; `arrive` reads
only `entry`). With no pending move it is `m.trace.length`; with `pending = some p` and
`e = some _` the trace either loses its head (the move returned through the head's entry port) or
gains `(p, e)`, a length independent of which `some` port `e` is; with `e = none` it is
`m.trace.length`. Last component of `vRank`; it lowers at a `home` move (`vRank_arrive`). -/
def traceLen (m : Mem) (e : Option ℕ) : ℕ := (arrive ⟨0, e, fun _ => 0, 0⟩ m).trace.length

/-- **The Verify rank** (Dobrev2013Tokens, Lemma 11, p. 41) of a memory `m`, for `N` nodes,
maximum degree `Δ`, `t` tokens at the centre of the agent's node and entry port `e` of the pending
arrival: the lexicographic sextuple, with `V = vTop m.stk`, `K = Kb N Δ` and `n = m.ex.beta.length`,
1. phase: `2` if `V = [vSrWait]` and `t ≠ 0` (the centre is occupied, so the agent waits rather
   than puts, Alg. 4 l. 3–10), else `(vStage n V).1`;
2. budget flag `F`: `1` iff `m.ex.pos < K ∧ m.ex.neg < K` (Verify keeps looping, l. 20–27);
3. budget `2((K - pos) + (K - neg)) + isBack V` when `F = 1`, else `0`;
4. stage `(vStage n V).2.1` and 5. frame counter `(vStage n V).2.2`;
6. `traceLen m e`.
`coreRule_verify_rank` shows that one core step from a `VShape` memory that keeps `exAfter` does not
raise this rank and lowers it at a move. -/
def vRank (N Δ : ℕ) (m : Mem) (t : ℕ) (e : Option ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  let V := vTop m.stk
  let K := Kb N Δ
  let st := vStage m.ex.beta.length V
  let F : ℕ := if m.ex.pos < K ∧ m.ex.neg < K then 1 else 0
  let B : ℕ := if F = 1 then 2 * ((K - m.ex.pos) + (K - m.ex.neg)) + isBack V else 0
  let ph : ℕ := if V = [Fr.vSrWait] ∧ t ≠ 0 then 2 else st.1
  toLex (ph, toLex (F, toLex (B, toLex (st.2.1, toLex (st.2.2, traceLen m e)))))

/-! ## Helpers for `coreRule_verify_rank` -/

/-- The Verify segment of a stack with `exAfter` on top is empty (Verify has returned). -/
theorem vTop_ex (s : List Fr) : vTop (Fr.exAfter :: s) = [] := by
  simp [vTop]

/-- A frame other than `exAfter` on top belongs to the Verify segment. -/
theorem vTop_cons {f : Fr} (s : List Fr) (h : f ≠ Fr.exAfter) : vTop (f :: s) = f :: vTop s := by
  simp [vTop, h]

/-- The rank of a memory with no pending arrival does not depend on the entry port. -/
theorem vRank_pend (N Δ : ℕ) (m : Mem) (hp : m.pending = none) (t : ℕ) (e e' : Option ℕ) :
    vRank N Δ m t e = vRank N Δ m t e' := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only at hp
  subst hp
  rfl

/-- Arrival keeps the stack and the registers and leaves the trace length of the rank. -/
theorem vRank_arrive (N Δ : ℕ) (u : NView) (m : Mem) (t : ℕ) (e : Option ℕ) :
    vRank N Δ (arrive u m) t e = vRank N Δ m t u.entry := by
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  obtain ⟨d, en, tk, c⟩ := u
  cases pending <;> cases en <;> rfl

/-- After `arrive`, no move is pending (with no pending move `arrive` is the identity). -/
theorem arrive_pending (u : NView) (m : Mem) : (arrive u m).pending = none := by
  exact Shared.ArrivePend.arrive_pending u m

/-- `vRank` with the budget flag unfolded into one condition. -/
theorem vRank_eq (N Δ : ℕ) (m : Mem) (t : ℕ) (e : Option ℕ) :
    vRank N Δ m t e =
      toLex ((if vTop m.stk = [Fr.vSrWait] ∧ t ≠ 0 then 2 else (vStage m.ex.beta.length (vTop m.stk)).1),
        toLex ((if m.ex.pos < Kb N Δ ∧ m.ex.neg < Kb N Δ then 1 else 0),
        toLex ((if m.ex.pos < Kb N Δ ∧ m.ex.neg < Kb N Δ then
            2 * ((Kb N Δ - m.ex.pos) + (Kb N Δ - m.ex.neg)) + isBack (vTop m.stk) else 0),
        toLex ((vStage m.ex.beta.length (vTop m.stk)).2.1,
        toLex ((vStage m.ex.beta.length (vTop m.stk)).2.2, traceLen m e))))) := by
  simp only [vRank]
  by_cases hc : m.ex.pos < Kb N Δ ∧ m.ex.neg < Kb N Δ
  · simp only [hc, and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte, zero_ne_one]

/-- The rank type. -/
abbrev RT : Type := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ

/-- What an atomic step (a move, a wait or a token operation) must satisfy against the rank
`r0`: the memory is not larger, and strictly smaller after the arrival of a move. -/
def ActOK (N Δ T : ℕ) (r0 : RT) (o : Option (Bool × Option ℕ)) (a : GAct) (m' : Mem) : Prop :=
  (∀ t e, (o = none → t = T) → vRank N Δ m' t e ≤ r0) ∧
  (∀ p, a = .go p → vRank N Δ { m' with pending := some p } 0 (some 0) < r0)

/-- One frame from a Verify stack. -/
def SR (N Δ T : ℕ) (r0 : RT) : Res → Prop
  | .ctl m' => m'.pending = none ∧
      ((VShape m'.stk ∧ vRank N Δ m' T none ≤ r0) ∨ TokensLivelockVerifyLost.LostStk m'.stk)
  | .act o a _ m' => ActOK N Δ T r0 o a m'
  | .fin _ _ => False

/-- A result of `exec` that keeps `exAfter`. -/
def Good (N Δ T : ℕ) (r0 : RT) : Res → Prop
  | .act o a _ m' => ActOK N Δ T r0 o a m'
  | _ => False

/-- `Good` against a rank `r1` gives `Good` against every larger rank `r0`; used in `exec_rank` to
chain a control step of non-increasing rank with the result of the rest of the run. -/
theorem good_mono {N Δ T : ℕ} {r1 r0 : RT} {r : Res} (h : Good N Δ T r1 r) (hle : r1 ≤ r0) :
    Good N Δ T r0 r := by
  cases r with
  | act o a wf m' => exact ⟨fun t e ht => le_trans (h.1 t e ht) hle,
      fun p hp => lt_of_lt_of_le (h.2 p hp) hle⟩
  | ctl m' => exact h
  | fin g m' => exact h

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- **One frame** of Verify (Alg. 4, p. 36) does not raise the rank, lowers it at a move, and
either keeps the Verify segment or drops the continuation (`LostStk`). -/
theorem step_rank (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hp : m.pending = none)
    (hv : VShape (fr :: m.stk)) :
    SR N Δ (tok v none) (vRank N Δ { m with stk := fr :: m.stk } (tok v none) none)
      (step1 N Δ v m fr) := by
  obtain ⟨V, R, hs, hVf, hR⟩ := hv
  obtain ⟨map, trace, pending, sr1, sr2, dang1, flag, abort, ex, stk⟩ := m
  simp only at hp hs
  subst hp
  rcases vForm_cases hVf with rfl | rfl | rfl | rfl | rfl | rfl | ⟨ps, rfl⟩ | rfl | ⟨ps, rfl⟩ |
    ⟨ps, rfl⟩ | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
  simp only [List.nil_append, List.cons_append, List.cons.injEq] at hs <;>
  obtain ⟨rfl, rfl⟩ := hs <;>
  simp only [step1] <;> (repeat' split) <;> simp only [SR, ActOK] <;>
  first
    | exact ⟨by trivial, Or.inr (Or.inl ⟨_, rfl, hR⟩)⟩
    | exact ⟨by trivial, Or.inr (Or.inr (Or.inl ⟨_, rfl, hR⟩))⟩
    | exact ⟨by trivial, Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))⟩
    | (refine ⟨by trivial, Or.inl ⟨?_, ?_⟩⟩
       · first
          | exact vmk [] trivial hR
          | exact vmk [.vStart] trivial hR
          | exact vmk [.home, .vH] trivial hR
          | exact vmk [.vH] trivial hR
          | exact vmk [.vSr] trivial hR
          | exact vmk [.vSrWait] trivial hR
          | exact vmk [.route _, .vLoop] trivial hR
          | exact vmk [.vLoop] trivial hR
          | exact vmk [.home, .route _, .vOther, .home, .vH13] trivial hR
          | exact vmk [.route _, .vOther, .home, .vH13] trivial hR
          | exact vmk [.vOther, .home, .vH13] trivial hR
          | exact vmk [.home, .vH13] trivial hR
          | exact vmk [.vH13] trivial hR
          | exact vmk [.vFwd _] trivial hR
          | exact vmk [.vBack _] trivial hR
       · simp only [vRank_eq, vTop_ex, vTop_cons, vStage, isBack, traceLen, arrive, push, ne_eq,
           reduceCtorEq, not_false_eq_true, List.cons.injEq, and_true, true_and, and_false,
           false_and, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, List.cons_append,
           List.nil_append, ite_eq_left_iff, zero_ne_one, imp_false, not_not, ↓reduceIte, lt_self_iff_false, false_or, or_false, List.length_cons] <;> (repeat' split) <;> omega)
    | (refine ⟨fun t e ht => ?_, fun p hp => ?_⟩
       · simp only [vRank_eq, vTop_ex, vTop_cons, vStage, isBack, traceLen, arrive, push, ne_eq,
           reduceCtorEq, not_false_eq_true, List.cons.injEq, and_true, true_and, and_false,
           false_and, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, List.cons_append,
           List.nil_append, ite_eq_left_iff, zero_ne_one, imp_false, not_not, ↓reduceIte, lt_self_iff_false, false_or, or_false, List.length_cons, true_implies, forall_const] at ht ⊢ <;> (repeat' split) <;> omega
       · first
          | (simp at hp; done)
          | (cases hp
             simp only [vRank_eq, vTop_ex, vTop_cons, vStage, isBack, traceLen, arrive, push, ne_eq,
               reduceCtorEq, not_false_eq_true, List.cons.injEq, and_true, true_and, and_false,
               false_and, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, List.cons_append,
               List.nil_append, ↓reduceIte, ite_eq_left_iff, zero_ne_one, imp_false, not_not, ↓reduceIte, lt_self_iff_false, false_or, or_false, List.length_cons] <;> (repeat' split) <;> omega))


/-- **The frame interpreter** from a Verify stack: a result that keeps `exAfter` is an atomic
step (never termination) that does not raise the rank and lowers it at a move. -/
theorem exec_rank (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), m.pending = none → VShape m.stk →
      Fr.exAfter ∈ (TokensLivelockVerifyShape.resMem (exec N Δ v f m)).stk →
      Good N Δ (tok v none) (vRank N Δ m (tok v none) none) (exec N Δ v f m)
  | 0, m, hp, _ => by
    intro _
    simp only [exec, Good, ActOK]
    refine ⟨fun t e ht => ?_, fun p hp' => by cases hp'⟩
    rw [ht trivial, vRank_pend N Δ m hp _ e none]
  | f + 1, m, hp, hv => by
    simp only [exec]
    split
    · rename_i hst
      obtain ⟨V, R, hs, -, -⟩ := hv
      rw [hst] at hs
      simp at hs
    · rename_i fr rest hst
      have h1 : VShape (fr :: ({ m with stk := rest } : Mem).stk) := by
        rw [hst] at hv; exact hv
      have h2 := step_rank N Δ v { m with stk := rest } fr hp h1
      have hm : ({ ({ m with stk := rest } : Mem) with stk := fr :: rest } : Mem) = m := by
        cases m; simp_all
      rw [hm] at h2
      generalize step1 N Δ v { m with stk := rest } fr = r at h2 ⊢
      cases r with
      | ctl m' =>
        obtain ⟨hp', (⟨hv', hle⟩ | hL)⟩ := h2
        · intro hx
          exact good_mono (exec_rank N Δ v f m' hp' hv' hx) hle
        · intro hx
          exact absurd hx (TokensLivelockVerifyLost.exec_lost N Δ v f m' hL)
      | act o a wf m' => intro _; exact h2
      | fin g m' => exact h2.elim

/-- The automatic R4 trigger (p. 35) either leaves the memory unchanged or replaces the stack
by `[r4go wk, r4fin]` (a `LostStk` form, so `exec` from it cannot keep `exAfter`). -/
theorem r4auto_cases (u : NView) (m : Mem) :
    r4auto u m = m ∨ ∃ wk, (r4auto u m).stk = [Fr.r4go wk, Fr.r4fin] := by
  unfold r4auto
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- **One core step inside Verify** (Dobrev2013Tokens, Lemma 11, p. 41). Let the state `s`
decode to a memory `m` whose stack has a Verify segment (`VShape m.stk`, the form that
`TokensLivelockVerifyForm.dobrev_verify_form` gives on reachable configurations), let the core
rule at view `u` produce a state decoding to `m'`, and suppose `m'` still carries `exAfter`. Then,
with the old rank `vRank N Δ m (tok u none) u.entry` (centre tokens of `u`, rank taken after the
arrival through `u.entry`):
* the agent does not stop;
* at a move through port `p`, the new memory (which records `pending = some p`) has a strictly
  smaller rank, evaluated at `t = 0` (for `vSrWait` the larger phase 5, so the worst case) and
  entry `some 0` (every `some` entry gives the same trace length, see `traceLen`);
* at a wait, the new rank is not larger for every `t` and `e`, with `t` the old centre count when
  no token operation is done.
The step runs `arrive`, `r4auto` and `exec` with fuel 256 (`coreRule`); a move through a port
`p ≥ u.degree` is turned into a wait. Proof: `r4auto_cases`, then `exec_rank` or
`TokensLivelockVerifyLost.exec_lost`, and `vRank_arrive`. -/
theorem coreRule_verify_rank (N Δ s : ℕ) (u : NView) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hv : VShape m.stk) (m' : Mem)
    (hd : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m')
    (hx : Fr.exAfter ∈ m'.stk) :
    (coreRule N Δ s u).act ≠ .stop ∧
    (∀ p, (coreRule N Δ s u).act = .go p →
      vRank N Δ m' 0 (some 0) < vRank N Δ m (tok u none) u.entry) ∧
    ((coreRule N Δ s u).act = .wait → ∀ t e,
      ((coreRule N Δ s u).op = none → t = tok u none) →
      vRank N Δ m' t e ≤ vRank N Δ m (tok u none) u.entry) := by
  have hG : Fr.exAfter ∈
      (TokensLivelockVerifyShape.resMem (exec N Δ u 256 (r4auto u (arrive u m)))).stk →
      Good N Δ (tok u none) (vRank N Δ m (tok u none) u.entry)
        (exec N Δ u 256 (r4auto u (arrive u m))) := by
    rcases r4auto_cases u (arrive u m) with h | ⟨wk, h⟩
    · rw [h, ← vRank_arrive N Δ u m (tok u none) none]
      exact exec_rank N Δ u 256 (arrive u m) (arrive_pending u m)
        (by rw [arrive_stk]; exact hv)
    · intro hx'
      exact absurd hx' (TokensLivelockVerifyLost.exec_lost N Δ u 256 _ (Or.inr (Or.inr ⟨wk, h⟩)))
  simp only [coreRule, hs] at hd ⊢
  generalize exec N Δ u 256 (r4auto u (arrive u m)) = res at hd hG ⊢
  cases res with
  | act o a wf m'' =>
    cases a with
    | wait =>
      simp only [Encodable.encodek, Option.some.injEq] at hd
      subst hd
      have hg := hG hx
      refine ⟨by simp, fun p hp => by simp at hp, fun _ t e ht => hg.1 t e ht⟩
    | go p =>
      by_cases hpd : p < u.degree
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        have hg := hG hx
        refine ⟨by simp, fun q hq => ?_, fun hw => by simp at hw⟩
        simp only [CAct.go.injEq] at hq
        subst hq
        exact hg.2 p rfl
      · simp only [hpd, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hd ⊢
        subst hd
        have hg := hG hx
        refine ⟨by simp, fun q hq => by simp at hq, fun _ t e ht => hg.1 t e ht⟩
  | fin g m'' =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact (hG hx).elim
  | ctl m'' =>
    simp only [Encodable.encodek, Option.some.injEq] at hd
    subst hd
    exact (hG hx).elim

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyStepRank
