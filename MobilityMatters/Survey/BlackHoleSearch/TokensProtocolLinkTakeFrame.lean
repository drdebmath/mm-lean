module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolPortTokenStays

@[expose] public section

/-!
# Only cs2 takes at a link: a link loses a token only at a step of an agent holding a cs2 frame

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.
Piece of hub #3191 (Lemma 6, p. 40, bounded-map prefix removal budget).

| Source | Lean name | Status |
|---|---|---|
| p. 32 R1 cautious step (only cs2 removes from a link) | `dobrev_link_take_cs2` | PROVED |
| p. 32 R1: among the frames only `cs2 l` takes, and only from port `l` | `step1_cs2Ok`, `exec_take_cs2` | PROVED |
| p. 32 R1: a port take of the guarded rule comes from a `cs2` frame of the decoded state | `coreRule_take`, `convOp_take_eq`, `genRule_take_cs2` | PROVED |
| p. 31: a place loses a token only by the rule's own take | `chosen_dec_take`, `delivered_state_eq` | PROVED |

Proof: a port take can only be requested by the frame `cs2 l` (`step1`); `cs2` is pushed only by
`cs1`, which issues its atomic step at once, so the `cs2` frame that `exec` pops was already in the
stack after `arrive` (which keeps the stack) and `r4auto` (which keeps it or replaces it by
`[r4go, r4fin]`). `convOp` keeps port numbers, the guard keeps the operation or drops it, and a
place decreases only by the rule's take (`Chosen`); delay and death steps keep the places, an
arrival keeps the agent's state. No `Scheduler` hypothesis is used.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLinkTakeFrame
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-- The `cs2` frames. -/
def isCs2 : Fr → Bool
  | .cs2 _ _ => true
  | _ => false

/-- What a frame other than `cs2` returns, relative to the stack `s` below it: a control result
adds no `cs2` frame, and an atomic step does not take from a port. -/
def Cs2Ok (s : List Fr) : Res → Prop
  | .ctl m' => ∀ l ini, Fr.cs2 l ini ∈ m'.stk → Fr.cs2 l ini ∈ s
  | .fin _ _ => True
  | .act o _ _ _ => ∀ l, o ≠ some (false, some l)

/-- **Every frame other than `cs2` satisfies `Cs2Ok`** (p. 32, rule R1). For any `N`, `Δ`, view
`v` and memory `m` (whose stack `m.stk` is the stack below the frame), if the frame `fr` is not a
`cs2` frame (`isCs2 fr = false`), then its result `step1 N Δ v m fr` satisfies `Cs2Ok m.stk`: a
control result has no `cs2` frame that was not already below `fr`, and an atomic step requests no
take from a port. Role: the frame-level step of `exec_take_cs2`; proved by case analysis on the
frame and on every branch of `step1`. -/
theorem step1_cs2Ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hfr : isCs2 fr = false) :
    Cs2Ok m.stk (step1 N Δ v m fr) := by
  cases fr <;> simp only [isCs2] at hfr <;> simp only [step1] <;>
    (repeat' split) <;> simp_all [Cs2Ok, push, addNode, addQuasi]

/-- **A port take of the frame interpreter comes from a `cs2` frame already on the stack**
(p. 32, R1). If `exec N Δ v f m` (at most `f` control frames) ends in an atomic step taking from
port `l`, then the starting stack `m.stk` holds a frame `cs2 l ini` for some `ini`. Induction on
the fuel `f`: the popped frame is either `cs2 l' ini` itself (and `step1` makes `l' = l`), or a
non-`cs2` frame, which by `step1_cs2Ok` either requests no port take or returns a control result
whose `cs2` frames were already below it. -/
theorem exec_take_cs2 (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem) (l : ℕ) (a : GAct)
    (wf : List (Option ℕ)) (m' : Mem), exec N Δ v f m = .act (some (false, some l)) a wf m' →
    ∃ ini, Fr.cs2 l ini ∈ m.stk
  | 0, m, l, a, wf, m', h => by simp [exec] at h
  | f + 1, m, l, a, wf, m', h => by
    unfold exec at h
    split at h
    · simp at h
    · rename_i fr rest hstk
      rw [hstk]
      by_cases hc : isCs2 fr = true
      · obtain ⟨l', ini, rfl⟩ : ∃ l' ini, fr = .cs2 l' ini := by
          cases fr <;> simp_all [isCs2]
        simp [step1] at h
        exact ⟨ini, by simp [h.1]⟩
      · have hok := step1_cs2Ok N Δ v { m with stk := rest } fr (by simpa using hc)
        split at h
        · rename_i m'' hm''
          rw [hm''] at hok
          obtain ⟨ini, hini⟩ := exec_take_cs2 N Δ v f m'' l a wf m' h
          exact ⟨ini, List.mem_cons_of_mem _ (hok l ini hini)⟩
        · rw [h] at hok
          exact absurd rfl (hok l)

/-- **A port take of the core rule comes from the interpreter** (p. 31: one computational step).
If the reply of `coreRule N Δ s u` takes from port `l`, then the state `s` decodes to a memory `m0`
and the frame interpreter, run with 256 frames of fuel on `r4auto u (arrive u m0)`, ends in an
atomic step `.act (some (false, some l)) a wf m'`. The undecodable branch, the `fin` and `ctl`
results request no operation, and the `go p` branch keeps the operation whether or not
`p < u.degree`. Role: links `genRule_take_cs2` to `exec_take_cs2`. -/
theorem coreRule_take (N Δ s : ℕ) (u : NView) (l : ℕ)
    (h : (coreRule N Δ s u).op = some (false, some l)) :
    ∃ m0, Encodable.decode (α := Mem) s = some m0 ∧
      ∃ a wf m', exec N Δ u 256 (TokensProtocolImplementation.r4auto u (arrive u m0)) =
        .act (some (false, some l)) a wf m' := by
  unfold coreRule at h
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · simp [hd] at h
  · refine ⟨m0, rfl, ?_⟩
    rcases hx : exec N Δ u 256 (TokensProtocolImplementation.r4auto u (arrive u m0)) with
      ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · simp only [hd, hx] at h
      have ho : o = some (false, some l) := by
        cases a with
        | wait => exact h
        | go p => dsimp only at h; split_ifs at h <;> exact h
      subst ho
      exact ⟨a, wf, m', rfl⟩
    · simp [hd, hx] at h
    · simp [hd, hx] at h

/-- **`convOp` keeps the port number of a take.** If the operation `o` over natural-number ports,
typed at the port bound `D` by `convOp D`, is a take from port `q : Fin D`, then `o` was the take
from port `q.val`. Role: in `genRule_take_cs2`, turns a take of the decorated reply back into a take
of the core rule. -/
theorem convOp_take_eq (D : ℕ) (o : Option (Bool × Option ℕ)) (q : Fin D)
    (h : convOp D o = some (false, some q)) : o = some (false, some q.val) := by
  rcases o with _ | ⟨bb, _ | l⟩
  · simp [convOp] at h
  · simp [convOp, convPlace] at h
  · simp only [convOp, convPlace] at h
    split_ifs at h with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    subst h2
    rfl

/-- **A port take of the guarded rule comes from a `cs2` frame of the decoded state** (pp. 31–32,
R1). If the generic rule `genRule N Δ D s v` takes from port `q`, then `s` decodes to a memory `m0`
whose stack holds `cs2 q.val ini` for some `ini`. Proof: the guard keeps the reply or replaces it
by a hold with no operation (`TokensProtocolPortTokenStays.guard_cases`); `convOp_take_eq` and
`coreRule_take` give an interpreter take from port `q.val`, `exec_take_cs2` a `cs2 q.val` frame in
the stack after `r4auto` and `arrive`. `arrive` keeps the stack (`arrive_stk`), and `r4auto`
keeps it or replaces it by a stack without `cs1`/`cs2` frames (`r4auto_stk`), which cannot hold the
`cs2` frame; so the frame was in `m0.stk`. -/
theorem genRule_take_cs2 (N Δ D s : ℕ) (v : LocalView D) (q : Fin D)
    (h : (genRule N Δ D s v).operation = some (false, some q)) :
    ∃ m0, Encodable.decode (α := Mem) s = some m0 ∧ ∃ ini, Fr.cs2 q.val ini ∈ m0.stk := by
  unfold genRule at h
  rcases TokensProtocolPortTokenStays.guard_cases s v (decorate D (coreRule N Δ s (forget v))) with
    ⟨hG, -⟩ | ⟨-, hG, -⟩
  · rw [hG] at h
    have h1 := convOp_take_eq D _ q h
    obtain ⟨m0, hd, a, wf, m', hx⟩ := coreRule_take N Δ s (forget v) q.val h1
    obtain ⟨ini, hini⟩ := exec_take_cs2 N Δ (forget v) 256 _ q.val a wf m' hx
    refine ⟨m0, hd, ini, ?_⟩
    rcases TokensProtocolPortTokenStays.r4auto_stk (forget v) (arrive (forget v) m0) with h2 | h2
    · rw [h2, TokensProtocolPortTokenStays.arrive_stk] at hini
      exact hini
    · exfalso
      have h3 := h2.2
      unfold TokensProtocolPortTokenStays.NoC at h3
      rw [List.all_eq_true] at h3
      have := h3 _ hini
      simp [TokensProtocolPortTokenStays.isC] at this
  · rw [hG] at h
    cases h

/-- **A place loses a token only by the rule's own take** (p. 31: at most one token operation per
step). If `r` is the token change `Chosen` by the operation `op` of agent `i` at node `x` from the
resources `r0`, and the token count of the port place `(y, some q)` decreases from `r0` to `r`,
then `op` is the take from port `q`. No operation keeps the places, a put only raises the count of
its place, and a take from another place leaves `(y, some q)` unchanged. (Only the port, not the
node `y = x`, is concluded.) -/
theorem chosen_dec_take {w : GraphInst} {k : ℕ} (r0 r : Resources w k) (i : Fin k) (x : Fin w.n)
    (op : Option (Bool × Place w.D)) (h : Chosen r0 r i x op) (y : Fin w.n) (q : Fin w.D)
    (hd : r.places (y, some q) < r0.places (y, some q)) : op = some (false, some q) := by
  rcases op with _ | ⟨_ | _, p⟩
  · simp only [Chosen] at h
    subst h
    exact absurd hd (lt_irrefl _)
  · obtain ⟨-, -, -, rfl⟩ := h
    by_cases hp : p = some q
    · rw [hp]
    · exfalso
      have hne : (y, some q) ≠ (x, p) := by
        intro he
        apply hp
        rw [Prod.mk.injEq] at he
        exact he.2.symm
      simp only [replace, Function.update_of_ne hne] at hd
      exact lt_irrefl _ hd
  · obtain ⟨-, -, rfl⟩ := h
    exfalso
    by_cases he : (y, some q) = (x, p)
    · rw [he] at hd
      simp only [replace, Function.update_self] at hd
      omega
    · simp only [replace, Function.update_of_ne he] at hd
      exact lt_irrefl _ hd

/-- **An arrival keeps the agent states.** Delivering agent `i` through port `p` (with black hole
`b`), `delivered c b i p`, leaves the state of every agent as in `c`. Role: in
`dobrev_link_take_cs2`, the rule of an arrival step reads the state the agent had before it
arrived. -/
theorem delivered_state_eq {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) : (delivered c b i p).agents.state = c.agents.state := by
  unfold delivered arriveStep
  split_ifs <;> rfl

/-- **Only `cs2` takes at a link** (p. 32, R1 cautious step; used for Lemma 6, p. 40). In any
execution `e` of `dobrevProtocol w` with `delta w + 1` agents and black hole `b`, if the token
count of the port place `(x, some q)` decreases from time `t` to time `t + 1`, then the state of
the agent selected at time `t` decodes to a memory `m` whose stack holds a frame `cs2 q.val ini`.
Delay and death steps keep the places; at a node step or an arrival the decrease is the rule's own
take (`chosen_dec_take`), which comes from a `cs2` frame (`genRule_take_cs2`), and an arrival keeps
the agent's state (`delivered_state_eq`). No `Scheduler` hypothesis is used. -/
theorem dobrev_link_take_cs2 (w : GraphInst) (b : Fin w.n)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (t : ℕ) (x : Fin w.n) (q : Fin w.D)
    (hdec : (e.config (t+1)).resources.places (x, some q) <
      (e.config t).resources.places (x, some q)) :
    ∃ m : Mem, Encodable.decode (α := Mem) ((e.config t).agents.state (e.selected t)) = some m ∧
      ∃ ini, Fr.cs2 q.val ini ∈ m.stk := by
  have hs := e.next t
  generalize e.config t = c at hs hdec ⊢
  generalize e.config (t+1) = d at hs hdec
  generalize e.selected t = i at hs ⊢
  generalize e.death t = dth at hs
  cases hs with
  | delay => exact absurd hdec (lt_irrefl _)
  | node _ r _ chosen _ =>
    rw [compute_resources] at hdec
    have hop := chosen_dec_take _ _ _ _ _ chosen x q hdec
    exact genRule_take_cs2 _ _ _ _ _ q hop
  | arrival _ p tail _ _ _ r chosen _ =>
    rw [compute_resources] at hdec
    have hop := chosen_dec_take _ _ _ _ _ chosen x q hdec
    have := genRule_take_cs2 _ _ _ _ _ q hop
    rw [delivered_state_eq] at this
    exact this
  | death _ p tail _ _ _ =>
    exact absurd hdec (lt_irrefl _)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolLinkTakeFrame
