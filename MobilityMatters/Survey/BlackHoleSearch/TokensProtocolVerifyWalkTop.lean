module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome

@[expose] public section

/-!
# A stored `vBack 0` frame comes only from the step of `vBack 1` (Alg. 4 line 20, p. 36)

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45; Alg. 4 lines 14–20
p. 36. Piece of hub #3288 (for #3241).

Lean reading: in a node or arrival reply on a reachable configuration, if the memory of the
interpreter's result (`exec` with fuel 256 on the decoded memory after `arrive` and `r4auto`)
has top frame `vBack 0`, then the interpreter reached the frame `vBack 1` (on `m1`) and the result
is exactly that frame's move: no operation, `go` through the reverse port of the first step of β,
memory `push m1 [.vBack 0]`. So `vBack 0` is never left on top by fuel exhaustion, an empty stack,
a `fin`, or a frame popping down to it (it is never below another frame), and `vFwd` never runs
with an empty β.

| Source | Lean name | Status |
|---|---|---|
| (interpreter shape) the result memory with top `vBack 0` is the move of `vBack 1` | `dobrev_exec_vback0_top` | PROVED |
| (helper) stack shape: β nonempty while a β/Verify frame is stacked; `vBack 0` only on top | `vbNeedB`, `vbIsV0`, `vbNoV0`, `vbBC`, `vbBI`, `vbSI`, `vb_step1`, `vb_exec`, `vb_exec_top` | PROVED |
| (helper) the shape on every stored state of a reachable configuration | `vbStateOK`, `vbInv`, `vb_rule`, `vb_inv_step`, `vb_inv_reachable` | PROVED |

Proof: `vb_step1` checks every frame (as `TokensProtocolWaitsHome.step1_ok`): β is written only by
`exBeta` (to `mkBeta`, of length at least 2), and the frames that need β (`bGo` … `vBack`) are
pushed only by frames that need it or by `exBeta`, so `vFwd` pushes `vBack n` with `n ≠ 0`; a
control step never leaves `vBack 0` anywhere on the stack, and a move leaves it only on top, only
from `vBack 1`. `arrive` keeps the stack, `r4auto` replaces it by `[r4go, r4fin]`, the guard keeps
the old state, so every stored memory has `vBack 0` at most on top (`vb_inv_reachable`). Then
induction on the fuel (`vb_exec_top`): with fuel 256 the first frame runs, control steps leave no
`vBack 0`, so a result with top `vBack 0` is a move of `vBack 1`. No scheduler hypothesis.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyWalkTop
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensProtocolWaitsHome

/-- The memory of an interpreter result. -/
def resM : Res → Mem
  | .act _ _ _ m => m
  | .ctl m => m
  | .fin _ m => m

/-- Frames that run only once β has been built (by `exBeta`). -/
def vbNeedB : Fr → Bool
  | .bGo _ _ => true
  | .bChk _ => true
  | .cyc _ _ _ => true
  | .vStart => true
  | .vH => true
  | .vSr => true
  | .vSrWait => true
  | .vLoop => true
  | .vOther => true
  | .vH13 => true
  | .vFwd _ => true
  | .vBack _ => true
  | _ => false

/-- The frame `vBack 0`. -/
def vbIsV0 : Fr → Bool
  | .vBack j => j == 0
  | _ => false

/-- No `vBack 0` in the list. -/
def vbNoV0 (l : List Fr) : Bool := l.all (fun f => !vbIsV0 f)

/-- β is nonempty, or no frame needing β is stacked. -/
def vbBC (m : Mem) : Prop := m.ex.beta ≠ [] ∨ m.stk.all (fun f => !vbNeedB f) = true

/-- The stored shape: `vbBC` and no `vBack 0` below the top. -/
def vbBI (m : Mem) : Prop := vbBC m ∧ vbNoV0 m.stk.tail = true

/-- What one frame guarantees. -/
def vbSI (fr : Fr) : Res → Prop
  | .act _ _ _ m' => vbBC m' ∧ vbNoV0 m'.stk.tail = true ∧ (vbNoV0 m'.stk = true ∨ fr = .vBack 1)
  | .ctl m' => vbBC m' ∧ vbNoV0 m'.stk = true
  | .fin _ m' => vbBC m' ∧ vbNoV0 m'.stk = true

/-- The sequence β_w built by `mkBeta` (p. 33) is never empty: it begins with the step
`(e, prim)` out of the storeroom and ends with `(prim, e)`, so it has length at least 2. Since
`exBeta` is the only frame that writes β (to `mkBeta …`), after it the frames that need β
(`vbNeedB`) always see `m.ex.beta ≠ []`; used in the `exBeta` case of `vb_step1`. -/
theorem vb_mkBeta_ne_nil (mp : List NodeRec) (prim e u l1 l2 w : ℕ) :
    mkBeta mp prim e u l1 l2 w ≠ [] := by
  simp [mkBeta]

/-- Dropping the top frame keeps "no `vBack 0`": if `l` has no `vBack 0`, neither has
`l.tail`. Turns `vbNoV0 m.stk` into the second half of `vbBI`. -/
theorem vb_noV0_tail (l : List Fr) (h : vbNoV0 l = true) : vbNoV0 l.tail = true := by
  cases l with
  | nil => exact h
  | cons a t =>
    simp only [vbNoV0, List.all_cons, Bool.and_eq_true, List.tail_cons] at h ⊢
    exact h.2

/-- Pushing `vBack k` with `k ≠ 0` onto a list without `vBack 0` gives a list without
`vBack 0`. Used for the frames `vFwd` (which pushes `vBack` with index the length of β, nonzero
by `vbBC`) and `vBack j` with `j ≥ 2` (which pushes `vBack (j - 1)`). -/
theorem vb_noV0_vBack (k : ℕ) (hk : k ≠ 0) (l : List Fr) (hl : vbNoV0 l = true) :
    vbNoV0 (.vBack k :: l) = true := by
  simpa [vbNoV0, vbIsV0, hk] using hl

/-- A list with `vBack 0` on top fails `vbNoV0`. This is the contradiction used whenever a
result whose top is `vBack 0` is known to carry no `vBack 0` at all. -/
theorem vb_not_noV0 (l : List Fr) : vbNoV0 (.vBack 0 :: l) = false := by
  simp [vbNoV0, vbIsV0]

set_option maxHeartbeats 1000000 in
/-- **One frame keeps the shape** (Alg. 3–4, pp. 34–36). Let `m` be the memory with the frame
`fr` already popped (`m.stk` is the stack below `fr`). Assume `hB`: β is nonempty, or neither
`fr` nor any frame of `m.stk` needs β; and `hV`: `m.stk` has no `vBack 0`. Then the result of
`step1 N Δ v m fr` satisfies `vbSI fr`: β stays nonempty or no stacked frame needs it, a control
step or a `fin` leaves no `vBack 0` anywhere on the stack, and a move leaves `vBack 0` at most on
top and only when `fr = vBack 1`. Checked frame by frame, as `TokensProtocolWaitsHome.step1_ok`. -/
theorem vb_step1 (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hB : m.ex.beta ≠ [] ∨ (vbNeedB fr = false ∧ m.stk.all (fun f => !vbNeedB f) = true))
    (hV : vbNoV0 m.stk = true) : vbSI fr (step1 N Δ v m fr) := by
  have hVt := vb_noV0_tail _ hV
  cases fr
  case vFwd j =>
    have hb : m.ex.beta ≠ [] := by
      rcases hB with h | ⟨h, _⟩
      · exact h
      · simp [vbNeedB] at h
    have hn : m.ex.beta.length ≠ 0 := fun h => hb (List.eq_nil_of_length_eq_zero h)
    clear hB
    simp only [step1]
    split
    · split
      · exact ⟨Or.inl hb, vb_noV0_vBack _ hn _ hV⟩
      · exact ⟨Or.inl hb, vb_noV0_vBack _ hn _ hV⟩
    · refine ⟨Or.inl hb, hV, Or.inl ?_⟩
      simpa [vbNoV0, vbIsV0, push] using hV
  case vBack j =>
    have hb : m.ex.beta ≠ [] := by
      rcases hB with h | ⟨h, _⟩
      · exact h
      · simp [vbNeedB] at h
    clear hB
    simp only [step1]
    split
    · rename_i hj
      subst hj
      split
      · refine ⟨Or.inr ?_, ?_⟩ <;> simp [vbNeedB, vbNoV0, vbIsV0]
      · split
        · refine ⟨Or.inl hb, ?_⟩
          simpa [push, vbNoV0, vbIsV0] using hV
        · exact ⟨Or.inl hb, vb_noV0_tail _ hV, Or.inl hV⟩
    · rename_i hj
      refine ⟨Or.inl hb, hV, ?_⟩
      by_cases h1 : j = 1
      · exact Or.inr (by rw [h1])
      · exact Or.inl (vb_noV0_vBack (j - 1) (by omega) _ hV)
  case scan x here prog =>
    cases here <;> cases prog <;> rcases hB with hB | ⟨hf, hB⟩ <;> simp only [step1] <;>
      (repeat' split) <;> simp_all [vbSI, vbBC, vbNoV0, push, vbNeedB, vbIsV0]
  all_goals (rcases hB with hB | ⟨hf, hB⟩ <;> simp only [step1] <;> (repeat' split) <;>
    simp_all [vbSI, vbBC, vbNoV0, push, vbNeedB, vbIsV0, addNode, addQuasi, vb_mkBeta_ne_nil])

/-- From the stored shape `vbBI m` and `m.stk = fr :: rest`, the two hypotheses of `vb_step1`
for the frame `fr` on the popped memory `{ m with stk := rest }`: β nonempty or (`fr` and `rest`
need no β), and `rest` has no `vBack 0` (it is the tail of `m.stk`). -/
theorem vb_pre {m : Mem} {fr : Fr} {rest : List Fr} (h : vbBI m) (hs : m.stk = fr :: rest) :
    (({ m with stk := rest } : Mem).ex.beta ≠ [] ∨
      (vbNeedB fr = false ∧ ({ m with stk := rest } : Mem).stk.all (fun f => !vbNeedB f) = true)) ∧
    vbNoV0 ({ m with stk := rest } : Mem).stk = true := by
  obtain ⟨h1, h2⟩ := h
  rw [hs] at h2
  refine ⟨?_, h2⟩
  rcases h1 with h1 | h1
  · exact Or.inl h1
  · right
    rw [hs] at h1
    simpa using h1

/-- **The interpreter keeps the stored shape.** For any fuel `f`, if `m` has the stored shape
`vbBI`, so has the memory of `exec N Δ v f m`. Induction on the fuel with `vb_pre` and
`vb_step1`; a control step passes its result back into `exec`. -/
theorem vb_exec (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), vbBI m → vbBI (resM (exec N Δ v f m))
  | 0, m, h => h
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact h
    · obtain ⟨p1, p2⟩ := vb_pre h hs
      have key := vb_step1 N Δ v { m with stk := rest } fr p1 p2
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key
        exact ⟨key.1, key.2.1⟩
      · rw [h1] at key
        exact vb_exec N Δ v f m' ⟨key.1, vb_noV0_tail _ key.2⟩
      · rw [h1] at key
        exact ⟨key.1, vb_noV0_tail _ key.2⟩

/-- **Interpreter shape, by induction on the fuel.** Let `m` have the stored shape and either
no `vBack 0` on its stack or positive fuel `f` (with fuel 0 the result is `m` itself). If the
result memory of `exec N Δ v f m` has top frame `vBack 0`, then `exec` reached the frame
`vBack 1` on some memory `m1` after control frames only (`Runs … (.vBack 1)`), and the result is
that frame's move: no operation, `go` through the reverse port `(β.getD 0 (0, 0)).2` of the first
step of β, memory `push m1 [.vBack 0]`. An empty stack, a `fin` or a control step cannot leave
`vBack 0` on top (`vb_step1`). -/
theorem vb_exec_top (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), vbBI m →
    (vbNoV0 m.stk = true ∨ 0 < f) → ∀ rest : List Fr,
    (resM (exec N Δ v f m)).stk = .vBack 0 :: rest →
    ∃ m1, Runs N Δ v f m m1 (.vBack 1) ∧
      exec N Δ v f m = .act none (.go (m1.ex.beta.getD 0 (0, 0)).2) [] (push m1 [.vBack 0])
  | 0, m, _, h0, rest, ht => by
    simp only [exec, resM] at ht
    rcases h0 with h0 | h0
    · rw [ht, vb_not_noV0] at h0
      exact absurd h0 (by decide)
    · exact absurd h0 (Nat.lt_irrefl 0)
  | f + 1, m, h, _, rest, ht => by
    rcases hs : m.stk with _ | ⟨fr, rest'⟩
    · simp [exec, hs, resM] at ht
    · obtain ⟨p1, p2⟩ := vb_pre h hs
      have key := vb_step1 N Δ v { m with stk := rest' } fr p1 p2
      rcases h1 : step1 N Δ v { m with stk := rest' } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · have hex : exec N Δ v (f + 1) m = .act o a wf m' := by simp only [exec, hs, h1]
        rw [h1] at key
        rw [hex] at ht ⊢
        simp only [resM] at ht
        rcases key with ⟨_, _, hk | hk⟩
        · rw [ht, vb_not_noV0] at hk
          exact absurd hk (by decide)
        · subst hk
          have hv : step1 N Δ v { m with stk := rest' } (.vBack 1) =
              .act none (.go (m.ex.beta.getD 0 (0, 0)).2) [] (push { m with stk := rest' } [.vBack 0]) := by
            simp [step1]
          rw [hv] at h1
          exact ⟨_, Runs.top hs, h1.symm⟩
      · have hex : exec N Δ v (f + 1) m = exec N Δ v f m' := by simp only [exec, hs, h1]
        rw [h1] at key
        rw [hex] at ht ⊢
        obtain ⟨m1, hr, heq⟩ :=
          vb_exec_top N Δ v f m' ⟨key.1, vb_noV0_tail _ key.2⟩ (Or.inl key.2) rest ht
        exact ⟨m1, Runs.ctl hs h1 hr, heq⟩
      · have hex : exec N Δ v (f + 1) m = .fin g m' := by simp only [exec, hs, h1]
        rw [h1] at key
        rw [hex] at ht
        simp only [resM] at ht
        have h2 := key.2
        rw [ht, vb_not_noV0] at h2
        exact absurd h2 (by decide)

/-- `arrive` (the arrival bookkeeping) changes only `pending` and `trace`, so it keeps the
stored shape `vbBI`. -/
theorem vb_arrive (u : NView) (m : Mem) (h : vbBI m) : vbBI (arrive u m) := by
  unfold arrive
  split
  · exact h
  · split
    · exact h
    · exact h

/-- The automatic trigger of rule R4 (p. 35) keeps the stored shape: it either leaves the
memory unchanged or replaces the stack by `[r4go _, r4fin]`, which holds no frame needing β and
no `vBack 0`. -/
theorem vb_r4auto (u : NView) (m : Mem) (h : vbBI m) : vbBI (r4auto u m) := by
  unfold r4auto
  split
  · refine ⟨Or.inr ?_, ?_⟩ <;> simp [vbNeedB, vbNoV0, vbIsV0]
  · exact h

/-- Every memory coded by the state has the stored shape. -/
def vbStateOK (s : ℕ) : Prop := ∀ m, Encodable.decode (α := Mem) s = some m → vbBI m

/-- The code `Encodable.encode m` of a memory with the stored shape satisfies `vbStateOK`
(decoding returns `m`). -/
theorem vb_enc {m : Mem} (h : vbBI m) : vbStateOK (Encodable.encode m) := by
  intro m' hm
  rw [Encodable.encodek] at hm
  obtain rfl := Option.some.inj hm
  exact h

/-- **The core rule keeps `vbStateOK`.** If the state `s` decodes only to memories of the stored
shape, so does the state of `coreRule N Δ s u`: an undecodable state is kept, otherwise the new
state codes the result memory of `exec` with fuel 256 after `arrive` and `r4auto` (`vb_arrive`,
`vb_r4auto`, `vb_exec`), with `pending` set on a move (which does not touch the stack or β). -/
theorem vb_core (N Δ s : ℕ) (u : NView) (h : vbStateOK s) :
    vbStateOK (coreRule N Δ s u).state := by
  unfold coreRule
  rcases hd : Encodable.decode (α := Mem) s with _ | m0
  · exact h
  · have hb := vb_exec N Δ u 256 _ (vb_r4auto u _ (vb_arrive u m0 (h m0 hd)))
    dsimp only
    rcases hx : exec N Δ u 256 (r4auto u (arrive u m0)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hb
      cases a with
      | wait => exact vb_enc hb
      | go p =>
        dsimp only
        split
        · exact vb_enc (m := { m' with pending := some p }) hb
        · exact vb_enc hb
    · rw [hx] at hb
      exact vb_enc hb
    · rw [hx] at hb
      exact vb_enc hb

/-- **The protocol rule keeps `vbStateOK`.** For `dobrevProtocol w`: if the legality guard
passes, the reply is the core reply (`vb_core`); if it fires, the state is kept
(`guard_fires_keeps_state`). -/
theorem vb_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D) (h : vbStateOK s) :
    vbStateOK ((dobrevProtocol w).rule s v).state := by
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    exact vb_core w.n (delta w) s (forget v) h
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    rw [(guard_fires_keeps_state s v _ hg').1]
    exact h

/-- The invariant: every agent's state has the stored shape. -/
def vbInv {w : GraphInst} {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, vbStateOK (c.agents.state j)

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- A computational step `compute c i r a` changes only the state of agent `i`, to `a.state`;
so if `vbInv c` holds and `a.state` satisfies `vbStateOK`, then `vbInv` holds afterwards. -/
theorem vb_inv_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : vbInv c) (hi : vbStateOK a.state) :
    vbInv (compute c i r a) := by
  intro j
  rw [(compute_fields c i r a).1]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- **One step keeps `vbInv`.** Every `Step b (dobrevProtocol w) c d i death` preserves the
invariant: a delay changes nothing; a node step stores a reply of the rule (`vb_rule`); an
arrival on a safe link first delivers the agent (states unchanged, `delivered_fields`) and then
stores a reply; a death in the black hole only sets the agent's status to dead. -/
theorem vb_inv_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : vbInv c) : vbInv d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply vb_inv_compute c i r _ hc
    exact vb_rule w _ (localView c i) (hc i)
  | arrival _ p tail transit _ safe r _ _ =>
    obtain ⟨-, -, -, hsta⟩ := delivered_fields c b i p safe
    have hd : vbInv (delivered c b i p) := by
      intro j
      rw [hsta]
      exact hc j
    apply vb_inv_compute _ i r _ hd
    exact vb_rule w _ (localView (delivered c b i p) i) (hd i)
  | death _ p tail transit _ black =>
    have e1 : (destroy c b i p).agents = { c.agents with
        status := Function.update c.agents.status i .dead } := by
      simp [destroy, delivered, arriveStep, net, black]
    intro j
    rw [e1]
    exact hc j

/-- **`vbInv` on every reachable configuration** of `dobrevProtocol w` (any black hole `b`,
any scheduler). Initially every state codes `mem0`, whose stack `[ini0]` needs no β and has no
`vBack 0`; then induction with `vb_inv_step`. -/
theorem vb_inv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : vbInv c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, dobrevProtocol, ofGeneric]
    exact vb_enc ⟨Or.inr (by simp [mem0, vbNeedB]), by simp [mem0, vbNoV0]⟩
  | next _ hs ih => exact vb_inv_step w b hs ih

/-- **Alg. 4 line 20 (p. 36): a stored `vBack 0` comes only from the step of `vBack 1`.** In a
reply context (`ReplyCtx w b c' i`: a node step of an enabled agent or an arrival on a safe link,
on a reachable configuration), let `m0` be the decoded memory of agent `i`. If the memory of the
interpreter's result (`exec` with fuel 256 on `r4auto (arrive m0)`) has top frame `vBack 0`, then
the interpreter ran `vBack 1` on some `m1` in this reply (`RunsInReply … (.vBack 1)`), and the
result is no operation, a move through the reverse port of the first step of β
(`(m1.ex.beta.getD 0 (0, 0)).2`) and memory `push m1 [.vBack 0]`. The hypothesis `hb : b ≠ w.h`
is not used (cleared in the proof). Proof: `vb_inv_reachable` (the shape of `m0`, also after a
delivery, which keeps states), `vb_arrive`, `vb_r4auto`, then `vb_exec_top` with fuel 256 > 0. -/
theorem dobrev_exec_vback0_top (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m0 : Mem}
    (hctx : ReplyCtx w b c' i)
    (hdec : Encodable.decode (α := Mem) (c'.agents.state i) = some m0)
    (hs : ∃ rest, (resM (exec w.n (delta w) (forget (localView c' i)) 256
      (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0)))).stk =
        Fr.vBack 0 :: rest) :
    ∃ m1, RunsInReply w b c' i m1 (.vBack 1) ∧
      exec w.n (delta w) (forget (localView c' i)) 256
          (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0)) =
        .act none (.go (m1.ex.beta.getD 0 (0, 0)).2) [] (push m1 [.vBack 0]) := by
  clear hb
  have hbi : vbBI m0 := by
    obtain ⟨c, hc, hcase⟩ := hctx
    have hinv := vb_inv_reachable w b hc
    rcases hcase with ⟨rfl, _⟩ | ⟨q, tail, _, _, hsafe, rfl⟩
    · exact hinv i m0 hdec
    · rw [(delivered_fields c b i q hsafe).2.2.2] at hdec
      exact hinv i m0 hdec
  have hB := vb_r4auto (forget (localView c' i)) _ (vb_arrive (forget (localView c' i)) m0 hbi)
  obtain ⟨rest, hrest⟩ := hs
  obtain ⟨m1, hr, heq⟩ := vb_exec_top w.n (delta w) (forget (localView c' i)) 256 _ hB
    (Or.inr (by decide)) rest hrest
  exact ⟨m1, ⟨hctx, m0, hdec, hr⟩, heq⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolVerifyWalkTop
