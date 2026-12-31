module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut
public import MobilityMatters.Survey.BlackHoleSearch.Shared.GoodReachable

@[expose] public section

/-!
# R2 (p. 33), Alg. 4 l. 3–10 and Alg. 7 (pp. 36–37): a centre put away from H is a vSr or wk1 put

Source: Dobrev, Flocchini, Královič and Santoro, TCS 472 (2013) 28–45.

| Source | Lean name | Status |
|---|---|---|
| R2 p. 33, Alg. 4 l. 3–10 p. 36, Alg. 6 l. 1–2 and Alg. 7 p. 37 | `dobrev_nonhome_centre_put_frame` | PROVED |
| the frames putting on a centre are `vSr`, `wk1`, `sus0` (Alg. 4 l. 3–10, Alg. 7, Alg. 6 l. 1–2) | `step1_put`, `exec_put` | PROVED |
| stack invariant: `sus0` is pushed only below `.home` (Alg. 1/6 `scan`) or re-pushed by its own waits, so on top of a stored stack it has an empty trace and no pending move | `ChainOK`, `Good`, `ResGood`, `step1_good`, `exec_good`, `arrive_good`, `r4auto_good`, `coreRule_good`, `rule_good`, `good_reachable` (every `Reachable` configuration) | PROVED |
| a put chosen by the step is the agent's `some (true, none)` at its node; guarded replies, delays and deaths change no centre | `chosen_put`, `convOp_put`, `core`, `step_put` | PROVED |

Proof. A centre increase at `x` at step `t` is a node or arrival step of the selected agent whose
reply operation is `some (true, none)` at `x` (`chosen_put`); the guard did not fire (a held reply
has no operation), so `exec` returned a put. Only `vSr`, `wk1` and `sus0` put on a centre
(`step1_put`). `sus0` puts only with an empty trace (stack invariant `Good`, preserved by every
frame, `arrive`, `r4auto` and `coreRule`, and so on every reachable configuration); the trace after
`arrive` then reads back to H (`TokensProtocolTraceSound.arrive_ok`), so `x = H`, excluded.
For `vSr`/`wk1` the stored memory is the frame's output (possibly with `pending` set), whose
`stk` and `sr1` (hence `primP`) are those of the frame's push; `decode ∘ encode = some`.
The scheduler hypothesis is not used.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolCentrePutFrame
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation
open scoped Classical

/-- Stack discipline of `sus0`: in the control stack, the frame directly above a `sus0` frame is
`.home` (Suspend is pushed only as `[.home, .sus0]` by `scan`, Alg. 1/6). -/
def ChainOK : List Fr → Prop
  | [] => True
  | a :: l => (l.head? = some Fr.sus0 → a = Fr.home) ∧ ChainOK l

/-- The stack invariant: if `sus0` is the top frame, the trace is empty and no move is pending;
and the whole stack satisfies `ChainOK`. -/
def Good (m : Mem) : Prop :=
  (m.stk.head? = some Fr.sus0 → m.trace = [] ∧ m.pending = none) ∧ ChainOK m.stk

/-- `Good` for the result of a frame or of `exec`: the result memory is `Good`, and an atomic step
that moves (`.go p`) does not leave `sus0` on top (so `coreRule` may set `pending` safely). -/
def ResGood : Res → Prop
  | .act _ a _ m' => Good m' ∧ ∀ p, a = .go p → m'.stk.head? ≠ some Fr.sus0
  | .ctl m' => Good m'
  | .fin _ m' => Good m'

/-- One frame keeps the stack invariant: interpreting `fr` on the memory `m` (the stack below `fr`),
with no pending move, an empty trace when `fr = sus0`, and `ChainOK (fr :: m.stk)`, gives a
`ResGood` result. The single-frame step of `exec_good` and `exec_put`. -/
theorem step1_good (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hp : m.pending = none)
    (hhd : fr = Fr.sus0 → m.trace = []) (hch : ChainOK (fr :: m.stk)) :
    ResGood (step1 N Δ v m fr) := by
  simp only [ChainOK] at hch
  obtain ⟨hc1, hc2⟩ := hch
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [ResGood, Good, ChainOK, push]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [ResGood, Good, ChainOK, push, addNode, addQuasi])

/-- The frames that put on the node centre (operation `some (true, none)`): the result stack starts
`route [primP m'] :: vLoop` (the `vSr` put, Alg. 4 l. 3–10), or
`route [primP m'] :: home :: grab0` (the `wk1` put, Alg. 7), or the frame is `sus0` (Alg. 6 l. 1–2). -/
theorem step1_put (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) {a wf m'}
    (h : step1 N Δ v m fr = .act (some (true, none)) a wf m') :
    (∃ rest, m'.stk = Fr.route [primP m'] :: Fr.vLoop :: rest) ∨
    (∃ rest, m'.stk = Fr.route [primP m'] :: Fr.home :: Fr.grab0 :: rest) ∨ fr = Fr.sus0 := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] at h <;> (repeat' split at h) <;>
      simp_all
  all_goals (simp only [step1] at h; (repeat' split at h) <;>
    first
    | (obtain ⟨-, -, rfl⟩ := h
       first
       | exact Or.inl ⟨_, rfl⟩
       | exact Or.inr (Or.inl ⟨_, rfl⟩))
    | simp_all)


/-- By induction on the fuel, `exec` keeps the stack invariant: from a `Good` memory with no
pending move its result is `ResGood` (control frames keep `pending = none` by `step1_tp`). -/
theorem exec_good (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), Good m → m.pending = none →
    ResGood (exec N Δ v f m)
  | 0, m, hg, _ => by
    simp only [exec]
    exact ⟨hg, by simp⟩
  | f + 1, m, hg, hp => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨hg, by simp⟩
    · have hhd : fr = Fr.sus0 → m.trace = [] := by
        intro hf; subst hf; exact (hg.1 (by rw [hs]; rfl)).1
      have hch : ChainOK (fr :: ({ m with stk := rest } : Mem).stk) := by
        show ChainOK (fr :: rest); rw [← hs]; exact hg.2
      have hg' := step1_good N Δ v { m with stk := rest } fr hp hhd hch
      have key := MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only; rw [h1] at hg'; exact hg'
      · dsimp only; rw [h1] at hg' key; exact exec_good N Δ v f m' hg' (key.2.trans hp)
      · dsimp only; rw [h1] at hg'; exact hg'

/-- The two stack shapes left by a `vSr` put and a `wk1` put (the conclusion of the main theorem). -/
def Forms (m : Mem) : Prop :=
  (∃ rest, m.stk = Fr.route [primP m] :: Fr.vLoop :: rest) ∨
    (∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest)

/-- A centre put returned by `exec` from a `Good` memory with no pending move either leaves a stack
of one of the `Forms`, or comes from `sus0`, in which case the starting trace is empty (the frames
do not change the trace, `step1_tp`). -/
theorem exec_put (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), Good m → m.pending = none →
    ∀ a wf m', exec N Δ v f m = .act (some (true, none)) a wf m' → Forms m' ∨ m.trace = []
  | 0, m, _, _, a, wf, m', h => by simp [exec] at h
  | f + 1, m, hg, hp, a, wf, m', h => by
    simp only [exec] at h
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · rw [hs] at h; simp at h
    · rw [hs] at h
      dsimp only at h
      have hhd : fr = Fr.sus0 → m.trace = [] := by
        intro hf; subst hf; exact (hg.1 (by rw [hs]; rfl)).1
      have hch : ChainOK (fr :: ({ m with stk := rest } : Mem).stk) := by
        show ChainOK (fr :: rest); rw [← hs]; exact hg.2
      have hg' := step1_good N Δ v { m with stk := rest } fr hp hhd hch
      have key := MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.step1_tp N Δ v { m with stk := rest } fr
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a', wf', m''⟩ | m'' | ⟨g, m''⟩
      · rw [h1] at h
        simp only [Res.act.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rcases step1_put N Δ v _ fr h1 with h2 | h2 | h2
        · exact Or.inl (Or.inl h2)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (hhd h2)
      · rw [h1] at h hg' key
        dsimp only at h
        rcases exec_put N Δ v f m'' hg' (key.2.trans hp) a wf m' h with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (key.1.symm.trans h2)
      · rw [h1] at h; simp at h

/-- `arrive` keeps `Good`: with a pending move, `Good` says `sus0` is not on top, and `arrive`
changes only `trace` and `pending`, not the stack. -/
theorem arrive_good (u : NView) (m : Mem) (hg : Good m) : Good (arrive u m) := by
  unfold arrive
  rcases hp : m.pending with _ | p
  · exact hg
  · have hn : m.stk.head? ≠ some Fr.sus0 := fun h => by
      have := (hg.1 h).2; rw [hp] at this; cases this
    dsimp only
    split
    · exact ⟨fun h => absurd h hn, hg.2⟩
    · exact ⟨fun h => absurd h hn, hg.2⟩

/-- Rule R4's automatic trigger keeps `Good`: the new stack `[r4go _, r4fin]` has no `sus0`. -/
theorem r4auto_good (u : NView) (m : Mem) (hg : Good m) : Good (r4auto u m) := by
  unfold r4auto
  split
  · exact ⟨by simp, by simp [ChainOK]⟩
  · exact hg

/-- One core-rule step keeps `Good`: if every memory coded by `s` is `Good`, so is every memory
coded by the new state (via `arrive_good`, `r4auto_good`, `exec_good`; a move sets `pending` only
when `sus0` is not on top). -/
theorem coreRule_good (N Δ s : ℕ) (u : NView)
    (hgs : ∀ m, Encodable.decode (α := Mem) s = some m → Good m) :
    ∀ m, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m → Good m := by
  unfold coreRule
  rcases hdec : Encodable.decode (α := Mem) s with _ | m0
  · simp only; rw [hdec]; intro m h; cases h
  · simp only
    have hm1 := r4auto_good u _ (arrive_good u _ (hgs m0 hdec))
    have hp1 : (r4auto u (arrive u m0)).pending = none :=
      (MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.r4auto_tp u _).2.trans (MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.arrive_pending u m0)
    have hE := exec_good N Δ u 256 _ hm1 hp1
    rcases hx : exec N Δ u 256 (r4auto u (arrive u m0)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
      rw [hx] at hE
    · cases a with
      | wait =>
        intro m h; simp only [Encodable.encodek, Option.some.injEq] at h; subst h; exact hE.1
      | go p =>
        dsimp only
        split
        · intro m h; simp only [Encodable.encodek, Option.some.injEq] at h; subst h
          exact ⟨fun h => absurd h (hE.2 p rfl), hE.1.2⟩
        · intro m h; simp only [Encodable.encodek, Option.some.injEq] at h; subst h; exact hE.1
    · intro m h; simp only [Encodable.encodek, Option.some.injEq] at h; subst h; exact hE
    · intro m h; simp only [Encodable.encodek, Option.some.injEq] at h; subst h; exact hE

/-- A centre put of the core rule from a `Good` memory `m0`: either the trace after `arrive` is
empty (the `sus0` case), or the new state decodes to a memory of one of the `Forms`. -/
theorem coreRule_put (N Δ s : ℕ) (u : NView) (m0 : Mem)
    (hdec : Encodable.decode (α := Mem) s = some m0) (hg0 : Good m0)
    (hop : (coreRule N Δ s u).op = some (true, none)) :
    (arrive u m0).trace = [] ∨
      ∃ m, Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m ∧ Forms m := by
  unfold coreRule at hop ⊢
  rw [hdec] at hop ⊢
  simp only at hop ⊢
  have hm1 := r4auto_good u _ (arrive_good u _ hg0)
  have hp1 : (r4auto u (arrive u m0)).pending = none :=
    (MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.r4auto_tp u _).2.trans (MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.arrive_pending u m0)
  have htr := (MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.r4auto_tp u (arrive u m0)).1
  have hP := exec_put N Δ u 256 _ hm1 hp1
  rcases hx : exec N Δ u 256 (r4auto u (arrive u m0)) with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩ <;>
    rw [hx] at hop
  · have ho : o = some (true, none) := by
      cases a with
      | wait => exact hop
      | go p => dsimp only at hop; split at hop <;> exact hop
    subst ho
    rcases hP a wf m' hx with hf | hf
    · right
      cases a with
      | wait => exact ⟨m', by simp [Encodable.encodek], hf⟩
      | go p =>
        dsimp only
        split
        · exact ⟨_, Encodable.encodek _, hf⟩
        · exact ⟨_, Encodable.encodek _, hf⟩
    · left; rw [← htr]; exact hf
  · simp at hop
  · simp at hop

/-- Typing at the port bound keeps a centre put: if `convOp D o` is a centre put, so is `o`. -/
theorem convOp_put (D : ℕ) (o : Option (Bool × Option ℕ))
    (h : convOp D o = some (true, none)) : o = some (true, none) :=
  MobilityMatters.Survey.BlackHoleSearch.Shared.ConvopPut.convOp_put_shared D o h

/-- `coreRule_good` for the protocol's rule: `decorate` keeps the state, and a held reply
(the guard fires) keeps the state `s` (`guard_fires_keeps_state`). -/
theorem rule_good (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hgs : ∀ m, Encodable.decode (α := Mem) s = some m → Good m) :
    ∀ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m → Good m := by
  change ∀ m, Encodable.decode (α := Mem)
    (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state = some m → Good m
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    exact coreRule_good _ _ _ _ hgs
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    rw [(guard_fires_keeps_state s v _ hg').1]
    exact hgs

/-- **Stack invariant on reachable configurations**: every agent state of a `Reachable`
configuration decodes only to `Good` memories (initial `mem0`; node and arrival steps by
`rule_good`; delays and deaths keep the states). -/
theorem good_reachable (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i m, Encodable.decode (α := Mem) (c.agents.state i) = some m → Good m := by
  exact Shared.GoodReachable.reachable_inv_of_rule w Good
    ⟨by simp [mem0], by simp [ChainOK, mem0]⟩ (fun s v hs => rule_good w s v hs) b h

/-- The rule of an agent at node `x ≠ H` (satisfying `AgentOK` with status `.here`, and with `Good`
stored memories) that puts on the centre leaves a memory of one of the `Forms`: the `sus0` case would
need an empty trace after `arrive`, which reads back to H (`arrive_ok`), so `x = H`. -/
theorem core (w : GraphInst) (b : Fin w.n) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hent : v.entry = e)
    (hok : MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.AgentOK w b .here s x e)
    (hgs : ∀ m, Encodable.decode (α := Mem) s = some m → Good m)
    (hop : ((dobrevProtocol w).rule s v).operation = some (true, none)) (hx : x ≠ w.h) :
    ∃ m, Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m ∧ Forms m := by
  obtain ⟨_, m0, hdec, hhere⟩ := hok
  have htb := MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.arrive_ok w b m0 x e v hent hhere
  change (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).operation =
    some (true, none) at hop
  change ∃ m, Encodable.decode (α := Mem)
    (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state = some m ∧ Forms m
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg] at hop ⊢
    have hop' := convOp_put w.D _ hop
    rcases coreRule_put w.n (delta w) s (forget v) m0 hdec (hgs m0 hdec) hop' with h | h
    · rw [h] at htb; exact absurd htb hx
    · exact h
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    rw [(guard_fires_keeps_state s v _ hg').2.1] at hop
    cases hop

/-- If the token change chosen for an operation `op` at node `x` raises the centre count of `y`, then
`op` is a centre put and `y = x`. -/
theorem chosen_put {w : GraphInst} {k : ℕ} (r0 r : Resources w k) (i : Fin k) (x y : Fin w.n)
    (op : Option (Bool × Place w.D)) (hc : Chosen r0 r i x op)
    (hlt : r0.places (y, none) < r.places (y, none)) : op = some (true, none) ∧ y = x := by
  rcases op with _ | ⟨_ | _, p⟩
  · have hr : r = r0 := hc
    subst hr; exact absurd hlt (lt_irrefl _)
  · obtain ⟨_, _, _, rfl⟩ := hc
    simp only [replace] at hlt
    by_cases hz : (y, (none : Place w.D)) = (x, p)
    · rw [hz, Function.update_self] at hlt; omega
    · rw [Function.update_of_ne hz] at hlt; exact absurd hlt (lt_irrefl _)
  · obtain ⟨_, _, rfl⟩ := hc
    simp only [replace] at hlt
    by_cases hz : (y, (none : Place w.D)) = (x, p)
    · simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hz] at hlt; exact absurd hlt (lt_irrefl _)

/-- One step from a reachable configuration that raises the centre count at `x ≠ H`: the selected
agent's new state decodes to a memory of one of the `Forms` (node and arrival steps via
`chosen_put` and `core`; delays and deaths change no centre). -/
theorem step_put (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c d : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {dth : Bool}
    (hs : Step b (dobrevProtocol w) c d i dth) (hc : Reachable b (dobrevProtocol w) c)
    (x : Fin w.n) (hx : x ≠ w.h)
    (hput : c.resources.places (x, none) < d.resources.places (x, none)) :
    ∃ m, Encodable.decode (α := Mem) (d.agents.state i) = some m ∧ Forms m := by
  have hinv := MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.inv_reachable w b hb hc
  have hgood := good_reachable w b hc
  cases hs with
  | delay => exact absurd hput (lt_irrefl _)
  | death _ p tail transit fifo black => exact absurd hput (lt_irrefl _)
  | node _ r en chosen change =>
    rw [compute_resources] at hput
    obtain ⟨hop, rfl⟩ := chosen_put _ _ _ _ _ _ chosen hput
    rw [compute_state, Function.update_self]
    have hi := hinv i
    rw [en.1] at hi
    exact core w b _ _ _ (localView c i) rfl hi (hgood i) hop hx
  | arrival _ p tail transit fifo safe r chosen change =>
    rw [compute_resources] at hput
    obtain ⟨hop, rfl⟩ := chosen_put _ _ _ _ _ _ chosen hput
    rw [compute_state, Function.update_self]
    have hi := hinv i
    rw [transit] at hi
    obtain ⟨hxb, hlt, m, hdec, hpd, hw⟩ := hi
    have hsd : (delivered c b i p).agents.state i = c.agents.state i := by
      rw [delivered_state]
    have hent : (localView (delivered c b i p) i).entry = some (w.G.rev (c.agents.pos i) p) := by
      simp [localView, delivered, arriveStep, net, safe]
    have hok : MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.AgentOK w b .here ((delivered c b i p).agents.state i)
        (w.G.nbr (c.agents.pos i) p) (some (w.G.rev (c.agents.pos i) p)) := by
      rw [hsd]
      refine ⟨safe, m, hdec, ?_⟩
      unfold MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound.HereOK
      rw [hpd]
      exact ⟨c.agents.pos i, p, rfl, hlt, hxb, hw, rfl, rfl⟩
    exact core w b _ _ _ _ hent hok (by rw [hsd]; exact hgood i) hop hx

/-- **R2 (p. 33), Alg. 4 l. 3–10, Alg. 7**: in an execution, a step that raises the centre count of
a node `x ≠ H` leaves the selected agent with the stack of a `vSr` or a `wk1` put. The scheduler
hypothesis is not used. -/
theorem dobrev_nonhome_centre_put_frame (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e) (t : ℕ)
    (x : Fin w.n) (hx : x ≠ w.h)
    (hput : (e.config t).resources.places (x, none) <
      (e.config (t+1)).resources.places (x, none)) :
    ∃ m : Mem, Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m ∧
      ((∃ rest, m.stk = Fr.route [primP m] :: Fr.vLoop :: rest) ∨
        (∃ rest, m.stk = Fr.route [primP m] :: Fr.home :: Fr.grab0 :: rest)) := by
  -- the scheduler hypothesis is not needed
  exact (fun _ : Scheduler e => step_put w b hb (e.next t) (execution_reachable e t) x hx hput) hs


end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolCentrePutFrame
