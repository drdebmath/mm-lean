module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound

@[expose] public section

/-!
# Dobrev token protocol: the waits of Verify line 13 and Suspend line 1 happen at H (hub #3226 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013): Alg. 4 Verify line 13 (p. 36: "at H, wait until the centre of H and the known
safe links of H are free") and Alg. 6 Suspend line 1 (p. 37: R2 at H). In the implementation the
frames `vH13` and `sus0` are pushed only right below a `home` frame (return to H along the trace,
`vLoop`, `scan`) or by themselves after a wait; with the trace empty the agent is at H
(`TokensProtocolTraceSound`).

This file also holds the shared definitions of the split of hub #3226: `Runs` (the frame
interpreter `exec` reaches a frame on a memory), `ReplyCtx` (the configuration in which an agent
computes a reply: an enabled agent of a reachable configuration, or an agent delivered at the head
of a safe link) and `RunsInReply`.

| source | Lean name | status |
|---|---|---|
| `exec` runs frame `fr` on memory `m1` | `Runs` | DEFINED |
| node or arrival reply on a reachable configuration | `ReplyCtx`, `RunsInReply` | DEFINED |
| Alg. 4 l. 13 (p. 36), Alg. 6 l. 1 (p. 37): `vH13`, `sus0` run at H | `dobrev_home_waits_at_h` | PROVED |
| (helper) stack invariant: `vH13`/`sus0` lie only directly below `home`, or on top with the trace empty | `isW`, `isHome`, `okB`, `okB_mono`, `SOK`, `sok_cons`, `SR`, `step1_ok`, `ER`, `exec_ok`, `runs_trace` | PROVED |
| (helper) the stack invariant on every reachable configuration (`arrive`, R4 trigger, guard, arrivals) | `AOK`, `Inv`, `arrive_sok`, `r4auto_sok`, `rule_ok`, `compute_fields`, `inv_compute`, `inv_step`, `inv_reachable` | PROVED |
| (helper) the reply context: status `here`, the invariant, the trace reads back to H | `delivered_fields`, `inv_delivered`, `ctx_facts` | PROVED |

Proof: by `step1_ok` every frame keeps the trace and the shape `SOK` (every `vH13`/`sus0` of the
stack lies directly below a `home`, or the trace is empty and the top frame may be one of them):
`vLoop` and `scan` push them below `home`, they re-push themselves only on a wait (the trace is
then empty), and `home` passes control only with the trace empty. `arrive` changes the trace
only after a move, and a move (`go`) is emitted only with no `vH13`/`sus0` exposed, so the shape
holds on every reachable configuration (`inv_reachable`). When `Runs` reaches `vH13` or `sus0`
the trace is empty (`runs_trace`), and an empty trace read back from the agent's node gives H
(`TokensProtocolTraceSound.dobrev_trace_sound`, `arrive_ok`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation

/-- `Runs N Δ v f m m1 fr`: running `exec N Δ v f m`, the interpreter reaches the frame `fr`
and calls `step1 N Δ v m1 fr` (`m1` is the memory with `fr` popped), after control frames only. -/
inductive Runs (N Δ : ℕ) (v : NView) : ℕ → Mem → Mem → Fr → Prop
  | top {f : ℕ} {m : Mem} {fr : Fr} {rest : List Fr} (h : m.stk = fr :: rest) :
      Runs N Δ v (f + 1) m { m with stk := rest } fr
  | ctl {f : ℕ} {m m' m1 : Mem} {fr fr1 : Fr} {rest : List Fr} (h : m.stk = fr :: rest)
      (hc : step1 N Δ v { m with stk := rest } fr = .ctl m') (hr : Runs N Δ v f m' m1 fr1) :
      Runs N Δ v (f + 1) m m1 fr1

/-- The configuration `c'` in which agent `i` computes a reply: a reachable configuration in
which `i` is enabled (node step), or the delivery of `i` at the head of a safe link of a
reachable configuration (arrival step). -/
def ReplyCtx (w : GraphInst) (b : Fin w.n) (c' : Configuration w (delta w + 1))
    (i : Fin (delta w + 1)) : Prop :=
  ∃ c, Reachable b (dobrevProtocol w) c ∧
    ((c' = c ∧ Enabled c i) ∨
     ∃ (q : Fin w.D) (tail : List (Fin (delta w + 1))), c.agents.status i = .transit q ∧
       c.queue (c.agents.pos i, q) = i :: tail ∧ w.G.nbr (c.agents.pos i) q ≠ b ∧
       c' = delivered c b i q)

/-- In the reply of agent `i` on `c'` (`ReplyCtx`), the core rule's interpreter (`coreRule`:
`exec` with fuel 256 on the decoded memory after `arrive` and `r4auto`) runs frame `fr` on `m1`. -/
def RunsInReply (w : GraphInst) (b : Fin w.n) (c' : Configuration w (delta w + 1))
    (i : Fin (delta w + 1)) (m1 : Mem) (fr : Fr) : Prop :=
  ReplyCtx w b c' i ∧ ∃ m0 : Mem, Encodable.decode (α := Mem) (c'.agents.state i) = some m0 ∧
    Runs w.n (delta w) (forget (localView c' i)) 256
      (r4auto (forget (localView c' i)) (arrive (forget (localView c' i)) m0)) m1 fr

/-! ## The stack shape -/

/-- The frames `vH13` and `sus0` (the waits at H of Alg. 4 l. 13 and Alg. 6 l. 1). -/
def isW : Fr → Bool
  | .vH13 => true
  | .sus0 => true
  | _ => false

/-- The frame `home`. -/
def isHome : Fr → Bool
  | .home => true
  | _ => false

/-- Every `vH13`/`sus0` of the stack lies directly below `home` (`h`: the frame above is `home`). -/
def okB : Bool → List Fr → Bool
  | _, [] => true
  | h, f :: rest => (!isW f || h) && okB (isHome f) rest

/-- Monotonicity of `okB` in its flag: if `l` has the shape with no `home` frame above it
(`okB false l`), it also has the shape when the frame above is `home` (`okB true l`). Only the
head of `l` reads the flag (it may then be `vH13`/`sus0`); the tail is checked against
`isHome` of the head in both cases. Used by `step1_ok` to close the frames that push their
continuation below `home` or with the trace empty. -/
theorem okB_mono (l : List Fr) (h : okB false l = true) : okB true l = true := by
  cases l with
  | nil => rfl
  | cons f rest =>
    simp only [okB, Bool.and_eq_true] at h
    simp only [okB, Bool.or_true, Bool.true_and]
    exact h.2

/-- The stack shape: no `vH13`/`sus0` exposed, or the trace is empty and the top may be one. -/
def SOK (m : Mem) : Prop := okB false m.stk = true ∨ (m.trace = [] ∧ okB true m.stk = true)

/-- Popping the top frame `fr` of a stack of shape `SOK m` (`m.stk = fr :: rest`): the rest has
the shape relative to `fr` (`okB (isHome fr) rest`), and if `fr` is `vH13` or `sus0` the trace is
empty (in the first case of `SOK` such a top frame is excluded; in the second the trace is
empty). These are the two hypotheses of `step1_ok`. -/
theorem sok_cons {m : Mem} {fr : Fr} {rest : List Fr} (h : SOK m) (hs : m.stk = fr :: rest) :
    okB (isHome fr) rest = true ∧ (isW fr = true → m.trace = []) := by
  constructor
  · rcases h with h | ⟨_, h⟩ <;> rw [hs] at h <;> simp only [okB, Bool.and_eq_true] at h <;>
      exact h.2
  · intro hf
    rcases h with h | ⟨ht, _⟩
    · rw [hs] at h; simp [okB, hf] at h
    · exact ht

/-- What one frame guarantees: the trace is kept and the result has the shape; a move leaves
no `vH13`/`sus0` exposed. -/
def SR (m : Mem) : Res → Prop
  | .act _ a _ m' => m'.trace = m.trace ∧ SOK m' ∧ (∀ p, a = .go p → okB false m'.stk = true)
  | .ctl m' => m'.trace = m.trace ∧ SOK m'
  | .fin _ _ => True

/-- **One frame keeps the shape.** Let `m` be the memory with the frame `fr` already popped
(as `exec` calls `step1`). If the stack below `fr` has the shape relative to `fr`
(`okB (isHome fr) m.stk`) and, when `fr` is `vH13`/`sus0`, the trace is empty, then the result
of `step1 N Δ v m fr` satisfies `SR m`: the trace is unchanged, the result memory has shape
`SOK`, and a move `go p` leaves no `vH13`/`sus0` exposed (`okB false`). Proof: case analysis on
every frame and branch of `step1` (`scan` split by `here`/`prog`). -/
theorem step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hrest : okB (isHome fr) m.stk = true) (hsf : isW fr = true → m.trace = []) :
    SR m (step1 N Δ v m fr) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [isHome, isW] at hrest hsf <;> simp only [step1] <;>
      (repeat' split) <;> simp_all [SR, SOK, push, okB, isW, isHome, okB_mono]
  all_goals (simp only [isHome] at hrest; simp only [step1]; (repeat' split) <;>
    simp_all [SR, SOK, push, okB, isW, isHome, addNode, addQuasi, okB_mono])

/-- What `exec` guarantees (the trace is handled by `TokensProtocolTraceSound.exec_tp`). -/
def ER : Res → Prop
  | .act _ a _ m' => SOK m' ∧ (∀ p, a = .go p → okB false m'.stk = true)
  | .ctl m' => SOK m'
  | .fin _ _ => True

/-- **`exec` keeps the shape.** For any fuel `f` and memory `m` of shape `SOK`, the result of
`exec N Δ v f m` satisfies `ER`: an `act` or `ctl` result memory has shape `SOK`, and a move
`go p` is emitted only with `okB false` on the result stack. Induction on the fuel, using
`sok_cons` and `step1_ok` for the frame on top and the induction hypothesis after a control
frame. -/
theorem exec_ok (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), SOK m → ER (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    exact ⟨h, fun p hp => by cases hp⟩
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨h, fun p hp => by cases hp⟩
    · obtain ⟨hr, hsf⟩ := sok_cons h hs
      have key := step1_ok N Δ v { m with stk := rest } fr hr hsf
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        obtain ⟨_, k2, k3⟩ := key
        exact ⟨k2, k3⟩
      · dsimp only
        rw [h1] at key
        exact exec_ok N Δ v f m' key.2
      · dsimp only
        trivial

/-- When `Runs` reaches `vH13` or `sus0` from a memory of the right shape, its trace is empty. -/
theorem runs_trace {N Δ : ℕ} {v : NView} {f : ℕ} {m m1 : Mem} {fr : Fr}
    (h : Runs N Δ v f m m1 fr) : SOK m → isW fr = true → m.trace = [] := by
  induction h with
  | top hs =>
    intro hok hw
    exact (sok_cons hok hs).2 hw
  | @ctl f m m' m1 fr fr1 rest hs hc hr ih =>
    intro hok hw
    obtain ⟨hrest, hsf⟩ := sok_cons hok hs
    have key := step1_ok N Δ v { m with stk := rest } fr hrest hsf
    rw [hc] at key
    obtain ⟨k1, k2⟩ := key
    exact k1.symm.trans (ih k2 hw)

/-! ## The shape on reachable configurations -/

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- Per-agent invariant: a stored memory has the shape; with a move pending (or in transit) no
`vH13`/`sus0` is exposed. -/
def AOK {D : ℕ} (st : Status D) (s : ℕ) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ SOK m ∧
      (m.pending ≠ none → okB false m.stk = true)
  | .transit _ => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ okB false m.stk = true
  | .done _ => True
  | .dead => True

/-- **`arrive` keeps the shape.** If `m` has shape `SOK` and, whenever a move is pending, no
`vH13`/`sus0` is exposed (`okB false m.stk`), then `arrive u m` has shape `SOK`. With no pending
move `arrive` is the identity; with a pending move it changes only `pending` and `trace`, and
the first case of `SOK` (which does not mention the trace) holds. -/
theorem arrive_sok (u : NView) (m : Mem) (h : SOK m)
    (hp : m.pending ≠ none → okB false m.stk = true) : SOK (arrive u m) := by
  cases hpm : m.pending with
  | none =>
    simp only [arrive, hpm]
    exact h
  | some p =>
    have hs := hp (by simp [hpm])
    left
    simp only [arrive, hpm]
    split <;> exact hs

/-- **The automatic R4 trigger keeps the shape** (R4, p. 35). `r4auto` either leaves `m`
unchanged or replaces the stack by `[r4go _, r4fin]`, which holds no `vH13`/`sus0`
(first case of `SOK`). -/
theorem r4auto_sok (u : NView) (m : Mem) (h : SOK m) : SOK (r4auto u m) := by
  unfold r4auto
  split
  · exact Or.inl rfl
  · exact h

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- **One computational step keeps `AOK`.** For an agent at node `x` whose view `v` has the
degree of `x` (`hdeg`) and whose state `s` satisfies `AOK .here s`, the status after the action
of `(dobrevProtocol w).rule s v` and its new state satisfy `AOK`. If the guard passes, the memory
goes through `arrive_sok`, `r4auto_sok` and `exec_ok` (with `pending = none` after `arrive`,
by `TokensProtocolTraceSound.arrive_pending`, `r4auto_tp`, `exec_tp`): a wait, a `ctl` result or
an invalid port gives status `here` with no pending move; a move through a valid port gives
status `transit` with `okB false` on the stored stack; `fin` gives `done` (`AOK` is `True`). If
the guard fires, the state is kept and the agent waits (`guard_fires_keeps_state`). -/
theorem rule_ok (w : GraphInst) (s : ℕ) (x : Fin w.n) (v : LocalView w.D)
    (hdeg : v.degree = w.G.degree x) (h : AOK (D := w.D) .here s) :
    AOK (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state := by
  obtain ⟨m0, hdec, hsok, hpend⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have ha3 := arrive_sok (forget v) m0 hsok hpend
    have ha1 := TokensProtocolTraceSound.arrive_pending (forget v) m0
    have hb3 := r4auto_sok (forget v) _ ha3
    have hb2 := (TokensProtocolTraceSound.r4auto_tp (forget v) (arrive (forget v) m0)).2
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb2 hb3
    have hpd1 : m1.pending = none := hb2.trans ha1
    have hE := exec_ok w.n (delta w) (forget v) 256 m1 hb3
    have hpE := TokensProtocolTraceSound.exec_tp w.n (delta w) (forget v) 256 m1
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE hpE
      obtain ⟨hsok', hgo⟩ := hE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      cases a with
      | wait =>
        simp only [decorate, afterAct, AOK]
        exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AOK]
          exact ⟨_, Encodable.encodek _, hgo p rfl⟩
        · simp only [hp, ite_false, decorate, afterAct, AOK]
          exact ⟨m', Encodable.encodek m', hsok', fun h => absurd hpd' h⟩
    · rw [hx] at hE hpE
      obtain ⟨_, hpp⟩ := hpE
      have hpd' : m'.pending = none := hpp.trans hpd1
      simp only [decorate, afterAct, AOK]
      exact ⟨m', Encodable.encodek m', hE, fun h => absurd hpd' h⟩
    · simp only [decorate, afterAct, AOK]
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AOK]
    exact ⟨m0, hdec, hsok, hpend⟩

/-- The invariant: every agent satisfies `AOK`. -/
def Inv {w : GraphInst} {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AOK (c.agents.status j) (c.agents.state j)

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- The agent fields that a node computation `compute c i r a` changes: the state of agent `i`
becomes `a.state` and its status becomes `afterAct (net w.G) (c.agents.pos i) a.action`; the
other agents keep theirs. -/
theorem compute_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.state = Function.update c.agents.state i a.state ∧
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- `compute` keeps `Inv`: if `Inv c` holds and the new status and state of agent `i` satisfy
`AOK`, then `Inv (compute c i r a)` (the other agents are unchanged, `compute_fields`). -/
theorem inv_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : Inv c)
    (hi : AOK (afterAct (net w.G) (c.agents.pos i) a.action) a.state) :
    Inv (compute c i r a) := by
  obtain ⟨h1, h4⟩ := compute_fields c i r a
  intro j
  rw [h1, h4]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- The agent fields after the delivery of agent `i` over port `p` of its node on a safe link
(`w.G.nbr (c.agents.pos i) p ≠ b`): its position becomes the neighbour, its entry port becomes
`some (w.G.rev (c.agents.pos i) p)`, its status becomes `here`, and all states are unchanged. -/
theorem delivered_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).agents.pos =
        Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) ∧
    (delivered c b i p).agents.entry =
        Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) ∧
    (delivered c b i p).agents.status = Function.update c.agents.status i .here ∧
    (delivered c b i p).agents.state = c.agents.state := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [delivered, arriveStep, net, safe]

/-- Delivery keeps `Inv`: if agent `i` is in transit over `p` on a safe link and `Inv c` holds,
then `Inv (delivered c b i p)`. The transit clause of `AOK` gives `okB false` on the stored stack,
which yields both `SOK` and the pending clause of the `here` case. -/
theorem inv_delivered {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b)
    (transit : c.agents.status i = .transit p) (hc : Inv c) : Inv (delivered c b i p) := by
  obtain ⟨-, -, hst, hsta⟩ := delivered_fields c b i p safe
  intro j
  rw [hst, hsta]
  by_cases hj : j = i
  · subst hj
    have hi := hc j
    rw [transit] at hi
    obtain ⟨m, hdec, hstk⟩ := hi
    simp only [Function.update_self, AOK]
    exact ⟨m, hdec, Or.inl hstk, fun _ => hstk⟩
  · simp only [Function.update_of_ne hj]
    exact hc j

open MobilityMatters.Papers.BlackHoleModel hiding Protocol in
/-- **One step keeps `Inv`.** Every `Step` of `dobrevProtocol w` (delay, node step, arrival on a
safe link, death in Bh) maps a configuration with `Inv` to one with `Inv`: a node step by
`rule_ok` and `inv_compute`; an arrival by `inv_delivered`, then `rule_ok` and `inv_compute`;
a death sets the status of the agent to `dead` (`AOK` is `True`). -/
theorem inv_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : Inv c) : Inv d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_ok w _ _ (localView c i) rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hd := inv_delivered c b i p safe transit hc
    obtain ⟨-, -, hst, -⟩ := delivered_fields c b i p safe
    apply inv_compute _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact rule_ok w _ _ (localView (delivered c b i p) i) rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [AOK]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- **The shape on every reachable configuration**: `Inv c` for every configuration reachable
by `dobrevProtocol w` (any team size `k`, any black hole `b`). Initially every agent stores
`mem0` (stack `[ini0]`, no pending move); then `inv_step`. -/
theorem inv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : Inv c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AOK, dobrevProtocol, ofGeneric]
    exact ⟨mem0, Encodable.encodek mem0, Or.inl rfl, fun h => absurd rfl h⟩
  | next _ hs ih => exact inv_step w b hs ih

/-- In a reply context the agent is at a node, the shape holds, and the trace completed by
`arrive` reads back to H. -/
theorem ctx_facts (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} (h : ReplyCtx w b c' i) :
    c'.agents.status i = .here ∧ Inv c' ∧
      ∀ m, Encodable.decode (α := Mem) (c'.agents.state i) = some m →
        TokensProtocolTraceSound.TraceBack w b (c'.agents.pos i)
          (arrive (forget (localView c' i)) m).trace := by
  obtain ⟨c, hc, ⟨rfl, hen⟩ | ⟨q, tail, htr, _, hsafe, rfl⟩⟩ := h
  · exact ⟨hen.1, inv_reachable w b hc,
      fun m hm => (TokensProtocolTraceSound.dobrev_trace_sound w b hb hc i m hm).1 hen.1⟩
  · obtain ⟨hpos, hent, hst, hsta⟩ := delivered_fields c b i q hsafe
    refine ⟨by rw [hst]; simp, inv_delivered c b i q hsafe htr (inv_reachable w b hc),
      fun m hm => ?_⟩
    have hi := TokensProtocolTraceSound.inv_reachable w b hb hc i
    rw [htr] at hi
    obtain ⟨hxb, hlt, m', hdec', hpd, hw⟩ := hi
    rw [hsta] at hm
    have hmm : m' = m := Option.some.inj (hdec'.symm.trans hm)
    rw [hmm] at hpd hw
    have hhere : TokensProtocolTraceSound.HereOK w b m ((delivered c b i q).agents.pos i)
        ((delivered c b i q).agents.entry i) := by
      unfold TokensProtocolTraceSound.HereOK
      rw [hpd, hpos, hent]
      simp only [Function.update_self]
      exact ⟨c.agents.pos i, q, rfl, hlt, hxb, hw, rfl, rfl⟩
    exact TokensProtocolTraceSound.arrive_ok w b m _ _ (localView (delivered c b i q) i) rfl hhere

/-- **Alg. 4 line 13 (p. 36) and Alg. 6 line 1 (p. 37).** In every node or arrival reply on a
reachable configuration, the frames `vH13` and `sus0` run only while the agent is at H. -/
theorem dobrev_home_waits_at_h (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c' : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {m1 : Mem} {fr : Fr}
    (h : RunsInReply w b c' i m1 fr) (hfr : fr = .vH13 ∨ fr = .sus0) :
    c'.agents.pos i = w.h := by
  obtain ⟨hctx, m0, hdec, hruns⟩ := h
  obtain ⟨hst, hinv, htb⟩ := ctx_facts w b hb hctx
  have hi := hinv i
  rw [hst] at hi
  obtain ⟨m, hdm, hsok, hpend⟩ := hi
  have hmm : m = m0 := Option.some.inj (hdm.symm.trans hdec)
  rw [hmm] at hsok hpend
  have hok := r4auto_sok (forget (localView c' i)) _ (arrive_sok (forget (localView c' i)) m0 hsok hpend)
  have h0 := runs_trace hruns hok (by rcases hfr with rfl | rfl <;> rfl)
  rw [(TokensProtocolTraceSound.r4auto_tp _ _).1] at h0
  have htr := htb m0 hdec
  rw [h0] at htr
  exact htr

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolWaitsHome
