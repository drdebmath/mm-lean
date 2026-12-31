module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15

@[expose] public section

/-!
# Dobrev token protocol: a terminated agent stopped from the main loop (Alg. 1, p. 32; hub #3281 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), Algorithm 1 (p. 32, lines 1-9) and the termination condition (p. 31). Piece of
`dobrev_stuck_store_holder` (TokensProtocolDeadlockStoreHolder.lean, hub #3281), any team size.

The only frame that terminates is `scan x false false` (Alg. 1 l. 9); it keeps the memory below the
frame. Every `scan x here false` of a stack lies directly above `mainLoop` (pushed by `mainLoop`
as `[home, scan 0 false false, mainLoop]`; `scan` replaces itself keeping the rest; `scan _ _ true`
of Suspend, Alg. 6, never terminates). So a terminated agent's memory has `mainLoop` on top.

| source | Lean name | status |
|---|---|---|
| Alg. 1 l. 1-9 p. 32: the decoded memory of a terminated agent has `mainLoop` on top | `dobrev_done_head` | PROVED |
| stack invariant: every `scan x here false` lies directly above `mainLoop` (Alg. 1 l. 1-9, Alg. 6, R4) | `dhIsSc`, `dhOk`, `dh_step1_ok`, `dh_exec_ok` | PROVED |
| the invariant on every reachable configuration (a done agent is never selected again) | `dhAOK`, `dh_rule_ok`, `DhInv`, `dh_inv_step`, `dh_inv_reachable` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The frames `scan x here false` of the main traversal (Alg. 1). -/
def dhIsSc : Fr → Bool
  | .scan _ _ false => true
  | _ => false

/-- Every `scan x here false` of the stack lies directly above `mainLoop`. -/
def dhOk : List Fr → Bool
  | [] => true
  | f :: rest => (!dhIsSc f || decide (rest.head? = some Fr.mainLoop)) && dhOk rest

/-- What a frame or a run of frames produces: an atomic step or a control memory with a good
stack, or a terminated memory whose stack has `mainLoop` on top. -/
def DhR : Res → Prop
  | .act _ _ _ m' => dhOk m'.stk = true
  | .ctl m' => dhOk m'.stk = true
  | .fin _ m' => m'.stk.head? = some Fr.mainLoop

/-- **One frame keeps the stack invariant** (Alg. 1 l. 1-9, Alg. 3-7, R1-R4 as frames of
`step1`). Let `fr` be the frame just popped and `m.stk` the stack below it. If the stack below is
good (`hrest : dhOk m.stk`) and, when `fr` is a main-traversal frame `scan x here false`
(`dhIsSc fr`), the frame below it is `mainLoop` (`hsc`), then the result of
`step1 N Δ v m fr` satisfies `DhR`: an atomic step (`Res.act`) or a control memory (`Res.ctl`)
has a good stack, and a termination (`Res.fin`, only from `scan x false false` when
`map.length ≤ x`, `map.length + 1 = N` and `count0 map ≤ Δ`) keeps `m`, whose stack has
`mainLoop` on top by `hsc`. Every push is checked by `simp` case by case: `mainLoop` pushes
`[home, scan 0 false false, mainLoop]`, each `scan x _ prog` re-pushes `scan _ _ prog` directly
above the same rest, `scan _ _ true` (Suspend, Alg. 6) is not a `dhIsSc` frame, and no other
frame pushes a `scan _ _ false`; `vBack 0`, `grab3` and `r4fin` replace the stack by
`[r4go _, r4fin]`, `[r4wake _, r4fin]` or `[mainLoop]`. Used by `dh_exec_ok`. -/
theorem dh_step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hrest : dhOk m.stk = true)
    (hsc : dhIsSc fr = true → m.stk.head? = some Fr.mainLoop) :
    DhR (step1 N Δ v m fr) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [dhIsSc] at hsc <;> simp only [step1] <;>
      (repeat' split) <;> simp_all [DhR, push, dhOk, dhIsSc]
  all_goals (simp only [step1]; (repeat' split) <;>
    simp_all [DhR, push, dhOk, dhIsSc, addNode, addQuasi])

/-- **The frame interpreter keeps the stack invariant.** From a memory with a good stack
(`dhOk m.stk`), `exec N Δ v f m` satisfies `DhR` for every fuel `f`: fuel `0` and an empty
stack give `Res.act none .wait [] m` with the same good stack; otherwise the top frame `fr` is run
on the rest by `step1`, whose hypotheses `dh_step1_ok` reads off `dhOk (fr :: rest)`; a control
result recurses with one less fuel, an atomic step or termination is returned. Applied with fuel
`256` in `dh_rule_ok`. -/
theorem dh_exec_ok (N Δ : ℕ) (v : NView) :
    ∀ (f : ℕ) (m : Mem), dhOk m.stk = true → DhR (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    exact h
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · simp only
      exact h
    · rw [hs] at h
      simp only [dhOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at h
      have key := dh_step1_ok N Δ v { m with stk := rest } fr h.2
        (fun hf => by rcases h.1 with h1 | h1 <;> simp_all)
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · rw [h1] at key; exact key
      · rw [h1] at key; exact dh_exec_ok N Δ v f m' key
      · rw [h1] at key; exact key

/-- The per-agent invariant: a live agent's state decodes to a memory with a good stack; a
terminated agent's state decodes to a memory with `mainLoop` on top. -/
def dhAOK (w : GraphInst) (st : Status w.D) (s : ℕ) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ dhOk m.stk = true
  | .transit _ => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ dhOk m.stk = true
  | .done _ => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      m.stk.head? = some Fr.mainLoop
  | .dead => True


/-- The automatic R4 trigger (p. 35) keeps a good stack: `r4auto` either leaves the memory
unchanged or replaces the stack by `[r4go _, r4fin]`, which has no `scan x here false` frame.
Used by `dh_rule_ok`. -/
theorem dh_r4auto_ok (u : NView) (m : Mem) (h : dhOk m.stk = true) :
    dhOk (r4auto u m).stk = true := by
  unfold r4auto
  split
  · rfl
  · exact h

/-- **One computational step of a live agent at a node keeps `dhAOK`** (p. 31). Let the agent
stand at node `x` with status `here` and state `s` satisfying `dhAOK` (a decoded memory `m0` with
a good stack), and let the view `v` have the degree of `x` (`hdeg`). Then the reply of
`dobrevProtocol w` on `s` and `v` gives a new status `afterAct (net w.G) x action` and a new
state satisfying `dhAOK`. If the guard passes, the core rule runs `exec` with fuel `256` on
`r4auto (forget v) (arrive (forget v) m0)`, whose stack is good (`arrive_stk`,
`dh_r4auto_ok`), so `dh_exec_ok` applies: a `wait`, a control result, or a `go p` with
`p ≥ degree` leaves the agent `here` with a good stack; a `go p` with `p < degree` (hence
`p < w.D` by `degree_le`) puts it in `transit` with the memory `{m' with pending := some p}`,
same stack; a termination gives `done []` with `mainLoop` on top. If the guard fires, the state is
kept and the agent waits (`guard_fires_keeps_state`), so `m0` still witnesses `dhAOK`. -/
theorem dh_rule_ok (w : GraphInst) (s : ℕ) (x : Fin w.n) (v : LocalView w.D)
    (hdeg : v.degree = w.G.degree x) (h : dhAOK w .here s) :
    dhAOK w (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state := by
  obtain ⟨m0, hdec, hok⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have hb : dhOk (r4auto (forget v) (arrive (forget v) m0)).stk = true :=
      dh_r4auto_ok _ _ (by rw [arrive_stk]; exact hok)
    have hE := dh_exec_ok w.n (delta w) (forget v) 256 _ hb
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb hE
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE
      cases a with
      | wait =>
        simp only [decorate, afterAct, dhAOK]
        exact ⟨m', Encodable.encodek m', hE⟩
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, dhAOK]
          exact ⟨_, Encodable.encodek _, hE⟩
        · simp only [hp, ite_false, decorate, afterAct, dhAOK]
          exact ⟨m', Encodable.encodek m', hE⟩
    · rw [hx] at hE
      simp only [decorate, afterAct, dhAOK]
      exact ⟨m', Encodable.encodek m', hE⟩
    · rw [hx] at hE
      simp only [decorate, afterAct, dhAOK]
      exact ⟨m', Encodable.encodek m', hE⟩
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, dhAOK]
    exact ⟨m0, hdec, hok⟩

/-- The invariant on a configuration: every agent satisfies `dhAOK`. -/
def DhInv (w : GraphInst) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, dhAOK w (c.agents.status j) (c.agents.state j)

/-- The agent fields that `compute c i r a` changes: the state of agent `i` becomes `a.state`
and its status becomes `afterAct (net w.G) (c.agents.pos i) a.action`; the states and statuses of
the other agents are unchanged. Holds in every branch of `compute` (move through a valid port
or not). Used by `dh_inv_compute`. -/
theorem dh_compute_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.state = Function.update c.agents.state i a.state ∧
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

/-- `compute` keeps `DhInv`: if every agent of `c` satisfies `dhAOK` (`hc`) and the new
status and state of the selected agent `i` satisfy `dhAOK` (`hi`), then every agent of
`compute c i r a` does (`dh_compute_fields`; agents `j ≠ i` are unchanged). Used for the node and
arrival cases of `dh_inv_step`. -/
theorem dh_inv_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : DhInv w c)
    (hi : dhAOK w (afterAct (net w.G) (c.agents.pos i) a.action) a.state) :
    DhInv w (compute c i r a) := by
  obtain ⟨h1, h4⟩ := dh_compute_fields c i r a
  intro j
  rw [h1, h4]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- **One step of `TokenPlaces.Step` keeps `DhInv`** for the protocol `dobrevProtocol w`, with
black hole `b`. `delay`: the configuration is unchanged. `node`: the selected agent is enabled,
so its status is `here` (`en.1`), and `dh_rule_ok` (with the degree of `localView`) and
`dh_inv_compute` apply. `arrival` through port `p`: `delivered` sets the agent's status to
`here` and keeps all states, so the `transit` clause of `dhAOK` (good stack) becomes the `here`
clause; then as for a node step on the delivered configuration. `death` (the far end of `p` is
`b`): the agent becomes `dead`, for which `dhAOK` is `True`; the others are unchanged. A `done`
agent is never selected for a node step (it is not `here`) nor for an arrival (it is not in
`transit`), so its `mainLoop` head is kept. -/
theorem dh_inv_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : DhInv w c) :
    DhInv w d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply dh_inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact dh_rule_ok w _ _ (localView c i) rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hst : (delivered c b i p).agents.status = Function.update c.agents.status i .here := by
      simp [delivered, arriveStep, net, safe]
    have hsta : (delivered c b i p).agents.state = c.agents.state := by
      simp [delivered, arriveStep, net, safe]
    have hd : DhInv w (delivered c b i p) := by
      intro j
      rw [hst, hsta]
      by_cases hj : j = i
      · subst hj
        have hi := hc j
        rw [transit] at hi
        simp only [Function.update_self, dhAOK]
        exact hi
      · simp only [Function.update_of_ne hj]
        exact hc j
    apply dh_inv_compute _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact dh_rule_ok w _ _ (localView (delivered c b i p) i) rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [dhAOK]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- **`DhInv` on every reachable configuration** of `dobrevProtocol w` with black hole `b`,
any team size `k`. Initially every agent is `here` with state `encode mem0`, whose stack
`[ini0]` is good; each step keeps the invariant (`dh_inv_step`). -/
theorem dh_inv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : DhInv w c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, dhAOK, dobrevProtocol, ofGeneric]
    exact ⟨mem0, Encodable.encodek mem0, rfl⟩
  | next _ hs ih => exact dh_inv_step w b hs ih

/-- (Alg. 1, p. 32.) On a reachable configuration, a terminated agent's state decodes to a memory
whose top frame is `mainLoop`. -/
theorem dobrev_done_head (w : GraphInst) (b : Fin w.n) {k : ℕ}
    {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) {i : Fin k} {out : List (Fin w.D)}
    (hd : c.agents.status i = .done out) :
    ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧
      m.stk.head? = some Fr.mainLoop := by
  have hi := dh_inv_reachable w b h i
  rw [hd] at hi
  exact hi

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
