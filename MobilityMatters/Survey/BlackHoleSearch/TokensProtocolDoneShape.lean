module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# A terminated agent stopped at the homebase after the termination test (hub #3133 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), Algorithm 1 (p. 32, lines 1–9) and
the termination condition (p. 31). Native reading: the only frame that terminates is `Fr.scan x
false false` past the last map node, reached only after `Fr.home` has walked the trace back to
H; it outputs `output m` and keeps `m` as the state. So a `.done` agent's state decodes to a
memory `m` whose output is the agent's output map, with `N − 1` map nodes, at most `Δ`
unexplored ports, and the agent is at H (the trace records the walk from H: `arrive`,
`pending`, cancellation of an immediate return through `rev_spec`).

| source | Lean name | status |
|---|---|---|
| Alg. 1 l. 9 (p. 32), test p. 31: the output and the position of a terminated agent | `dobrev_done_shape` | PROVED |
| stack invariant (Alg. 1 l. 1–2: the test runs only after `Fr.home`) | `okB`, `SOK`, `step1_ok`, `exec_ok` | PROVED |
| trace invariant (the trace is a walk from H; `arrive`, `rev_spec`) | `TrWalk`, `HereOK`, `arrive_ok`, `AOK`, `rule_ok`, `inv_step`, `inv_reachable` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDoneShape
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- The frame `scan x false false` (the termination test of Alg. 1). -/
def isSF : Fr → Bool
  | .scan _ false false => true
  | _ => false

/-- The frame `home`. -/
def isHome : Fr → Bool
  | .home => true
  | _ => false

/-- Every `scan x false false` of the stack lies directly below `home` (`h`: the frame above is `home`). -/
def okB : Bool → List Fr → Bool
  | _, [] => true
  | h, f :: rest => (!isSF f || h) && okB (isHome f) rest

/-- A stack that passes `okB` with the flag `false` (the frame above its top is not `home`)
also passes it with the flag `true` (it is): the flag only relaxes the condition on the top
frame. `step1_ok` uses this after pushing a frame, where the flag of the pushed stack becomes
`isHome` of that frame. -/
theorem okB_mono (l : List Fr) (h : okB false l = true) : okB true l = true := by
  cases l with
  | nil => rfl
  | cons f rest =>
    simp only [okB, Bool.and_eq_true] at h
    simp only [okB, Bool.or_true, Bool.true_and]
    exact h.2

/-- The stack invariant of a run: the stack passes `okB false`, or the trace is empty
(`trace = []`) and the stack passes the relaxed `okB true`, which leaves the top frame
unconstrained (a top `scan x false false` is then allowed without `home` above it).
`step1_ok` and `exec_ok` start from it. -/
def SOK (m : Mem) : Prop := okB false m.stk = true ∨ (m.trace = [] ∧ okB true m.stk = true)

/-- What one step of the algorithm may do (`step1`): `.act` takes an atomic step and leaves the
trace and the pending return port and leaves `okB false` on the stack; `.ctl` keeps the trace
and the pending return port and re-establishes `SOK`; `.fin` is the termination test: its
output is `output m'` of the result memory, which has `N - 1` map nodes and at most `Δ`
unexplored ports, and whose trace is empty and equal to the trace before the step (so the
trace was already empty when the test ran; `step1` does not empty it), with the pending return
port kept (Alg. 1 l. 9, p. 32; test p. 31). -/
def SR (N Δ : ℕ) (m : Mem) : Res → Prop
  | .act _ _ _ m' => m'.trace = m.trace ∧ m'.pending = m.pending ∧ okB false m'.stk = true
  | .ctl m' => m'.trace = m.trace ∧ m'.pending = m.pending ∧ SOK m'
  | .fin g m' => g = output m' ∧ m'.map.length + 1 = N ∧ count0 m'.map ≤ Δ ∧ m'.trace = [] ∧
      m'.trace = m.trace ∧ m'.pending = m.pending

/-- One frame keeps the step relation `SR`. It assumes that the stack below the frame passes
`okB` for it, and that a termination-test frame (`scan x false false`) is only processed with
an empty trace, i.e. after `Fr.home` has walked the trace back to the homebase (p. 31). -/
theorem step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr)
    (hrest : okB (isHome fr) m.stk = true) (hsf : isSF fr = true → m.trace = []) :
    SR N Δ m (step1 N Δ v m fr) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [isHome, isSF] at hrest hsf <;> simp only [step1] <;>
      (repeat' split) <;> simp_all [SR, SOK, push, okB, isSF, isHome, okB_mono]
  all_goals (simp only [isHome] at hrest; simp only [step1]; (repeat' split) <;>
    simp_all [SR, SOK, push, okB, isSF, isHome, addNode, addQuasi, okB_mono])


/-- The result relation of the loop `exec` (Alg. 1 l. 1-9): the trace and the pending return
port are kept through every step, `SOK` holds after each one, and a `.go p` step additionally
leaves `okB false` on the stack, so the walk can continue from the next node; `.fin` states the
termination conclusion as in `SR`: the output is `output m'`, the map has `N - 1` nodes and at
most `Δ` unexplored ports, and the trace is empty and equal to the trace before the run (it was
already empty, not emptied by the run). -/
def ER (N Δ : ℕ) (m : Mem) : Res → Prop
  | .act _ a _ m' => m'.trace = m.trace ∧ m'.pending = m.pending ∧ SOK m' ∧
      (∀ p, a = .go p → okB false m'.stk = true)
  | .ctl m' => m'.trace = m.trace ∧ m'.pending = m.pending ∧ SOK m'
  | .fin g m' => g = output m' ∧ m'.map.length + 1 = N ∧ count0 m'.map ≤ Δ ∧ m'.trace = [] ∧
      m'.trace = m.trace ∧ m'.pending = m.pending

/-- `ER` is transported back across a step that keeps the trace and the pending return port,
so the loop invariant can be stated at the memory before `step1` rather than after it. -/
theorem ER_trans {N Δ : ℕ} {m m' : Mem} (r : Res) (h : ER N Δ m' r) (ht : m'.trace = m.trace)
    (hp : m'.pending = m.pending) : ER N Δ m r := by
  rcases r with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1.trans ht, h2.trans hp, h3, h4⟩
  · obtain ⟨h1, h2, h3⟩ := h
    exact ⟨h1.trans ht, h2.trans hp, h3⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨h1, h2, h3, h4, h5.trans ht, h6.trans hp⟩

/-- The loop invariant: `exec` of any number of frames, from a memory satisfying `SOK`,
satisfies `ER`. Induction on the fuel `f`: `step1_ok` gives the one-frame relation and
`ER_trans` moves it back across the step. -/
theorem exec_ok (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), SOK m → ER N Δ m (exec N Δ v f m)
  | 0, m, h => by
    simp only [exec]
    exact ⟨rfl, rfl, h, fun p hp => by cases hp⟩
  | f + 1, m, h => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨rfl, rfl, h, fun p hp => by cases hp⟩
    · have hr : okB (isHome fr) rest = true := by
        rcases h with h | ⟨_, h⟩ <;> rw [hs] at h <;> simp only [okB, Bool.and_eq_true] at h <;>
          exact h.2
      have hsf : isSF fr = true → m.trace = [] := by
        intro hf
        rcases h with h | ⟨ht, _⟩
        · rw [hs] at h; simp [okB, hf] at h
        · exact ht
      have key := step1_ok N Δ v { m with stk := rest } fr hr hsf
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        obtain ⟨k1, k2, k3⟩ := key
        exact ⟨k1, k2, Or.inl k3, fun _ _ => k3⟩
      · dsimp only
        rw [h1] at key
        obtain ⟨k1, k2, k3⟩ := key
        exact ER_trans _ (exec_ok N Δ v f m' k3) k1 k2
      · dsimp only
        rw [h1] at key
        exact key

/-- The trace (most recent step first) is a walk from the homebase ending at the node. -/
def TrWalk (w : GraphInst) : List (ℕ × ℕ) → Fin w.n → Prop
  | [], y => y = w.h
  | s :: t, y => ∃ y' : Fin w.n, ∃ q : Fin w.D, q.val = s.1 ∧ q.val < w.G.degree y' ∧
      (w.G.rev y' q).val = s.2 ∧ w.G.nbr y' q = y ∧ TrWalk w t y'

/-- The agent stands at node `x` with entry port `e`, consistently with its memory: with no
pending return port the trace is a walk from the homebase to `x`; with a pending return port
`p` the stack passes `okB false`, the trace is a walk to the node `y` the agent came from, `x`
is the neighbour of `y` at `p`, and `e` is the port back to `y`. -/
def HereOK (w : GraphInst) (m : Mem) (x : Fin w.n) (e : Option (Fin w.D)) : Prop :=
  match m.pending with
  | none => TrWalk w m.trace x
  | some p => okB false m.stk = true ∧ ∃ y : Fin w.n, ∃ q : Fin w.D, q.val = p ∧
      q.val < w.G.degree y ∧ TrWalk w m.trace y ∧ x = w.G.nbr y q ∧ e = some (w.G.rev y q)

/-- The per-agent invariant, one clause per status: `.here` decodes to a memory satisfying
`SOK` and `HereOK`; `.transit q` decodes to a memory whose pending return port is `q`, whose
stack passes `okB false` and whose trace is a walk to `x`; `.done o` decodes to a memory that
passed the termination test (`N - 1` map nodes, at most `Δ` unexplored ports), with `o` its
output map and `x` the homebase; `.dead` is trivial. -/
def AOK (w : GraphInst) (st : Status w.D) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (o : Option (MapOutput w)) : Prop :=
  match st with
  | .here => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ SOK m ∧ HereOK w m x e
  | .transit q => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ m.pending = some q.val ∧
      okB false m.stk = true ∧ q.val < w.G.degree x ∧ TrWalk w m.trace x
  | .done _ => ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      o = some (toMapOutput w (output m)) ∧ m.map.length + 1 = w.n ∧ count0 m.map ≤ delta w ∧
      x = w.h
  | .dead => True

/-- Arrival keeps the invariant: without a pending return port the memory is unchanged;
otherwise the pending port is cleared and the trace gains the edge just traversed, unless that
step just undoes the previous one, which is then dropped (`rev_spec`). -/
theorem arrive_ok (w : GraphInst) (m : Mem) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hent : v.entry = e) (hsok : SOK m) (h : HereOK w m x e) :
    (arrive (forget v) m).pending = none ∧ TrWalk w (arrive (forget v) m).trace x ∧
      SOK (arrive (forget v) m) := by
  unfold HereOK at h
  cases hp : m.pending with
  | none =>
    simp only [hp] at h
    have ha : arrive (forget v) m = m := by simp [arrive, hp]
    rw [ha]
    exact ⟨hp, h, hsok⟩
  | some p =>
    simp only [hp] at h
    obtain ⟨hstk, y, q, hq, hqd, hw, hx, he⟩ := h
    have hfe : (forget v).entry = some (w.G.rev y q).val := by simp [forget, hent, he]
    simp only [arrive, hp, hfe]
    refine ⟨by trivial, ?_, Or.inl hstk⟩
    subst hx
    revert hw
    cases ht : m.trace with
    | nil =>
      intro hw
      exact ⟨y, q, hq, hqd, rfl, rfl, hw⟩
    | cons s t =>
      intro hw
      obtain ⟨y', q', hq', hqd', hrev, hnbr, hw'⟩ := hw
      by_cases hps : p = s.2
      · simp only [hps, ite_true]
        have hqq : q = w.G.rev y' q' := Fin.ext (by rw [hq, hps, ← hrev])
        subst hnbr
        rw [hqq, w.G.rev_spec y' q' hqd']
        exact hw'
      · simp only [hps, ite_false]
        exact ⟨y, q, hq, hqd, rfl, rfl, y', q', hq', hqd', hrev, hnbr, hw'⟩

/-- The automatic trigger of rule R4 (p. 35), `r4auto` in `TokensProtocolImplementation`, fires
when the trace is empty (the agent is at `H`), `dang1` is set, `sr1` is not, port 0 holds no
token and no frame of `inhibit` is on the stack. It keeps the trace and the pending return port
and preserves `SOK`: when it fires it only replaces the stack by `[r4go _, r4fin]`, which
passes `okB false` by computation; otherwise the memory is unchanged. -/
theorem r4auto_ok (u : NView) (m : Mem) (h : SOK m) :
    (r4auto u m).trace = m.trace ∧ (r4auto u m).pending = m.pending ∧ SOK (r4auto u m) := by
  unfold r4auto
  split
  · exact ⟨rfl, rfl, Or.inl rfl⟩
  · exact ⟨rfl, rfl, h⟩

/-- A rule whose guard rejects the view (`opOK v ... = false`) emits no output, so the agent
keeps its output map; `rule_ok` uses this in the branch where the guard does not fire. -/
theorem guard_fires_output {D : ℕ} (s : ℕ) (v : LocalView D) (r : GReply D)
    (h : opOK v r.operation = false) : (guard s v r).output = none := by
  unfold TokensProtocolImplementation.guard
  simp [h, holdReply]

/-- One protocol step keeps `AOK`, from the `.here` clause. When the guard passes, the view is
applied: arrival bookkeeping (`arrive_ok`), then `r4auto` (`r4auto_ok`), then `exec` with fuel
256 (`exec_ok`). By the result of `exec`: a `wait` step, a `go p` step with `p` not below the
degree, and a `.ctl` result give the `.here` clause back; a `go p` step with `p` below the
degree gives the `.transit` clause (pending return port `p`, `okB false` on the stack,
`p < degree x`, the trace a walk to `x`); a `.fin` result gives the `.done` clause (output
`output m'`, `N - 1` map nodes, at most `Δ` unexplored ports, and the agent at `H` because the
trace is empty). When the guard rejects the view, the state, action and output are those of
`holdReply` and the `.here` clause holds unchanged (`guard_fires_keeps_state`,
`guard_fires_output`). -/
theorem rule_ok (w : GraphInst) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (o : Option (MapOutput w)) (v : LocalView w.D) (hdeg : v.degree = w.G.degree x)
    (hent : v.entry = e) (h : AOK w .here s x e o) :
    AOK w (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state x e ((dobrevProtocol w).rule s v).output := by
  obtain ⟨m0, hdec, hsok, hhere⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    obtain ⟨ha1, ha2, ha3⟩ := arrive_ok w m0 x e v hent hsok hhere
    obtain ⟨hb1, hb2, hb3⟩ := r4auto_ok (forget v) _ ha3
    have hE := exec_ok w.n (delta w) (forget v) 256 _ hb3
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb1 hb2 hb3 hE
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE
      obtain ⟨htr, hpd, hsok', hgo⟩ := hE
      cases a with
      | wait =>
        simp only [decorate, afterAct, AOK]
        refine ⟨m', Encodable.encodek m', hsok', ?_⟩
        unfold HereOK
        rw [hpd, hb2, ha1]
        simp only
        rw [htr, hb1]; exact ha2
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AOK]
          refine ⟨_, Encodable.encodek _, rfl, hgo p rfl, ?_, ?_⟩
          · first | exact hpx | trivial
          · rw [htr, hb1]; exact ha2
        · simp only [hp, ite_false, decorate, afterAct, AOK]
          refine ⟨m', Encodable.encodek m', hsok', ?_⟩
          unfold HereOK
          rw [hpd, hb2, ha1]
          simp only
          rw [htr, hb1]; exact ha2
    · rw [hx] at hE
      obtain ⟨htr, hpd, hsok'⟩ := hE
      simp only [decorate, afterAct, AOK]
      refine ⟨m', Encodable.encodek m', hsok', ?_⟩
      unfold HereOK
      rw [hpd, hb2, ha1]
      simp only
      rw [htr, hb1]; exact ha2
    · rw [hx] at hE
      obtain ⟨hg', hl, hc, htr, htr2, _⟩ := hE
      simp only [decorate, afterAct, AOK, Option.map_some]
      refine ⟨m', Encodable.encodek m', by rw [hg'], hl, hc, ?_⟩
      have hw : TrWalk w m'.trace x := by rw [htr2, hb1]; exact ha2
      rw [htr] at hw
      exact hw
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact, guard_fires_output s v _ hg']
    simp only [afterAct, AOK]
    exact ⟨m0, hdec, hsok, hhere⟩

/-- The invariant: every agent satisfies `AOK`. -/
def Inv (w : GraphInst) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AOK w (c.agents.status j) (c.agents.state j) (c.agents.pos j) (c.agents.entry j) (c.output j)

/-- The fields `compute` changes: only the acting agent's state, status and output; the entry
ports and the positions are untouched, and the status is updated to `afterAct` of the reply's
action. -/
theorem compute_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.state = Function.update c.agents.state i a.state ∧
    (compute c i r a).agents.entry = c.agents.entry ∧
    (compute c i r a).agents.pos = c.agents.pos ∧
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) ∧
    (compute c i r a).output = Function.update c.output i a.output := by
  unfold compute
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `compute` keeps the invariant: every agent but the acting one keeps its record, and the
new status of the acting agent satisfies `AOK` by hypothesis. -/
theorem inv_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : Inv w c)
    (hi : AOK w (afterAct (net w.G) (c.agents.pos i) a.action) a.state (c.agents.pos i)
      (c.agents.entry i) a.output) : Inv w (compute c i r a) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := compute_fields c i r a
  intro j
  rw [h1, h2, h3, h4, h5]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- Every protocol step keeps the invariant `Inv`: a delay changes nothing; a node step
applies the rule (`rule_ok`, `inv_compute`); an arrival first delivers the agent (status
`.here` at the neighbour, the return port in `entry`, the `.transit` clause turned into
`HereOK`), and then takes a node step on the delivered configuration (`rule_ok`,
`inv_compute`); a death makes the agent `dead`. -/
theorem inv_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : Inv w c) : Inv w d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_ok w _ _ _ _ (localView c i) rfl rfl hi
  | arrival _ p tail transit _ safe r _ _ =>
    have hpos : (delivered c b i p).agents.pos =
        Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) := by
      simp [delivered, arriveStep, net, safe]
    have hent : (delivered c b i p).agents.entry =
        Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) := by
      simp [delivered, arriveStep, net, safe]
    have hst : (delivered c b i p).agents.status = Function.update c.agents.status i .here := by
      simp [delivered, arriveStep, net, safe]
    have hsta : (delivered c b i p).agents.state = c.agents.state := by
      simp [delivered, arriveStep, net, safe]
    have hout : (delivered c b i p).output = c.output := rfl
    have hd : Inv w (delivered c b i p) := by
      intro j
      rw [hpos, hent, hst, hsta, hout]
      by_cases hj : j = i
      · subst hj
        have hi := hc j
        rw [transit] at hi
        obtain ⟨m, hdec, hpd, hstk, hlt, hw⟩ := hi
        simp only [Function.update_self, AOK]
        refine ⟨m, hdec, Or.inl hstk, ?_⟩
        unfold HereOK
        rw [hpd]
        exact ⟨hstk, c.agents.pos j, p, rfl, hlt, hw, rfl, rfl⟩
      · simp only [Function.update_of_ne hj]
        exact hc j
    apply inv_compute _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact rule_ok w _ _ _ _ (localView (delivered c b i p) i) rfl rfl hi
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
      have e2 : (destroy c b i p).output = c.output := rfl
      rw [e1, e2]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- The invariant holds in every reachable configuration: induction on `Reachable` from the
initial configuration (the empty memory `mem0` at the homebase), with `inv_step`. -/
theorem inv_reachable (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : Inv w c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AOK, dobrevProtocol, ofGeneric]
    refine ⟨mem0, Encodable.encodek mem0, Or.inl rfl, ?_⟩
    unfold HereOK
    rfl
  | next _ hs ih => exact inv_step w b hs ih

/-- **Algorithm 1, line 9 (p. 32) and the termination test (p. 31).** A terminated agent's
state is the code of a memory `m` that passed the test (`N − 1` map nodes, at most `Δ`
unexplored ports), its output is `output m`, and it stands at the homebase. -/
theorem dobrev_done_shape (w : GraphInst) (b : Fin w.n) {k : ℕ} {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) :
    ∀ i out, c.agents.status i = .done out →
      ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧
        c.output i = some (toMapOutput w (output m)) ∧
        m.map.length + 1 = w.n ∧ count0 m.map ≤ delta w ∧ c.agents.pos i = w.h := by
  intro i out hst
  have hi := inv_reachable w b h i
  rw [hst] at hi
  exact hi

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDoneShape
