module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.Shared.ArrivePend

@[expose] public section

/-!
# Dobrev token protocol: the trace leads back to H over real links (hub #3140 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: the agent returns to the homebase along the links it used (Alg. 1, p. 32;
Lemma 9's proof, p. 40: "home/trace" moves follow links proven safe). Protocol
`TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired by #3112), native semantics
of TokenPlaces.lean, any team size. The memory field `trace` (head = last step, records
`(port left by, port entered by)`) is extended only by `arrive`.

| source | Lean name | status |
|---|---|---|
| p. 40 (home/trace moves are safe): the trace of a live agent is a real walk back to H avoiding Bh | `TraceBack`, `dobrev_trace_sound` | PROVED |
| the frames never change `trace` or `pending` (only `arrive` and the `go` branch of `coreRule` do) | `SR`, `step1_tp`, `exec_tp`, `r4auto_tp`, `arrive_pending` | PROVED |
| invariant: a live agent is not at Bh; a transit port is valid; the trace (completed by a pending arrival, head cancellation via `rev_spec`) reads back to H avoiding Bh | `HereOK`, `AgentOK`, `arrive_ok`, `rule_ok`, `Inv`, `inv_step`, `inv_reachable` | PROVED |

Proof: induction on `Reachable`. A computational step changes the memory only through `arrive`
(which completes a pending move: `(p, e)` is pushed, or the head is cancelled when `p` is the
entry port of the last step, i.e. the agent went straight back) and through the `go` branch of
`coreRule` (which sets `pending`); a step held by the guard keeps the state
(`guard_fires_keeps_state`), and then `arrive` on the next view completes the pending move.
Arrivals are only at nodes other than Bh (`Step.arrival.safe`), so every node of the trace avoids
Bh. Other agents' steps leave the agent's position, status, entry and state unchanged.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Reading the trace from node `z` (head first): each record `(o, e)` says the agent came to the
current node from a node `y ≠ Bh` through the valid port `o` of `y`, entering by `e = rev y o`;
the walk ends at the homebase. -/
def TraceBack (w : GraphInst) (b : Fin w.n) : Fin w.n → List (ℕ × ℕ) → Prop
  | z, [] => z = w.h
  | z, s :: t => ∃ y : Fin w.n, ∃ o : Fin w.D, o.val = s.1 ∧ o.val < w.G.degree y ∧
      w.G.nbr y o = z ∧ (w.G.rev y o).val = s.2 ∧ y ≠ b ∧ TraceBack w b y t

/-! ## The frames keep `trace` and `pending` -/

/-- The result of a frame (or of `exec`) has the same `trace` and `pending` as `m`. -/
def SR (m : Mem) : Res → Prop
  | .act _ _ _ m' => m'.trace = m.trace ∧ m'.pending = m.pending
  | .ctl m' => m'.trace = m.trace ∧ m'.pending = m.pending
  | .fin _ m' => m'.trace = m.trace ∧ m'.pending = m.pending

/-- One step of a single frame (or the special frames in `step1`) preserves the `trace` and `pending` fields of the memory: `SR m (step1 N Δ v m fr)` holds for every frame. -/
theorem step1_tp (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) : SR m (step1 N Δ v m fr) := by
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [SR, push]
  all_goals (simp only [step1]; (repeat' split) <;> simp_all [SR, push, addNode, addQuasi])

/-- Transitivity of `SR`: if a result preserves `trace` and `pending` from a memory with those fields, then it preserves them from any memory having the same `trace` and `pending`. -/
theorem SR_trans {m m' : Mem} (r : Res) (h : SR m' r) (ht : m'.trace = m.trace)
    (hp : m'.pending = m.pending) : SR m r := by
  rcases r with ⟨o, a, wf, m''⟩ | m'' | ⟨g, m''⟩
  · exact ⟨h.1.trans ht, h.2.trans hp⟩
  · exact ⟨h.1.trans ht, h.2.trans hp⟩
  · exact ⟨h.1.trans ht, h.2.trans hp⟩

/-- Executing `exec` on a frame with any fuel `f` leaves `trace` and `pending` unchanged; proved by induction on `f` using `step1_tp` and `SR_trans`. -/
theorem exec_tp (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), SR m (exec N Δ v f m)
  | 0, m => by
    simp only [exec]
    exact ⟨rfl, rfl⟩
  | f + 1, m => by
    simp only [exec]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨rfl, rfl⟩
    · have key := step1_tp N Δ v { m with stk := rest } fr
      dsimp only
      rcases h1 : step1 N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        exact key
      · dsimp only
        rw [h1] at key
        exact SR_trans _ (exec_tp N Δ v f m') key.1 key.2
      · dsimp only
        rw [h1] at key
        exact key

/-- The R4 automatic step leaves the `trace` and `pending` fields of the memory unchanged. -/
theorem r4auto_tp (u : NView) (m : Mem) :
    (r4auto u m).trace = m.trace ∧ (r4auto u m).pending = m.pending := by
  unfold r4auto
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- An arrival always clears the pending move: after `arrive u m`, the pending field is `none`. -/
theorem arrive_pending (u : NView) (m : Mem) : (arrive u m).pending = none := by
  exact Shared.ArrivePend.arrive_pending u m

/-! ## The invariant -/

/-- An agent at node `x` with entry `e`: with no pending move its trace reads back from `x`;
with a pending move `p` it came from a node `y ≠ Bh` over the valid port `p`, entering by `e`,
and its trace reads back from `y`. -/
def HereOK (w : GraphInst) (b : Fin w.n) (m : Mem) (x : Fin w.n) (e : Option (Fin w.D)) : Prop :=
  match m.pending with
  | none => TraceBack w b x m.trace
  | some p => ∃ y : Fin w.n, ∃ q : Fin w.D, q.val = p ∧ q.val < w.G.degree y ∧ y ≠ b ∧
      TraceBack w b y m.trace ∧ x = w.G.nbr y q ∧ e = some (w.G.rev y q)

/-- The per-agent invariant, by status. -/
def AgentOK (w : GraphInst) (b : Fin w.n) (st : Status w.D) (s : ℕ) (x : Fin w.n)
    (e : Option (Fin w.D)) : Prop :=
  match st with
  | .here => x ≠ b ∧ ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧ HereOK w b m x e
  | .transit q => x ≠ b ∧ q.val < w.G.degree x ∧ ∃ m : Mem, Encodable.decode (α := Mem) s = some m ∧
      m.pending = some q.val ∧ TraceBack w b x m.trace
  | .done _ => True
  | .dead => True

/-- Completing the pending move by `arrive (forget v) m` yields a trace reading back to `x`. The hypotheses are `hent : v.entry = e`, matching the view entry with the entry `e` in `h : HereOK w b m x e`. With no pending move, `arrive` leaves `m` unchanged and `h` is already the conclusion. With pending move `p`, `h` supplies the predecessor `y ≠ b` and port `q` with `q.val = p`, `x = w.G.nbr y q` and `e = some (w.G.rev y q).val`; `arrive` pushes `(p, e)` onto the trace, or cancels the head when `p` is the entry port of the last recorded step, using `w.G.rev_spec`. -/
theorem arrive_ok (w : GraphInst) (b : Fin w.n) (m : Mem) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hent : v.entry = e) (h : HereOK w b m x e) :
    TraceBack w b x (arrive (forget v) m).trace := by
  unfold HereOK at h
  cases hp : m.pending with
  | none =>
    simp only [hp] at h
    have ha : arrive (forget v) m = m := by simp [arrive, hp]
    rw [ha]
    exact h
  | some p =>
    simp only [hp] at h
    obtain ⟨y, q, hq, hqd, hyb, hw, hx, he⟩ := h
    have hfe : (forget v).entry = some (w.G.rev y q).val := by simp [forget, hent, he]
    simp only [arrive, hp, hfe]
    subst hx
    revert hw
    cases ht : m.trace with
    | nil =>
      intro hw
      exact ⟨y, q, hq, hqd, rfl, rfl, hyb, hw⟩
    | cons s t =>
      intro hw
      obtain ⟨y', q', hq', hqd', hnbr, hrev, hyb', hw'⟩ := hw
      by_cases hps : p = s.2
      · simp only [hps, ite_true]
        have hqq : q = w.G.rev y' q' := Fin.ext (by rw [hq, hps, ← hrev])
        subst hnbr
        rw [hqq, w.G.rev_spec y' q' hqd']
        exact hw'
      · simp only [hps, ite_false]
        exact ⟨y, q, hq, hqd, rfl, rfl, hyb, y', q', hq', hqd', hnbr, hrev, hyb', hw'⟩

/-- One rule application preserves `AgentOK` for an agent currently `.here` at `x` with entry `e`. The hypotheses are `hdeg : v.degree = w.G.degree x`, `hent : v.entry = e`, and `h : AgentOK w b .here s x e`. The conclusion is `AgentOK` for the status after `((dobrevProtocol w).rule s v).action` at `x` with entry `e`, the new state `((dobrevProtocol w).rule s v).state`, and the same `x` and `e`. If the guard passes, the rule first applies `arrive`, then `r4auto` and `exec` with fuel `256`, all preserving `trace` and `pending` except for the `arrive` completion handled by `arrive_ok`; the resulting `go` or `wait` action stays `.here` or becomes `.transit`. If the guard fires, `guard_fires_keeps_state` gives the old state and action, so `h` is reused. -/
theorem rule_ok (w : GraphInst) (b : Fin w.n) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x)
    (hent : v.entry = e) (h : AgentOK w b .here s x e) :
    AgentOK w b (afterAct (net w.G) x ((dobrevProtocol w).rule s v).action)
      ((dobrevProtocol w).rule s v).state x e := by
  obtain ⟨hxb, m0, hdec, hhere⟩ := h
  simp only [dobrevProtocol, ofGeneric, genRule]
  by_cases hg : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have ha2 := arrive_ok w b m0 x e v hent hhere
    have ha1 := arrive_pending (forget v) m0
    obtain ⟨hb1, hb2⟩ := r4auto_tp (forget v) (arrive (forget v) m0)
    have hE := exec_tp w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRule
    rw [hdec]
    simp only
    generalize r4auto (forget v) (arrive (forget v) m0) = m1 at hb1 hb2 hE
    rcases hx : exec w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
    · rw [hx] at hE
      obtain ⟨htr, hpd⟩ := hE
      cases a with
      | wait =>
        simp only [decorate, afterAct, AgentOK]
        refine ⟨hxb, m', Encodable.encodek m', ?_⟩
        unfold HereOK
        rw [hpd, hb2, ha1]
        simp only
        rw [htr, hb1]; exact ha2
      | go p =>
        by_cases hp : p < (forget v).degree
        · have hpD : p < w.D := lt_of_lt_of_le (hfd ▸ hp) (w.G.degree_le x)
          have hpx : p < w.G.degree x := hfd ▸ hp
          simp only [hp, ite_true, decorate, hpD, dite_true, afterAct, net, hpx, AgentOK]
          refine ⟨hxb, ?_, _, Encodable.encodek _, rfl, ?_⟩
          · first | exact hpx | trivial
          show TraceBack w b x m'.trace
          rw [htr, hb1]; exact ha2
        · simp only [hp, ite_false, decorate, afterAct, AgentOK]
          refine ⟨hxb, m', Encodable.encodek m', ?_⟩
          unfold HereOK
          rw [hpd, hb2, ha1]
          simp only
          rw [htr, hb1]; exact ha2
    · rw [hx] at hE
      obtain ⟨htr, hpd⟩ := hE
      simp only [decorate, afterAct, AgentOK]
      refine ⟨hxb, m', Encodable.encodek m', ?_⟩
      unfold HereOK
      rw [hpd, hb2, ha1]
      simp only
      rw [htr, hb1]; exact ha2
    · simp only [decorate, afterAct, AgentOK]
  · have hg' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AgentOK]
    exact ⟨hxb, m0, hdec, hhere⟩

/-- The invariant: every agent satisfies `AgentOK`. -/
def Inv (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k) : Prop :=
  ∀ j, AgentOK w b (c.agents.status j) (c.agents.state j) (c.agents.pos j) (c.agents.entry j)

/-- The four field equations for the configuration `compute c i r a`. The state function is updated at `i` to `a.state`; the entry and position functions are unchanged; and the status function is updated at `i` to `afterAct (net w.G) (c.agents.pos i) a.action`. The resource argument `r` and the reply `a` enter only through `a.state` and `a.action` in these equations. -/
theorem compute_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.state = Function.update c.agents.state i a.state ∧
    (compute c i r a).agents.entry = c.agents.entry ∧
    (compute c i r a).agents.pos = c.agents.pos ∧
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Preserving `Inv` under `compute c i r a`. The hypothesis `hc : Inv w b c` covers every agent in `c`, and `hi` gives `AgentOK` for agent `i` at its new status `afterAct (net w.G) (c.agents.pos i) a.action`, with new state `a.state`, at its unchanged position `c.agents.pos i` and entry `c.agents.entry i`. By `compute_fields`, agents `j ≠ i` keep their status, state, position and entry, so `hc j` applies; agent `i` is covered by `hi`. -/
theorem inv_compute {w : GraphInst} {b : Fin w.n} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (hc : Inv w b c)
    (hi : AgentOK w b (afterAct (net w.G) (c.agents.pos i) a.action) a.state (c.agents.pos i)
      (c.agents.entry i)) : Inv w b (compute c i r a) := by
  obtain ⟨h1, h2, h3, h4⟩ := compute_fields c i r a
  intro j
  rw [h1, h2, h3, h4]
  by_cases hj : j = i
  · subst hj
    simpa using hi
  · simp only [Function.update_of_ne hj]
    exact hc j

/-- One `Step b (dobrevProtocol w) c d i death` preserves the invariant `Inv w b`. The hypotheses are the step `hs` and `hc : Inv w b c`; the conclusion is `Inv w b d`. A delay leaves the configuration unchanged. A node step or an arrival step goes through `inv_compute` and `rule_ok`; an arrival first establishes `Inv` for the delivered configuration, using the transit form of `hc i` and the arrival safety fact that the destination is not `b`. A death makes agent `i` `.dead`, for which `AgentOK` is trivial, and leaves every other agent unchanged. -/
theorem inv_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocol w) c d i death) (hc : Inv w b c) :
    Inv w b d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact rule_ok w b _ _ _ (localView c i) rfl rfl hi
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
    have hd : Inv w b (delivered c b i p) := by
      intro j
      rw [hpos, hent, hst, hsta]
      by_cases hj : j = i
      · subst hj
        have hi := hc j
        rw [transit] at hi
        obtain ⟨hxb, hlt, m, hdec, hpd, hw⟩ := hi
        simp only [Function.update_self, AgentOK]
        refine ⟨safe, m, hdec, ?_⟩
        unfold HereOK
        rw [hpd]
        exact ⟨c.agents.pos j, p, rfl, hlt, hxb, hw, rfl, rfl⟩
      · simp only [Function.update_of_ne hj]
        exact hc j
    apply inv_compute _ i r _ hd
    have hi := hd i
    rw [hst, Function.update_self] at hi
    exact rule_ok w b _ _ _ (localView (delivered c b i p) i) rfl rfl hi
  | death _ p tail transit _ black =>
    intro j
    by_cases hj : j = i
    · subst hj
      have : (destroy c b j p).agents.status j = .dead := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [this]
      simp only [AgentOK]
    · have e1 : (destroy c b i p).agents = { c.agents with
          status := Function.update c.agents.status i .dead } := by
        simp [destroy, delivered, arriveStep, net, black]
      rw [e1]
      simp only [Function.update_of_ne hj]
      exact hc j

/-- Every configuration reachable by `dobrevProtocol w` from the initial configuration satisfies `Inv w b`. The hypotheses are `hb : b ≠ w.h` and `h : Reachable b (dobrevProtocol w) c`. The proof is induction on `h`: initially each agent is at the homebase `w.h`, which differs from `b` by `hb`, with memory `mem0` and empty trace, and each subsequent step preserves `Inv` by `inv_step`. -/
theorem inv_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) : Inv w b c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AgentOK, dobrevProtocol, ofGeneric]
    refine ⟨fun h => hb h.symm, mem0, Encodable.encodek mem0, ?_⟩
    unfold HereOK
    rfl
  | next _ hs ih => exact inv_step w b hs ih

/-- **The trace is sound** on every reachable configuration: an agent at a node reads its trace,
completed by its pending arrival (`arrive` on its current view), back to H; an agent in transit
over port `q` has `q` pending and its trace leads from its node back to H. -/
theorem dobrev_trace_sound (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) :
    (c.agents.status i = .here →
      TraceBack w b (c.agents.pos i) (arrive (forget (localView c i)) m).trace) ∧
    (∀ q, c.agents.status i = .transit q →
      m.pending = some q.val ∧ TraceBack w b (c.agents.pos i) m.trace) := by
  have hi := inv_reachable w b hb hc i
  refine ⟨fun hst => ?_, fun q hst => ?_⟩
  · rw [hst] at hi
    obtain ⟨_, m', hdec, hhere⟩ := hi
    rw [hm, Option.some.injEq] at hdec
    subst hdec
    exact arrive_ok w b m (c.agents.pos i) (c.agents.entry i) (localView c i) rfl hhere
  · rw [hst] at hi
    obtain ⟨_, _, m', hdec, hpd, hw⟩ := hi
    rw [hm, Option.some.injEq] at hdec
    subst hdec
    exact ⟨hpd, hw⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
