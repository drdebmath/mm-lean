module

public import MobilityMatters.Survey.BlackHoleSearch.Shared.Helpers15
public import MobilityMatters.Survey.BlackHoleSearch.Shared.Sus4wComputeWaitfor

@[expose] public section

/-!
# Dobrev token protocol, stuck configurations: every token on a port lies on a link leading to the black hole (hub #3132 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), §4, Lemma 15 (p. 43). Static (quiescent) reading of hub #3132: a configuration is *stuck* if it
is `Reachable`, no agent is `Enabled` or in transit, and some agent `j` is neither dead nor done.
The main theorem `dobrev_quiescent_done` (TokensProtocolDeadlock.lean) says no configuration is
stuck; this file proves every token on a port lies on a link leading to the black hole for stuck configurations, the static form of the paper's
"eventually" (a quiescent configuration is the end of every `Scheduler` execution reaching it).

| source | Lean name | status |
|---|---|---|
| p. 43 Lemma 15, Cor. 2: every port not leading to Bh is eventually free | `dobrev_stuck_ports_free` | PROVED (on every `Reachable` configuration of the repaired protocol; uses neither `live` nor `waiting`) |
| p. 32 R1 cautious step: a token is put on a link only by `cs0`, which leaves through it with `cs1` on top | `l15_exec_ok`, `l15_exec_tail`, `l15_rule_general` | PROVED |
| p. 32 R1: `cs1` returns through the entry port, `cs2` takes the token (or the guard holds with an empty waiting set) | `l15_rule_cs1`, `l15_rule_cs2` | PROVED |
| p. 43 proof of Lemma 15: every token on a port not leading to Bh belongs to the agent inside the cautious step that put it there (on the link, on the way back, or back and enabled) | `L15Owns`, `L15PortInv`, `l15_portInv_reachable` | PROVED (reachable invariant over decoded memories; also: live agents are never at Bh, Bh holds no token, cautious frames occur only on top of the stack) |

The static reading: in a quiescent configuration the owner would be in transit or `Enabled`
(its waiting set is empty), so no such token exists.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- A frame is a cautious-step frame `cs1` or `cs2` (the second and third move of R1, p. 32); every other frame is not. -/
def L15IsCS : Fr → Bool
  | .cs1 _ _ => true
  | .cs2 _ _ => true
  | _ => false

/-- No frame of the stack is a cautious-step frame (`cs1` or `cs2`). -/
def L15NoCS (s : List Fr) : Prop := ∀ f ∈ s, L15IsCS f = false

/-- Shape of a result of one frame step from a stack without cautious frames. The operation never takes a token from a port. Either the new stack has no cautious frame and no token is put on a port, or the operation puts a token on port `l`, the action is `go l`, and the new stack is `cs1 l ini` on top of a stack without cautious frames. -/
def L15StepOK : Res → Prop
  | .act o a _ m' => (∀ q, o ≠ some (false, some q)) ∧
      ((L15NoCS m'.stk ∧ ∀ q, o ≠ some (true, some q)) ∨
        ∃ l ini rest, o = some (true, some l) ∧ a = .go l ∧ m'.stk = .cs1 l ini :: rest ∧ L15NoCS rest)
  | .ctl m' => L15NoCS m'.stk
  | .fin _ m' => L15NoCS m'.stk

/-- A single step of a non-cautious frame `fr` from a memory whose stack has no cautious frame gives a result satisfying `L15StepOK`. -/
theorem l15_step1_ok (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (hf : L15IsCS fr = false)
    (hm : L15NoCS m.stk) : L15StepOK (step1 N Δ v m fr) := by
  cases fr <;> simp only [L15IsCS] at hf <;> simp only [step1] <;>
    (repeat' split) <;> simp_all [L15StepOK, push, L15NoCS, addNode, addQuasi, L15IsCS]

/-- The stack has no cautious frame below its top (`L15NoCS` of the tail). -/
def L15TailOK (s : List Fr) : Prop := L15NoCS s.tail

/-- Weaker form of `L15StepOK` for stacks that may have a cautious frame on top: the new stack has no cautious frame below its top, and a put on port `l` comes with action `go l` and the new stack `cs1 l ini :: rest`. -/
def L15StepOK2 : Res → Prop
  | .act o a _ m' => L15TailOK m'.stk ∧
      ∀ l, o = some (true, some l) → a = .go l ∧ ∃ ini rest, m'.stk = .cs1 l ini :: rest
  | .ctl m' => L15TailOK m'.stk
  | .fin _ m' => L15TailOK m'.stk

/-- A stack without cautious frames has no cautious frame below its top. -/
theorem l15_noCS_tail {s : List Fr} (h : L15NoCS s) : L15TailOK s := by
  cases s with
  | nil => intro f hf; simp at hf
  | cons x t => intro f hf; exact h f (List.mem_cons_of_mem _ hf)

/-- `L15StepOK` of a result implies `L15StepOK2` of the same result. -/
theorem l15_stepOK2_of {r : Res} (h : L15StepOK r) : L15StepOK2 r := by
  rcases r with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · obtain ⟨_, h2 | ⟨l, ini, rest, ho, ha, hs, hr⟩⟩ := h
    · exact ⟨l15_noCS_tail h2.1, fun l hl => absurd hl (h2.2 l)⟩
    · refine ⟨by rw [hs]; exact hr, fun l' hl' => ?_⟩
      rw [ho] at hl'; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl'
      subst hl'; exact ⟨ha, ini, rest, hs⟩
  · exact l15_noCS_tail h
  · exact l15_noCS_tail h

/-- Running `exec` with any fuel from a memory whose stack has no cautious frame gives a result satisfying `L15StepOK`. Induction on the fuel, using `l15_step1_ok` for each frame. -/
theorem l15_exec_ok (N Δ : ℕ) (v : NView) : ∀ f m, L15NoCS m.stk → L15StepOK (exec N Δ v f m)
  | 0, m, hm => by simp [exec, L15StepOK, hm]
  | f + 1, m, hm => by
    unfold exec
    split
    · rename_i hstk; simp [L15StepOK, hstk, L15NoCS]
    · rename_i fr rest hstk
      have hfr : L15IsCS fr = false := hm fr (by simp [hstk])
      have hr : L15NoCS rest := fun g hg => hm g (by simp [hstk, hg])
      have h1 := l15_step1_ok N Δ v { m with stk := rest } fr hfr hr
      generalize step1 N Δ v { m with stk := rest } fr = r at h1 ⊢
      cases r with
      | ctl m' => exact l15_exec_ok N Δ v f m' h1
      | act o a wf m' => exact h1
      | fin g m' => exact h1

/-- Running `exec` with any fuel from a memory whose stack has no cautious frame below its top gives a result satisfying `L15StepOK2`. A `cs1` or `cs2` on top is handled directly, any other frame by `l15_step1_ok`. -/
theorem l15_exec_tail (N Δ : ℕ) (v : NView) : ∀ f m, L15TailOK m.stk → L15StepOK2 (exec N Δ v f m)
  | 0, m, hm => by simp [exec, L15StepOK2, hm]
  | f + 1, m, hm => by
    unfold exec
    split
    · rename_i hstk; simp [L15StepOK2, hstk, L15TailOK, L15NoCS]
    · rename_i fr rest hstk
      have hr : L15NoCS rest := by simpa [L15TailOK, hstk] using hm
      cases hfr : L15IsCS fr
      · have h1 := l15_step1_ok N Δ v { m with stk := rest } fr hfr hr
        generalize step1 N Δ v { m with stk := rest } fr = r at h1 ⊢
        cases r with
        | ctl m' => exact l15_stepOK2_of (l15_exec_ok N Δ v f m' h1)
        | act o a wf m' => exact l15_stepOK2_of h1
        | fin g m' => exact l15_stepOK2_of h1
      · cases fr <;> (try simp only [L15IsCS, Bool.false_eq_true] at hfr)
        · simp [step1, L15StepOK2, push, L15TailOK, hr]
        · simp only [step1]
          split_ifs <;> simp_all [L15StepOK2, push, L15TailOK, L15NoCS, L15IsCS]

/-- The automatic rule `r4auto` keeps the property that no cautious frame lies below the top of the stack. -/
theorem l15_r4auto_tail (v : NView) (m : Mem) (h : L15TailOK m.stk) : L15TailOK (r4auto v m).stk := by
  unfold r4auto; split
  · simp [L15TailOK, L15NoCS, L15IsCS]
  · exact h

/-- If the stack inhibits automatic moves (`inhibit` holds, as when a cautious frame is on top), `r4auto` leaves the memory unchanged. -/
theorem l15_r4auto_inhibit (v : NView) (m : Mem) (h : inhibit m.stk = true) : r4auto v m = m := by
  simp [r4auto, h]

/-- If the converted operation `convOp D o` is a put or take on port `q : Fin D`, then the original operation `o` was the same put or take on the number `q.val`. -/
theorem l15_convOp_some {D : ℕ} {o : Option (Bool × Option ℕ)} {bb : Bool} {q : Fin D}
    (h : convOp D o = some (bb, some q)) : o = some (bb, some q.val) := by
  rcases o with _ | ⟨b', _ | l⟩
  · simp [convOp] at h
  · simp [convOp, convPlace] at h
  · simp only [convOp, convPlace] at h
    split_ifs at h with hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    cases h2; rfl

/-- The general shape of a rule step from a memory whose stack has no cautious frame below
its top: the new state is the old one or a code of such a memory, and a put on a port is the
first half of a cautious step (R1): the agent leaves through that port with `cs1` on top. -/
theorem l15_rule_general (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) (ht : L15TailOK m0.stk) :
    ((genRule w.n (delta w) w.D s v).state = s ∨
      ∃ m' : Mem, (genRule w.n (delta w) w.D s v).state = Encodable.encode m' ∧ L15TailOK m'.stk) ∧
    ∀ q : Fin w.D, (genRule w.n (delta w) w.D s v).operation = some (true, some q) →
      (genRule w.n (delta w) w.D s v).action = .go q ∧ ∃ (m' : Mem) (ini : Bool) (rest : List Fr),
        (genRule w.n (delta w) w.D s v).state = Encodable.encode m' ∧
        m'.stk = .cs1 q.val ini :: rest := by
  have hx := l15_exec_tail w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0))
    (l15_r4auto_tail _ _ (by rw [arrive_stk]; exact ht))
  unfold genRule TokensProtocolImplementation.guard coreRule
  simp only [hd]
  generalize exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) = res at hx ⊢
  rcases res with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · obtain ⟨htl, hput⟩ := hx
    cases a with
    | wait =>
      split_ifs with hok
      · refine ⟨Or.inr ⟨m', rfl, htl⟩, fun q hq => ?_⟩
        simp only [decorate] at hq
        exact absurd (hput _ (l15_convOp_some hq)).1 (by simp)
      · simp [holdReply]
    | go p =>
      by_cases hp : p < (forget v).degree
      · simp only [hp, ↓reduceIte]
        split_ifs with hok
        · refine ⟨Or.inr ⟨_, rfl, htl⟩, fun q hq => ?_⟩
          simp only [decorate] at hq ⊢
          obtain ⟨hgo, ini, rest, hs⟩ := hput _ (l15_convOp_some hq)
          cases hgo
          exact ⟨by simp [q.isLt], _, ini, rest, rfl, hs⟩
        · simp [holdReply]
      · simp only [hp, ↓reduceIte]
        split_ifs with hok
        · refine ⟨Or.inr ⟨m', rfl, htl⟩, fun q hq => ?_⟩
          simp only [decorate] at hq hok
          obtain ⟨hgo, -⟩ := hput _ (l15_convOp_some hq)
          cases hgo
          rw [hq] at hok
          simp only [opOK, placeOK, Bool.and_eq_true, decide_eq_true_eq] at hok
          exact absurd hok.1.1 hp
        · simp [holdReply]
  · split_ifs
    · exact ⟨Or.inr ⟨m', rfl, hx⟩, fun q hq => by simp [decorate, convOp] at hq⟩
    · simp [holdReply]
  · split_ifs
    · exact ⟨Or.inr ⟨m', rfl, hx⟩, fun q hq => by simp [decorate, convOp] at hq⟩
    · simp [holdReply]

/-- R1, second move: an agent with `cs1` on top goes back through its entry port. -/
theorem l15_rule_cs1 (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) {l : ℕ} {ini : Bool} {rest : List Fr}
    (hs : m0.stk = .cs1 l ini :: rest) (e : Fin w.D) (he : v.entry = some e)
    (hel : e.val < v.degree) :
    (genRule w.n (delta w) w.D s v).operation = none ∧
    (genRule w.n (delta w) w.D s v).action = .go e ∧
    ∃ m' : Mem, (genRule w.n (delta w) w.D s v).state = Encodable.encode m' ∧
      m'.stk = .cs2 l ini :: rest := by
  have hinh : inhibit (arrive (forget v) m0).stk = true := by
    rw [arrive_stk, hs]; simp [inhibit]
  have hent : entryN (forget v) = e.val := by simp [entryN, forget, he]
  have hex : exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
      .act none (.go e.val) []
        (push { arrive (forget v) m0 with stk := rest } [.cs2 l ini]) := by
    rw [l15_r4auto_inhibit _ _ hinh]
    simp only [exec, arrive_stk, hs, step1, hent]
  have hcore : coreRule w.n (delta w) s (forget v) =
      ⟨none, Encodable.encode { push { arrive (forget v) m0 with stk := rest } [.cs2 l ini] with
        pending := some e.val }, .go e.val, [], none⟩ := by
    unfold coreRule
    simp only [hd, hex]
    have : e.val < (forget v).degree := hel
    simp [this]
  unfold genRule TokensProtocolImplementation.guard
  rw [hcore]
  simp only [decorate, convOp, opOK, ↓reduceIte, e.isLt, dite_true]
  exact ⟨trivial, trivial, _, rfl, by simp [push]⟩

/-- R1, third move: an agent with `cs2` on top takes the token from its port (or, if the
guard fires, keeps its state and waits with an empty waiting set). -/
theorem l15_rule_cs2 (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m0 : Mem)
    (hd : Encodable.decode (α := Mem) s = some m0) {l : ℕ} {ini : Bool} {rest : List Fr}
    (hs : m0.stk = .cs2 l ini :: rest) (hl : l < w.D) :
    (genRule w.n (delta w) w.D s v).operation = some (false, some ⟨l, hl⟩) ∨
    ((genRule w.n (delta w) w.D s v).operation = none ∧
      (genRule w.n (delta w) w.D s v).state = s ∧
      (genRule w.n (delta w) w.D s v).action = .wait ∧
      (genRule w.n (delta w) w.D s v).waitFor = ∅) := by
  have hinh : inhibit (arrive (forget v) m0).stk = true := by
    rw [arrive_stk, hs]; simp [inhibit]
  have hex : ∃ m'', exec w.n (delta w) (forget v) 256 (r4auto (forget v) (arrive (forget v) m0)) =
      .act (some (false, some l)) .wait [] m'' := by
    rw [l15_r4auto_inhibit _ _ hinh]
    simp only [exec, arrive_stk, hs, step1]
    exact ⟨_, rfl⟩
  obtain ⟨m'', hex⟩ := hex
  have hcore : coreRule w.n (delta w) s (forget v) =
      ⟨some (false, some l), Encodable.encode m'', .wait, [], none⟩ := by
    unfold coreRule
    simp only [hd, hex]
  unfold genRule TokensProtocolImplementation.guard
  rw [hcore]
  split_ifs
  · left; simp [decorate, convOp, convPlace, hl]
  · right; simp [holdReply, decorate, convOp, convPlace, hl]

/-! ## Configuration bookkeeping -/


/-- Computing agent `i` does not change any agent's position. -/
theorem l15_compute_pos' {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.pos = c.agents.pos := by
  unfold compute; split <;> (try split) <;> rfl

/-- Computing agent `i` changes only its status: it becomes `afterAct` of the chosen action at its node. -/
theorem l15_compute_status' {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute; split <;> (try split) <;> rfl

/-- Computing agent `i` changes only its waiting set: it becomes the waiting set of the reply. -/
theorem l15_compute_waitFor' {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (r : Resources w k) (a : Reply w) :
    (compute c i r a).waitFor = Function.update c.waitFor i a.waitFor :=
  compute_waitFor c i r a

/-- Arrival at a safe node (the neighbour through port `p` is not the black hole `b`): agent `i` moves to that neighbour, gets the entry port `rev`, and becomes `here`. Other agents, all states, waiting sets and resources are unchanged. -/
theorem l15_delivered_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n) (i : Fin k) (p : Fin w.D)
    (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).agents.pos = Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) ∧
    (delivered c b i p).agents.entry =
      Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) ∧
    (delivered c b i p).agents.status = Function.update c.agents.status i .here ∧
    (delivered c b i p).agents.state = c.agents.state ∧
    (delivered c b i p).waitFor = c.waitFor ∧
    (delivered c b i p).resources = c.resources := by
  simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
    MobilityMatters.Papers.BlackHoleModel.net, safe]

/-- Arrival at the black hole `b` (the neighbour through port `p` is `b`): agent `i` becomes `dead`. Positions, states, waiting sets and the token places are unchanged. -/
theorem l15_destroy_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n) (i : Fin k) (p : Fin w.D)
    (black : w.G.nbr (c.agents.pos i) p = b) :
    (destroy c b i p).agents.pos = c.agents.pos ∧
    (destroy c b i p).agents.status = Function.update c.agents.status i .dead ∧
    (destroy c b i p).agents.state = c.agents.state ∧
    (destroy c b i p).waitFor = c.waitFor ∧
    (destroy c b i p).resources.places = c.resources.places := by
  simp [destroy, delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
    MobilityMatters.Papers.BlackHoleModel.net, black]

/-- If an action leaves an agent in transit on port `p`, the action was `go p` and `p` is a valid port of the node. -/
theorem l15_afterAct_transit {w : GraphInst} (x : Fin w.n) (a : Action w.D) (p : Fin w.D)
    (h : afterAct (net w.G) x a = .transit p) : a = .go p ∧ p.val < w.G.degree x := by
  cases a with
  | wait => simp [afterAct] at h
  | stop out => simp [afterAct] at h
  | go q =>
    simp only [afterAct, net] at h
    by_cases hq : q.val < w.G.degree x
    · simp only [hq, ↓reduceIte, Status.transit.injEq] at h
      subst h; exact ⟨rfl, hq⟩
    · simp [hq] at h

/-- If a chosen operation of agent `i` at node `x` produces a place `z` with a token that had none before, then `z` is at `x` and the operation is a put on `z.2`. -/
theorem l15_chosen_new {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n}
    {op : Option (Bool × Place w.D)} (h : Chosen r0 r i x op) (z : Fin w.n × Place w.D)
    (hz : 0 < r.places z) (h0 : r0.places z = 0) : z.1 = x ∧ op = some (true, z.2) := by
  rcases op with _ | ⟨_ | _, p⟩
  · have : r = r0 := h
    subst this; omega
  · obtain ⟨_, _, _, rfl⟩ := h
    by_cases hz' : z = (x, p)
    · subst hz'; simp [replace] at hz; omega
    · simp [replace, Function.update_of_ne hz'] at hz; omega
  · obtain ⟨_, _, rfl⟩ := h
    by_cases hz' : z = (x, p)
    · subst hz'; simp
    · simp [replace, Function.update_of_ne hz'] at hz; omega

/-- A chosen take on place `p` of node `x` lowers the token count there by one. -/
theorem l15_chosen_take {w : GraphInst} {k : ℕ} {r0 r : Resources w k} {i : Fin k} {x : Fin w.n} {p : Place w.D}
    (h : Chosen r0 r i x (some (false, p))) : r.places (x, p) = r0.places (x, p) - 1 := by
  obtain ⟨_, _, _, rfl⟩ := h
  simp [replace]

/-- Agent `i` owns the token on port `q` of node `x`: it is inside the cautious step that
put it there (R1, p. 32): with `cs1` on top it is on that link; with `cs2` on top it is on
the way back to `x`, or back at `x` waiting with an empty waiting set. -/
def L15Owns {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k) (x : Fin w.n) (q : Fin w.D) : Prop :=
  ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ ∃ ini rest,
    (m.stk = .cs1 q.val ini :: rest ∧ c.agents.status i = .transit q ∧ c.agents.pos i = x ∧
      q.val < w.G.degree x) ∨
    (m.stk = .cs2 q.val ini :: rest ∧
      ((∃ e, c.agents.status i = .transit e ∧ w.G.nbr (c.agents.pos i) e = x) ∨
        (c.agents.status i = .here ∧ c.agents.pos i = x ∧ c.waitFor i = ∅)))

/-- Ownership is determined by the agent's state, status, position and waiting set: if configuration `d` agrees with `c` on these for agent `i`, then `L15Owns c i x q` gives `L15Owns d i x q`. -/
theorem l15_owns_transfer {w : GraphInst} {k : ℕ} {c d : Configuration w k} {i : Fin k} {x : Fin w.n} {q : Fin w.D}
    (ho : L15Owns c i x q) (h1 : d.agents.state i = c.agents.state i)
    (h2 : d.agents.status i = c.agents.status i) (h3 : d.agents.pos i = c.agents.pos i)
    (h4 : d.waitFor i = c.waitFor i) : L15Owns d i x q := by
  obtain ⟨m, hm, ini, rest, h⟩ := ho
  exact ⟨m, by rw [h1]; exact hm, ini, rest, by rw [h2, h3, h4]; exact h⟩

/-- The reachable invariant behind Lemma 15. -/
def L15PortInv {w : GraphInst} {k : ℕ} (b : Fin w.n) (c : Configuration w k) : Prop :=
  (∀ i, c.agents.status i ≠ .dead → c.agents.pos i ≠ b) ∧
  (∀ p, c.resources.places (b, p) = 0) ∧
  (∀ i, ∃ m : Mem, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧ L15TailOK m.stk) ∧
  (∀ i p, c.agents.status i = .transit p → p.val < w.G.degree (c.agents.pos i)) ∧
  (∀ x q, 0 < c.resources.places (x, some q) → w.G.nbr x q ≠ b → ∃ i, L15Owns c i x q)

/-- A state number decodes to at most one memory. -/
theorem l15_decode_unique {s : ℕ} {m m' : Mem} (h : Encodable.decode (α := Mem) s = some m)
    (h' : Encodable.decode (α := Mem) s = some m') : m = m' :=
  Option.some.inj (h.symm.trans h')

/-- The first four parts of the invariant after one computation of agent `a` at its node. -/
theorem l15_compute_basic {w : GraphInst} {k : ℕ} (b : Fin w.n) (c0 : Configuration w k) (a : Fin k) (r : Resources w k)
    (h0 : ∀ i, c0.agents.status i ≠ .dead → c0.agents.pos i ≠ b)
    (h1 : ∀ p, c0.resources.places (b, p) = 0)
    (h2 : ∀ i, ∃ m : Mem, Encodable.decode (α := Mem) (c0.agents.state i) = some m ∧ L15TailOK m.stk)
    (h5 : ∀ i p, c0.agents.status i = .transit p → p.val < w.G.degree (c0.agents.pos i))
    (hhere : c0.agents.status a = .here)
    (hch : Chosen c0.resources r a (c0.agents.pos a)
      ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a)).operation) :
    let d := compute c0 a r ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a))
    (∀ i, d.agents.status i ≠ .dead → d.agents.pos i ≠ b) ∧
    (∀ p, d.resources.places (b, p) = 0) ∧
    (∀ i, ∃ m : Mem, Encodable.decode (α := Mem) (d.agents.state i) = some m ∧ L15TailOK m.stk) ∧
    (∀ i p, d.agents.status i = .transit p → p.val < w.G.degree (d.agents.pos i)) := by
  intro d
  have hpa : c0.agents.pos a ≠ b := h0 a (by rw [hhere]; simp)
  refine ⟨fun i hi => ?_, fun p => ?_, fun i => ?_, fun i p hp => ?_⟩
  · show (compute _ _ _ _).agents.pos i ≠ b
    rw [l15_compute_pos']
    by_cases hia : i = a
    · subst hia; exact hpa
    · apply h0 i
      have := hi
      simp only [d, l15_compute_status', Function.update_of_ne hia] at this
      exact this
  · show (compute _ _ _ _).resources.places (b, p) = 0
    rw [compute_resources]
    by_contra hne
    have := l15_chosen_new hch (b, p) (Nat.pos_of_ne_zero hne) (h1 p)
    exact hpa this.1.symm
  · show ∃ m : Mem, Encodable.decode (α := Mem) ((compute _ _ _ _).agents.state i) = some m ∧ _
    rw [compute_state]
    by_cases hia : i = a
    · subst hia
      rw [Function.update_self]
      obtain ⟨m0, hm0, ht⟩ := h2 i
      rcases (l15_rule_general w _ (localView c0 i) m0 hm0 ht).1 with hs | ⟨m', hs, ht'⟩
      · exact ⟨m0, by rw [show ((dobrevProtocol w).rule _ _).state = _ from hs]; exact hm0, ht⟩
      · exact ⟨m', by rw [show ((dobrevProtocol w).rule _ _).state = _ from hs]; exact Encodable.encodek m', ht'⟩
    · rw [Function.update_of_ne hia]; exact h2 i
  · have hp' := hp
    simp only [d, l15_compute_status'] at hp'
    show p.val < w.G.degree ((compute _ _ _ _).agents.pos i)
    rw [l15_compute_pos']
    by_cases hia : i = a
    · subst hia
      rw [Function.update_self] at hp'
      exact (l15_afterAct_transit _ _ _ hp').2
    · rw [Function.update_of_ne hia] at hp'
      exact h5 i p hp'

/-- The ownership part of the invariant after one computation of agent `a` at its node, when
every token on a safe port is owned by another agent or is the token of `a`'s pending `cs2`. -/
theorem l15_compute_owns {w : GraphInst} {k : ℕ} (b : Fin w.n) (c0 : Configuration w k) (a : Fin k) (r : Resources w k)
    (h2 : ∀ i, ∃ m : Mem, Encodable.decode (α := Mem) (c0.agents.state i) = some m ∧ L15TailOK m.stk)
    (_hhere : c0.agents.status a = .here) (hstack : ∀ z, c0.resources.places z ≤ 1)
    (hch : Chosen c0.resources r a (c0.agents.pos a)
      ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a)).operation)
    (hold : ∀ x q, 0 < c0.resources.places (x, some q) → w.G.nbr x q ≠ b →
      (∃ i, i ≠ a ∧ L15Owns c0 i x q) ∨
      (x = c0.agents.pos a ∧ ∃ (m : Mem) (ini : Bool) (rest : List Fr),
        Encodable.decode (α := Mem) (c0.agents.state a) = some m ∧ m.stk = .cs2 q.val ini :: rest)) :
    let d := compute c0 a r ((dobrevProtocol w).rule (c0.agents.state a) (localView c0 a))
    ∀ x q, 0 < d.resources.places (x, some q) → w.G.nbr x q ≠ b → ∃ i, L15Owns d i x q := by
  intro d x q hpos hnb
  have hres : d.resources = r := compute_resources _ _ _ _
  rw [hres] at hpos
  set R := (dobrevProtocol w).rule (c0.agents.state a) (localView c0 a) with hR
  have hdst : d.agents.state = Function.update c0.agents.state a R.state := compute_state _ _ _ _
  have hdsu : d.agents.status = Function.update c0.agents.status a
      (afterAct (net w.G) (c0.agents.pos a) R.action) := l15_compute_status' _ _ _ _
  have hdpo : d.agents.pos = c0.agents.pos := l15_compute_pos' _ _ _ _
  have hdwf : d.waitFor = Function.update c0.waitFor a R.waitFor := l15_compute_waitFor' _ _ _ _
  by_cases h0 : c0.resources.places (x, some q) = 0
  · -- a new token: the put of a cautious step
    obtain ⟨hx, hop⟩ := l15_chosen_new hch (x, some q) hpos h0
    simp only at hx hop
    obtain ⟨m0, hm0, ht⟩ := h2 a
    obtain ⟨hact, m', ini, rest, hst, hstk⟩ :=
      (l15_rule_general w _ (localView c0 a) m0 hm0 ht).2 q hop
    rw [hop] at hch
    have hvalid : q.val < w.G.degree (c0.agents.pos a) := hch.1 q rfl
    refine ⟨a, m', ?_, ini, rest, Or.inl ⟨hstk, ?_, ?_, ?_⟩⟩
    · rw [hdst, Function.update_self]
      rw [show R.state = _ from hst]; exact Encodable.encodek m'
    · rw [hdsu, Function.update_self, show R.action = _ from hact]
      simp [afterAct, net, hvalid]
    · rw [hdpo, hx]
    · rw [hx]; exact hvalid
  · rcases hold x q (Nat.pos_of_ne_zero h0) hnb with ⟨i, hia, ho⟩ | ⟨hx, m, ini, rest, hm, hstk⟩
    · refine ⟨i, l15_owns_transfer ho ?_ ?_ ?_ ?_⟩
      · rw [hdst, Function.update_of_ne hia]
      · rw [hdsu, Function.update_of_ne hia]
      · rw [hdpo]
      · rw [hdwf, Function.update_of_ne hia]
    · rcases l15_rule_cs2 w _ (localView c0 a) m hm hstk q.isLt with htake | ⟨hnone, hsame, hwait, hwf⟩
      · have htake' : R.operation = some (false, some q) := htake
        rw [htake'] at hch
        have := l15_chosen_take hch
        rw [← hx] at this
        have := hstack (x, some q)
        omega
      · refine ⟨a, m, ?_, ini, rest, Or.inr ⟨hstk, Or.inr ⟨?_, ?_, ?_⟩⟩⟩
        · rw [hdst, Function.update_self, show R.state = _ from hsame]; exact hm
        · rw [hdsu, Function.update_self, show R.action = _ from hwait]; rfl
        · rw [hdpo, hx]
        · rw [hdwf, Function.update_self]; exact hwf

/-- **The invariant holds on every reachable configuration.** -/
theorem l15_portInv_reachable (w : GraphInst) {k : ℕ} (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w k} (h : Reachable b (dobrevProtocol w) c) : L15PortInv b c := by
  induction h with
  | initial =>
    refine ⟨fun i _ => ?_, fun p => ?_, fun i => ?_, fun i p hp => ?_, fun x q hq _ => ?_⟩
    · exact fun he => hb he.symm
    · rfl
    · exact ⟨mem0, Encodable.encodek mem0, by simp [L15TailOK, L15NoCS, mem0]⟩
    · simp [initial] at hp
    · simp [initial] at hq
  | @next c d a death hc hs ih =>
    obtain ⟨h0, h1, h2, h5, h4⟩ := ih
    have hstack := dobrev_no_stacking w b hc
    cases hs with
    | delay => exact ⟨h0, h1, h2, h5, h4⟩
    | node _ r en hch ht =>
      have hhere : c.agents.status a = .here := en.1
      obtain ⟨g0, g1, g2, g5⟩ := l15_compute_basic b c a r h0 h1 h2 h5 hhere hch
      refine ⟨g0, g1, g2, g5, l15_compute_owns b c a r h2 hhere hstack hch ?_⟩
      intro x q hq hnb
      obtain ⟨i, ho⟩ := h4 x q hq hnb
      by_cases hia : i = a
      · subst hia
        right
        obtain ⟨m, hm, ini, rest, h⟩ := ho
        rcases h with ⟨_, ht', _, _⟩ | ⟨hstk, ⟨e, ht', _⟩ | ⟨_, hpx, _⟩⟩
        · rw [hhere] at ht'; cases ht'
        · rw [hhere] at ht'; cases ht'
        · exact ⟨hpx.symm, m, ini, rest, hm, hstk⟩
      · exact Or.inl ⟨i, hia, ho⟩
    | arrival _ p tail transit fifo safe r hch ht =>
      obtain ⟨dpos, dent, dsta, dstt, dwf, dres⟩ := l15_delivered_fields c b a p safe
      have k0 : ∀ i, (delivered c b a p).agents.status i ≠ .dead →
          (delivered c b a p).agents.pos i ≠ b := by
        intro i hi
        rw [dpos]
        by_cases hia : i = a
        · subst hia; rw [Function.update_self]; exact safe
        · rw [Function.update_of_ne hia]; apply h0 i
          rw [dsta, Function.update_of_ne hia] at hi; exact hi
      have k1 : ∀ q, (delivered c b a p).resources.places (b, q) = 0 := by rw [dres]; exact h1
      have k2 : ∀ i, ∃ m : Mem, Encodable.decode (α := Mem) ((delivered c b a p).agents.state i)
          = some m ∧ L15TailOK m.stk := by rw [dstt]; exact h2
      have k5 : ∀ i q, (delivered c b a p).agents.status i = .transit q →
          q.val < w.G.degree ((delivered c b a p).agents.pos i) := by
        intro i q hq
        by_cases hia : i = a
        · subst hia; rw [dsta, Function.update_self] at hq; cases hq
        · rw [dsta, Function.update_of_ne hia] at hq
          rw [dpos, Function.update_of_ne hia]; exact h5 i q hq
      have khere : (delivered c b a p).agents.status a = .here := by
        rw [dsta, Function.update_self]
      have kstack : ∀ z, (delivered c b a p).resources.places z ≤ 1 := by rw [dres]; exact hstack
      have hpa : (delivered c b a p).agents.pos a = w.G.nbr (c.agents.pos a) p := by
        rw [dpos, Function.update_self]
      have hch' : Chosen (delivered c b a p).resources r a ((delivered c b a p).agents.pos a)
          ((dobrevProtocol w).rule ((delivered c b a p).agents.state a)
            (localView (delivered c b a p) a)).operation := by
        rw [dres, hpa]; exact hch
      obtain ⟨g0, g1, g2, g5⟩ := l15_compute_basic b _ a r k0 k1 k2 k5 khere hch'
      refine ⟨g0, g1, g2, g5, ?_⟩
      obtain ⟨m0, hm0, ht0⟩ := h2 a
      have hm0' : Encodable.decode (α := Mem) ((delivered c b a p).agents.state a) = some m0 := by
        rw [dstt]; exact hm0
      have tr : ∀ i x q, i ≠ a → L15Owns c i x q → L15Owns (delivered c b a p) i x q :=
        fun i x q hia ho => l15_owns_transfer ho (by rw [dstt])
          (by rw [dsta, Function.update_of_ne hia]) (by rw [dpos, Function.update_of_ne hia])
          (by rw [dwf])
      by_cases hcs1 : ∃ l ini rest, m0.stk = .cs1 l ini :: rest
      · obtain ⟨l, ini, rest, hstk⟩ := hcs1
        have hpv : p.val < w.G.degree (c.agents.pos a) := h5 a p transit
        have hent : (localView (delivered c b a p) a).entry = some (w.G.rev (c.agents.pos a) p) := by
          show (delivered c b a p).agents.entry a = _
          rw [dent, Function.update_self]
        have hel : (w.G.rev (c.agents.pos a) p).val < (localView (delivered c b a p) a).degree := by
          show _ < w.G.degree ((delivered c b a p).agents.pos a)
          rw [hpa]; exact w.G.rev_valid _ _ hpv
        obtain ⟨hnone, hgo, m', hst, hstk'⟩ :=
          l15_rule_cs1 w _ (localView (delivered c b a p) a) m0 hm0' hstk _ hent hel
        have hr : r = (delivered c b a p).resources := by
          have h' := hch'
          rw [show ((dobrevProtocol w).rule ((delivered c b a p).agents.state a)
            (localView (delivered c b a p) a)).operation = none from hnone] at h'
          exact h'
        intro x q hq hnb
        rw [compute_resources, hr, dres] at hq
        obtain ⟨i, ho⟩ := h4 x q hq hnb
        by_cases hia : i = a
        · subst hia
          obtain ⟨m, hm, ini2, rest2, h⟩ := ho
          have hmm : m = m0 := l15_decode_unique hm hm0
          subst hmm
          rcases h with ⟨hstk2, htr, hpx, hqv⟩ | ⟨hstk2, _⟩
          · rw [transit] at htr
            injection htr with hpq
            subst hpq
            rw [hstk] at hstk2
            simp only [Fr.cs1.injEq, List.cons.injEq] at hstk2
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hstk2
            refine ⟨i, m', ?_, ini, rest, Or.inr ⟨hstk', Or.inl ⟨w.G.rev (c.agents.pos i) p, ?_, ?_⟩⟩⟩
            · rw [compute_state, Function.update_self,
                show ((dobrevProtocol w).rule _ _).state = _ from hst]
              exact Encodable.encodek m'
            · rw [l15_compute_status', Function.update_self,
                show ((dobrevProtocol w).rule _ _).action = _ from hgo]
              have hel' : (w.G.rev (c.agents.pos i) p).val <
                  w.G.degree ((delivered c b i p).agents.pos i) := hel
              simp [afterAct, net, hel']
            · rw [l15_compute_pos', hpa, ← hpx]; exact w.G.rev_spec _ _ hpv
          · rw [hstk] at hstk2; simp at hstk2
        · refine ⟨i, l15_owns_transfer (tr i x q hia ho) ?_ ?_ ?_ ?_⟩
          · rw [compute_state, Function.update_of_ne hia]
          · rw [l15_compute_status', Function.update_of_ne hia]
          · rw [l15_compute_pos']
          · rw [l15_compute_waitFor', Function.update_of_ne hia]
      · apply l15_compute_owns b _ a r k2 khere kstack hch'
        intro x q hq hnb
        rw [dres] at hq
        obtain ⟨i, ho⟩ := h4 x q hq hnb
        by_cases hia : i = a
        · subst hia
          right
          obtain ⟨m, hm, ini, rest, h⟩ := ho
          have hmm : m = m0 := l15_decode_unique hm hm0
          subst hmm
          rcases h with ⟨hstk2, _⟩ | ⟨hstk2, ⟨e, htr, hnx⟩ | ⟨hh, _⟩⟩
          · exact absurd ⟨_, _, _, hstk2⟩ hcs1
          · rw [transit] at htr
            injection htr with hpe
            subst hpe
            exact ⟨by rw [hpa, hnx], m, ini, rest, hm0', hstk2⟩
          · rw [transit] at hh; cases hh
        · exact Or.inl ⟨i, hia, tr i x q hia ho⟩
    | death _ p tail transit fifo black =>
      obtain ⟨dpos, dsta, dstt, dwf, dpl⟩ := l15_destroy_fields c b a p black
      refine ⟨fun i hi => ?_, fun q => ?_, fun i => ?_, fun i q hq => ?_, fun x q hq hnb => ?_⟩
      · rw [dpos]
        by_cases hia : i = a
        · subst hia; rw [dsta, Function.update_self] at hi; exact absurd rfl hi
        · rw [dsta, Function.update_of_ne hia] at hi; exact h0 i hi
      · rw [dpl]; exact h1 q
      · rw [dstt]; exact h2 i
      · rw [dpos]
        by_cases hia : i = a
        · subst hia; rw [dsta, Function.update_self] at hq; cases hq
        · rw [dsta, Function.update_of_ne hia] at hq; exact h5 i q hq
      · rw [dpl] at hq
        obtain ⟨i, ho⟩ := h4 x q hq hnb
        by_cases hia : i = a
        · subst hia
          obtain ⟨m, hm, ini, rest, h⟩ := ho
          rcases h with ⟨_, htr, hpx, _⟩ | ⟨_, ⟨e, htr, hnx⟩ | ⟨hh, _⟩⟩
          · rw [transit] at htr
            injection htr with hpq
            subst hpq
            exact absurd (by rw [← hpx]; exact black) hnb
          · rw [transit] at htr
            injection htr with hpe
            subst hpe
            have hxb : x = b := by rw [← hnx]; exact black
            subst hxb
            rw [h1] at hq; exact absurd hq (lt_irrefl 0)
          · rw [transit] at hh; cases hh
        · exact ⟨i, l15_owns_transfer ho (by rw [dstt]) (by rw [dsta, Function.update_of_ne hia])
            (by rw [dpos]) (by rw [dwf])⟩


/-- (Lemma 15, p. 43; Corollary 2.) In a stuck configuration every token on a port lies on a link
leading to the black hole. -/
theorem dobrev_stuck_ports_free (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    (quiet : ∀ i, ¬ Enabled c i ∧ ∀ p, c.agents.status i ≠ .transit p)
    {j : Fin (delta w + 1)} (live : c.agents.status j ≠ .dead)
    (waiting : ∀ out, c.agents.status j ≠ .done out) :
    ∀ (x : Fin w.n) (q : Fin w.D), 0 < c.resources.places (x, some q) → w.G.nbr x q = b := by
  have _hlive := live
  have _hwait := waiting
  intro x q hq
  by_contra hnb
  obtain ⟨_, _, _, _, h4⟩ := l15_portInv_reachable w b hb h
  obtain ⟨i, m, _, ini, rest, hown⟩ := h4 x q hq hnb
  rcases hown with ⟨_, htr, _, _⟩ | ⟨_, ⟨e, htr, _⟩ | ⟨hh, _, hwf⟩⟩
  · exact (quiet i).2 q htr
  · exact (quiet i).2 e htr
  · exact (quiet i).1 ⟨hh, Or.inr (Or.inl hwf)⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
