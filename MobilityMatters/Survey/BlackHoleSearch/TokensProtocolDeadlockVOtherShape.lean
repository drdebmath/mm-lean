module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlockStoreOtherWait

@[expose] public section

/-!
# Dobrev token protocol: an agent stopped in Verify line 12 stands in `Sr2` and knows `Sr1` (hub #3223 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013), Alg. 4 Verify lines 11-12 (p. 36): line 12 is executed only when both storerooms are
known safe (`vLoop` pushes `home, route [1], vOther` only if `sr1 ∧ sr2`), after walking home and
through port `#2` (port `1`) of H. Piece of `dobrev_stuck_store_owner`
(TokensProtocolDeadlockStoreOwner.lean, hub #3223). Uses the trace soundness of `home` and that a
move is requested only through a valid port.

Proof (hub #3283). `sr1` comes from `owv_reachable` (TokensProtocolDeadlockStoreOtherWait.lean:
`sr1` holds while `vOther` is on the stack). For the position, a new reachable invariant `vosSI` of
decoded memories: either `vOther` is not on the stack, or the stack is `vOther :: r`,
`route [] :: vOther :: r`, `route [1] :: vOther :: r` or `home :: route [1] :: vOther :: r` with
`vOther ∉ r`, and then the trace is `[(1, e)]` (top `vOther`, no pending move), `[]` with pending
move `1` or `[(1, e)]` (top `route []`), `[]` (top `route [1]`). Every frame keeps it (`vos_step1`:
the four frames above `vOther` by hand, every other frame never pushes `vOther` except `vLoop`,
`vos_nov`), hence `exec`; `arrive` turns the pending move `1` from the empty trace into `[(1, e)]`
(the entry is known: `TokensProtocolTraceSound.inv_reachable`, or the arrival itself); the `go 1`
of `route [1]` is below the degree, as every node has degree at least 2
(`TokensPortsInv.degree_two_le`, 2-connectivity), so `coreRule` records it as pending. Finally `dobrev_trace_sound` reads the trace `[(1, e)]` back: the agent came
from H through a valid port `q1` with `q1.val = 1`.

| source | Lean name | status |
|---|---|---|
| p. 36 Alg. 4 l. 11-12: an agent at a node with top frame `vOther` has `sr1` and stands in `Sr2 = nbr H 1`, port `1` valid at H | `dobrev_vOther_shape` | PROVED |
| p. 36 Alg. 4 l. 11-12: stack/trace shape around `vOther` (`home`, `route [1]`, `route []`, `vOther`) on reachable decoded memories | `vosSI`, `vosEI`, `vosRG`, `vos_nov`, `vos_step1`, `vos_exec`, `vos_arrive`, `vos_r4auto`, `vos_core`, `vos_rule`, `vos_entry`, `vos_reachable` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- Stack/trace shape around `vOther` of a stored (decoded) memory (Alg. 4 l. 11-12, p. 36).
Either `vOther` is not on the stack `m.stk`, or `m.stk` is one of the four stacks that `vLoop`'s
push `home, route [1], vOther` (only when `sr1 ∧ sr2`) passes through, over a rest `r` without
`vOther`:
* `vOther :: r`: no pending move and trace `[(1, e)]` (the agent left H by port `1`, i.e. `#2`);
* `route [] :: vOther :: r`: either the move by port `1` is still pending with trace `[]`
  (the agent left H, its arrival not yet recorded), or it is recorded as trace `[(1, e)]`;
* `route [1] :: vOther :: r`: no pending move and trace `[]` (the agent is back at H);
* `home :: route [1] :: vOther :: r`: no constraint on trace or pending (walking home).
Read by `dobrev_vOther_shape`, where only the first case is possible. -/
def vosSI (m : Mem) : Prop :=
  Fr.vOther ∉ m.stk ∨ ∃ r : List Fr, Fr.vOther ∉ r ∧
    ((m.stk = Fr.vOther :: r ∧ m.pending = none ∧ ∃ e, m.trace = [(1, e)]) ∨
     (m.stk = Fr.route [] :: Fr.vOther :: r ∧
        ((m.pending = some 1 ∧ m.trace = []) ∨ (m.pending = none ∧ ∃ e, m.trace = [(1, e)]))) ∨
     (m.stk = Fr.route [1] :: Fr.vOther :: r ∧ m.pending = none ∧ m.trace = []) ∨
     m.stk = Fr.home :: Fr.route [1] :: Fr.vOther :: r)

/-- The shape of a memory inside the interpreter: `vosSI` with no pending move (as after
`arrive`, which always clears `pending`). The precondition of `vos_step1` and `vos_exec`. -/
def vosEI (m : Mem) : Prop := vosSI m ∧ m.pending = none

/-- The shape of the memory a frame result leaves, read as `coreRule` stores it: for a move
`go p` the memory with `pending := some p` satisfies `vosSI` (the move is recorded as pending);
for a wait, a control result or a termination the memory satisfies `vosEI`. -/
def vosRG : Res → Prop
  | .act _ (.go p) _ m => vosSI { m with pending := some p }
  | .act _ .wait _ m => vosEI m
  | .ctl m => vosEI m
  | .fin _ m => vosEI m

/-- No frame other than `vLoop` puts `vOther` on a stack without it: if `vOther` is neither the
frame `fr` nor in the stack `m.stk` below it, and `fr ≠ vLoop`, then the memory of the result of
`step1 N Δ v m fr` (`owvMem`) has no `vOther` on its stack. Proof by cases on `fr` and its
branches. Used in `vos_step1` for every frame when `vOther` is absent. -/
theorem vos_nov (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (h : Fr.vOther ∉ fr :: m.stk)
    (hl : fr ≠ Fr.vLoop) : Fr.vOther ∉ (owvMem (step1 N Δ v m fr)).stk := by
  simp only [List.mem_cons, not_or] at h
  obtain ⟨h1, h2⟩ := h
  cases fr
  case scan x here prog =>
    cases here <;> cases prog <;> simp only [step1] <;> (repeat' split) <;>
      simp_all [owvMem, push]
  all_goals (simp only [step1]; (repeat' split) <;> simp_all [owvMem, push, addNode, addQuasi])

/-- A frame result with no `vOther` on its stack has the shape `vosRG`, provided the frame ran
from a memory `m` without a pending move (`hp`) and kept `trace` and `pending`
(`TokensProtocolTraceSound.SR m r`, from `step1_tp`): the first disjunct of `vosSI` applies, the
pending move of a `go p` result included, and every other result keeps `pending = none`. Closes
the case of `vos_step1` where `vOther` is not on the stack and the frame is not `vLoop`. -/
theorem vos_of_nov (r : Res) (m : Mem) (hp : m.pending = none)
    (htp : TokensProtocolTraceSound.SR m r) (hn : Fr.vOther ∉ (owvMem r).stk) : vosRG r := by
  rcases r with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
  · obtain ⟨-, h2⟩ := htp
    cases a with
    | wait => exact ⟨Or.inl hn, h2.trans hp⟩
    | go p => exact Or.inl hn
  · obtain ⟨-, h2⟩ := htp
    exact ⟨Or.inl hn, h2.trans hp⟩
  · obtain ⟨-, h2⟩ := htp
    exact ⟨Or.inl hn, h2.trans hp⟩

/-- One frame keeps the shape: if the stack of `m` is `fr :: rest` and `vosEI m`, then the result
of running `fr` on `m` with stack `rest` satisfies `vosRG`. With `vOther` on the stack the four
cases of `vosSI` are checked by hand: `vOther` waits on the centre token (kept) or pops itself
(rest without `vOther`); `route []` pops itself (the pending case is excluded by `vosEI`);
`route [1]` moves by port `1` with the trace `[]`, leaving `route [] :: vOther :: r` with pending
`1`; `home` either stops (trace `[]`, leaving `route [1]` on top) or moves back along the trace.
Without `vOther`: `vLoop` either pushes `home, route [1], vOther, home, vH13` (last case of
`vosSI`, with `r = home :: vH13 :: rest`) or `home, vH13`; any other frame uses `vos_nov` and
`vos_of_nov`. -/
theorem vos_step1 (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) (rest : List Fr)
    (hm : m.stk = fr :: rest) (h : vosEI m) : vosRG (step1 N Δ v { m with stk := rest } fr) := by
  obtain ⟨hS, hp⟩ := h
  by_cases hv : Fr.vOther ∈ m.stk
  · rcases hS with hn | ⟨r, hr, ⟨hst, -, e, htr⟩ | ⟨hst, hpt⟩ | ⟨hst, -, htr⟩ | hst⟩
    · exact absurd hv hn
    · rw [hm, List.cons.injEq] at hst
      obtain ⟨rfl, hrr⟩ := hst
      subst hrr
      simp only [step1]
      split_ifs
      · exact ⟨Or.inr ⟨rest, hr, Or.inl ⟨rfl, hp, e, htr⟩⟩, hp⟩
      · exact ⟨Or.inl hr, hp⟩
    · rw [hm, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      rcases hpt with ⟨h1, -⟩ | ⟨-, e, htr⟩
      · rw [hp] at h1
        exact absurd h1 (by simp)
      · exact ⟨Or.inr ⟨r, hr, Or.inl ⟨rfl, hp, e, htr⟩⟩, hp⟩
    · rw [hm, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      exact Or.inr ⟨r, hr, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, htr⟩⟩)⟩
    · rw [hm, List.cons.injEq] at hst
      obtain ⟨rfl, rfl⟩ := hst
      rcases ht : m.trace with _ | ⟨s, t⟩
      · simp only [step1]
        exact ⟨Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inl ⟨rfl, hp, rfl⟩))⟩, hp⟩
      · simp only [step1]
        exact Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr rfl))⟩
  · rw [hm] at hv
    by_cases hl : fr = Fr.vLoop
    · subst hl
      have hr : Fr.vOther ∉ rest := fun h => hv (List.mem_cons_of_mem _ h)
      simp only [step1]
      split_ifs
      · exact ⟨Or.inr ⟨Fr.home :: Fr.vH13 :: rest, by simp [hr], Or.inr (Or.inr (Or.inr rfl))⟩, hp⟩
      · exact ⟨Or.inl (by simp [push, hr]), hp⟩
    · exact vos_of_nov _ { m with stk := rest } hp (TokensProtocolTraceSound.step1_tp N Δ v _ fr)
        (vos_nov N Δ v _ fr hv hl)

/-- The frame interpreter keeps the shape: for every fuel `f`, `vosEI m` gives `vosRG` of
`exec N Δ v f m`. Induction on the fuel with `vos_step1`; a control result continues the run,
an out-of-fuel or empty-stack wait returns `m` itself. -/
theorem vos_exec (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), vosEI m → vosRG (exec N Δ v f m)
  | 0, m, h => h
  | f + 1, m, h => by
    simp only [exec]
    split
    · exact h
    · rename_i fr rest hm
      have h1 := vos_step1 N Δ v m fr rest hm h
      generalize step1 N Δ v { m with stk := rest } fr = r at h1 ⊢
      cases r with
      | ctl m' => exact vos_exec N Δ v f m' h1
      | act o a wf m' => exact h1
      | fin g m' => exact h1

/-- Arrival bookkeeping turns the stored shape into the interpreter shape: from `vosSI m`, and
provided the view shows an entry port whenever a move is pending (`hent`), `arrive v m`
satisfies `vosEI`. With no pending move `arrive` is the identity. With a pending move and entry
`e`, the only `vosSI` case that allows it, `route [] :: vOther :: r` with pending `1` and trace
`[]`, becomes trace `[(1, e)]`; the stack is unchanged (`owv_arrive_stk`) and `pending` becomes
`none` (`TokensProtocolTraceSound.arrive_pending`). -/
theorem vos_arrive (v : NView) (m : Mem) (h : vosSI m) (hent : m.pending ≠ none → v.entry ≠ none) :
    vosEI (arrive v m) := by
  have hpa := TokensProtocolTraceSound.arrive_pending v m
  rcases hp : m.pending with _ | p
  · have ha : arrive v m = m := by simp only [arrive, hp]
    rw [ha]
    exact ⟨h, hp⟩
  · have he := hent (by simp [hp])
    rcases he' : v.entry with _ | e
    · exact absurd he' he
    · rcases h with hn | ⟨r, hr, ⟨hst, hpn, _⟩ | ⟨hst, ⟨hp1, htr⟩ | ⟨hpn, _⟩⟩ | ⟨hst, hpn, _⟩ | hst⟩
      · exact ⟨Or.inl (by rw [owv_arrive_stk]; exact hn), hpa⟩
      · rw [hp] at hpn; cases hpn
      · rw [hp, Option.some.injEq] at hp1
        subst hp1
        have htr' : (arrive v m).trace = [(1, e)] := by simp [arrive, hp, he', htr]
        exact ⟨Or.inr ⟨r, hr, Or.inr (Or.inl ⟨by rw [owv_arrive_stk]; exact hst,
          Or.inr ⟨hpa, e, htr'⟩⟩)⟩, hpa⟩
      · rw [hp] at hpn; cases hpn
      · rw [hp] at hpn; cases hpn
      · exact ⟨Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr (by rw [owv_arrive_stk]; exact hst)))⟩, hpa⟩

/-- The automatic trigger of rule R4 (p. 35) keeps `vosEI`: when it fires the stack becomes
`[r4go _, r4fin]`, without `vOther`, and `pending` is unchanged; otherwise the memory is kept. -/
theorem vos_r4auto (v : NView) (m : Mem) (h : vosEI m) : vosEI (r4auto v m) := by
  unfold r4auto
  split
  · exact ⟨Or.inl (by simp), h.2⟩
  · exact h

/-- The core rule (p. 31) keeps the shape. Assumptions: every memory decoded from the state `s`
satisfies `vosSI` (`hs`); if it has a pending move the view `u` shows an entry port (`hent`);
the view has degree at least 2 (`hdeg`). Then the memory decoded from the new state satisfies
`vosSI`. Chain `vos_arrive`, `vos_r4auto`, `vos_exec` with 256 frames, then read the reply: a
move `go p` with `p < u.degree` is stored with `pending := some p` (exactly `vosRG`); a move with
`p ≥ u.degree` is stored without the pending move, and the case `route [] :: vOther :: r` with
pending `1` would need `1 ≥ u.degree`, excluded by `hdeg`; a wait, control or termination stores
a `vosEI` memory. -/
theorem vos_core (N Δ s : ℕ) (u : NView)
    (hs : ∀ m0, Encodable.decode (α := Mem) s = some m0 → vosSI m0)
    (hent : ∀ m0, Encodable.decode (α := Mem) s = some m0 → m0.pending ≠ none → u.entry ≠ none)
    (hdeg : 2 ≤ u.degree)
    (m : Mem) (hm : Encodable.decode (α := Mem) (coreRule N Δ s u).state = some m) : vosSI m := by
  unfold coreRule at hm
  cases hd : Encodable.decode (α := Mem) s with
  | none => simp [hd] at hm
  | some m0 =>
    have hG := vos_exec N Δ u 256 _ (vos_r4auto u _ (vos_arrive u m0 (hs m0 hd) (hent m0 hd)))
    simp only [hd] at hm
    generalize exec N Δ u 256 (r4auto u (arrive u m0)) = res at hG hm
    cases res with
    | act o a wf mm =>
      cases a with
      | wait =>
        simp only [Encodable.encodek, Option.some.injEq] at hm
        subst hm
        obtain ⟨h1, -⟩ := hG
        exact h1
      | go p =>
        by_cases hp : p < u.degree
        · simp only [hp, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          exact hG
        · simp only [hp, ↓reduceIte, Encodable.encodek, Option.some.injEq] at hm
          subst hm
          rcases hG with hn | ⟨r, hr, ⟨-, hpn, -⟩ | ⟨-, ⟨hp1, -⟩ | ⟨hpn, -⟩⟩ | ⟨-, hpn, -⟩ | hst⟩
          · exact Or.inl hn
          · simp at hpn
          · simp only [Option.some.injEq] at hp1
            omega
          · simp at hpn
          · simp at hpn
          · exact Or.inr ⟨r, hr, Or.inr (Or.inr (Or.inr hst))⟩
    | ctl mm =>
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, -⟩ := hG
      exact h1
    | fin g mm =>
      simp only [Encodable.encodek, Option.some.injEq] at hm
      subst hm
      obtain ⟨h1, -⟩ := hG
      exact h1

/-- The rule of `dobrevProtocol w` keeps the shape, guard included, on a view `v` of degree at
least 2 with an entry port whenever the decoded memory has a pending move. The rule is
`genRule w.n (delta w) w.D`: when the guard passes the state is that of `coreRule` (`vos_core`);
when it fires the state stays `s` (`hs`). -/
theorem vos_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (hs : ∀ m0, Encodable.decode (α := Mem) s = some m0 → vosSI m0)
    (hent : ∀ m0, Encodable.decode (α := Mem) s = some m0 → m0.pending ≠ none →
      (forget v).entry ≠ none)
    (hdeg : 2 ≤ (forget v).degree)
    (m : Mem) (hm : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m) :
    vosSI m := by
  change Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m at hm
  unfold genRule TokensProtocolImplementation.guard at hm
  split at hm
  · exact vos_core w.n (delta w) s (forget v) hs hent hdeg m hm
  · exact hs m hm

/-- An agent at a node with a pending move knows its entry port: on a configuration reachable with
the black hole `b ≠ H`, an agent `i` with status `here` whose state decodes to `m0` with
`m0.pending ≠ none` has a local view with an entry port. From the trace soundness invariant
(`TokensProtocolTraceSound.inv_reachable`, clause `HereOK`): a pending move `p` was through a valid
port `q` of a node `y` and the entry is `rev y q`. Supplies `hent` of `vos_rule` at node steps. -/
theorem vos_entry (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ} {c : Configuration w k}
    (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (hst : c.agents.status i = .here)
    (m0 : Mem) (h0 : Encodable.decode (α := Mem) (c.agents.state i) = some m0)
    (hpn : m0.pending ≠ none) : (forget (localView c i)).entry ≠ none := by
  have hi := TokensProtocolTraceSound.inv_reachable w b hb hc i
  rw [hst] at hi
  obtain ⟨_, m, hdec, hh⟩ := hi
  rw [h0, Option.some.injEq] at hdec
  subst hdec
  unfold TokensProtocolTraceSound.HereOK at hh
  cases hp : m0.pending with
  | none => exact absurd hp hpn
  | some p =>
    rw [hp] at hh
    obtain ⟨y, q, -, -, -, -, -, he⟩ := hh
    simp [forget, localView, he]

/-- The shape invariant on every reachable configuration with `delta w + 1` agents and black hole
`b ≠ H`: every agent state (any status) that decodes to a memory `m` gives `vosSI m`. Induction on
`Reachable`: initially the stack is `[ini0]`; a node step uses `vos_rule` with `vos_entry`; an
arrival step uses `vos_rule` with the entry just set by the arrival; every node has degree at least
2 (`TokensPortsInv.degree_two_le`); delays, deaths and other agents' steps keep the states. -/
theorem vos_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) :
    ∀ a m, Encodable.decode (α := Mem) (c.agents.state a) = some m → vosSI m := by
  induction h with
  | initial =>
    intro a m hm
    have h0 : (initial w (delta w + 1) (dobrevProtocol w)).agents.state a =
        Encodable.encode mem0 := rfl
    rw [h0, Encodable.encodek, Option.some.injEq] at hm
    subst hm
    exact Or.inl (by show Fr.vOther ∉ [Fr.ini0]; simp)
  | @next c _ i _ hc hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hch ht =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        exact vos_rule w _ _ (fun m0 h0 => ih j m0 h0)
          (fun m0 h0 hpn => vos_entry w b hb hc j en.1 m0 h0 hpn)
          (TokensPortsInv.degree_two_le w _) m hm
      · rw [Function.update_of_ne hj] at hm
        exact ih j m hm
    | arrival _ p tail transit fifo safe r hch ht =>
      intro j m hm
      rw [compute_state] at hm
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hm
        have hent : (forget (localView (delivered c b j p) j)).entry ≠ none := by
          simp [forget, localView, delivered, arriveStep, net, safe]
        exact vos_rule w _ _ (fun m0 h0 => ih j m0 (by rwa [delivered_state] at h0))
          (fun _ _ _ => hent) (TokensPortsInv.degree_two_le w _) m hm
      · rw [Function.update_of_ne hj, delivered_state] at hm
        exact ih j m hm
    | death i p tail transit fifo black =>
      intro j m hm
      have hm' : Encodable.decode (α := Mem) (c.agents.state j) = some m := by
        rw [← delivered_state c b i p]; exact hm
      exact ih j m hm'

/-- A list whose head is `vOther` contains `vOther`. -/
theorem vos_mem_of_head {l : List Fr} (h : l.head? = some Fr.vOther) : Fr.vOther ∈ l := by
  cases l with
  | nil => simp at h
  | cons f t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    simp [h]

/-- (Alg. 4 l. 11-12, p. 36.) On every reachable configuration, an agent at a node whose decoded
memory has top frame `vOther` knows `Sr1` as safe (`sr1 = true`) and stands in `nbr H q1` with
`q1 = 1` a valid port of H. -/
theorem dobrev_vOther_shape (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c)
    {a : Fin (delta w + 1)} (hhere : c.agents.status a = .here)
    {m : Mem} (hdec : Encodable.decode (α := Mem) (c.agents.state a) = some m)
    (htop : m.stk.head? = some Fr.vOther) :
    m.sr1 = true ∧ ∃ q1 : Fin w.D, q1.val = 1 ∧ q1.val < w.G.degree w.h ∧
      c.agents.pos a = w.G.nbr w.h q1 := by
  have hmem := vos_mem_of_head htop
  have hsr1 : m.sr1 = true := (owv_reachable w b h a m hdec).1.2 hmem
  obtain ⟨hpn, e, htr⟩ : m.pending = none ∧ ∃ e, m.trace = [(1, e)] := by
    rcases vos_reachable w b hb h a m hdec with hn | ⟨r, hr, ⟨hst, hpn, e, htr⟩ | ⟨hst, _⟩ |
        ⟨hst, _⟩ | hst⟩
    · exact absurd hmem hn
    · exact ⟨hpn, e, htr⟩
    · rw [hst] at htop; simp at htop
    · rw [hst] at htop; simp at htop
    · rw [hst] at htop; simp at htop
  have hts := (TokensProtocolTraceSound.dobrev_trace_sound w b hb h a m hdec).1 hhere
  have har : arrive (forget (localView c a)) m = m := by simp only [arrive, hpn]
  rw [har, htr] at hts
  obtain ⟨y, o, ho, hlt, hnbr, -, -, hy⟩ := hts
  have hy' : y = w.h := hy
  subst hy'
  exact ⟨hsr1, o, ho, hlt, hnbr.symm⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
