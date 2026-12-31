module

public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreMemReach
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv

@[expose] public section

/-!
# Dobrev et al. (2013): agent memories of a native execution are walk-consistent core-rule memories

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], §2
(model, pp. 30–31) and §3. Native semantics `TokenPlaces` (hub #25), protocol `dobrevProtocol`.

| Source | Lean name | Status |
|---|---|---|
| p. 31 (each step applies the rule to the local view) + 2-connectivity (§2) | `dobrev_states_memReach` | PROVED |
| helpers: a walk back to H gives the view hypotheses of `MemReach.step`; one rule application and one native `Step` keep `MemReach` | `traceBack_view`, `rule_memReach`, `step_memReach`, `reachable_memReach` | PROVED |

Proof. Induction on `Reachable`. A `Step` changes only the state of the selected agent, to the
state of the guarded reply: either the old state (the `holdReply` branch of `guard`, whose state is `s`) or
`(coreRule …).state`, which is a `MemReach.step`. Its view hypotheses come from the trace
invariant of `TokensProtocolTraceSound` (`inv_reachable`, `arrive_ok`): an agent at a node with a
pending move has an entry port (`HereOK`); at an arrival the entry is `rev pos p`; the completed
trace reads back to H, so its head's entry port is `rev y o < degree` (`PortGraph.rev_valid`);
every node has at least two ports (`TokensPortsInv.degree_two_le`, from 2-connectivity and no
loops). Deaths and delays keep every state.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreReach
open MobilityMatters.Assemble.BlackHole
open TokenPlaces TokensProtocolImplementation TokensLivelockCentreMemReach

open TokensProtocolTraceSound in
/-- **The entry port of the trace head is a port of the current node.** If the trace `tr` reads
back from `x` to H avoiding `b` (`TokensProtocolTraceSound.TraceBack w b x tr`) and its head record
is `st`, then `st.2 < degree x`. By `TraceBack`, `x = nbr y o` and `st.2 = rev y o` for the
previous node `y` and a port `o < degree y`, so `PortGraph.rev_valid` gives
`rev y o < degree (nbr y o)`. Used for the `hport` hypothesis of `rule_memReach` (and so of
`MemReach.step`) on the trace after the arrival has been recorded (`arrive_ok`). -/
theorem traceBack_view (w : GraphInst) (b x : Fin w.n) (tr : List (ℕ × ℕ))
    (h : TraceBack w b x tr) : ∀ st tl, tr = st :: tl → st.2 < w.G.degree x := by
  intro st tl htr
  subst htr
  obtain ⟨y, o, -, hlt, hnbr, hrev, -, -⟩ := h
  rw [← hrev, ← hnbr]
  exact w.G.rev_valid y o hlt

/-- **One application of the protocol's rule keeps `MemReach`.** Let `s` decode to a memory `m`
(`hs`) with `MemReach w.n (delta w) m` (`hm`), and let the local view `v` be walk-consistent: if
`m` has a pending move then `v` has an entry port (`hent`); the node has at least two ports
(`hdeg`, asked here for every trace, while `MemReach.step` needs it only for an empty trace); the
head of the trace after `arrive (forget v) m` has its entry port below `v.degree` (`hport`). Then
every memory `m''` decoded from the state of `(dobrevProtocol w).rule s v` satisfies `MemReach`.
The rule is `genRule = guard s v (decorate (coreRule w.n (delta w) s (forget v)))`: if the guard
passes, the state is that of `coreRule` and `MemReach.step` applies (with
`(forget v).entry = v.entry.map Fin.val`); if it fires, the reply is `holdReply s _`, whose state
is `s` itself, so `m'' = m`. -/
theorem rule_memReach (w : GraphInst) (s : ℕ) (v : LocalView w.D) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m) (hm : MemReach w.n (delta w) m)
    (hent : ∀ p, m.pending = some p → v.entry ≠ none) (hdeg : 2 ≤ v.degree)
    (hport : ∀ st tl, (arrive (forget v) m).trace = st :: tl → st.2 < v.degree) (m'' : Mem)
    (h : Encodable.decode (α := Mem) ((dobrevProtocol w).rule s v).state = some m'') :
    MemReach w.n (delta w) m'' := by
  change Encodable.decode (α := Mem) (genRule w.n (delta w) w.D s v).state = some m'' at h
  unfold genRule TokensProtocolImplementation.guard at h
  split at h
  · exact MemReach.step s (forget v) hm hs
      (fun p hp => by simpa [forget] using hent p hp) (fun _ => hdeg) hport h
  · change Encodable.decode (α := Mem) s = some m'' at h
    rw [hs, Option.some.injEq] at h
    subst h
    exact hm

open TokensProtocolTraceSound in
/-- **One native `Step` keeps `MemReach`.** Let `b ≠ H` be the black hole, `c` a configuration
reachable under `dobrevProtocol w`, and `Step b (dobrevProtocol w) c d i death` one step of agent
`i`. If every decoded state of every agent of `c` is `MemReach` (`ih`), so is every decoded state
of `d`. By cases on `Step`:
* `delay`: the states of `d` are those of `c`;
* `node` (a computational step at a node): only agent `i`'s state changes (`compute_state`), to the
  rule's state on `localView c i`. The trace invariant (`inv_reachable`) gives `HereOK` at `pos i`:
  a pending move has `entry = some (rev y q)`, so the entry hypothesis holds, and by `arrive_ok`
  the trace after the arrival reads back to H, so `traceBack_view` bounds its head's entry port;
  `2 ≤ degree` is `TokensPortsInv.degree_two_le`; `rule_memReach` concludes;
* `arrival` through port `p` on a link not leading to `b`: `delivered` keeps all states
  (`delivered_state`) and puts agent `i` at `nbr (pos i) p` with entry `rev (pos i) p`. The
  `transit` clause of the invariant (pending `p`, `p < degree (pos i)`, trace reading back from
  `pos i`) gives `HereOK` at the new node, and the rule is applied as in the `node` case;
* `death` (an arrival into the black hole): `delivered` keeps all states. -/
theorem step_memReach (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} {death : Bool}
    (hc : Reachable b (dobrevProtocol w) c) (hs : Step b (dobrevProtocol w) c d i death)
    (ih : ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m →
      MemReach w.n (delta w) m) :
    ∀ j m, Encodable.decode (α := Mem) (d.agents.state j) = some m →
      MemReach w.n (delta w) m := by
  have hinv := inv_reachable w b hb hc
  cases hs with
  | delay => exact ih
  | node _ r en _ _ =>
    intro j m'' hj
    rw [compute_state] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      obtain ⟨-, m, hdec, hhere⟩ : c.agents.pos j ≠ b ∧ ∃ m : Mem,
          Encodable.decode (α := Mem) (c.agents.state j) = some m ∧
          HereOK w b m (c.agents.pos j) (c.agents.entry j) := by
        have hi := hinv j
        rw [en.1] at hi
        exact hi
      have htb := arrive_ok w b m _ _ (localView c j) rfl hhere
      refine rule_memReach w _ _ m hdec (ih j m hdec) ?_ (TokensPortsInv.degree_two_le w _)
        (traceBack_view w b _ _ htb) m'' hj
      intro p hp
      unfold HereOK at hhere
      simp only [hp] at hhere
      obtain ⟨y, q, -, -, -, -, -, he⟩ := hhere
      show c.agents.entry j ≠ none
      rw [he]
      exact Option.some_ne_none _
    · rw [Function.update_of_ne hji] at hj
      exact ih j m'' hj
  | arrival _ p tail transit _ safe r _ _ =>
    intro j m'' hj
    rw [compute_state] at hj
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      obtain ⟨hxb, hlt, m, hdec, hpd, hw⟩ : c.agents.pos j ≠ b ∧
          p.val < w.G.degree (c.agents.pos j) ∧ ∃ m : Mem,
          Encodable.decode (α := Mem) (c.agents.state j) = some m ∧
          m.pending = some p.val ∧ TraceBack w b (c.agents.pos j) m.trace := by
        have hi := hinv j
        rw [transit] at hi
        exact hi
      have hentd : (delivered c b j p).agents.entry j = some (w.G.rev (c.agents.pos j) p) := by
        simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, safe]
      have hposd : (delivered c b j p).agents.pos j = w.G.nbr (c.agents.pos j) p := by
        simp [delivered, MobilityMatters.Papers.BlackHoleModel.arriveStep,
          MobilityMatters.Papers.BlackHoleModel.net, safe]
      have hhere : HereOK w b m ((delivered c b j p).agents.pos j)
          ((delivered c b j p).agents.entry j) := by
        unfold HereOK
        simp only [hpd]
        exact ⟨c.agents.pos j, p, rfl, hlt, hxb, hw, hposd, hentd⟩
      have htb := arrive_ok w b m _ _ (localView (delivered c b j p) j) rfl hhere
      have hdec' : Encodable.decode (α := Mem) ((delivered c b j p).agents.state j) = some m := by
        rw [delivered_state]; exact hdec
      refine rule_memReach w _ _ m hdec' (ih j m hdec) ?_ (TokensPortsInv.degree_two_le w _)
        (traceBack_view w b _ _ htb) m'' hj
      intro _ _
      show (delivered c b j p).agents.entry j ≠ none
      rw [hentd]
      exact Option.some_ne_none _
    · rw [Function.update_of_ne hji, delivered_state] at hj
      exact ih j m'' hj
  | death _ p tail transit _ black =>
    intro j m'' hj
    change Encodable.decode (α := Mem) ((delivered c b i p).agents.state j) = some m'' at hj
    rw [delivered_state] at hj
    exact ih j m'' hj

/-- **Every decoded state of a reachable configuration is `MemReach`.** For a black hole
`b ≠ H` and a configuration `c` with `k` agents reachable under `dobrevProtocol w`, every agent
state that decodes to a memory `m` gives `MemReach w.n (delta w) m`. Induction on `Reachable`: in
the initial configuration every state is `encode mem0`, which decodes to `mem0`
(`Encodable.encodek`), so `MemReach.init` applies; a step is `step_memReach`. -/
theorem reachable_memReach (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocol w) c) :
    ∀ j m, Encodable.decode (α := Mem) (c.agents.state j) = some m →
      MemReach w.n (delta w) m := by
  induction hc with
  | initial =>
    intro j m hj
    have h0 : Encodable.decode (α := Mem) (Encodable.encode mem0) = some m := hj
    rw [Encodable.encodek, Option.some.injEq] at h0
    subst h0
    exact MemReach.init
  | next hr hs ih => exact step_memReach w b hb hr hs ih

/-- **Native agent states are walk-consistent core-rule memories** (Dobrev et al. 2013, p. 31:
each computational step applies the rule to the agent's local view; §2: the graph is 2-connected
with no loops, so every node has at least two ports). For a black hole `b ≠ H`, a configuration `c`
with `k` agents reachable under the native semantics of `dobrevProtocol w`, and an agent `i` whose
state decodes to the memory `m`, `m` satisfies `MemReach w.n (delta w) m`: it is reached from
`mem0` by the core rule with `N = w.n`, `Δ = delta w` on views that agree with a real walk. This
carries the memory-level results of `TokensLivelockCentreMemReach` (such as
`memReach_centre_put`) to native executions. Pointwise form of `reachable_memReach`. -/
theorem dobrev_states_memReach (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocol w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) :
    MemReach w.n (delta w) m := by
  exact reachable_memReach w b hb hc i m hm

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreReach
