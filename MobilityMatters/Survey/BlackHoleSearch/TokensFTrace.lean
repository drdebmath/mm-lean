module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound

@[expose] public section

/-!
# The trace of a live agent of `dobrevProtocolF` is a real walk back to H avoiding Bh (hub #3364 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013): Alg. 1 and the `trace` bookkeeping
(pp. 31–32). The accepted `TokensProtocolTraceSound.dobrev_trace_sound` (#3217) for the accepted
protocol (with the facts `q < degree`, position `≠ b` of a link in transit, which its invariant
`AgentOK` carries), re-proved for `TokensProtocolFaithful.dobrevProtocolF` (its `step1_tp`, `exec_tp`,
`r4auto_tp` are frame-level and carry over to `step1F`, `execF`, `r4autoF`: R-A changes only the
`sr` flags, R4 only the stack).

| source | Lean name | status |
|---|---|---|
| trace soundness for `dobrevProtocolF` | `dobrevF_trace_sound` | PROVED |
| the frames of `step1F`/`execF`/`r4autoF` keep `trace` and `pending` | `step1F_tp`, `execF_tp`, `r4autoF_tp` | PROVED |
| the invariant `TokensProtocolTraceSound.Inv` (protocol-independent) is kept by `dobrevProtocolF` | `ruleF_ok`, `invF_step`, `invF_reachable` | PROVED |

Proof: as #3217. `step1F` differs from `step1` only on `grab3` (R-A: sets `sr1`, `sr2`, `stk`)
and `r4go` (R-A: pushes frames on a memory with `sr1`, `sr2` set); both keep `trace` and
`pending`; every other frame is `step1_tp`. The transit clause reads `x ≠ b` and
`q < degree x` from `AgentOK`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensFTrace
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolTraceSound TokensProtocolFaithful

/-- `step1F` keeps `trace` and `pending` (R-A frames by hand, the rest is `step1_tp`). -/
theorem step1F_tp (N Δ : ℕ) (v : NView) (m : Mem) (fr : Fr) : SR m (step1F N Δ v m fr) := by
  cases fr
  case grab3 =>
    simp only [step1F]
    (repeat' split) <;> simp_all [SR, push]
  case r4go wake =>
    simp only [step1F]
    (repeat' split) <;> simp_all [SR, push]
  all_goals (simp only [step1F]; exact step1_tp N Δ v m _)

/-- `execF` keeps `trace` and `pending`: for every fuel `f` and memory `m`, the result of
running the control frames of `m.stk` (view `v`, size bound `N`, degree bound `Δ`) satisfies
`SR m`. Induction on the fuel: with no fuel left or an empty stack `execF` returns `m` itself in a
`.act none .wait []` reply; otherwise the top frame runs through `step1F` on the rest of the stack
(`step1F_tp`), and a `.ctl m'` result continues on `m'`, the two steps composed by `SR_trans`.
The analogue of `TokensProtocolTraceSound.exec_tp`; used in `ruleF_ok` with the fuel 256 of
`coreRuleF`. -/
theorem execF_tp (N Δ : ℕ) (v : NView) : ∀ (f : ℕ) (m : Mem), SR m (execF N Δ v f m)
  | 0, m => by
    simp only [execF]
    exact ⟨rfl, rfl⟩
  | f + 1, m => by
    simp only [execF]
    rcases hs : m.stk with _ | ⟨fr, rest⟩
    · exact ⟨rfl, rfl⟩
    · have key := step1F_tp N Δ v { m with stk := rest } fr
      dsimp only
      rcases h1 : step1F N Δ v { m with stk := rest } fr with ⟨o, a, wf, m'⟩ | m' | ⟨g, m'⟩
      · dsimp only
        rw [h1] at key
        exact key
      · dsimp only
        rw [h1] at key
        exact SR_trans _ (execF_tp N Δ v f m') key.1 key.2
      · dsimp only
        rw [h1] at key
        exact key

/-- The automatic trigger of rule R4 with the narrowed inhibition, `r4autoF` (p. 35), keeps
`trace` and `pending`: it returns `m` or `m` with only the stack replaced by
`[.r4go (hasWake m.stk), .r4fin]`. The analogue of `r4auto_tp`; used in `ruleF_ok` on the memory
`arrive (forget v) m0`. -/
theorem r4autoF_tp (u : NView) (m : Mem) :
    (r4autoF u m).trace = m.trace ∧ (r4autoF u m).pending = m.pending := by
  unfold r4autoF
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- One computational step of `dobrevProtocolF w` keeps the per-agent invariant
`TokensProtocolTraceSound.AgentOK` (black hole `b`). Hypotheses: the agent stands at node `x` with
status `.here`, entry `e` and state `s`, `AgentOK` holds for them, and the view `v` shows the
degree of `x` (`hdeg`) and the entry `e` (`hent`). Conclusion: the status after the rule's action
(`afterAct (net w.G) x`) and the rule's new state satisfy `AgentOK` at the same `x` and `e`.

Cases, as in `rule_ok` (#3217) with `execF`/`r4autoF` for `exec`/`r4auto`:
* the guard passes (`guard_passes`): `s` decodes to `m0`, `arrive` completes the pending move
  (`arrive_ok`, and `arrive_pending` gives `pending = none`), `r4autoF_tp` and `execF_tp` keep
  `trace` and `pending`. A wait, a `.ctl` result or a `go p` with `p` not below the view's degree
  leaves the agent at `x` with no pending move and a trace reading back from `x` to H; a `go p`
  with `p < degree x` (hence `p < w.D` by `degree_le`) puts it in transit over `p` with
  `pending = some p`, `x ≠ b` and that trace; a `.fin` reply stops the agent, whose `AgentOK`
  is `True`;
* the guard fires (`guard_fires_keeps_state`): state and status are kept, so the hypothesis
  itself is the conclusion. -/
theorem ruleF_ok (w : GraphInst) (b : Fin w.n) (s : ℕ) (x : Fin w.n) (e : Option (Fin w.D))
    (v : LocalView w.D) (hdeg : v.degree = w.G.degree x)
    (hent : v.entry = e) (h : AgentOK w b .here s x e) :
    AgentOK w b (afterAct (net w.G) x ((dobrevProtocolF w).rule s v).action)
      ((dobrevProtocolF w).rule s v).state x e := by
  obtain ⟨hxb, m0, hdec, hhere⟩ := h
  simp only [dobrevProtocolF, ofGeneric, genRuleF]
  by_cases hg : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hg]
    have ha2 := arrive_ok w b m0 x e v hent hhere
    have ha1 := arrive_pending (forget v) m0
    obtain ⟨hb1, hb2⟩ := r4autoF_tp (forget v) (arrive (forget v) m0)
    have hE := execF_tp w.n (delta w) (forget v) 256 (r4autoF (forget v) (arrive (forget v) m0))
    have hfd : (forget v).degree = w.G.degree x := by simp [forget, hdeg]
    unfold coreRuleF
    rw [hdec]
    simp only
    generalize r4autoF (forget v) (arrive (forget v) m0) = m1 at hb1 hb2 hE
    rcases hx : execF w.n (delta w) (forget v) 256 m1 with ⟨op, a, wf, m'⟩ | m' | ⟨g, m'⟩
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
  · have hg' : opOK v (decorate w.D (coreRuleF w.n (delta w) s (forget v))).operation = false := by
      simpa using hg
    obtain ⟨hs, _, hact⟩ := guard_fires_keeps_state s v _ hg'
    rw [hs, hact]
    simp only [afterAct, AgentOK]
    exact ⟨hxb, m0, hdec, hhere⟩

/-- One native step `Step b (dobrevProtocolF w) c d i death` keeps `Inv w b` (every agent
satisfies `AgentOK`). Cases of `TokenPlaces.Step`:
* `delay`: the configuration is unchanged;
* `node`: the selected agent is enabled, hence `.here`, and `ruleF_ok` with `inv_compute` gives the
  invariant after `compute` (other agents keep position, entry, status and state);
* `arrival` over port `p` to a node `≠ b` (`safe`): in the delivered configuration the agent is
  `.here` at `nbr x p` with entry `rev x p`; its transit clause (`x ≠ b`, `p < degree x`,
  `pending = some p`, trace back from `x`) is exactly the pending case of `HereOK`; then the
  computational step as for `node`;
* `death` (arrival into `b`): the agent becomes `.dead` (`AgentOK` is `True`), the others are
  unchanged.
The analogue of `TokensProtocolTraceSound.inv_step` (#3217). -/
theorem invF_step (w : GraphInst) (b : Fin w.n) {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {death : Bool} (hs : Step b (dobrevProtocolF w) c d i death) (hc : Inv w b c) :
    Inv w b d := by
  cases hs with
  | delay => exact hc
  | node _ r en _ _ =>
    apply inv_compute c i r _ hc
    have hi := hc i
    rw [en.1] at hi
    exact ruleF_ok w b _ _ _ (localView c i) rfl rfl hi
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
    exact ruleF_ok w b _ _ _ (localView (delivered c b i p) i) rfl rfl hi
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

/-- `Inv w b` holds on every configuration reachable by `dobrevProtocolF w` with black hole
`b ≠ w.h` (`hb`). Induction on `Reachable`: initially every agent is `.here` at H, which is not
`b` by `hb`, with state `encode mem0`; `mem0` has no pending move and an empty trace, which reads
back from H trivially. Each step is `invF_step`. The analogue of `inv_reachable` (#3217). -/
theorem invF_reachable (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (h : Reachable b (dobrevProtocolF w) c) : Inv w b c := by
  induction h with
  | initial =>
    intro j
    simp only [initial, AgentOK, dobrevProtocolF, ofGeneric]
    refine ⟨fun h => hb h.symm, mem0, Encodable.encodek mem0, ?_⟩
    unfold HereOK
    rfl
  | next _ hs ih => exact invF_step w b hs ih

/-- **Trace soundness for `dobrevProtocolF`** (`dobrev_trace_sound` re-proved; Alg. 1 p. 32 and
the home/trace moves of Lemma 9's proof, p. 40). On every configuration reachable with black hole
`b ≠ w.h`, for agent `i` whose state decodes to `m`:
* at a node (`.here`): the trace completed by its pending arrival, `(arrive (forget v) m).trace`
  with `v` its local view, is a `TraceBack` from its node to H over real links avoiding `b`;
* in transit over port `q`: `q` is a valid port of its node (`q < degree`), its node is not `b`,
  `m.pending = some q` and `m.trace` reads back from its node to H avoiding `b`.
The first two transit facts are additions to `dobrev_trace_sound`, read from `AgentOK`. -/
theorem dobrevF_trace_sound (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c : Configuration w k} (hc : Reachable b (dobrevProtocolF w) c) (i : Fin k) (m : Mem)
    (hm : Encodable.decode (α := Mem) (c.agents.state i) = some m) :
    (c.agents.status i = .here →
      TraceBack w b (c.agents.pos i) (arrive (forget (localView c i)) m).trace) ∧
    (∀ q, c.agents.status i = .transit q →
      q.val < w.G.degree (c.agents.pos i) ∧ c.agents.pos i ≠ b ∧
      m.pending = some q.val ∧ TraceBack w b (c.agents.pos i) m.trace) := by
  have hi := invF_reachable w b hb hc i
  refine ⟨fun hst => ?_, fun q hst => ?_⟩
  · rw [hst] at hi
    obtain ⟨_, m', hdec, hhere⟩ := hi
    rw [hm, Option.some.injEq] at hdec
    subst hdec
    exact arrive_ok w b m (c.agents.pos i) (c.agents.entry i) (localView c i) rfl hhere
  · rw [hst] at hi
    obtain ⟨hxb, hlt, m', hdec, hpd, hw⟩ := hi
    rw [hm, Option.some.injEq] at hdec
    subst hdec
    exact ⟨hlt, hxb, hpd, hw⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensFTrace
