module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolTraceSound
public import MobilityMatters.Survey.BlackHoleSearch.TokensPortsInv
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreMemReach
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreReach

@[expose] public section

/-!
# Dobrev et al. (2013), Algorithms 4, 6 and 8 (pp. 35–36), centre put locality

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], §3–4.
A centre put away from H is the R2 put of `vSr` (Verify) or `wk1` (Wake-Up) at the storeroom
reached by the single step `go (primP m)` from H; the `sus0` put happens at H. The memory-level
classification is `memReach_centre_put`; the trace locates the agent (`dobrev_trace_sound`).

| Source | Lean name | Status |
|---|---|---|
| Algorithms 4, 6 and 8 (pp. 35–36), centre put locality | `dobrev_nonhome_centre_put_site` | PROVED |
| a centre put of the rule's reply is a centre put of the core rule (guard, typing at `D`) | `core_put_of_rule` | PROVED |
| a chosen token change raising the centre count of `x` is a centre put at `x` | `put_site_of_chosen` | PROVED |
| arrival bookkeeping and short traces | `arrive_trace_one`, `arrive_nil_pop`, `traceBack_nil`, `traceBack_one`, `delivered_state`, `delivered_entry` | PROVED |
| centre puts of core-rule memories: empty trace after arrival, or one step from H by port 0/1 | `TokensLivelockCentreMemReach.memReach_centre_put` (hub #3246) | PROVED |
| agent states of reachable configurations are `MemReach` | `TokensLivelockCentreReach.dobrev_states_memReach` (hub #3247) | PROVED |
| the trace leads back to H | `TokensProtocolTraceSound.dobrev_trace_sound` | PROVED (other task) |
| every node has at least two ports | `TokensPortsInv.degree_two_le` | PROVED (other task) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreSites
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- A centre put in the rule's reply is a centre put of the core rule (the guard and the
typing at `D` keep it or drop the operation). -/
theorem core_put_of_rule (w : GraphInst) (s : ℕ) (v : LocalView w.D)
    (h : ((dobrevProtocol w).rule s v).operation = some (true, none)) :
    (coreRule w.n (delta w) s (forget v)).op = some (true, none) := by
  have h' : (genRule w.n (delta w) w.D s v).operation = some (true, none) := h
  unfold genRule TokensProtocolImplementation.guard at h'
  split at h'
  · simp only [decorate] at h'
    revert h'
    generalize (coreRule w.n (delta w) s (forget v)).op = o
    rcases o with _ | ⟨bb, _ | q⟩
    · simp [convOp]
    · intro h'
      simp [convOp, convPlace] at h'
      simp [h']
    · intro h'
      by_cases hq : q < w.D <;> simp [convOp, convPlace, hq] at h'
  · simp [holdReply] at h'

/-- A chosen token change that increases the centre count of `x` is a centre put at `x`. -/
theorem put_site_of_chosen {w : GraphInst} {k : ℕ} {r s : Resources w k} {i : Fin k}
    {y x : Fin w.n} {op : Option (Bool × Place w.D)} (hc : Chosen r s i y op)
    (hlt : r.places (x, none) < s.places (x, none)) : op = some (true, none) ∧ y = x := by
  rcases op with _ | ⟨_ | _, p⟩
  · simp only [Chosen] at hc
    subst hc
    exact absurd hlt (lt_irrefl _)
  · simp only [Chosen] at hc
    obtain ⟨_, _, _, hs⟩ := hc
    subst hs
    simp only [replace, Function.update_apply] at hlt
    split at hlt
    · rename_i he
      rw [he] at hlt
      omega
    · exact absurd hlt (lt_irrefl _)
  · simp only [Chosen] at hc
    obtain ⟨_, _, hs⟩ := hc
    subst hs
    simp only [replace, Function.update_apply] at hlt
    split at hlt
    · rename_i he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨rfl, rfl⟩
    · exact absurd hlt (lt_irrefl _)

/-- The empty trace reads back to the homebase: an agent whose memory records no step is at `w.h`
(the base case of `TokensProtocolTraceSound.TraceBack`). A centre put of a memory with an empty
trace is therefore a put at H, never at a node `≠ w.h`. -/
theorem traceBack_nil {w : GraphInst} {b z : Fin w.n}
    (h : TokensProtocolTraceSound.TraceBack w b z []) : z = w.h := by
  simpa [TokensProtocolTraceSound.TraceBack] using h

/-- A one-record trace `(o, e)` pins the agent one step from H: it came to `z` from a node `y`
through the valid port `o` of `y` (so `nbr y o = z`), entered by `e = rev y o`, and `y = w.h`. The
recorded step is thus the link H-`z`: `o` is the port the agent left H by, and `e` the port at `z`
leading back to H. -/
theorem traceBack_one {w : GraphInst} {b z : Fin w.n} {o e : ℕ}
    (h : TokensProtocolTraceSound.TraceBack w b z [(o, e)]) :
    ∃ y : Fin w.n, ∃ j : Fin w.D, j.val = o ∧ j.val < w.G.degree y ∧ w.G.nbr y j = z ∧
      (w.G.rev y j).val = e ∧ y = w.h := by
  simp only [TokensProtocolTraceSound.TraceBack] at h
  obtain ⟨y, j, hj, hlt, hnb, hrev, _, hy⟩ := h
  exact ⟨y, j, hj, hlt, hnb, hrev, hy⟩

/-- `arrive` only completes a pending move: with an empty trace and `pending = some o`, the new
trace is empty (no entry port seen) or the single record `(o, e)` of the step into the node whose
entry port is `e`; since the trace is empty there is no head to cancel. -/
theorem arrive_trace_one (u : NView) (m : Mem) (ht : m.trace = []) (o : ℕ)
    (hp : m.pending = some o) :
    (arrive u m).trace = [] ∨ ∃ e, (arrive u m).trace = [(o, e)] := by
  cases hu : u.entry with
  | none => left; simp [arrive, hp, hu, ht]
  | some e => right; exact ⟨e, by simp [arrive, hp, hu, ht]⟩

/-- If a pending arrival that sees an entry port leaves an empty trace, the previous trace was the
single record `(s1, q)` of the earlier step into the current node, entered by port `q`: the step
just taken left through the pending port `q = s.2`, back through the port the agent had entered by,
so `arrive` cancelled that head record. -/
theorem arrive_nil_pop (u : NView) (m : Mem) (q e : ℕ) (hp : m.pending = some q)
    (he : u.entry = some e) (h : (arrive u m).trace = []) : ∃ s1, m.trace = [(s1, q)] := by
  cases ht : m.trace with
  | nil => simp [arrive, hp, he, ht] at h
  | cons s tl =>
    by_cases hq : q = s.2
    · have h2 : tl = [] := by simpa [arrive, hp, he, ht, hq] using h
      exact ⟨s.1, by rw [h2, hq]⟩
    · simp [arrive, hp, he, ht, hq] at h

/-- An arrival (`delivered`) does not change the protocol state of the arriving agent: `state` is
the encoded memory, which `arriveStep` leaves alone; only position, entry and status change. -/
theorem delivered_state {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) : (delivered c b i p).agents.state i = c.agents.state i := by
  simp only [delivered, arriveStep]
  split <;> rfl

/-- A safe arrival (`nbr (pos i) p ≠ b`) leaves the agent at `nbr (pos i) p` with entry port `rev
(pos i) p`, so the protocol view (`forget` of `localView`) sees the entry port as `(rev (pos i)
p).val`. -/
theorem delivered_entry {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (forget (localView (delivered c b i p) i)).entry =
      some (w.G.rev (c.agents.pos i) p).val := by
  simp [forget, localView, delivered, arriveStep, net, safe]

/-- Centre put locality (Algorithms 4, 6 and 8, pp. 35–36): in an execution of `dobrevProtocol` with
`b ≠ w.h`, a step at time `t` that raises the centre count of a node `x ≠ w.h` can only be the R2
put of `vSr` (Verify) or `wk1` (Wake-Up) at the storeroom, reached by `go (primP m)` from H: `x` is
`nbr w.h j` for a port `j` of H with `j.val < 2` (the port `primP m` tries first). The `sus0` put
happens at H, hence the exclusion of `x = w.h`. Scheduler fairness `hs` is unused: this is a
one-step locality fact. -/
theorem dobrev_nonhome_centre_put_site (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (t : ℕ) (x : Fin w.n) (hx : x ≠ w.h)
    (hput : (e.config t).resources.places (x, none) <
      (e.config (t+1)).resources.places (x, none)) :
    ∃ j : Fin w.D, j.val < 2 ∧ j.val < w.G.degree w.h ∧ x = w.G.nbr w.h j := by
  -- fairness of the scheduler is not needed for this one-step locality fact
  have _ := hs
  have hreach := TokenPlaces.execution_reachable e t
  have hd2 := TokensPortsInv.degree_two_le w w.h
  have hstep := e.next t
  generalize e.config (t+1) = d at hstep hput
  generalize e.config t = c at hstep hput hreach
  generalize e.selected t = i at hstep
  generalize e.death t = dd at hstep
  cases hstep with
  | delay => exact absurd hput (lt_irrefl _)
  | death => exact absurd hput (lt_irrefl _)
  | node _ r hen hch _ =>
    rw [compute_resources] at hput
    obtain ⟨hop, hpos⟩ := put_site_of_chosen hch hput
    have hcore := core_put_of_rule w _ _ hop
    cases hdec : Encodable.decode (α := Mem) (c.agents.state i) with
    | none => simp [coreRule, hdec] at hcore
    | some m =>
      have hR := TokensLivelockCentreReach.dobrev_states_memReach w b hb hreach i m hdec
      have hTS := (TokensProtocolTraceSound.dobrev_trace_sound w b hb hreach i m hdec).1 hen.1
      rw [hpos] at hTS
      rcases TokensLivelockCentreMemReach.memReach_centre_put w.n (delta w) hR _ hdec _ hcore
        with h0 | ⟨ht, o, ho, hpd⟩
      · rw [h0] at hTS
        exact absurd (traceBack_nil hTS) hx
      · rcases arrive_trace_one _ m ht o hpd with h0 | ⟨en, h1⟩
        · rw [h0] at hTS
          exact absurd (traceBack_nil hTS) hx
        · rw [h1] at hTS
          obtain ⟨y, j, hj, hjd, hxj, _, hy⟩ := traceBack_one hTS
          subst hy
          exact ⟨j, hj ▸ ho, hjd, hxj.symm⟩
  | arrival _ p tail htr _ hsafe r hch _ =>
    rw [compute_resources] at hput
    obtain ⟨hop, hpos⟩ := put_site_of_chosen hch hput
    have hcore := core_put_of_rule w _ _ hop
    rw [delivered_state] at hcore
    cases hdec : Encodable.decode (α := Mem) (c.agents.state i) with
    | none => simp [coreRule, hdec] at hcore
    | some m =>
      have hR := TokensLivelockCentreReach.dobrev_states_memReach w b hb hreach i m hdec
      obtain ⟨hpend, hTB⟩ :=
        (TokensProtocolTraceSound.dobrev_trace_sound w b hb hreach i m hdec).2 p htr
      rcases TokensLivelockCentreMemReach.memReach_centre_put w.n (delta w) hR _ hdec _ hcore
        with h0 | ⟨ht, o, ho, hpd⟩
      · obtain ⟨s1, hs1⟩ := arrive_nil_pop _ m _ _ hpend (delivered_entry c b i p hsafe) h0
        rw [hs1] at hTB
        obtain ⟨y, j, _, hjd, hnb, hrev, hy⟩ := traceBack_one hTB
        have hpj : p = w.G.rev y j := Fin.ext hrev.symm
        have : x = y := by
          rw [← hpos, ← hnb, hpj, w.G.rev_spec y j hjd]
        exact absurd (this.trans hy) hx
      · rw [ht] at hTB
        have hph := traceBack_nil hTB
        rw [hpd] at hpend
        have hpo : p.val = o := (Option.some.inj hpend).symm
        rw [hph] at hpos
        exact ⟨p, hpo ▸ ho, by omega, hpos.symm⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreSites
