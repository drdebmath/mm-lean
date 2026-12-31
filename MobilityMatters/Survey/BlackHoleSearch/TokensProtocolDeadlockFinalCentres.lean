module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockCentreSites

@[expose] public section

/-!
# Dobrev token protocol: tokens in a node centre lie only at H and the storerooms (hub #3145 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013): rule R2 (p. 33, a token is put in the centre only at H or at a storeroom),
Alg. 4 lines 3–10 (p. 36, `vSr`), Alg. 6 line 4 (p. 37, `sus0` at H) and Alg. 7 (p. 37, `wk1` at the
primary storeroom). Used by `dobrev_stuck_impossible` (TokensProtocolDeadlockFinal.lean).

Proof: induction on `Reachable`. The initial configuration has no token in any centre; delays,
deaths and takes never raise a centre count; a step that raises the centre count of `x ≠ H` is a
centre put at `x`, which the step-level locality argument of `TokensLivelockCentreSites`
(the core rule's centre puts, `memReach_centre_put`, located by `dobrev_trace_sound`) places at
the neighbour of H through port `0` or `1`.

| source | Lean name | status |
|---|---|---|
| p. 33 R2, pp. 36–37 Alg. 4, 6, 7: centre tokens only at H, Sr1, Sr2 | `dobrev_centre_token_sites` | PROVED (standard axioms only) |
| R2 per step: a step from a reachable configuration that raises the centre count of `x ≠ H` puts at `nbr H q`, `q < 2` | `dobrev_centre_put_site_step` | PROVED (same argument as `TokensLivelockCentreSites.dobrev_nonhome_centre_put_site`, for a single `Step`) |
| centre puts of core-rule memories | `TokensLivelockCentreMemReach.memReach_centre_put` (hub #3246) | imported (PROVED) |
| reachable agent states are `MemReach` | `TokensLivelockCentreReach.dobrev_states_memReach` (hub #3247) | imported (PROVED) |
| every node has at least two ports | `TokensPortsInv.degree_two_le` (hub #3230) | imported (PROVED) |
| the trace leads back to H | `TokensProtocolTraceSound.dobrev_trace_sound` | imported |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- (R2, p. 33, per step.) A step from a reachable configuration that raises the number of
tokens in the centre of `x ≠ H` is a centre put at a storeroom: `x` is the neighbour of H
through port `0` or `1`. -/
theorem dobrev_centre_put_site_step (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c d : Configuration w (delta w + 1)} {i : Fin (delta w + 1)} {dd : Bool}
    (hreach : Reachable b (dobrevProtocol w) c) (hstep : Step b (dobrevProtocol w) c d i dd)
    (x : Fin w.n) (hx : x ≠ w.h)
    (hput : c.resources.places (x, none) < d.resources.places (x, none)) :
    ∃ j : Fin w.D, j.val < 2 ∧ j.val < w.G.degree w.h ∧ x = w.G.nbr w.h j := by
  have hd2 := TokensPortsInv.degree_two_le w w.h
  cases hstep with
  | delay => exact absurd hput (lt_irrefl _)
  | death => exact absurd hput (lt_irrefl _)
  | node _ r hen hch _ =>
    rw [compute_resources] at hput
    obtain ⟨hop, hpos⟩ := TokensLivelockCentreSites.put_site_of_chosen hch hput
    have hcore := TokensLivelockCentreSites.core_put_of_rule w _ _ hop
    cases hdec : Encodable.decode (α := Mem) (c.agents.state i) with
    | none => simp [coreRule, hdec] at hcore
    | some m =>
      have hR := TokensLivelockCentreReach.dobrev_states_memReach w b hb hreach i m hdec
      have hTS := (TokensProtocolTraceSound.dobrev_trace_sound w b hb hreach i m hdec).1 hen.1
      rw [hpos] at hTS
      rcases TokensLivelockCentreMemReach.memReach_centre_put w.n (delta w) hR _ hdec _ hcore
        with h0 | ⟨ht, o, ho, hpd⟩
      · rw [h0] at hTS
        exact absurd (TokensLivelockCentreSites.traceBack_nil hTS) hx
      · rcases TokensLivelockCentreSites.arrive_trace_one _ m ht o hpd with h0 | ⟨en, h1⟩
        · rw [h0] at hTS
          exact absurd (TokensLivelockCentreSites.traceBack_nil hTS) hx
        · rw [h1] at hTS
          obtain ⟨y, j, hj, hjd, hxj, _, hy⟩ := TokensLivelockCentreSites.traceBack_one hTS
          subst hy
          exact ⟨j, hj ▸ ho, hjd, hxj.symm⟩
  | arrival _ p tail htr _ hsafe r hch _ =>
    rw [compute_resources] at hput
    obtain ⟨hop, hpos⟩ := TokensLivelockCentreSites.put_site_of_chosen hch hput
    have hcore := TokensLivelockCentreSites.core_put_of_rule w _ _ hop
    rw [TokensLivelockCentreSites.delivered_state] at hcore
    cases hdec : Encodable.decode (α := Mem) (c.agents.state i) with
    | none => simp [coreRule, hdec] at hcore
    | some m =>
      have hR := TokensLivelockCentreReach.dobrev_states_memReach w b hb hreach i m hdec
      obtain ⟨hpend, hTB⟩ :=
        (TokensProtocolTraceSound.dobrev_trace_sound w b hb hreach i m hdec).2 p htr
      rcases TokensLivelockCentreMemReach.memReach_centre_put w.n (delta w) hR _ hdec _ hcore
        with h0 | ⟨ht, o, ho, hpd⟩
      · obtain ⟨s1, hs1⟩ := TokensLivelockCentreSites.arrive_nil_pop _ m _ _ hpend
          (TokensLivelockCentreSites.delivered_entry c b i p hsafe) h0
        rw [hs1] at hTB
        obtain ⟨y, j, _, hjd, hnb, hrev, hy⟩ := TokensLivelockCentreSites.traceBack_one hTB
        have hpj : p = w.G.rev y j := Fin.ext hrev.symm
        have : x = y := by
          rw [← hpos, ← hnb, hpj, w.G.rev_spec y j hjd]
        exact absurd (this.trans hy) hx
      · rw [ht] at hTB
        have hph := TokensLivelockCentreSites.traceBack_nil hTB
        rw [hpd] at hpend
        have hpo : p.val = o := (Option.some.inj hpend).symm
        rw [hph] at hpos
        exact ⟨p, hpo ▸ ho, by omega, hpos.symm⟩

/-- (R2, p. 33; Alg. 4 l. 3–10, p. 36; Alg. 6 l. 4 and Alg. 7, p. 37.) On every reachable
configuration a token lies in the centre of a node only at the homebase H or at a storeroom
(the neighbour of H through port `0` or `1`). -/
theorem dobrev_centre_token_sites (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    {c : Configuration w (delta w + 1)} (h : Reachable b (dobrevProtocol w) c) (x : Fin w.n)
    (hx : 0 < c.resources.places (x, none)) :
    x = w.h ∨ ∃ q : Fin w.D, q.val < 2 ∧ q.val < w.G.degree w.h ∧ x = w.G.nbr w.h q := by
  induction h with
  | initial => simp [TokenPlaces.initial] at hx
  | @next c1 d1 i1 dd1 hr hs ih =>
    by_cases hxh : x = w.h
    · exact Or.inl hxh
    · rcases lt_or_ge (c1.resources.places (x, none)) (d1.resources.places (x, none))
        with hlt | hle
      · exact Or.inr (dobrev_centre_put_site_step w b hb hr hs x hxh hlt)
      · exact ih (lt_of_lt_of_le hx hle)

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolDeadlock
