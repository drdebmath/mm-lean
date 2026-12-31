module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyRank

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 11 (p. 41), moves within Verify

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens], Alg. 4
(p. 36) and Lemma 11 (p. 41). Finite form used by #3138: once every place other than the
centre of H is frozen and no agent acquires a fresh Verify continuation (`Fr.exAfter`), only
finitely many departures keep such a continuation.

Proof: the rank `μ` of `TokensLivelockVerifyRank.dobrev_verify_rank` (lexicographic, six natural
components) never increases on a frozen event for an agent that keeps its continuation, and
strictly decreases at its departures. By `hentry` the continuation, once lost, never returns, so
for each agent the rank is antitone from the cut-off on; well-founded descent gives a last
departure per agent, and the maximum over the `Δ + 1` agents is the cut-off. Waiting is never
assumed to end; the scheduler hypothesis is not used.

Role: this is the Verify half of Lemma 11. `TokensProtocolLivelockCore.dobrev_finitely_many_ops_and_moves`
(Lemmas 11-14, pp. 41-43) uses it to rule out a departing agent that still carries `Fr.exAfter`; with
the Explore half (`TokensLivelockExploreTail.dobrev_explore_tail`) and the other-departures half
(`TokensLivelockMainTail.dobrev_other_departures_stop`) no agent is in transit after a cut-off.

Notation: a place is a node's centre `(x, none)` or its port `(x, some q)`; `w.h` is the black hole;
`delta w` is the maximum degree of `w`, so the execution runs `Δ + 1 = delta w + 1` agents.

| Source | Lean name | Status |
|---|---|---|
| Lemma 11 (p. 41), moves within Verify | `dobrev_verify_departures_stop` | PROVED (uses `TokensLivelockVerifyRank.dobrev_verify_rank`, #3249, and the shape lemma of #3248, both proved) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyTail
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Lemma 11 (p. 41): only finitely many Verify departures keep the continuation.** In an
execution `e` of the Dobrev protocol on `w` with `delta w + 1` agents started at `b`, where `w.h` is
the black hole and `b ≠ w.h`, suppose that eventually

* `hother`: every place token outside the black hole's centre `(w.h, none)` stays put, i.e. the board
  is frozen at all other places (no token is put down or taken back at a node's centre or port);
* `hentry`: no agent acquires the Verify continuation `Fr.exAfter` afresh: if `Fr.exAfter` is on an
  agent's stack at `t + 1` then it was already there at `t`, so once lost it never returns.

Then from some time `T` on, an agent that departs -- the agent `e.selected t` has status `.transit p`
at `t + 1` -- does not carry `Fr.exAfter`: every decoded memory `m` of that agent at `t + 1`
satisfies `Fr.exAfter ∉ m.stk`. Only finitely many departures keep the continuation, which is what
`TokensProtocolLivelockCore.dobrev_finitely_many_ops_and_moves` needs to show that eventually no
agent is in transit.

Proof: the six-component lexicographic rank `μ` of `TokensLivelockVerifyRank.dobrev_verify_rank`
never increases on a frozen event for an agent that carries `Fr.exAfter` before and after the event,
and strictly decreases at that agent's own departure. By `hentry`, carrying `Fr.exAfter` is
antitone, so `μ` is antitone from the cut-off on; well-founded descent on `μ (e.config s) i` gives
each agent a time after which it never departs keeping the continuation, and the maximum over the
`Δ + 1` agents is the cut-off. The scheduler hypothesis `hs` is not used (waiting is never assumed
to end); `w`, `b` and `hb` only fix the model. -/
theorem dobrev_verify_departures_stop (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hother : ∃ T, ∀ t, T ≤ t → ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      (e.config (t+1)).resources.places z = (e.config t).resources.places z)
    (hentry : ∃ T, ∀ t, T ≤ t → ∀ i m,
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state i) = some m →
      Fr.exAfter ∈ m.stk →
      ∃ m₀ : Mem, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m₀ ∧
        Fr.exAfter ∈ m₀.stk) :
    ∃ T, ∀ t, T ≤ t → ∀ p m,
      (e.config (t+1)).agents.status (e.selected t) = .transit p →
      Encodable.decode (α := Mem) ((e.config (t+1)).agents.state (e.selected t)) = some m →
      Fr.exAfter ∉ m.stk := by
  clear hs
  obtain ⟨T1, h1⟩ := hother
  obtain ⟨T2, h2⟩ := hentry
  obtain ⟨μ, hμ⟩ := TokensLivelockVerifyRank.dobrev_verify_rank w b hb
  set T0 := max T1 T2
  -- `VA t i`: agent `i` carries a Verify continuation at time `t`
  let VA : ℕ → Fin (delta w + 1) → Prop := fun t i =>
    ∃ m : Mem, Encodable.decode (α := Mem) ((e.config t).agents.state i) = some m ∧
      Fr.exAfter ∈ m.stk
  -- `bad t i`: agent `i` departs at `t` keeping the continuation
  let bad : ℕ → Fin (delta w + 1) → Prop := fun t i =>
    e.selected t = i ∧ (∃ p, (e.config (t+1)).agents.status i = .transit p) ∧ VA (t+1) i
  have hback : ∀ i s, T0 ≤ s → VA (s+1) i → VA s i := by
    intro i s hs ⟨m, hm, hx⟩
    exact h2 s (le_trans (le_max_right _ _) hs) i m hm hx
  have hdown : ∀ i s n, T0 ≤ s → VA (s+n) i → VA s i := by
    intro i s n hs
    induction n with
    | zero => exact id
    | succ n ih => intro h; exact ih (hback i (s+n) (le_trans hs (Nat.le_add_right _ _)) h)
  have hstep : ∀ i s, T0 ≤ s → VA (s+1) i →
      μ (e.config (s+1)) i ≤ μ (e.config s) i ∧ (bad s i → μ (e.config (s+1)) i < μ (e.config s) i) := by
    intro i s hs hva
    have := hμ (e.config s) (e.config (s+1)) (e.selected s) i (e.death s)
      (execution_reachable e s) (e.next s) (h1 s (le_trans (le_max_left _ _) hs))
      (hback i s hs hva) hva
    refine ⟨this.1, ?_⟩
    rintro ⟨hsel, ⟨p, hp⟩, _⟩
    exact this.2 hsel p hp
  have hanti : ∀ i s n, T0 ≤ s → VA (s+n) i → μ (e.config (s+n)) i ≤ μ (e.config s) i := by
    intro i s n hs
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro h
      have hn : T0 ≤ s + n := le_trans hs (Nat.le_add_right _ _)
      exact le_trans (hstep i (s+n) hn h).1 (ih (hback i (s+n) hn h))
  -- per agent: finitely many bad events, by well-founded descent of `μ`
  have hfin : ∀ i, ∃ Ti, ∀ t, Ti ≤ t → ¬ bad t i := by
    intro i
    have key : ∀ a, ∀ s, T0 ≤ s → μ (e.config s) i = a → ∃ Ti, ∀ t, Ti ≤ t → ¬ bad t i := by
      intro a
      induction a using WellFoundedLT.induction with
      | _ a ih =>
        intro s hs ha
        by_cases hall : ∀ t, s ≤ t → ¬ bad t i
        · exact ⟨s, hall⟩
        · push Not at hall
          obtain ⟨t, hst, hbad⟩ := hall
          obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
          have hva : VA (s+n+1) i := hbad.2.2
          have hlt := (hstep i (s+n) (le_trans hs (Nat.le_add_right _ _)) hva).2 hbad
          have hle := hanti i s n hs (hback i (s+n) (le_trans hs (Nat.le_add_right _ _)) hva)
          exact ih _ (ha ▸ lt_of_lt_of_le hlt hle) (s+n+1)
            (le_trans hs (by omega)) rfl
    exact key _ T0 le_rfl rfl
  choose Ti hTi using hfin
  refine ⟨max T0 (Finset.univ.sup Ti), ?_⟩
  intro t ht p m hp hm hx
  have hle : Ti (e.selected t) ≤ t :=
    le_trans (Finset.le_sup (Finset.mem_univ _)) (le_trans (le_max_right _ _) ht)
  exact hTi _ t hle ⟨rfl, ⟨p, hp⟩, ⟨m, hm, hx⟩⟩

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockVerifyTail
