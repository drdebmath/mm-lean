module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43), Grab-Token (Alg. 5, p. 36): the token count leaves a centre token (pure counting)

Piece of hub #3255 (`TokensLivelockDepGrab.dobrev_grab_departures_stop`), which is proved from
this stub and its three siblings. Source: Dobrev, Flocchini, Kralovic, Santoro, TCS 472 (2013)
[Dobrev2013Tokens]. Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired
by #3112) in the native semantics of `TokenPlaces.lean`.

Pure counting on one configuration, no protocol: `liveInventory` splits into centre tokens, port
tokens (all on links into Bh by `hports`) and carried tokens of live agents (at most one each,
none for `i`); doomed = dead by `hnotr`; dead + live = `k`. So the centre tokens are at least
`k - (dead) - (live - 1) = 1`. Use `Fintype.sum_prod_type`, `Fintype.sum_option`,
`Finset.sum_filter`, `Finset.filter_card_add_filter_neg_card_eq_card`.

| Source | Lean name | Status |
|---|---|---|
| Lemma 14 (p. 43), token count: tokens = agents; with all port tokens on links into Bh, one per doomed agent, a live empty-handed agent leaves a token on some centre | `centre_token_of_count` | PROVED (pure counting over one configuration; the hypotheses are supplied by the sibling pieces of #3255) |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabCount
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **Token count leaves a centre token** (Dobrev et al. 2013, Lemma 14, p. 43, the counting
step inside Grab-Token, Alg. 5, p. 36). Pure counting on one configuration `c` of `k` agents with
black hole at node `b`; no protocol and no execution enter.

Hypotheses, as the consumers (`TokensLivelockDepGrab`, `TokensLivelockExploreWakeGrabTail`)
supply them:
* `hbal`: token balance, live tokens (on places, plus carried by agents that are not dead) plus
  lost tokens equal `k` (one token per agent initially; `live_total`, `wg_live_total` in the consumers);
* `hcarry`: every agent carries at most one token (`execution_one_carried_token`);
* `hown`: the lost tokens plus the tokens on ports `(x, some p)` whose link leads into `b`
  (`w.G.nbr x p = b`) number at most the doomed agents, i.e. those dead or in transit on a link
  into `b` (`dobrev_bh_port_tokens_le_doomed`);
* `hports`: every port token lies on a link into `b` (no token on a port `(x, some p)` with
  `w.G.nbr x p ≠ b`);
* `hnotr`: no agent is in transit on a link into `b`, so the doomed agents are exactly the dead
  ones;
* `i` is not dead (`hi`) and carries no token (`hi0`).

Conclusion: some node centre `(x, none)` holds a token. Proof: if every centre is empty, all
placed tokens are port tokens on links into `b` (`hports`); with `hown` and `hnotr` they and the
lost tokens are at most the dead agents, the live carried tokens are at most the live agents
other than `i` (`hcarry`, `hi0`), so the total is at most `k - 1`, contradicting `hbal`. -/
theorem centre_token_of_count (w : GraphInst) (b : Fin w.n) {k : ℕ} (c : Configuration w k)
    (hbal : liveInventory c + c.resources.lost = k)
    (hcarry : ∀ j, c.resources.carry j ≤ 1)
    (hown : c.resources.lost +
        ∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
          c.resources.places (z.1, some z.2) ≤
      (Finset.univ.filter (fun j => c.agents.status j = .dead ∨
        ∃ p, c.agents.status j = .transit p ∧ w.G.nbr (c.agents.pos j) p = b)).card)
    (hports : ∀ (x : Fin w.n) (p : Fin w.D), w.G.nbr x p ≠ b →
      c.resources.places (x, some p) = 0)
    (hnotr : ∀ j p, c.agents.status j = .transit p → w.G.nbr (c.agents.pos j) p ≠ b)
    (i : Fin k) (hi : c.agents.status i ≠ .dead) (hi0 : c.resources.carry i = 0) :
    ∃ x, 0 < c.resources.places (x, none) := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ x, c.resources.places (x, none) = 0 := fun x => Nat.le_zero.mp (hcon x)
  have hown' := hown.trans (Finset.card_le_card
    (t := Finset.univ.filter (fun j => c.agents.status j = .dead)) (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases hj with h | ⟨p, hp, hb⟩
      · exact h
      · exact absurd hb (hnotr j p hp)))
  have hsplit : (∑ z, c.resources.places z) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin w.n × Fin w.D => w.G.nbr z.1 z.2 = b),
        c.resources.places (z.1, some z.2) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_option, h0, zero_add]
    rw [← Fintype.sum_prod_type' (f := fun x q => c.resources.places (x, some q)),
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs with h
    · rfl
    · exact hports z.1 z.2 h
  classical
  have hb2 : (∑ z, c.resources.places z) +
      (∑ j, if c.agents.status j = .dead then 0 else c.resources.carry j) +
      c.resources.lost = k := by
    have := hbal
    unfold liveInventory at this
    convert this using 3
  have hlive : (∑ j, if c.agents.status j = .dead then 0 else c.resources.carry j) + 1 +
      (Finset.univ.filter (fun j => c.agents.status j = .dead)).card ≤ k := by
    have h1 : ∀ j, (if c.agents.status j = .dead then 0 else c.resources.carry j) +
        (if j = i then 1 else 0) + (if c.agents.status j = .dead then 1 else 0) ≤ 1 := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hi, hi0]
      · have := hcarry j; split_ifs <;> omega
    have h2 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h1 j)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    convert (show _ ≤ k from h2) using 2
    rw [Finset.card_filter]
  rw [hsplit] at hb2
  omega

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabCount
