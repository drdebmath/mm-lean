module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabPortsClean

@[expose] public section

/-!
# Dobrev et al. (2013), R1 (p. 32), Lemma 9 (p. 40): once the non-home places freeze, every port token lies on a link into Bh and nobody is in transit into Bh

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) 28–45 [Dobrev2013Tokens]. Protocol `dobrevProtocol w` (hub #16, repaired by #3112) in the native semantics of `TokenPlaces.lean`. Piece of hub #3307 (`TokensLivelockExploreWakeGrabTail.dobrev_explore_wakegrab_tail`). Same conclusion as
`TokensLivelockGrabPortsClean.dobrev_ports_eventually_bh` (hub #3312) under the weaker hypothesis that only the places
other than the centre of H stop changing (the centre of H may change forever).

Proof (hub #3340). (a) `TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black` (hub #3253, R1
p. 32 with Scheduler fairness: the owner of a token on a safe link returns and takes it in `cs2`)
already assumes only that the places other than `(w.h, none)` freeze; it gives that from some time
on every positive port lies on a link into Bh. (b) As in #3312: an agent in transit into Bh dies at
a later step (`TokensLivelockGrabPortsClean.dies_later`, finite traversal), dead agents stay dead
(`dead_later`), and after the last time at which some agent first is dead nobody can be in transit
into Bh. Only finiteness of the team is used, no bound on deaths.

| Source | Lean name | Status |
|---|---|---|
| R1 (p. 32), Lemma 9 (p. 40): port tokens eventually only on links into Bh, no agent eventually in transit into Bh | `dobrev_ports_eventually_bh_nonhome` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockPortsCleanNonHome
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- **R1 (p. 32), Lemma 9 (p. 40): port tokens eventually only on links into Bh, nobody in
transit into Bh, when only the non-home places freeze.** For the protocol `dobrevProtocol w`
with the team of `delta w + 1` agents, a black hole `b ≠ w.h`, an execution `e` satisfying
`Scheduler` (finite traversal and finite wakeup, p. 31), and the hypothesis `hother` that from
some time on every place `z` other than the centre `(w.h, none)` of H keeps its token count
(the centre of H may change forever), there is a time `T` from which on, at every `t ≥ T`:
1. every port place `(x, some p)` whose link leads to a node other than `b`
   (`w.G.nbr x p ≠ b`) holds no token; and
2. no agent `j` with status `.transit p` is on a link into `b`
   (`w.G.nbr (pos j) p ≠ b`).
Item 1 is `TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black` (hub #3253), whose
hypothesis is exactly `hother`, read contrapositively (a positive port lies on a link into `b`).
Item 2 repeats the argument of `TokensLivelockGrabPortsClean.dobrev_ports_eventually_bh`
(hub #3312): each agent `j` that is ever dead is dead at a time `dt j` (an arbitrary time for an
agent that never dies); after `max T1 (Finset.univ.sup dt)`, an agent in transit into `b` would
die later (`TokensLivelockGrabPortsClean.dies_later`), so it is dead at `dt j ≤ t` and hence at `t`
(`TokensLivelockGrabPortsClean.dead_later`), contradicting its transit status. Only finiteness of
the team is used, no bound on the number of deaths. Piece of hub #3307
(`TokensLivelockExploreWakeGrabTail.dobrev_explore_wakegrab_tail`). -/
theorem dobrev_ports_eventually_bh_nonhome (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hother : ∃ T, ∀ t, T ≤ t → ∀ z : Fin w.n × Place w.D, z ≠ (w.h, none) →
      (e.config (t+1)).resources.places z = (e.config t).resources.places z) :
    ∃ T, ∀ t, T ≤ t →
      (∀ (x : Fin w.n) (p : Fin w.D), w.G.nbr x p ≠ b →
        (e.config t).resources.places (x, some p) = 0) ∧
      (∀ j p, (e.config t).agents.status j = .transit p →
        w.G.nbr ((e.config t).agents.pos j) p ≠ b) := by
  classical
  obtain ⟨T1, hT1⟩ :=
    TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black w b hb e hs hother
  have key : ∀ j : Fin (delta w + 1), ∃ s, (∃ t, (e.config t).agents.status j = .dead) →
      (e.config s).agents.status j = .dead := by
    intro j
    by_cases h : ∃ t, (e.config t).agents.status j = .dead
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose dt hdt using key
  refine ⟨max T1 (Finset.univ.sup dt), fun t ht => ⟨?_, ?_⟩⟩
  · intro x p hxp
    by_contra hne
    exact hxp (hT1 t (le_trans (le_max_left _ _) ht) x p (Nat.pos_of_ne_zero hne))
  · intro j p htr hbh
    obtain ⟨u, _, hdead⟩ := TokensLivelockGrabPortsClean.dies_later e hs t j p htr hbh
    have hdj := hdt j ⟨u + 1, hdead⟩
    have hle : dt j ≤ t :=
      le_trans (Finset.le_sup (f := dt) (Finset.mem_univ j)) (le_trans (le_max_right _ _) ht)
    have h2 := TokensLivelockGrabPortsClean.dead_later e (dt j) j hdj (t - dt j)
    rw [Nat.add_sub_cancel' hle, htr] at h2
    cases h2

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockPortsCleanNonHome
