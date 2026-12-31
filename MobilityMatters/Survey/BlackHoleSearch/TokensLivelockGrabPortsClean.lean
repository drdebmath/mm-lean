module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation
public import MobilityMatters.Survey.BlackHoleSearch.TokensLivelockSuspendPorts

@[expose] public section

/-!
# Dobrev et al. (2013), Lemma 14 (p. 43), Grab-Token (Alg. 5, p. 36): eventually every port token lies on a link into the black hole and no agent is on such a link

Piece of hub #3255 (`TokensLivelockDepGrab.dobrev_grab_departures_stop`), which is proved from
this stub and its three siblings. Source: Dobrev, Flocchini, Kralovic, Santoro, TCS 472 (2013)
[Dobrev2013Tokens]. Protocol `TokensProtocolImplementation.dobrevProtocol w` (hub #16 as repaired
by #3112) in the native semantics of `TokenPlaces.lean`.

Proof (hub #3312). (a) Frozen places freeze in particular every place other than the centre of
H, so `TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black` (hub #3253, R1 p. 32: the
owner of a token on a safe link returns and takes it in `cs2`, by Scheduler fairness) gives that
from some time on every positive port lies on a link into Bh. (b) An agent in transit on a link
into Bh keeps that status until it is selected (`TokensLivelockSuspendPorts.other_fields`); the
Scheduler selects it (finite traversal), and the only step then possible is the `death` step
(`transit_bh_step`). Dead agents stay dead (`dead_step`, `dead_later`). Each of the finitely many
agents that ever dies is dead from some time on; after the largest of these times an agent in
transit into Bh would die later although it is already dead, a contradiction. No bound on the
number of deaths (Corollary 1) is needed, only that the team is finite.

| Source | Lean name | Status |
|---|---|---|
| R1 (p. 32) with Scheduler fairness: the owner retakes a port token on a safe link (cs1/cs2); finitely many deaths | `dobrev_ports_eventually_bh` | PROVED |
| model: an agent selected in transit on a link into Bh dies | `transit_bh_step` | PROVED |
| model: dead agents stay dead | `dead_step`, `dead_later` | PROVED |
| p. 31 finite traversal: an agent in transit into Bh dies later | `dies_later` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabPortsClean
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- A step of an agent in transit on a link into the black hole is its death. -/
theorem transit_bh_step {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : Protocol w}
    {c d : Configuration w k} {j : Fin k} {dth : Bool} {p : Fin w.D}
    (hs : Step b P c d j dth) (htr : c.agents.status j = .transit p)
    (hbh : w.G.nbr (c.agents.pos j) p = b) : d.agents.status j = .dead := by
  cases hs with
  | delay _ _ notTransit => exact absurd htr (notTransit p)
  | node _ r enabled _ _ =>
    have h1 := enabled.1
    rw [htr] at h1
    cases h1
  | arrival _ p' tail transit _ safe _ _ _ =>
    rw [htr] at transit
    cases transit
    exact absurd hbh safe
  | death _ p' tail transit fifo black =>
    simp [destroy, delivered, arriveStep, net, black]

/-- A dead agent stays dead in one step. -/
theorem dead_step {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : Protocol w}
    {c d : Configuration w k} {i j : Fin k} {dth : Bool}
    (hs : Step b P c d j dth) (hi : c.agents.status i = .dead) : d.agents.status i = .dead := by
  by_cases hij : i = j
  · subst hij
    cases hs with
    | delay => exact hi
    | node _ r enabled _ _ =>
      have h1 := enabled.1
      rw [hi] at h1
      cases h1
    | arrival _ p tail transit _ _ _ _ _ =>
      rw [hi] at transit
      cases transit
    | death _ p tail transit _ _ =>
      rw [hi] at transit
      cases transit
  · rw [(TokensLivelockSuspendPorts.other_fields hs hij).2.1]
    exact hi

/-- Dead agents stay dead along an execution: if agent `i` has status `.dead` in configuration
`t` of the execution `e` (any protocol `P`, team size `k`, black hole `b`), then it has status
`.dead` in every later configuration `t + u`. Induction on `u` with `dead_step` applied to the
step `e.next (t + u)`; no scheduler hypothesis is needed. Used in `dobrev_ports_eventually_bh`
to carry the death time `dt j` of an agent forward to any `t ≥ dt j`. -/
theorem dead_later {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : Protocol w}
    (e : Execution w k b P) (t : ℕ) (i : Fin k) (hi : (e.config t).agents.status i = .dead) :
    ∀ u, (e.config (t + u)).agents.status i = .dead := by
  intro u
  induction u with
  | zero => exact hi
  | succ u ih => exact dead_step (e.next (t + u)) ih

/-- Finite traversal (p. 31): an agent in transit on a link into Bh dies at a later step. -/
theorem dies_later {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : Protocol w}
    (e : Execution w k b P) (hs : Scheduler e) (t : ℕ) (j : Fin k) (p : Fin w.D)
    (htr : (e.config t).agents.status j = .transit p)
    (hbh : w.G.nbr ((e.config t).agents.pos j) p = b) :
    ∃ u, t ≤ u ∧ (e.config (u + 1)).agents.status j = .dead := by
  obtain ⟨u, hu, hsu, hQ⟩ := TokensLivelockSuspendPorts.first_selection
    (fun s => (e.config s).agents.status j = .transit p ∧
      (e.config s).agents.pos j = (e.config t).agents.pos j) e.selected j t ⟨htr, rfl⟩
    (fun v hv hQ => by
      obtain ⟨_, a2, a3, _⟩ := TokensLivelockSuspendPorts.other_fields (e.next v) (Ne.symm hv)
      exact ⟨a2.trans hQ.1, a3.trans hQ.2⟩)
    (by obtain ⟨u, hu, hsu, _⟩ := hs.1 t j p htr; exact ⟨u, hu, hsu⟩)
  have hst := e.next u
  rw [hsu] at hst
  exact ⟨u, hu, transit_bh_step hst hQ.1 (by rw [hQ.2]; exact hbh)⟩

/-- **Lemma 14 (p. 43), port part, for Grab-Token (Alg. 5, p. 36).** For the protocol
`dobrevProtocol w` with the team of `delta w + 1` agents, a black hole `b ≠ w.h`, an execution
`e` satisfying `Scheduler` (finite traversal and finite wakeup, p. 31), and the hypothesis
`hplaces` that from some time on no place (node centre or port, at any node) changes its token
count, there is a time `T` from which on, at every `t ≥ T`:
1. every port place `(x, some p)` whose link leads to a node other than `b`
   (`w.G.nbr x p ≠ b`) holds no token; and
2. no agent is in transit (status `.transit p` at its position) on a link into `b`.
Item 1 comes from `TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black` (hub #3253),
whose hypothesis (every place other than the centre `(w.h, none)` of H frozen) follows from
`hplaces`. Item 2: each agent `j` that is ever dead is dead from a time `dt j` on (an
arbitrary time for an agent that never dies); after `Finset.univ.sup dt`, an agent in transit into `b` would
die later (`dies_later`) and hence be dead already now (`dead_later`), contradicting its
transit status. Only finiteness of the team is used, no bound on the number of deaths. -/
theorem dobrev_ports_eventually_bh (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h)
    (e : Execution w (delta w + 1) b (dobrevProtocol w)) (hs : Scheduler e)
    (hplaces : ∃ T, ∀ t, T ≤ t →
      (e.config (t+1)).resources.places = (e.config t).resources.places) :
    ∃ T, ∀ t, T ≤ t →
      (∀ (x : Fin w.n) (p : Fin w.D), w.G.nbr x p ≠ b →
        (e.config t).resources.places (x, some p) = 0) ∧
      (∀ j p, (e.config t).agents.status j = .transit p →
        w.G.nbr ((e.config t).agents.pos j) p ≠ b) := by
  classical
  obtain ⟨T1, hT1⟩ := TokensLivelockSuspendPorts.dobrev_frozen_port_tokens_black w b hb e hs
    (by
      obtain ⟨T, hT⟩ := hplaces
      exact ⟨T, fun t ht z _ => by rw [hT t ht]⟩)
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
    obtain ⟨u, _, hdead⟩ := dies_later e hs t j p htr hbh
    have hdj := hdt j ⟨u + 1, hdead⟩
    have hle : dt j ≤ t :=
      le_trans (Finset.le_sup (f := dt) (Finset.mem_univ j)) (le_trans (le_max_right _ _) ht)
    have h2 := dead_later e (dt j) j hdj (t - dt j)
    rw [Nat.add_sub_cancel' hle, htr] at h2
    cases h2

end MobilityMatters.Survey.BlackHoleSearch.TokensLivelockGrabPortsClean
