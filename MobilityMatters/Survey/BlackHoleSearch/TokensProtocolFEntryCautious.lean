module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFaithful
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFMovesFlagged
public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFHomeFlags

@[expose] public section

/-!
# Lemma 9, first half (p. 40), for the paper-faithful protocol `dobrevProtocolF` (hub #3361 split)

Source: Dobrev, Flocchini, Královič, Santoro, *Exploring an unknown dangerous graph using tokens*,
TCS 472 (2013) 28–45: R1 (p. 32, cautious step), Lemma 8 and the proof of Lemma 9 (p. 40): an
agent enters a link into the black hole only by a cautious step, which puts its token on that
empty port. Protocol: `TokensProtocolFaithful.dobrevProtocolF` (accepted #3354: #16/#3112 + R-A +
R-6'). The same fact for the accepted `dobrevProtocol` was the cancelled #3140/#3216 stub; do not
import those files. Suggested route: the R-G stack grammar of `TokensInterpreterGoodIni`
(accepted #3352), re-proved for `step1F`/`r4autoF` where they differ (`grab3`, `r4go`,
`inhibitF`), and the frame-by-frame list of `go` replies.

| source | Lean name | status |
|---|---|---|
| R1 p. 32, Lemma 9 proof p. 40 | `dobrevF_bh_entry_cautious` | PROVED (from `TokensProtocolFMovesFlagged.dobrevF_node_move_flagged`, `dobrevF_arrival_move_flagged`: a move into Bh is the cautious step or a flagged storeroom move from H, #3364; and `TokensProtocolFHomeFlags.dobrevF_home_flag_move_safe`: flagged moves from H are safe, #3365; both sorry-free; standard axioms only) |
| R1 p. 32 token bookkeeping: the guard-checked put of a cautious step lands on an empty port and leaves one token | `dobrevF_put_on_empty`, `cautious_tokensF` | PROVED |
| native semantics: a computation keeps the node and sets the agent's state and status | `afterAct_transit_go`, `compute_pos_eq`, `compute_status_self`, `compute_state_self` | PROVED (copied from the cancelled `TokensProtocolCautiousEntry`, not imported) |

Proof: a node or arrival step leaves the agent at its node and in transit on `p` only through
`go p` with `p` valid. By the first stub the reply is the cautious put on `p` (then the put is on
an empty place by the guard, and `Chosen` writes `0 + 1` there), or it is a flagged move from H;
the second stub, applied to the configuration after the step (reachable, agent in transit on `p`
from H with that memory), excludes a flagged move into Bh. A delay keeps the agent out of
transit; a death step has flag `true`.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFEntryCautious
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolFaithful

/-- `afterAct` puts the agent in transit only through a `go` over a valid port. -/
theorem afterAct_transit_go {w : GraphInst} (y : Fin w.n) (a : Action w.D) (p : Fin w.D)
    (h : afterAct (net w.G) y a = .transit p) : a = .go p ∧ p.val < w.G.degree y := by
  cases a with
  | wait => simp [afterAct] at h
  | stop out => simp [afterAct] at h
  | go q =>
    simp only [afterAct] at h
    split at h
    · cases h; exact ⟨rfl, by simpa [net] using ‹_›⟩
    · cases h

/-- A computation step does not move the agent: the positions of all agents after `compute c i r a` are those of `c`. -/
theorem compute_pos_eq {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : TokenPlaces.Reply w) : (compute c i r a).agents.pos = c.agents.pos := by
  unfold compute
  split <;> (try split) <;> rfl

/-- After `compute c i r a`, the status of agent `i` is `afterAct` of the reply's action at the agent's current node (so `go p` over a valid port puts it in transit on `p`). -/
theorem compute_status_self {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : TokenPlaces.Reply w) :
    (compute c i r a).agents.status i = afterAct (net w.G) (c.agents.pos i) a.action := by
  have : (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
    unfold compute
    split <;> (try split) <;> rfl
  rw [this, Function.update_self]

/-- After `compute c i r a`, the memory state of agent `i` is the state `a.state` carried by the reply. -/
theorem compute_state_self {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : TokenPlaces.Reply w) :
    (compute c i r a).agents.state i = a.state := by
  have : (compute c i r a).agents.state = Function.update c.agents.state i a.state := by
    unfold compute
    split <;> (try split) <;> rfl
  rw [this, Function.update_self]

open TokensProtocolImplementation in
/-- The guard: a put requested by `dobrevProtocolF` is on an empty place. -/
theorem dobrevF_put_on_empty (w : GraphInst) (s : ℕ) (v : LocalView w.D) (p : Place w.D)
    (h : ((dobrevProtocolF w).rule s v).operation = some (true, p)) : v.tokens p = 0 := by
  have hk : opOK v ((dobrevProtocolF w).rule s v).operation = true := by
    rw [dobrevProtocolF_uniform]
    exact guard_opOK _ _ _
  rw [h] at hk
  simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact hk.2

/-- The cautious put of R1 at node `y` on a view showing the resources `r0` at `y`: the port was
empty and holds one token after. -/
theorem cautious_tokensF {w : GraphInst} {k : ℕ} (r0 r : Resources w k) (i : Fin k)
    (y : Fin w.n) (s : ℕ) (v : LocalView w.D) (htok : ∀ q, v.tokens q = r0.places (y, q))
    (p : Fin w.D) (hop : ((dobrevProtocolF w).rule s v).operation = some (true, some p))
    (hch : Chosen r0 r i y ((dobrevProtocolF w).rule s v).operation) :
    r0.places (y, some p) = 0 ∧ r.places (y, some p) = 1 := by
  have hz : r0.places (y, some p) = 0 := by
    rw [← htok]; exact dobrevF_put_on_empty w s v (some p) hop
  rw [hop] at hch
  obtain ⟨_, _, hr⟩ := hch
  subst hr
  refine ⟨hz, ?_⟩
  simp [replace, hz]

/-- **R1 (p. 32) and Lemma 9, first half (p. 40)** for `dobrevProtocolF`: on a reachable
configuration, a node or arrival step after which the selected agent is in transit on a link into
the black hole is a cautious step: the port was empty before the step and holds one token after. -/
theorem dobrevF_bh_entry_cautious (w : GraphInst) (b : Fin w.n) (hb : b ≠ w.h) {k : ℕ}
    {c d : Configuration w k} {i : Fin k} (hc : Reachable b (dobrevProtocolF w) c)
    (hs : Step b (dobrevProtocolF w) c d i false) {p : Fin w.D}
    (ht : d.agents.status i = .transit p) (hbh : w.G.nbr (d.agents.pos i) p = b) :
    c.resources.places (d.agents.pos i, some p) = 0 ∧
      d.resources.places (d.agents.pos i, some p) = 1 := by
  have hd : Reachable b (dobrevProtocolF w) d := Reachable.next hc hs
  cases hs with
  | delay _ _ notTransit => exact absurd ht (notTransit p)
  | node _ r en hch hchg =>
    have hpos := compute_pos_eq c i r ((dobrevProtocolF w).rule (c.agents.state i) (localView c i))
    rw [hpos] at hbh ⊢
    have ht' := ht
    rw [compute_status_self] at ht'
    obtain ⟨hgo, hlt⟩ := afterAct_transit_go _ _ p ht'
    rcases TokensProtocolFMovesFlagged.dobrevF_node_move_flagged w b hb hc en p hgo hlt hbh with
      hop | ⟨hh, m', hm', hf⟩
    · rw [compute_resources]
      exact cautious_tokensF c.resources r i _ _ (localView c i) (fun _ => rfl) p hop hch
    · exfalso
      refine TokensProtocolFHomeFlags.dobrevF_home_flag_move_safe w b hb hd i m' p
        (by rw [compute_state_self]; exact hm') ht (by rw [hpos]; exact hh) hf ?_
      rw [← hh]; exact hbh
  | arrival _ q tail transit fifo safe r hch hchg =>
    have hpos0 := TokensProtocolImplementation.delivered_pos c b i q safe
    have hpos := compute_pos_eq (delivered c b i q) i r
      ((dobrevProtocolF w).rule ((delivered c b i q).agents.state i)
        (localView (delivered c b i q) i))
    rw [hpos, hpos0] at hbh ⊢
    have ht' := ht
    rw [compute_status_self, hpos0] at ht'
    obtain ⟨hgo, hlt⟩ := afterAct_transit_go _ _ p ht'
    rcases TokensProtocolFMovesFlagged.dobrevF_arrival_move_flagged w b hb hc transit fifo safe
      p hgo hlt hbh with hop | ⟨hh, m', hm', hf⟩
    · rw [compute_resources]
      exact cautious_tokensF c.resources r i _ _ (localView (delivered c b i q) i)
        (fun q' => by
          show c.resources.places ((delivered c b i q).agents.pos i, q') = _; rw [hpos0])
        p hop hch
    · exfalso
      refine TokensProtocolFHomeFlags.dobrevF_home_flag_move_safe w b hb hd i m' p
        (by rw [compute_state_self]; exact hm') ht (by rw [hpos, hpos0]; exact hh) hf ?_
      rw [← hh]; exact hbh

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFEntryCautious
