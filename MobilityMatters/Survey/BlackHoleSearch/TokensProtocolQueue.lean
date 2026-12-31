module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# Queue coherence on every reachable token-place configuration (hub #17 split)

The FIFO queues of `TokenPlaces.Configuration` list exactly the agents in transit on each link
(`TokenPlaces.QueueCoherent`, STATED ONLY in TokenPlaces.lean). Every `Step` of every protocol
preserves it: `compute` appends an agent to the queue of `(pos, p)` exactly when `afterAct` puts
it in transit on `p` (a valid port), `delivered`/`destroy` pop the head that arrives or dies.
Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013) §2, p. 30 (FIFO links).

| source | Lean name | status |
|---|---|---|
| p. 30 FIFO links: the queue of a link is its set of agents in transit | `queueCoherent_of_reachable` | PROVED (any protocol, induction on `Reachable`) |
| (helper) `compute` appends exactly the agent put in transit | `compute_queue`, `compute_agents` | PROVED |
| (helper) a computation from status `.here` preserves coherence | `queueCoherent_compute` | PROVED |
| (helper) popping the FIFO head (arrival or death) preserves coherence | `queueCoherent_pop` | PROVED |
| (helper) every `Step` preserves coherence | `queueCoherent_step` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolQueue
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-- `compute` acts on the agents exactly by `actStep` with the reply's state and action. -/
theorem compute_agents {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).agents =
      actStep (net w.G) ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents i := by
  unfold compute
  split
  · split <;> rfl
  all_goals rfl

/-- `compute` appends `i` to the queue of `(pos i, q)` exactly when its new status is
`.transit q`. -/
theorem compute_queue {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) (z : Fin w.n × Fin w.D) :
    (compute c i r a).queue z = c.queue z ++
      (if z.1 = c.agents.pos i ∧
          afterAct (net w.G) (c.agents.pos i) a.action = .transit z.2 then [i] else []) := by
  rcases a with ⟨op, st, act, wf, out⟩
  cases act with
  | wait => simp [compute, afterAct]
  | stop o => simp [compute, afterAct]
  | go p =>
    by_cases hp : p.val < w.G.degree (c.agents.pos i)
    · have hp' : p.val < (net w.G).degree (c.agents.pos i) := hp
      simp only [compute, afterAct, hp, hp', ite_true]
      by_cases hz : z = (c.agents.pos i, p)
      · subst hz; simp
      · rw [Function.update_of_ne hz, ite_eq_right, List.append_nil]
        rintro ⟨h1, h2⟩
        exact hz (Prod.ext h1 (Status.transit.inj h2).symm)
    · have hp' : ¬ p.val < (net w.G).degree (c.agents.pos i) := hp
      simp [compute, afterAct, hp, hp']

/-- A computation by an agent at a node (status `.here`) preserves queue coherence. -/
theorem queueCoherent_compute {w : GraphInst} {k : ℕ} {c : Configuration w k} {i : Fin k}
    (r : Resources w k) (a : Reply w) (hc : QueueCoherent c)
    (hi : c.agents.status i = .here) : QueueCoherent (compute c i r a) := by
  classical
  unfold QueueCoherent at hc ⊢
  intro z j
  have hpos : (compute c i r a).agents.pos = c.agents.pos := by rw [compute_agents]; rfl
  have hst : (compute c i r a).agents.status = Function.update c.agents.status i
      (afterAct (net w.G) (c.agents.pos i) a.action) := by rw [compute_agents]; rfl
  rw [compute_queue, List.count_append, hpos, hst]
  by_cases hj : j = i
  · subst hj
    have h0 : (c.queue z).count j = 0 := by
      rw [hc z j, ite_eq_right]
      rintro ⟨-, h⟩
      rw [hi] at h
      cases h
    rw [h0, Function.update_self]
    by_cases hcond : z.1 = c.agents.pos j ∧
        afterAct (net w.G) (c.agents.pos j) a.action = .transit z.2
    · rw [ite_eq_left hcond, ite_eq_left ⟨hcond.1.symm, hcond.2⟩]; simp
    · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.1.symm, h.2⟩)]; simp
  · rw [Function.update_of_ne hj, hc z j]
    have h0 : List.count j (if z.1 = c.agents.pos i ∧
        afterAct (net w.G) (c.agents.pos i) a.action = .transit z.2 then [i] else []) = 0 := by
      split
      · exact List.count_eq_zero_of_not_mem (by simpa using hj)
      · rfl
    rw [h0, add_zero]

/-- Popping the head `i` of the queue of `(pos i, p)` (FIFO arrival or death) preserves queue
coherence, provided the other agents keep their place and status and `i` leaves transit. -/
theorem queueCoherent_pop {w : GraphInst} {k : ℕ} {c d : Configuration w k} {i : Fin k}
    {p : Fin w.D} {tail : List (Fin k)}
    (hc : QueueCoherent c) (transit : c.agents.status i = .transit p)
    (fifo : c.queue (c.agents.pos i, p) = i :: tail)
    (hq : d.queue = Function.update c.queue (c.agents.pos i, p) (c.queue (c.agents.pos i, p)).tail)
    (hpos : ∀ j, j ≠ i → d.agents.pos j = c.agents.pos j)
    (hst : ∀ j, j ≠ i → d.agents.status j = c.agents.status j)
    (hi : ∀ q, d.agents.status i ≠ .transit q) : QueueCoherent d := by
  classical
  unfold QueueCoherent at hc ⊢
  intro z j
  rw [hq]
  by_cases hj : j = i
  · subst hj
    rw [ite_eq_right (fun h => hi _ h.2)]
    by_cases hz : z = (c.agents.pos j, p)
    · subst hz
      rw [Function.update_self, fifo, List.tail_cons]
      have h1 := hc (c.agents.pos j, p) j
      rw [fifo, ite_eq_left ⟨rfl, transit⟩, List.count_cons_self] at h1
      omega
    · rw [Function.update_of_ne hz, hc z j, ite_eq_right]
      rintro ⟨h1, h2⟩
      rw [transit] at h2
      exact hz (Prod.ext h1.symm (Status.transit.inj h2).symm)
  · rw [hpos j hj, hst j hj, ← hc z j]
    by_cases hz : z = (c.agents.pos i, p)
    · subst hz
      rw [Function.update_self, fifo, List.tail_cons, List.count_cons]
      simp [Ne.symm hj]
    · rw [Function.update_of_ne hz]

/-- Delivering agent `i` through port `p` leaves the position of every other agent `j ≠ i`
unchanged. Neither the status of `i` nor the safety of the far end is assumed: in `arriveStep`
the black-hole branch updates only the status of `i`, the safe branch only fields of `i`.
It supplies `hpos` of `queueCoherent_pop` in the arrival and death cases of
`queueCoherent_step` (`destroy` has the same agents as `delivered`). -/
theorem delivered_pos_ne {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (j : Fin k) (hj : j ≠ i) :
    (delivered c b i p).agents.pos j = c.agents.pos j := by
  unfold delivered arriveStep
  split_ifs <;> simp [Function.update_of_ne hj]

/-- Delivering agent `i` through port `p` leaves the status of every other agent `j ≠ i`
unchanged, whether or not the far end of `p` is the node `b`. It supplies `hst` of
`queueCoherent_pop` in the arrival and death cases of `queueCoherent_step`. -/
theorem delivered_status_ne {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (j : Fin k) (hj : j ≠ i) :
    (delivered c b i p).agents.status j = c.agents.status j := by
  unfold delivered arriveStep
  split_ifs <;> simp [Function.update_of_ne hj]

/-- After its delivery through port `p`, agent `i` is not in transit on any port `q`: its status
is `.dead` if the far end of `p` is the node `b`, and `.here` otherwise. It supplies `hi` of
`queueCoherent_pop` in the arrival and death cases of `queueCoherent_step`. -/
theorem delivered_status_self {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (q : Fin w.D) :
    (delivered c b i p).agents.status i ≠ .transit q := by
  unfold delivered arriveStep
  split_ifs <;> simp

/-- If the far end of port `p` at the position of `i` is not the node `b` (hypothesis `safe`),
then after the delivery agent `i` has status `.here`. In the arrival case of
`queueCoherent_step` this is the status hypothesis `hi` of `queueCoherent_compute`, applied to
the computation that follows the delivery in the same step. -/
theorem delivered_status_safe {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).agents.status i = .here := by
  have safe' : (net w.G).nbr (c.agents.pos i) p ≠ b := safe
  unfold delivered arriveStep
  simp [safe']

/-- Every `Step` of every protocol preserves queue coherence. -/
theorem queueCoherent_step {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j : Fin k} {death : Bool} (hc : QueueCoherent c)
    (hs : Step b P c d j death) : QueueCoherent d :=
  match hs with
  | .delay _ _ _ _ => hc
  | .node _ _ _ enabled _ _ => queueCoherent_compute _ _ hc enabled.1
  | .arrival _ _ p _ transit fifo safe _ _ _ =>
      queueCoherent_compute _ _
        (queueCoherent_pop hc transit fifo rfl (delivered_pos_ne c b j p)
          (delivered_status_ne c b j p) (delivered_status_self c b j p))
        (delivered_status_safe c b j p safe)
  | .death _ _ p _ transit fifo _ =>
      queueCoherent_pop (d := destroy c b j p) hc transit fifo rfl (delivered_pos_ne c b j p)
        (delivered_status_ne c b j p) (delivered_status_self c b j p)

/-- Every finitely reachable configuration of every protocol is queue-coherent. -/
theorem queueCoherent_of_reachable {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c : Configuration w k} (h : Reachable b P c) : QueueCoherent c := by
  induction h with
  | initial =>
    unfold QueueCoherent
    intro z i
    simp [initial]
  | next _ hs ih => exact queueCoherent_step ih hs

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolQueue
