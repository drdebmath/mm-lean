module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolImplementation

@[expose] public section

/-!
# An admissible (Scheduler) execution exists under the progress clauses (hub #17 split)

The existential clause of `TokenPlaces.ProtocolProgress`: from node progress, arrival progress
and queue coherence on reachable configurations, a round-robin schedule (an agent in transit that
is not at the head of its queue is replaced by that head) is a native `Execution` satisfying
`Scheduler`. Useful facts: `Enabled c i` is stable under every step of another agent (the
`awake` latch in `compute`; `delivered`/`destroy` change neither places nor wait sets), and an
agent in transit moves up its FIFO queue whenever its head is selected.
Source: Dobrev et al., TCS 472 (2013) §2, pp. 30–31 (asynchronous agents, finite delays, FIFO).

| source | Lean name | status |
|---|---|---|
| pp. 30–31 asynchrony with finite delays: an admissible schedule exists | `exists_scheduler_execution` | PROVED |
| (semantics) another agent's event keeps `Enabled c i` (latched `awake`) | `step_enabled` | PROVED |
| (semantics) another agent's event keeps the status and node of `i` | `step_other` | PROVED |
| (semantics, FIFO) an event changes a queue by append or by serving its head | `step_queue`, `step_head` | PROVED |
| (semantics) a round-robin execution with coherent queues satisfies `Scheduler` | `scheduler_of_rr` | PROVED |
| (construction) the round-robin event of an agent, its sequence and execution | `exists_move`, `rrRun`, `rrMove`, `rrExec` | DEFINED / PROVED |

Proof: at time `t` the agent `t mod k` is served: its node step if enabled (node progress), the
event of the head of its queue if it is in transit (queue coherence puts that head in transit on
the same link; arrival progress, or `death` on a link into the black hole), a delay otherwise.
An enabled agent stays enabled until its turn; an agent in transit keeps its link and its
position in the queue (`posIn`) never grows and strictly drops at each of its turns at which it
is not the head, so it is served after finitely many rounds. The sequence of configurations is
built by recursion on (configuration, reachability proof) with `Classical.choose`.
No hypothesis beyond the stub's is used; axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFairRun
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation

/-! ## Effects of one native event on the other agents -/

/-- The agents after a local computation are those of `actStep`. -/
theorem compute_agents {w : GraphInst} {k : ℕ} (c : Configuration w k) (j : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c j r a).agents =
      actStep (net w.G) ⟨fun _ => 0, (), fun _ _ => (a.state, (), a.action)⟩ c.agents j := by
  unfold compute; split <;> (try split_ifs) <;> rfl

/-- The `awake` latches after a local computation of `j` with resources `r`. The latch of `j` is
cleared. The latch of any other agent `j'` holds exactly when `j'` was `Enabled` in `c` or some
place it waits for, at its node, has no token in `r`. `enabled_compute` uses the first
alternative. -/
theorem compute_awake {w : GraphInst} {k : ℕ} (c : Configuration w k) (j : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c j r a).awake = Function.update (fun j' => Enabled c j' ∨
      ∃ p ∈ c.waitFor j', r.places (c.agents.pos j',p) = 0) j False := by
  unfold compute; split <;> (try split_ifs) <;> rfl

/-- A local computation of `j` replaces the wait set of `j` by that of the reply `a` and keeps
the wait sets of all other agents. It records the semantics of `compute`; no other proof in this
file uses it. -/
theorem compute_waitFor {w : GraphInst} {k : ℕ} (c : Configuration w k) (j : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c j r a).waitFor = Function.update c.waitFor j a.waitFor := by
  unfold compute; split <;> (try split_ifs) <;> rfl

/-- A local computation appends at most its own agent to one queue. -/
theorem compute_queue {w : GraphInst} {k : ℕ} (c : Configuration w k) (j : Fin k)
    (r : Resources w k) (a : Reply w) (z : Fin w.n × Fin w.D) :
    (compute c j r a).queue z = c.queue z ∨ (compute c j r a).queue z = c.queue z ++ [j] := by
  unfold compute
  split
  · split_ifs
    · rename_i p _ _
      by_cases hz : z = (c.agents.pos j, p)
      · subst hz; right; simp
      · left; simp [Function.update_of_ne hz]
    · left; rfl
  · left; rfl

/-- A local computation of `j` keeps the status of every other agent `i` (`hij : j ≠ i`). Used in
`enabled_compute` and in the node and arrival cases of `step_other`. -/
theorem compute_status_ne {w : GraphInst} {k : ℕ} (c : Configuration w k) {j i : Fin k}
    (r : Resources w k) (a : Reply w) (hij : j ≠ i) :
    (compute c j r a).agents.status i = c.agents.status i := by
  rw [compute_agents]; simp [actStep, Function.update_of_ne (Ne.symm hij)]

/-- A local computation moves no agent, `j` included: a `go` action changes the status of `j`, and
its position changes only on arrival. Used in the node and arrival cases of `step_other`. -/
theorem compute_pos {w : GraphInst} {k : ℕ} (c : Configuration w k) (j : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c j r a).agents.pos = c.agents.pos := by
  rw [compute_agents]; rfl

/-- The arrival of `j` through port `p` keeps the status and the position of every other agent
`i` (`hij : j ≠ i`). Both branches of `arriveStep` are covered: the far end of `p` is `b`, where
`j` dies, or another node, which `j` enters. `j` is not assumed to be in transit. Used for
`delivered` and `destroy`, whose agents are those of `arriveStep`. -/
theorem arriveStep_other {w : GraphInst} {k : ℕ} (b : Fin w.n)
    (c : Config (Fin w.n) ℕ Unit w.D k) {j i : Fin k} (p : Fin w.D) (hij : j ≠ i) :
    (arriveStep (net w.G) b c j p).status i = c.status i ∧
      (arriveStep (net w.G) b c j p).pos i = c.pos i := by
  unfold arriveStep
  split_ifs <;> simp [Function.update_of_ne (Ne.symm hij)]

/-- `Enabled` of another agent survives a local computation (the `awake` latch). -/
theorem enabled_compute {w : GraphInst} {k : ℕ} (c : Configuration w k) {j i : Fin k}
    (r : Resources w k) (a : Reply w) (hij : j ≠ i) (hE : Enabled c i) :
    Enabled (compute c j r a) i := by
  have h1 : c.agents.status i = .here := hE.1
  refine ⟨by rw [compute_status_ne c r a hij]; exact h1, Or.inl ?_⟩
  rw [compute_awake, Function.update_of_ne (Ne.symm hij)]
  exact Or.inl hE

/-- `Enabled` of another agent `i` survives the delivery of `j`: `delivered` changes only the
agents and one queue, so the latch, the wait set and the places are those of `c`, and
`arriveStep_other` keeps the status and the node of `i`. First half of the arrival case of
`step_enabled`; `enabled_compute` is the second. -/
theorem enabled_delivered {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    {j i : Fin k} (p : Fin w.D) (hij : j ≠ i) (hE : Enabled c i) :
    Enabled (delivered c b j p) i := by
  obtain ⟨hs, hp⟩ := arriveStep_other b c.agents p hij
  show (arriveStep (net w.G) b c.agents j p).status i = .here ∧ (c.awake i ∨ c.waitFor i = ∅ ∨
    ∃ q ∈ c.waitFor i, c.resources.places ((arriveStep (net w.G) b c.agents j p).pos i, q) = 0)
  rw [hs, hp]; exact hE

/-- `Enabled` of another agent `i` survives the destruction of `j`. Besides the agents and one
queue, `destroy` changes only the carried token of `j` and the count of lost tokens, which
`Enabled` does not read. This is the death case of `step_enabled`. -/
theorem enabled_destroy {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    {j i : Fin k} (p : Fin w.D) (hij : j ≠ i) (hE : Enabled c i) :
    Enabled (destroy c b j p) i := by
  obtain ⟨hs, hp⟩ := arriveStep_other b c.agents p hij
  show (arriveStep (net w.G) b c.agents j p).status i = .here ∧ (c.awake i ∨ c.waitFor i = ∅ ∨
    ∃ q ∈ c.waitFor i, c.resources.places ((arriveStep (net w.G) b c.agents j p).pos i, q) = 0)
  rw [hs, hp]; exact hE

/-- `Enabled c i` is stable under every event of another agent. -/
theorem step_enabled {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) (hE : Enabled c i) : Enabled d i := by
  cases hs with
  | delay _ _ _ => exact hE
  | node _ r _ _ _ => exact enabled_compute c r _ hij hE
  | arrival _ p tail _ _ _ r _ _ =>
      exact enabled_compute _ r _ hij (enabled_delivered c b p hij hE)
  | death _ p tail _ _ _ => exact enabled_destroy c b p hij hE

/-- An event of another agent changes neither the status nor the node of `i`. -/
theorem step_other {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j i : Fin k} {death : Bool} (hs : Step b P c d j death)
    (hij : j ≠ i) :
    d.agents.status i = c.agents.status i ∧ d.agents.pos i = c.agents.pos i := by
  cases hs with
  | delay _ _ _ => exact ⟨rfl, rfl⟩
  | node _ r _ _ _ => exact ⟨compute_status_ne c r _ hij, by rw [compute_pos]⟩
  | arrival _ p tail _ _ _ r _ _ =>
      refine ⟨?_, ?_⟩
      · rw [compute_status_ne _ r _ hij]; exact (arriveStep_other b c.agents p hij).1
      · rw [compute_pos]; exact (arriveStep_other b c.agents p hij).2
  | death _ p tail _ _ _ => exact arriveStep_other b c.agents p hij

/-- How one event changes a queue: unchanged, the agent appended, or the agent served at the
head (and possibly appended again). -/
theorem step_queue {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j : Fin k} {death : Bool} (hs : Step b P c d j death)
    (z : Fin w.n × Fin w.D) :
    d.queue z = c.queue z ∨ d.queue z = c.queue z ++ [j] ∨
      ∃ t, c.queue z = j :: t ∧ (d.queue z = t ∨ d.queue z = t ++ [j]) := by
  cases hs with
  | delay _ _ _ => exact Or.inl rfl
  | node _ r _ _ _ => exact (compute_queue c j r _ z).elim Or.inl (fun h => Or.inr (Or.inl h))
  | arrival _ p tail _ hfifo _ r _ _ =>
      have hq := compute_queue (delivered c b j p) j r
        (P.rule ((delivered c b j p).agents.state j) (localView (delivered c b j p) j)) z
      have hdel : (delivered c b j p).queue = Function.update c.queue (c.agents.pos j, p)
          (c.queue (c.agents.pos j, p)).tail := rfl
      by_cases hz : z = (c.agents.pos j, p)
      · subst hz
        rw [hdel, Function.update_self, hfifo, List.tail_cons] at hq
        exact Or.inr (Or.inr ⟨tail, hfifo, hq⟩)
      · rw [hdel, Function.update_of_ne hz] at hq
        exact hq.elim Or.inl (fun h => Or.inr (Or.inl h))
  | death _ p tail _ hfifo _ =>
      have hdel : (destroy c b j p).queue = Function.update c.queue (c.agents.pos j, p)
          (c.queue (c.agents.pos j, p)).tail := rfl
      by_cases hz : z = (c.agents.pos j, p)
      · subst hz
        refine Or.inr (Or.inr ⟨tail, hfifo, Or.inl ?_⟩)
        rw [hdel, Function.update_self, hfifo, List.tail_cons]
      · left; rw [hdel, Function.update_of_ne hz]

/-- An event of an agent in transit serves the head of its own queue. -/
theorem step_head {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    {c d : Configuration w k} {j : Fin k} {death : Bool} (hs : Step b P c d j death)
    {p : Fin w.D} (ht : c.agents.status j = .transit p) :
    ∃ t, c.queue (c.agents.pos j, p) = j :: t ∧
      (d.queue (c.agents.pos j, p) = t ∨ d.queue (c.agents.pos j, p) = t ++ [j]) := by
  cases hs with
  | delay _ _ hnt => exact absurd ht (hnt p)
  | node _ r hen _ _ =>
      have h1 : c.agents.status j = .here := hen.1
      rw [ht] at h1; cases h1
  | arrival _ p' tail htr hfifo _ r _ _ =>
      rw [ht] at htr; cases htr
      have hq := compute_queue (delivered c b j p) j r
        (P.rule ((delivered c b j p).agents.state j) (localView (delivered c b j p) j))
        (c.agents.pos j, p)
      have hdel : (delivered c b j p).queue = Function.update c.queue (c.agents.pos j, p)
          (c.queue (c.agents.pos j, p)).tail := rfl
      rw [hdel, Function.update_self, hfifo, List.tail_cons] at hq
      exact ⟨tail, hfifo, hq⟩
  | death _ p' tail htr hfifo _ =>
      rw [ht] at htr; cases htr
      refine ⟨tail, hfifo, Or.inl ?_⟩
      show Function.update c.queue (c.agents.pos j, p) (c.queue (c.agents.pos j, p)).tail
        (c.agents.pos j, p) = tail
      rw [Function.update_self, hfifo, List.tail_cons]

/-- Queue coherence read as membership. -/
theorem coh_mem {w : GraphInst} {k : ℕ} {c : Configuration w k} (h : QueueCoherent c)
    (x : Fin w.n) (p : Fin w.D) (i : Fin k) :
    i ∈ c.queue (x,p) ↔ c.agents.pos i = x ∧ c.agents.status i = .transit p := by
  have h' := h (x,p) i
  rw [← List.count_pos_iff, h']
  split_ifs with hc <;> simp_all

/-! ## Position in a FIFO queue -/

/-- The number of agents ahead of `i` in a queue. -/
def posIn {k : ℕ} (i : Fin k) : List (Fin k) → ℕ
  | [] => 0
  | a :: l => if a = i then 0 else posIn i l + 1

/-- Appending an agent `j` at the tail does not change the position of an agent `i` that is
already in the queue (`j = i` is allowed). Membership is needed: for `i ∉ l`, `posIn i l` is the
length of `l`, which grows when some `j ≠ i` is appended. -/
theorem posIn_append {k : ℕ} (i j : Fin k) : ∀ l : List (Fin k), i ∈ l →
    posIn i (l ++ [j]) = posIn i l
  | [], h => by simp at h
  | a :: l, h => by
      by_cases ha : a = i
      · simp [posIn, ha]
      · have hl : i ∈ l := (List.mem_cons.1 h).resolve_left (fun h' => ha h'.symm)
        simp [posIn, ha, posIn_append i j l hl]

/-- An agent `j ≠ i` at the head of the queue adds one to the position of `i` in the rest `t`.
Membership of `i` in `t` is not assumed. -/
theorem posIn_cons_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) (t : List (Fin k)) :
    posIn i (j :: t) = posIn i t + 1 := by
  simp [posIn, h]

/-- The position of `i` in a queue does not grow when the queue changes by an event of another
agent `j`. Hypothesis `h` lists the three cases of `step_queue`: `l` is unchanged, `j` is
appended, or `j` is removed from the head and possibly appended again. In `scheduler_of_rr` it
bounds the position of `i` until its next turn. -/
theorem posIn_le {k : ℕ} {i j : Fin k} {l l' : List (Fin k)} (hij : j ≠ i) (hm : i ∈ l)
    (h : l' = l ∨ l' = l ++ [j] ∨ ∃ t, l = j :: t ∧ (l' = t ∨ l' = t ++ [j])) :
    posIn i l' ≤ posIn i l := by
  rcases h with rfl | rfl | ⟨t, rfl, rfl | rfl⟩
  · exact le_refl _
  · rw [posIn_append i j l hm]
  · rw [posIn_cons_ne hij]; omega
  · have ht : i ∈ t := (List.mem_cons.1 hm).resolve_left (fun h' => hij h'.symm)
    rw [posIn_append i j t ht, posIn_cons_ne hij]; omega

/-- The position of `i` strictly drops when another agent `j` is served at the head of its queue.
Hypothesis `h` has the two cases of `step_head`: the rest `t`, or `t` with `j` appended again. In
`scheduler_of_rr` it is the decrease for the strong induction on the position of `i`. -/
theorem posIn_lt {k : ℕ} {i j : Fin k} {t l' : List (Fin k)} (hij : j ≠ i) (hm : i ∈ j :: t)
    (h : l' = t ∨ l' = t ++ [j]) : posIn i l' < posIn i (j :: t) := by
  have ht : i ∈ t := (List.mem_cons.1 hm).resolve_left (fun h' => hij h'.symm)
  rcases h with rfl | rfl
  · rw [posIn_cons_ne hij]; omega
  · rw [posIn_append i j t ht, posIn_cons_ne hij]; omega

/-- In a round-robin over `k > 0` agents, the turn of agent `i` comes at some time `t + m` at or
after any time `t`. No bound on `m` is stated. `scheduler_of_rr` uses it for agents in transit
and for enabled agents. -/
theorem rr_time {k : ℕ} (hk : 0 < k) (t : ℕ) (i : Fin k) : ∃ m, (t + m) % k = i.val := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (show t ≤ k * t + i.val from le_trans (Nat.le_mul_of_pos_left t hk) (Nat.le_add_right _ _))
  refine ⟨m, ?_⟩
  rw [← hm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt i.isLt

/-! ## The round-robin schedule satisfies `Scheduler` -/

/-- A round-robin execution (agent `t mod k` at time `t`, or the head of its queue when it is in
transit) satisfies `Scheduler`, given queue coherence along it. -/
theorem scheduler_of_rr {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (e : Execution w k b P) (hk : 0 < k) (coh : ∀ t, QueueCoherent (e.config t))
    (rrE : ∀ t (i : Fin k), t % k = i.val → Enabled (e.config t) i → e.selected t = i)
    (rrT : ∀ t (i : Fin k) p, t % k = i.val → (e.config t).agents.status i = .transit p →
      ∃ tail, (e.config t).queue ((e.config t).agents.pos i, p) = e.selected t :: tail) :
    Scheduler e := by
  refine ⟨fun t i p ht => ?_, fun t i hE => ?_⟩
  · have mem : ∀ s, (e.config s).agents.status i = .transit p →
        i ∈ (e.config s).queue ((e.config s).agents.pos i, p) :=
      fun s hs => (coh_mem (coh s) _ p i).2 ⟨rfl, hs⟩
    have walkT : ∀ t m, (e.config t).agents.status i = .transit p →
        (∃ u, t ≤ u ∧ e.selected u = i ∧ ∃ q, (e.config u).agents.status i = .transit q) ∨
        ((e.config (t+m)).agents.status i = .transit p ∧
          (e.config (t+m)).agents.pos i = (e.config t).agents.pos i ∧
          posIn i ((e.config (t+m)).queue ((e.config t).agents.pos i, p)) ≤
            posIn i ((e.config t).queue ((e.config t).agents.pos i, p))) := by
      intro t m ht
      induction m with
      | zero => exact Or.inr ⟨ht, rfl, le_refl _⟩
      | succ m ih =>
        rcases ih with h | ⟨hst, hpos, hidx⟩
        · exact Or.inl h
        by_cases hsel : e.selected (t+m) = i
        · exact Or.inl ⟨t+m, by omega, hsel, p, hst⟩
        · obtain ⟨h1, h2⟩ := step_other (e.next (t+m)) hsel
          have hm := mem (t+m) hst
          rw [hpos] at hm
          refine Or.inr ⟨?_, ?_, ?_⟩
          · show (e.config (t+m+1)).agents.status i = _
            rw [h1, hst]
          · show (e.config (t+m+1)).agents.pos i = _
            rw [h2, hpos]
          · exact (posIn_le hsel hm (step_queue (e.next (t+m)) _)).trans hidx
    have main : ∀ n t, (e.config t).agents.status i = .transit p →
        posIn i ((e.config t).queue ((e.config t).agents.pos i, p)) ≤ n →
        ∃ u, t ≤ u ∧ e.selected u = i ∧ ∃ q, (e.config u).agents.status i = .transit q := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro t ht hn
        obtain ⟨m, hmod⟩ := rr_time hk t i
        rcases walkT t m ht with hdone | ⟨hst, hpos, hidx⟩
        · exact hdone
        by_cases hsel : e.selected (t+m) = i
        · exact ⟨t+m, by omega, hsel, p, hst⟩
        obtain ⟨tl, htl⟩ := rrT (t+m) i p hmod hst
        have hhm : e.selected (t+m) ∈
            (e.config (t+m)).queue ((e.config (t+m)).agents.pos i, p) := by
          rw [htl]; exact List.mem_cons_self ..
        obtain ⟨hph, hsh⟩ := (coh_mem (coh (t+m)) _ p _).1 hhm
        obtain ⟨tl', hq, hq'⟩ := step_head (e.next (t+m)) hsh
        rw [hph] at hq hq'
        obtain ⟨h1, h2⟩ := step_other (e.next (t+m)) hsel
        have hmi := mem (t+m) hst
        rw [hq] at hmi
        have hlt := posIn_lt hsel hmi hq'
        rw [← hq, hpos] at hlt
        have hst' : (e.config (t+m+1)).agents.status i = .transit p := by rw [h1, hst]
        have key : posIn i ((e.config (t+m+1)).queue ((e.config (t+m+1)).agents.pos i, p)) < n := by
          rw [h2, hpos]; omega
        obtain ⟨u, hu, hsu, hqu⟩ := ih _ key (t+m+1) hst' le_rfl
        exact ⟨u, by omega, hsu, hqu⟩
    obtain ⟨u, hu, hsu, q, hq⟩ := main _ t ht le_rfl
    exact ⟨u, hu, hsu, Or.inr ⟨q, hq⟩⟩
  · have walk : ∀ m, (∃ u, t ≤ u ∧ e.selected u = i ∧ Enabled (e.config u) i) ∨
        Enabled (e.config (t+m)) i := by
      intro m
      induction m with
      | zero => exact Or.inr hE
      | succ m ih =>
        rcases ih with h | h
        · exact Or.inl h
        by_cases hsel : e.selected (t+m) = i
        · exact Or.inl ⟨t+m, by omega, hsel, h⟩
        · exact Or.inr (step_enabled (e.next (t+m)) hsel h)
    obtain ⟨m, hmod⟩ := rr_time hk t i
    rcases walk m with ⟨u, hu, hsu, hEu⟩ | h
    · exact ⟨u, hu, hsu, Or.inl hEu⟩
    · exact ⟨t+m, by omega, rrE _ _ hmod h, Or.inl h⟩

/-! ## The round-robin execution -/

/-- The three progress hypotheses of `exists_scheduler_execution`, bundled. -/
def Progress {w : GraphInst} (k : ℕ) (b : Fin w.n) (P : TokenPlaces.Protocol w) : Prop :=
  (∀ c : Configuration w k, Reachable b P c →
      ∀ i, Enabled c i → ∃ d, Step b P c d i false) ∧
  (∀ c : Configuration w k, Reachable b P c →
      ∀ i p tail, c.agents.status i = .transit p →
        c.queue (c.agents.pos i, p) = i :: tail → w.G.nbr (c.agents.pos i) p ≠ b →
        ∃ d, Step b P c d i false) ∧
  (∀ c : Configuration w k, Reachable b P c → QueueCoherent c)

/-- One event from a configuration. -/
structure Move {w : GraphInst} {k : ℕ} (b : Fin w.n) (P : TokenPlaces.Protocol w)
    (c : Configuration w k) where
  next : Configuration w k
  sel : Fin k
  death : Bool
  step : Step b P c next sel death

/-- The round-robin event for agent `j`: its node step if enabled, the event of the head of its
queue if in transit (arrival, or death on a link into the black hole), a delay otherwise. -/
theorem exists_move {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (H : Progress k b P) (c : Configuration w k) (hc : Reachable b P c) (j : Fin k) :
    ∃ m : Move b P c, (Enabled c j → m.sel = j) ∧
      (∀ p, c.agents.status j = .transit p →
        ∃ tail, c.queue (c.agents.pos j, p) = m.sel :: tail) := by
  obtain ⟨node, arrival, coherent⟩ := H
  by_cases hE : Enabled c j
  · obtain ⟨d, hd⟩ := node c hc j hE
    refine ⟨⟨d, j, false, hd⟩, fun _ => rfl, fun p hp => ?_⟩
    have h1 : c.agents.status j = .here := hE.1
    rw [hp] at h1; cases h1
  · by_cases hT : ∃ p, c.agents.status j = .transit p
    · obtain ⟨p, hp⟩ := hT
      have hcoh := coherent c hc
      have hjm : j ∈ c.queue (c.agents.pos j, p) := (coh_mem hcoh _ _ j).2 ⟨rfl, hp⟩
      obtain ⟨h, tail, hq⟩ : ∃ h tail, c.queue (c.agents.pos j, p) = h :: tail := by
        cases hl : c.queue (c.agents.pos j, p) with
        | nil => rw [hl] at hjm; simp at hjm
        | cons h tail => exact ⟨h, tail, rfl⟩
      have hhm : h ∈ c.queue (c.agents.pos j, p) := by rw [hq]; exact List.mem_cons_self ..
      obtain ⟨hph, hsh⟩ := (coh_mem hcoh _ _ h).1 hhm
      have hq' : c.queue (c.agents.pos h, p) = h :: tail := by rw [hph]; exact hq
      have hpost : ∀ p', c.agents.status j = .transit p' →
          ∃ tail', c.queue (c.agents.pos j, p') = h :: tail' := by
        intro p' hp'; rw [hp] at hp'; cases hp'
        exact ⟨tail, hq⟩
      by_cases hb : w.G.nbr (c.agents.pos h) p = b
      · exact ⟨⟨destroy c b h p, h, true, Step.death c h p tail hsh hq' hb⟩,
          fun h' => absurd h' hE, hpost⟩
      · obtain ⟨d, hd⟩ := arrival c hc h p tail hsh hq' hb
        exact ⟨⟨d, h, false, hd⟩, fun h' => absurd h' hE, hpost⟩
    · exact ⟨⟨c, j, false, Step.delay c j hE (fun p hp => hT ⟨p, hp⟩)⟩,
        fun h' => absurd h' hE, fun p hp => absurd ⟨p, hp⟩ hT⟩

/-- The round-robin sequence of reachable configurations. -/
noncomputable def rrRun {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (H : Progress k b P) (hk : 0 < k) : ℕ → {c : Configuration w k // Reachable b P c}
  | 0 => ⟨initial w k P, Reachable.initial⟩
  | t+1 => ⟨(Classical.choose (exists_move H (rrRun H hk t).1 (rrRun H hk t).2
        ⟨t % k, Nat.mod_lt t hk⟩)).next,
      Reachable.next (rrRun H hk t).2 (Classical.choose (exists_move H (rrRun H hk t).1
        (rrRun H hk t).2 ⟨t % k, Nat.mod_lt t hk⟩)).step⟩

/-- The event taken at time `t`. -/
noncomputable def rrMove {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (H : Progress k b P) (hk : 0 < k) (t : ℕ) : Move b P (rrRun H hk t).1 :=
  Classical.choose (exists_move H (rrRun H hk t).1 (rrRun H hk t).2 ⟨t % k, Nat.mod_lt t hk⟩)

/-- The round-robin execution. -/
noncomputable def rrExec {w : GraphInst} {k : ℕ} {b : Fin w.n} {P : TokenPlaces.Protocol w}
    (H : Progress k b P) (hk : 0 < k) : Execution w k b P where
  config t := (rrRun H hk t).1
  selected t := (rrMove H hk t).sel
  death t := (rrMove H hk t).death
  starts := rfl
  next t := (rrMove H hk t).step

/-- A protocol with node and arrival progress and coherent queues on reachable configurations has
an execution satisfying `Scheduler` (for a nonempty team). -/
theorem exists_scheduler_execution {w : GraphInst} {k : ℕ} (b : Fin w.n)
    (P : TokenPlaces.Protocol w) (hk : 0 < k)
    (node : ∀ c : Configuration w k, Reachable b P c →
      ∀ i, Enabled c i → ∃ d, Step b P c d i false)
    (arrival : ∀ c : Configuration w k, Reachable b P c →
      ∀ i p tail, c.agents.status i = .transit p →
        c.queue (c.agents.pos i, p) = i :: tail → w.G.nbr (c.agents.pos i) p ≠ b →
        ∃ d, Step b P c d i false)
    (coherent : ∀ c : Configuration w k, Reachable b P c → QueueCoherent c) :
    ∃ e : Execution w k b P, Scheduler e := by
  have H : Progress k b P := ⟨node, arrival, coherent⟩
  refine ⟨rrExec H hk, scheduler_of_rr (rrExec H hk) hk
    (fun t => coherent _ (execution_reachable _ t)) ?_ ?_⟩
  · intro t i hti hE
    have hspec := Classical.choose_spec
      (exists_move H (rrRun H hk t).1 (rrRun H hk t).2 ⟨t % k, Nat.mod_lt t hk⟩)
    have hi : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = i := Fin.ext hti
    subst hi
    exact hspec.1 hE
  · intro t i p hti hp
    have hspec := Classical.choose_spec
      (exists_move H (rrRun H hk t).1 (rrRun H hk t).2 ⟨t % k, Nat.mod_lt t hk⟩)
    have hi : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = i := Fin.ext hti
    subst hi
    exact hspec.2 p hp

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolFairRun
