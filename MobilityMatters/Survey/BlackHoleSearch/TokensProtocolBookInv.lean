module

public import MobilityMatters.Survey.BlackHoleSearch.TokensProtocolHandStack

@[expose] public section

/-!
# Token bookkeeping invariant of the Dobrev token protocol (hub #3146 split)

Source: Dobrev, Flocchini, Královič, Santoro, TCS 472 (2013), p. 30 ("there are never two
tokens placed on the same location"; one token per agent) and Claims 2–3 (pp. 36–37: the token
an agent leaves on the port of its cautious step stays there until the agent takes it back).
Global part of `dobrev_token_bookkeeping`: on every reachable configuration every live agent's
stack obeys the hand discipline `HandTop`, an agent in its cautious step (`cs1`/`cs2` on top) is
where R1 puts it, and every port place holds at least as many tokens as live agents own it.

| source | Lean name | status |
|---|---|---|
| p. 30, Claims 2–3: the bookkeeping invariant on reachable configurations | `bookInv_reachable` | PROVED (CONDITIONAL: on `TokensProtocolHandStack.coreRule_hand`, the sibling of the #3146 split, until that task is accepted; it is used as a black box) |
| (helper) one computational step of one agent keeps its part of the invariant and moves its owned port place only as its operation says | `step_agent` | PROVED |
| (helper) one node or arrival step at the configuration level | `bookInv_step` | PROVED |
| (helper) the initial configuration; a death step | `bookInv_initial`, `bookInv_death` | PROVED |
| (helper) `rev` is an involution on valid ports (from `rev_spec`, `rev_valid`, `nbr_inj`) | `rev_rev` | PROVED |

Proof (hub #3228): induction on `Reachable`. A node or arrival step of agent `i` changes only
the status, node, entry and state of `i` and the token places of its `Chosen` operation; by
`coreRule_hand` a new `cs1 l` head comes with the put on port `l` and the move through it (the
owner is the new port token), a new `cs2 l` head only follows a `cs1 l` head at the arrival over
`l` (the agent turns back through `rev`, owner unchanged), and a port take comes only from a
`cs2` head (owner and token both drop by one). When the guard fires the stack has no
cautious-step frame on top (the core operation would be legal), so the agent owns nothing.
Counting: `card_swap` (one coordinate changes one fibre by at most one).
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensProtocolBookInv
open MobilityMatters.Assemble.BlackHole
open MobilityMatters.Papers.BlackHoleModel hiding Protocol
open TokenPlaces TokensProtocolImplementation TokensProtocolHandStack

/-- The port place a live agent owns: its own token on the port of its cautious step
(`cs1 l`: the agent left `pos` through `l`; `cs2 l`: it is on its way back, or back at the node). -/
noncomputable def ownerOf (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) :
    Option (Fin w.n × Fin w.D) :=
  if c.agents.status i = .dead then none else
  match Encodable.decode (α := Mem) (c.agents.state i) with
  | none => none
  | some m =>
    match m.stk with
    | .cs1 l _ :: _ => if hl : l < w.D then some (c.agents.pos i, ⟨l, hl⟩) else none
    | .cs2 l _ :: _ =>
      if hl : l < w.D then
        match c.agents.status i with
        | .transit p => some (w.G.nbr (c.agents.pos i) p, ⟨l, hl⟩)
        | _ => some (c.agents.pos i, ⟨l, hl⟩)
      else none
    | _ => none

/-- The bookkeeping invariant (p. 30, Claims 2–3). -/
structure BookInv (w : GraphInst) {k : ℕ} (c : Configuration w k) : Prop where
  carry_le : ∀ i, c.resources.carry i ≤ 1
  hand : ∀ i, c.agents.status i ≠ .dead → ∃ m, Encodable.decode (α := Mem) (c.agents.state i) = some m ∧
    HandTop w.D (c.resources.carry i) m.stk
  cs1 : ∀ i m l ini rest, c.agents.status i ≠ .dead →
    Encodable.decode (α := Mem) (c.agents.state i) = some m → m.stk = .cs1 l ini :: rest →
    (hl : l < w.D) → c.agents.status i = .transit ⟨l, hl⟩ ∧ l < w.G.degree (c.agents.pos i)
  cs2 : ∀ i m l ini rest, c.agents.status i ≠ .dead →
    Encodable.decode (α := Mem) (c.agents.state i) = some m → m.stk = .cs2 l ini :: rest →
    (hl : l < w.D) →
    (∃ p, c.agents.status i = .transit p ∧ p.val < w.G.degree (c.agents.pos i) ∧
        w.G.rev (c.agents.pos i) p = ⟨l, hl⟩ ∧ l < w.G.degree (w.G.nbr (c.agents.pos i) p)) ∨
    (c.agents.status i = .here ∧ c.agents.entry i = some ⟨l, hl⟩ ∧ l < w.G.degree (c.agents.pos i))
  owned : ∀ z : Fin w.n × Fin w.D,
    (Finset.univ.filter (fun i => ownerOf w c i = some z)).card ≤ c.resources.places (z.1, some z.2)

/-! ## Helpers (hub #3228) -/

/-- The owner of an agent from its status, node and state: the body of `ownerOf`. -/
noncomputable def own (w : GraphInst) (st : Status w.D) (x : Fin w.n) (s : ℕ) :
    Option (Fin w.n × Fin w.D) :=
  if st = .dead then none else
  match Encodable.decode (α := Mem) s with
  | none => none
  | some m =>
    match m.stk with
    | .cs1 l _ :: _ => if hl : l < w.D then some (x, ⟨l, hl⟩) else none
    | .cs2 l _ :: _ =>
      if hl : l < w.D then
        match st with
        | .transit p => some (w.G.nbr x p, ⟨l, hl⟩)
        | _ => some (x, ⟨l, hl⟩)
      else none
    | _ => none

/-- The owned place of `i` in `c` is `own` applied to `i`'s status, position and state: `ownerOf` is definitionally that application. -/
theorem ownerOf_eq (w : GraphInst) {k : ℕ} (c : Configuration w k) (i : Fin k) :
    ownerOf w c i = own w (c.agents.status i) (c.agents.pos i) (c.agents.state i) := rfl

/-- A dead agent owns no port place: `own` with status `.dead` is `none`, whatever the node `x` and the encoded state `s`. -/
theorem own_dead (w : GraphInst) (x : Fin w.n) (s : ℕ) : own w .dead x s = none := by
  simp [own]

/-- If `st` is not `.dead`, `s` decodes to `m` and `m.stk` starts with `.cs1 l ini`, with `l < w.D`, then the owned place is `(x, ⟨l, hl⟩)`: the current node `x` together with the port `l` of the cautious step. -/
theorem own_cs1 (w : GraphInst) (st : Status w.D) (x : Fin w.n) (s : ℕ) (m : Mem) (l : ℕ)
    (ini : Bool) (rest : List Fr) (hl : l < w.D) (hd : st ≠ .dead)
    (hs : Encodable.decode (α := Mem) s = some m) (hm : m.stk = .cs1 l ini :: rest) :
    own w st x s = some (x, ⟨l, hl⟩) := by
  simp [own, hd, hs, hm, hl]

/-- If `s` decodes to `m` and `m.stk` starts with `.cs2 l ini`, with `l < w.D`, then an agent in transit on port `p` owns `(w.G.nbr x p, ⟨l, hl⟩)`: the neighbour reached through `p`, together with the return port `l`. -/
theorem own_cs2_transit (w : GraphInst) (p : Fin w.D) (x : Fin w.n) (s : ℕ) (m : Mem) (l : ℕ)
    (ini : Bool) (rest : List Fr) (hl : l < w.D)
    (hs : Encodable.decode (α := Mem) s = some m) (hm : m.stk = .cs2 l ini :: rest) :
    own w (.transit p) x s = some (w.G.nbr x p, ⟨l, hl⟩) := by
  simp [own, hs, hm, hl]

/-- If `s` decodes to `m` and `m.stk` starts with `.cs2 l ini`, with `l < w.D`, then an agent here owns `(x, ⟨l, hl⟩)`: its current node `x` together with the port `l` of the cautious step. -/
theorem own_cs2_here (w : GraphInst) (x : Fin w.n) (s : ℕ) (m : Mem) (l : ℕ)
    (ini : Bool) (rest : List Fr) (hl : l < w.D)
    (hs : Encodable.decode (α := Mem) s = some m) (hm : m.stk = .cs2 l ini :: rest) :
    own w .here x s = some (x, ⟨l, hl⟩) := by
  simp [own, hs, hm, hl]

/-- If `s` decodes to `m` and every `.cs1` or `.cs2` head of `m.stk` carries a port `l` with `w.D ≤ l`, then there is no valid cautious-step head and `own` is `none`, whatever the status `st`. -/
theorem own_none (w : GraphInst) (st : Status w.D) (x : Fin w.n) (s : ℕ) (m : Mem)
    (hs : Encodable.decode (α := Mem) s = some m)
    (h1 : ∀ l ini rest, m.stk = .cs1 l ini :: rest → w.D ≤ l)
    (h2 : ∀ l ini rest, m.stk = .cs2 l ini :: rest → w.D ≤ l) :
    own w st x s = none := by
  unfold own
  split_ifs
  · rfl
  · simp only [hs]
    split
    · rename_i l _ _ heq
      simp [Nat.not_lt.mpr (h1 _ _ _ heq)]
    · rename_i l _ _ heq
      simp [Nat.not_lt.mpr (h2 _ _ _ heq)]
    · rfl

/-- The per-agent part of `BookInv`. -/
def AgentInv (w : GraphInst) (st : Status w.D) (x : Fin w.n) (e : Option (Fin w.D))
    (s cr : ℕ) : Prop :=
  st ≠ .dead →
    (∃ m, Encodable.decode (α := Mem) s = some m ∧ HandTop w.D cr m.stk) ∧
    (∀ m l ini rest, Encodable.decode (α := Mem) s = some m → m.stk = .cs1 l ini :: rest →
      (hl : l < w.D) → st = .transit ⟨l, hl⟩ ∧ l < w.G.degree x) ∧
    (∀ m l ini rest, Encodable.decode (α := Mem) s = some m → m.stk = .cs2 l ini :: rest →
      (hl : l < w.D) →
      (∃ p, st = .transit p ∧ p.val < w.G.degree x ∧ w.G.rev x p = ⟨l, hl⟩ ∧
          l < w.G.degree (w.G.nbr x p)) ∨
      (st = .here ∧ e = some ⟨l, hl⟩ ∧ l < w.G.degree x))

/-- The per-agent part of `BookInv w c` for agent `i`: from `h`, the `AgentInv` at `i`'s status, position, entry, state and carried count, with its hand, `cs1` and `cs2` clauses taken directly from `h.hand`, `h.cs1` and `h.cs2`. -/
theorem agentInv_of {w : GraphInst} {k : ℕ} {c : Configuration w k} (h : BookInv w c)
    (i : Fin k) : AgentInv w (c.agents.status i) (c.agents.pos i) (c.agents.entry i)
      (c.agents.state i) (c.resources.carry i) := fun hi =>
  ⟨h.hand i hi, fun m l ini rest hs hm hl => h.cs1 i m l ini rest hi hs hm hl,
    fun m l ini rest hs hm hl => h.cs2 i m l ini rest hi hs hm hl⟩

/-- Assemble a `BookInv w c` from its three parts: `h1`, the bound `c.resources.carry i ≤ 1` for every agent; `h2`, the per-agent `AgentInv` at each agent's status, position, entry, state and carried count; and `h3`, the owned-count bound for every port place `z`. -/
theorem bookInv_of (w : GraphInst) {k : ℕ} (c : Configuration w k)
    (h1 : ∀ i, c.resources.carry i ≤ 1)
    (h2 : ∀ i, AgentInv w (c.agents.status i) (c.agents.pos i) (c.agents.entry i)
      (c.agents.state i) (c.resources.carry i))
    (h3 : ∀ z : Fin w.n × Fin w.D,
      (Finset.univ.filter (fun i => ownerOf w c i = some z)).card ≤
        c.resources.places (z.1, some z.2)) : BookInv w c :=
  ⟨h1, fun i hi => (h2 i hi).1, fun i m l ini rest hi hs hm hl => (h2 i hi).2.1 m l ini rest hs hm hl,
    fun i m l ini rest hi hs hm hl => (h2 i hi).2.2 m l ini rest hs hm hl, h3⟩

/-- Changing one coordinate of a function changes the size of a fibre by at most one. -/
theorem card_swap {k : ℕ} {β : Type*} [DecidableEq β] (f g : Fin k → β) (i : Fin k)
    (h : ∀ j, j ≠ i → g j = f j) (z : β) :
    (Finset.univ.filter (fun j => g j = z)).card + (if f i = z then 1 else 0) =
    (Finset.univ.filter (fun j => f j = z)).card + (if g i = z then 1 else 0) := by
  rw [Finset.card_filter, Finset.card_filter,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.ne_of_mem_erase hj)])]
  omega

/-- If `h : BookInv w c` and `i` owns the port place `z`, then `z` holds at least one token: `i` is counted among the owners of `z`, and `h.owned z` bounds that count by `c.resources.places (z.1, some z.2)`. -/
theorem pos_of_owned {w : GraphInst} {k : ℕ} {c : Configuration w k} (h : BookInv w c)
    {i : Fin k} {z : Fin w.n × Fin w.D} (hi : ownerOf w c i = some z) :
    0 < c.resources.places (z.1, some z.2) :=
  lt_of_lt_of_le (Finset.card_pos.mpr ⟨i, by simp [hi]⟩) (h.owned z)

/-- `rev` is an involution on valid ports (from `rev_spec`, `rev_valid` and `nbr_inj`). -/
theorem rev_rev (w : GraphInst) (x : Fin w.n) (p : Fin w.D) (hp : p.val < w.G.degree x) :
    w.G.rev (w.G.nbr x p) (w.G.rev x p) = p := by
  have hv := w.G.rev_valid x p hp
  have hs := w.G.rev_spec x p hp
  have hv2 := w.G.rev_valid _ _ hv
  have hs2 := w.G.rev_spec _ _ hv
  rw [hs] at hv2 hs2
  by_contra hne
  exact w.G.nbr_inj x _ p hv2 hp hne hs2

/-- A list whose head is `some f` is `f` consed onto some tail: from `stk.head? = some f` there is a `rest` with `stk = f :: rest`. -/
theorem head_eq {stk : List Fr} {f : Fr} (h : stk.head? = some f) : ∃ rest, stk = f :: rest := by
  rcases stk with _ | ⟨g, rest⟩
  · cases h
  · simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨rest, by rw [h]⟩

/-- What a `Chosen` token change does to the carried tokens and the places. -/
theorem chosen_spec {w : GraphInst} {k : ℕ} (r0 r : Resources w k) (i : Fin k) (x : Fin w.n)
    (o : Option (Bool × Place w.D)) (h : Chosen r0 r i x o) :
    r.carry i = afterHand (r0.carry i) o ∧ (∀ j, j ≠ i → r.carry j = r0.carry j) ∧
    (∀ z : Fin w.n × Fin w.D, (∀ q, o = some (false, some q) → z ≠ (x, q)) →
      r0.places (z.1, some z.2) ≤ r.places (z.1, some z.2)) ∧
    (∀ z : Fin w.n × Fin w.D, (∀ b q, o = some (b, some q) → z ≠ (x, q)) →
      r.places (z.1, some z.2) = r0.places (z.1, some z.2)) ∧
    (∀ q, o = some (true, some q) → r.places (x, some q) = r0.places (x, some q) + 1) ∧
    (∀ q, o = some (false, some q) → r.places (x, some q) + 1 = r0.places (x, some q)) := by
  classical
  rcases o with _ | ⟨b, p⟩
  · have h' : r = r0 := h
    subst h'
    refine ⟨rfl, fun _ _ => rfl, fun _ _ => le_rfl, fun _ _ => rfl, fun q hq => ?_, fun q hq => ?_⟩ <;>
      cases hq
  · cases b
    · obtain ⟨-, -, hpr, rfl⟩ := h
      refine ⟨by simp [replace, afterHand], fun j hj => by simp [replace, Function.update_of_ne hj],
        fun z hz => ?_, fun z hz => ?_, fun q hq => (by cases hq), fun q hq => ?_⟩
      · by_cases hzp : (z.1, some z.2) = (x, p)
        · exfalso
          simp only [Prod.mk.injEq] at hzp
          obtain ⟨h1, h2⟩ := hzp
          exact hz z.2 (by rw [← h2]) (by rw [← h1])
        · simp [replace, Function.update_of_ne hzp]
      · by_cases hzp : (z.1, some z.2) = (x, p)
        · exfalso
          simp only [Prod.mk.injEq] at hzp
          obtain ⟨h1, h2⟩ := hzp
          exact hz false z.2 (by rw [← h2]) (by rw [← h1])
        · simp [replace, Function.update_of_ne hzp]
      · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hq
        subst hq
        simp only [replace, Function.update_self]
        omega
    · obtain ⟨-, -, rfl⟩ := h
      refine ⟨by simp [replace, afterHand], fun j hj => by simp [replace, Function.update_of_ne hj],
        fun z _ => ?_, fun z hz => ?_, fun q hq => ?_, fun q hq => (by cases hq)⟩
      · by_cases hzp : (z.1, some z.2) = (x, p)
        · rw [hzp]; simp [replace]
        · simp [replace, Function.update_of_ne hzp]
      · by_cases hzp : (z.1, some z.2) = (x, p)
        · exfalso
          simp only [Prod.mk.injEq] at hzp
          obtain ⟨h1, h2⟩ := hzp
          exact hz true z.2 (by rw [← h2]) (by rw [← h1])
        · simp [replace, Function.update_of_ne hzp]
      · simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hq
        subst hq
        simp [replace]

/-- What one `compute` step changes: the resources become `r` and agent `i`'s state becomes `a.state`, while `entry` and `pos` are unchanged and only `i`'s status changes, to `afterAct (net w.G) (c.agents.pos i) a.action`. -/
theorem compute_fields' {w : GraphInst} {k : ℕ} (c : Configuration w k) (i : Fin k)
    (r : Resources w k) (a : Reply w) :
    (compute c i r a).resources = r ∧
    (compute c i r a).agents.state = Function.update c.agents.state i a.state ∧
    (compute c i r a).agents.entry = c.agents.entry ∧
    (compute c i r a).agents.pos = c.agents.pos ∧
    (compute c i r a).agents.status =
      Function.update c.agents.status i (afterAct (net w.G) (c.agents.pos i) a.action) := by
  unfold compute
  split <;> (try split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Under `safe`, that `i` moving through `p` does not reach `b`, a `delivered` arrival leaves resources and states unchanged and sets only `i`'s entry to `some (w.G.rev (c.agents.pos i) p)`, `i`'s position to `w.G.nbr (c.agents.pos i) p` and `i`'s status to `.here`. -/
theorem delivered_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (safe : w.G.nbr (c.agents.pos i) p ≠ b) :
    (delivered c b i p).resources = c.resources ∧
    (delivered c b i p).agents.state = c.agents.state ∧
    (delivered c b i p).agents.entry =
      Function.update c.agents.entry i (some (w.G.rev (c.agents.pos i) p)) ∧
    (delivered c b i p).agents.pos =
      Function.update c.agents.pos i (w.G.nbr (c.agents.pos i) p) ∧
    (delivered c b i p).agents.status = Function.update c.agents.status i .here := by
  have safe' : (net w.G).nbr (c.agents.pos i) p ≠ b := safe
  unfold delivered arriveStep
  simp [safe']
  exact ⟨rfl, rfl⟩

theorem destroy_fields {w : GraphInst} {k : ℕ} (c : Configuration w k) (b : Fin w.n)
    (i : Fin k) (p : Fin w.D) (black : w.G.nbr (c.agents.pos i) p = b) :
    (destroy c b i p).resources.places = c.resources.places ∧
    (destroy c b i p).resources.carry = Function.update c.resources.carry i 0 ∧
    (destroy c b i p).agents.state = c.agents.state ∧
    (destroy c b i p).agents.entry = c.agents.entry ∧
    (destroy c b i p).agents.pos = c.agents.pos ∧
    (destroy c b i p).agents.status = Function.update c.agents.status i .dead := by
  have black' : (net w.G).nbr (c.agents.pos i) p = b := black
  unfold destroy delivered arriveStep
  simp [black']

/-- **One computational step of the agent `i`** (the agent-local part): from its old status,
node and state, now standing at `x'` with entry `e'` and view `v`, the reply of the protocol keeps
the per-agent invariant, and the agent's owned port place changes only as the operation says. -/
theorem step_agent (w : GraphInst) (st : Status w.D) (x : Fin w.n) (e : Option (Fin w.D))
    (s cr : ℕ) (x' : Fin w.n) (e' : Option (Fin w.D)) (v : LocalView w.D)
    (hvd : v.degree = w.G.degree x') (hve : v.entry = e') (hvc : v.carried = cr)
    (hinv : AgentInv w st x e s cr) (hd : st ≠ .dead) (hcr : cr ≤ 1)
    (P0 : ∀ q, own w st x s = some (x', q) → 0 < v.tokens (some q))
    (P1 : ∀ m l ini rest, Encodable.decode (α := Mem) s = some m →
      m.stk = .cs2 l ini :: rest → (hl : l < w.D) →
        l < w.G.degree x' ∧ own w st x s = some (x', ⟨l, hl⟩))
    (P2 : ∀ m l ini rest, Encodable.decode (α := Mem) s = some m →
      m.stk = .cs1 l ini :: rest → (hl : l < w.D) →
        ∃ q : Fin w.D, e' = some q ∧ q.val < w.G.degree x' ∧ w.G.rev x' q = ⟨l, hl⟩ ∧
          l < w.G.degree (w.G.nbr x' q) ∧ own w st x s = some (w.G.nbr x' q, ⟨l, hl⟩)) :
    AgentInv w (afterAct (net w.G) x' ((dobrevProtocol w).rule s v).action) x' e'
        ((dobrevProtocol w).rule s v).state (afterHand cr ((dobrevProtocol w).rule s v).operation) ∧
    (own w (afterAct (net w.G) x' ((dobrevProtocol w).rule s v).action) x'
        ((dobrevProtocol w).rule s v).state = none ∨
      (∃ q, ((dobrevProtocol w).rule s v).operation = some (true, some q) ∧
        own w (afterAct (net w.G) x' ((dobrevProtocol w).rule s v).action) x'
          ((dobrevProtocol w).rule s v).state = some (x', q)) ∨
      (((dobrevProtocol w).rule s v).operation = none ∧
        own w (afterAct (net w.G) x' ((dobrevProtocol w).rule s v).action) x'
          ((dobrevProtocol w).rule s v).state = own w st x s)) ∧
    (∀ q, ((dobrevProtocol w).rule s v).operation = some (false, some q) →
      own w st x s = some (x', q)) := by
  obtain ⟨⟨m, hs, hok⟩, -, -⟩ := hinv hd
  have hcs2 : ∀ l ini rest, m.stk = .cs2 l ini :: rest → (hl : l < w.D) →
      0 < v.tokens (some ⟨l, hl⟩) ∧ l < v.degree := fun l ini rest hm hl => by
    obtain ⟨h1, h2⟩ := P1 m l ini rest hs hm hl
    exact ⟨P0 _ h2, by rw [hvd]; exact h1⟩
  have H := coreRule_hand w.n (delta w) w.D s v m hs (by rw [hvc]; exact hcr)
    (by rw [hvc]; exact hok) hcs2
  obtain ⟨⟨hA1, hA2⟩, m', hdec, hB, hC, hD, hE, hF, hG⟩ := H
  rw [hvc] at hB
  have eop : ((dobrevProtocol w).rule s v).operation =
      (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).operation := rfl
  have est : ((dobrevProtocol w).rule s v).state =
      (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).state := rfl
  have eac : ((dobrevProtocol w).rule s v).action =
      (guard s v (decorate w.D (coreRule w.n (delta w) s (forget v)))).action := rfl
  rw [eop, est, eac]
  by_cases hok' : opOK v (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = true
  · rw [guard_passes _ _ _ hok']
    -- the cases of the new head
    have hcs1new : ∀ l ini, m'.stk.head? = some (.cs1 l ini) → (hl : l < w.D) →
        (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = some (true, some ⟨l, hl⟩) ∧
        afterAct (net w.G) x' (decorate w.D (coreRule w.n (delta w) s (forget v))).action =
          .transit ⟨l, hl⟩ ∧ l < w.G.degree x' := by
      intro l ini hh hl
      obtain ⟨hop, hact⟩ := hC l ini hh hl
      have hlt : l < v.degree := by
        rw [hop] at hok'
        simp only [opOK, placeOK, Bool.and_eq_true, decide_eq_true_eq] at hok'
        exact hok'.1.1
      refine ⟨hop, ?_, by rw [← hvd]; exact hlt⟩
      rw [hact hlt]
      simp only [afterAct, net]
      simp [show l < w.G.degree x' by rw [← hvd]; exact hlt]
    have hcs2new : ∀ l ini, m'.stk.head? = some (.cs2 l ini) → (hl : l < w.D) →
        ∃ q : Fin w.D,
        (decorate w.D (coreRule w.n (delta w) s (forget v))).operation = none ∧
        afterAct (net w.G) x' (decorate w.D (coreRule w.n (delta w) s (forget v))).action =
          .transit q ∧ q.val < w.G.degree x' ∧ w.G.rev x' q = ⟨l, hl⟩ ∧
          l < w.G.degree (w.G.nbr x' q) ∧ own w st x s = some (w.G.nbr x' q, ⟨l, hl⟩) := by
      intro l ini hh hl
      obtain ⟨ini0, h0⟩ := hD l ini hh hl
      obtain ⟨rest0, hm0⟩ := head_eq h0
      obtain ⟨q, he', hq, hrev, hlq, hown⟩ := P2 m l ini0 rest0 hs hm0 hl
      obtain ⟨-, hnone, hgo⟩ := hE l ini0 h0
      have hact := hgo q (by rw [hve, he']) (by rw [hvd]; exact hq)
      refine ⟨q, hnone, ?_, hq, hrev, hlq, hown⟩
      rw [hact]
      simp only [afterAct, net]
      simp [hq]
    refine ⟨fun _ => ⟨⟨m', hdec, hB⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro M l ini rest hM hMs hl
      rw [hdec, Option.some.injEq] at hM
      subst hM
      obtain ⟨-, h2, h3⟩ := hcs1new l ini (by rw [hMs]; rfl) hl
      exact ⟨h2, h3⟩
    · intro M l ini rest hM hMs hl
      rw [hdec, Option.some.injEq] at hM
      subst hM
      obtain ⟨q, -, h2, h3, h4, h5, -⟩ := hcs2new l ini (by rw [hMs]; rfl) hl
      exact Or.inl ⟨q, h2, h3, h4, h5⟩
    · by_cases h1 : ∃ l ini rest, m'.stk = .cs1 l ini :: rest ∧ l < w.D
      · obtain ⟨l, ini, rest, hm1, hl⟩ := h1
        obtain ⟨hop, hst, -⟩ := hcs1new l ini (by rw [hm1]; rfl) hl
        refine Or.inr (Or.inl ⟨⟨l, hl⟩, hop, ?_⟩)
        rw [hst]
        exact own_cs1 w _ x' _ m' l ini rest hl (by simp) hdec hm1
      · by_cases h2 : ∃ l ini rest, m'.stk = .cs2 l ini :: rest ∧ l < w.D
        · obtain ⟨l, ini, rest, hm2, hl⟩ := h2
          obtain ⟨q, hop, hst, -, -, -, hown⟩ := hcs2new l ini (by rw [hm2]; rfl) hl
          refine Or.inr (Or.inr ⟨hop, ?_⟩)
          rw [hst, hown]
          exact own_cs2_transit w q x' _ m' l ini rest hl hdec hm2
        · refine Or.inl (own_none w _ x' _ m' hdec ?_ ?_)
          · intro l ini rest hm
            exact Nat.le_of_not_lt fun hl => h1 ⟨l, ini, rest, hm, hl⟩
          · intro l ini rest hm
            exact Nat.le_of_not_lt fun hl => h2 ⟨l, ini, rest, hm, hl⟩
    · intro q hq
      obtain ⟨ini, h0⟩ := hG q hq
      obtain ⟨rest0, hm0⟩ := head_eq h0
      exact (P1 m q.val ini rest0 hs hm0 q.isLt).2
  · obtain ⟨hst', hop', hact'⟩ :=
      guard_fires_keeps_state s v (decorate w.D (coreRule w.n (delta w) s (forget v)))
        (by simpa using hok')
    rw [hst', hop', hact']
    have hn1 : ∀ l ini rest, m.stk = .cs1 l ini :: rest → False := by
      intro l ini rest hm
      obtain ⟨-, hnone, -⟩ := hE l ini (by rw [hm]; rfl)
      apply hok'
      rw [hnone]
      rfl
    have hn2 : ∀ l ini rest, m.stk = .cs2 l ini :: rest → l < w.D → False := by
      intro l ini rest hm hl
      have htake := hF l ini (by rw [hm]; rfl) hl
      obtain ⟨h0, h1, h2⟩ := hA2 _ htake
      apply hok'
      rw [htake]
      simp [opOK, h0, h1, h2]
    have hown : own w .here x' s = none :=
      own_none w _ x' s m hs (fun l ini rest hm => (hn1 l ini rest hm).elim)
        (fun l ini rest hm => Nat.le_of_not_lt (hn2 l ini rest hm))
    have haa : afterAct (net w.G) x' (.wait : MobilityMatters.Papers.BlackHoleModel.Action w.D) =
        .here := rfl
    rw [haa]
    refine ⟨fun _ => ⟨⟨m, hs, hok⟩, ?_, ?_⟩, Or.inl hown, fun q hq => by cases hq⟩
    · intro M l ini rest hM hMs _
      rw [hs, Option.some.injEq] at hM
      subst hM
      exact (hn1 _ _ _ hMs).elim
    · intro M l ini rest hM hMs hl
      rw [hs, Option.some.injEq] at hM
      subst hM
      exact (hn2 _ _ _ hMs hl).elim

/-- **One computational step at the configuration level**: the agent `i` (old data in `c`) acts
at `x'` with entry `e'` and view `v` on the resources of `c`; every other agent is unchanged. -/
theorem bookInv_step (w : GraphInst) {k : ℕ} (c d : Configuration w k) (i : Fin k)
    (ih : BookInv w c) (hdi : c.agents.status i ≠ .dead)
    (x' : Fin w.n) (e' : Option (Fin w.D)) (v : LocalView w.D)
    (hvd : v.degree = w.G.degree x') (hve : v.entry = e')
    (hvt : ∀ p, v.tokens p = c.resources.places (x', p)) (hvc : v.carried = c.resources.carry i)
    (P1 : ∀ m l ini rest, Encodable.decode (α := Mem) (c.agents.state i) = some m →
      m.stk = .cs2 l ini :: rest → (hl : l < w.D) →
        l < w.G.degree x' ∧ ownerOf w c i = some (x', ⟨l, hl⟩))
    (P2 : ∀ m l ini rest, Encodable.decode (α := Mem) (c.agents.state i) = some m →
      m.stk = .cs1 l ini :: rest → (hl : l < w.D) →
        ∃ q : Fin w.D, e' = some q ∧ q.val < w.G.degree x' ∧ w.G.rev x' q = ⟨l, hl⟩ ∧
          l < w.G.degree (w.G.nbr x' q) ∧ ownerOf w c i = some (w.G.nbr x' q, ⟨l, hl⟩))
    (r : Resources w k)
    (hch : Chosen c.resources r i x' ((dobrevProtocol w).rule (c.agents.state i) v).operation)
    (hres : d.resources = r)
    (hfr : ∀ j, j ≠ i → d.agents.status j = c.agents.status j ∧ d.agents.pos j = c.agents.pos j ∧
      d.agents.state j = c.agents.state j ∧ d.agents.entry j = c.agents.entry j)
    (hst : d.agents.status i =
      afterAct (net w.G) x' ((dobrevProtocol w).rule (c.agents.state i) v).action)
    (hpos : d.agents.pos i = x') (hent : d.agents.entry i = e')
    (hstate : d.agents.state i = ((dobrevProtocol w).rule (c.agents.state i) v).state) :
    BookInv w d := by
  classical
  have P0 : ∀ q, own w (c.agents.status i) (c.agents.pos i) (c.agents.state i) = some (x', q) →
      0 < v.tokens (some q) := fun q hq => by
    rw [hvt]
    exact pos_of_owned ih (z := (x', q)) (by rw [ownerOf_eq]; exact hq)
  obtain ⟨hA, hBo, hCt⟩ := step_agent w (c.agents.status i) (c.agents.pos i) (c.agents.entry i)
    (c.agents.state i) (c.resources.carry i) x' e' v hvd hve hvc (agentInv_of ih i) hdi
    (ih.carry_le i) P0 P1 P2
  obtain ⟨hci, hcj, hge, hun, hput, htake⟩ := chosen_spec _ _ _ _ _ hch
  have hown_j : ∀ j, j ≠ i → ownerOf w d j = ownerOf w c j := by
    intro j hj
    obtain ⟨h1, h2, h3, -⟩ := hfr j hj
    rw [ownerOf_eq, ownerOf_eq, h1, h2, h3]
  have hown_i : ownerOf w d i = own w (afterAct (net w.G) x'
      ((dobrevProtocol w).rule (c.agents.state i) v).action) x'
      ((dobrevProtocol w).rule (c.agents.state i) v).state := by
    rw [ownerOf_eq, hst, hpos, hstate]
  refine bookInv_of w d ?_ ?_ ?_
  · intro j
    rw [hres]
    by_cases hj : j = i
    · rw [hj, hci]
      have := ih.carry_le i
      rcases ((dobrevProtocol w).rule (c.agents.state i) v).operation with _ | ⟨b, p⟩
      · exact this
      · cases b <;> simp [afterHand]
    · rw [hcj j hj]; exact ih.carry_le j
  · intro j
    by_cases hj : j = i
    · rw [hj, hst, hpos, hent, hstate, hres, hci]; exact hA
    · obtain ⟨h1, h2, h3, h4⟩ := hfr j hj
      rw [h1, h2, h3, h4, hres, hcj j hj]; exact agentInv_of ih j
  · intro z
    have hcount := card_swap (ownerOf w c) (ownerOf w d) i hown_j (some z)
    have hc := ih.owned z
    rw [hres]
    rw [hown_i] at hcount
    rcases hBo with hnone | ⟨q, hop, hod⟩ | ⟨hop, hod⟩
    · rw [hnone] at hcount
      by_cases ht : ∃ q, ((dobrevProtocol w).rule (c.agents.state i) v).operation =
          some (false, some q) ∧ z = (x', q)
      · obtain ⟨q, hq, rfl⟩ := ht
        have h1 := hCt q hq
        have h2 := htake q hq
        rw [← ownerOf_eq] at h1
        rw [h1] at hcount
        simp only [ite_true, reduceCtorEq, ite_false] at hcount
        dsimp only at hc ⊢
        omega
      · have hle := hge z (fun q hq hz => ht ⟨q, hq, hz⟩)
        simp only [reduceCtorEq, ite_false] at hcount
        split_ifs at hcount <;> omega
    · rw [hod] at hcount
      have hle := hge z (fun q' hq' => by rw [hop] at hq'; cases hq')
      by_cases hz : z = (x', q)
      · subst hz
        have h2 := hput q hop
        dsimp only at hc hle ⊢
        split_ifs at hcount <;> omega
      · have hne : (some (x', q) : Option (Fin w.n × Fin w.D)) ≠ some z := by
          intro h; exact hz (Option.some.inj h).symm
        simp only [hne, ite_false] at hcount
        split_ifs at hcount <;> omega
    · rw [hod, ← ownerOf_eq] at hcount
      have heq := hun z (fun b q' hq' => by rw [hop] at hq'; cases hq')
      rw [heq]
      omega

theorem bookInv_initial (w : GraphInst) (k : ℕ) : BookInv w (initial w k (dobrevProtocol w)) := by
  classical
  have hdec : ∀ i, Encodable.decode (α := Mem) ((initial w k (dobrevProtocol w)).agents.state i) =
      some mem0 := fun i => Encodable.encodek mem0
  have hstk : mem0.stk = [Fr.ini0] := rfl
  refine bookInv_of w _ (fun i => le_rfl) ?_ ?_
  · intro i _
    refine ⟨⟨mem0, hdec i, ?_⟩, ?_, ?_⟩
    · rw [hstk]; exact ⟨rfl, trivial⟩
    · intro m l ini rest hm hms
      rw [hdec i, Option.some.injEq] at hm
      subst hm
      rw [hstk] at hms; cases hms
    · intro m l ini rest hm hms
      rw [hdec i, Option.some.injEq] at hm
      subst hm
      rw [hstk] at hms; cases hms
  · intro z
    have hn : ∀ i, ownerOf w (initial w k (dobrevProtocol w)) i = none := fun i =>
      own_none w _ _ _ mem0 (hdec i) (fun l ini rest h => by rw [hstk] at h; cases h)
        (fun l ini rest h => by rw [hstk] at h; cases h)
    simp [hn]

theorem bookInv_death (w : GraphInst) {k : ℕ} (b : Fin w.n) (c : Configuration w k) (i : Fin k)
    (p : Fin w.D) (black : w.G.nbr (c.agents.pos i) p = b) (ih : BookInv w c) :
    BookInv w (destroy c b i p) := by
  classical
  obtain ⟨hpl, hca, hsta, hent, hpos, hstu⟩ := destroy_fields c b i p black
  have hown_j : ∀ j, j ≠ i → ownerOf w (destroy c b i p) j = ownerOf w c j := by
    intro j hj
    rw [ownerOf_eq, ownerOf_eq, hsta, hpos, hstu, Function.update_of_ne hj]
  have hown_i : ownerOf w (destroy c b i p) i = none := by
    rw [ownerOf_eq, hstu, Function.update_self]; exact own_dead w _ _
  refine bookInv_of w _ ?_ ?_ ?_
  · intro j
    rw [hca]
    by_cases hj : j = i
    · rw [hj, Function.update_self]; exact Nat.zero_le _
    · rw [Function.update_of_ne hj]; exact ih.carry_le j
  · intro j
    by_cases hj : j = i
    · intro hd; rw [hj, hstu, Function.update_self] at hd; exact (hd rfl).elim
    · rw [hstu, Function.update_of_ne hj, hpos, hent, hsta, hca, Function.update_of_ne hj]
      exact agentInv_of ih j
  · intro z
    have hcount := card_swap (ownerOf w c) (ownerOf w (destroy c b i p)) i hown_j (some z)
    have hc := ih.owned z
    rw [hown_i] at hcount
    rw [hpl]
    simp only [reduceCtorEq, ite_false, add_zero] at hcount
    split_ifs at hcount <;> omega


/-- **p. 30, Claims 2–3.** The bookkeeping invariant holds on every reachable configuration. -/
theorem bookInv_reachable (w : GraphInst) {k : ℕ} (b : Fin w.n) {c : Configuration w k}
    (h : Reachable b (dobrevProtocol w) c) : BookInv w c := by
  induction h with
  | initial => exact bookInv_initial w k
  | @next c _ i _ _ hs ih =>
    cases hs with
    | delay => exact ih
    | node _ r en hc ht =>
      obtain ⟨hres, hsta, hent, hpos, hstu⟩ := compute_fields' c i r
        ((dobrevProtocol w).rule (c.agents.state i) (localView c i))
      have hhere := en.1
      have hdi : c.agents.status i ≠ .dead := by rw [hhere]; simp
      refine bookInv_step w c _ i ih hdi (c.agents.pos i) (c.agents.entry i) (localView c i)
        rfl rfl (fun _ => rfl) rfl ?_ ?_ r hc hres ?_ ?_ ?_ ?_ ?_
      · intro m l ini rest hs hm hl
        rcases ih.cs2 i m l ini rest hdi hs hm hl with ⟨p, hp, -⟩ | ⟨-, -, hlt⟩
        · rw [hhere] at hp; cases hp
        · refine ⟨hlt, ?_⟩
          rw [ownerOf_eq, hhere]
          exact own_cs2_here w _ _ m l ini rest hl hs hm
      · intro m l ini rest hs hm hl
        have := (ih.cs1 i m l ini rest hdi hs hm hl).1
        rw [hhere] at this; cases this
      · intro j hj
        rw [hsta, hpos, hstu, Function.update_of_ne hj, Function.update_of_ne hj, hent]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [hstu, Function.update_self]
      · rw [hpos]
      · rw [hent]
      · rw [hsta, Function.update_self]
    | arrival _ p tail transit fifo safe r hc ht =>
      obtain ⟨dres, dsta, dent, dpos, dstu⟩ := delivered_fields c b i p safe
      have e1 : (delivered c b i p).agents.state i = c.agents.state i := by rw [dsta]
      rw [e1] at hc ⊢
      obtain ⟨hres, hsta, hent, hpos, hstu⟩ := compute_fields' (delivered c b i p) i r
        ((dobrevProtocol w).rule (c.agents.state i) (localView (delivered c b i p) i))
      have hdi : c.agents.status i ≠ .dead := by rw [transit]; simp
      have hpi : (delivered c b i p).agents.pos i = w.G.nbr (c.agents.pos i) p := by
        rw [dpos, Function.update_self]
      have hpi' : w.G.nbr (c.agents.pos i) p = (delivered c b i p).agents.pos i := hpi.symm
      refine bookInv_step w c _ i ih hdi (w.G.nbr (c.agents.pos i) p)
        (some (w.G.rev (c.agents.pos i) p)) (localView (delivered c b i p) i)
        (by show w.G.degree _ = _; rw [hpi])
        (by show (delivered c b i p).agents.entry i = _; rw [dent, Function.update_self])
        (fun q => by show (delivered c b i p).resources.places _ = _; rw [dres, hpi])
        (by show (delivered c b i p).resources.carry i = _; rw [dres]) ?_ ?_ r
        (by rw [hpi'] at hc ⊢; exact hc) hres ?_ ?_ ?_ ?_ ?_
      · intro m l ini rest hs hm hl
        rcases ih.cs2 i m l ini rest hdi hs hm hl with ⟨p0, hp0, hpd, hrev, hlt⟩ | ⟨hh, -, -⟩
        · rw [transit] at hp0
          cases hp0
          refine ⟨hlt, ?_⟩
          rw [ownerOf_eq, transit]
          exact own_cs2_transit w p _ _ m l ini rest hl hs hm
        · rw [transit] at hh; cases hh
      · intro m l ini rest hs hm hl
        obtain ⟨hp0, hlt⟩ := ih.cs1 i m l ini rest hdi hs hm hl
        rw [transit] at hp0
        cases hp0
        have hpv : (⟨l, hl⟩ : Fin w.D).val < w.G.degree (c.agents.pos i) := hlt
        refine ⟨w.G.rev (c.agents.pos i) ⟨l, hl⟩, rfl, w.G.rev_valid _ _ hpv,
          rev_rev w _ _ hpv, ?_, ?_⟩
        · rw [w.G.rev_spec _ _ hpv]; exact hlt
        · rw [w.G.rev_spec _ _ hpv, ownerOf_eq]
          exact own_cs1 w _ _ _ m l ini rest hl hdi hs hm
      · intro j hj
        rw [hsta, hpos, hstu, Function.update_of_ne hj, Function.update_of_ne hj, hent,
          dsta, dpos, dent, dstu, Function.update_of_ne hj, Function.update_of_ne hj,
          Function.update_of_ne hj]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [hstu, Function.update_self, hpi]
      · rw [hpos, hpi]
      · rw [hent, dent, Function.update_self]
      · rw [hsta, Function.update_self]
    | death i p tail transit fifo black => exact bookInv_death w b c i p black ih

end MobilityMatters.Survey.BlackHoleSearch.TokensProtocolBookInv

