module

public import MobilityMatters.Papers.BlackHoleRingTwoAgents

@[expose] public section

/-!
# Two agents with a sense of direction locate the black hole on every 2-connected graph

In the papers' asynchronous model (`Papers/BlackHoleModel.lean`: whiteboards accessed in
mutual exclusion, fair adversarial schedules, explicit termination with a path to the black
hole), two agents that know the number of nodes `n` and a **weak sense of direction** `c`
(`WeakSoD`: from any node, two valid port sequences get the same code exactly when they end
at the same node), but not the graph, solve black hole search on every 2-connected
port-labelled graph, for every home base `h`, every black hole `b ≠ h` and every fair
schedule: `two_agents_solve_sod`, with its coded form `two_agents_solve_sod_coded`
(`sodProtocolCoded n D c : Protocol ℕ ℕ D`).  The protocol depends on `n`, `D` and `c` only.
Simplicity (`NoLoops`) is not needed.  `WeakSoD` is stated as in `Assemble/BlackHole.lean`
(the same definition, restated here so that `Papers/` does not import `Assemble/`).

## The protocol (`actF`)

Nodes are named by the code of a walk from home.  The home whiteboard (`Rec`) holds the
explored list (entries `(path, deg)`: a port path from `h` to a safe node other than `h`, and
its degree; the code of an entry is recomputed as `c path`) and the two claims
(`Option ℕ`, the code of the node an agent explores).  Other whiteboards never change.  The
frontier (`frontier`) is the list of paths `π ++ [p]` with `(π, d)` home (`([], deg h)`, the
degree read from the view at home) or an entry, `p < d`, whose code is not known.
* `home`: if `n - 2` entries are explored, stop with the first frontier path; else claim the
  first frontier path whose code is not the other agent's claim and take its first port (wait
  if there is none).
* `out`: push the entry port on the stack; at the claimed node record its degree and turn
  back through the entry port; else take the next port of the path.
* `back`: pop a port and take it; at home (empty stack) append `(path, deg)` to the explored
  list and clear the claim (a wait action; the next home action follows).

## The proof

* `RecOK`: the entries are valid paths through safe nodes to pairwise distinct nodes other
  than `h` and `b`, with the right degree and length `≤` the number of entries (so
  `ex_len`: at most `n - 2` entries).  `TripOK`: the path of a trip is valid, its inner nodes
  are safe, its target is not known.
* `AgOK`: the claim on the whiteboard is the code of the trip; the position along the trip
  (out: `walk (P.take (m+1))`, stack = return ports `rpath` of the prefix; back: the
  reverse), a dead agent was out with target `b`, a stopped agent is at home with an output
  that leads to `b`.  `Inv`: these, and two trips have distinct targets (`Dist`; claims
  differ by the atomic check, `WeakSoD` turns codes into nodes); so not both agents die.
* Stopping is correct (`stop_ok`): with `n - 2` entries all nodes but `b` are known, and some
  frontier edge exists (2-connectivity), so the first one leads to `b`.
* Progress (`safe_frontier`, `wait_partner`): with fewer entries, `G - b` connected gives a
  frontier edge to a safe node, so a waiting agent waits for the other agent, which is alive
  and on a trip.
* Liveness: the measure `Phi` (entries, and the positions of both agents in their trips) is
  bounded and never decreases, and increases with every action except waiting
  (`step_cases`); so it is eventually constant (`eventually_const`); after that every
  scheduled agent is stopped or dead, since a waiting agent's partner would make progress at
  its next action (`stable_between`).  Fairness gives an instant where both agents are
  stopped or dead.

## Deviations from the brief

The entries store `(path, deg)`, not `(code, path, deg)` (the code is `c path`); the home base
is not an entry (its degree is read from the view at home, as `board0` cannot depend on the
graph), so the stopping threshold is `n - 2` entries; `NoLoops` is dropped.
-/

namespace MobilityMatters.Papers.BlackHoleSodTwoAgents

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth oth_ne oth_oth fin2_cases codeProtocol
  solves_code)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- **Weak sense of direction**: the coding `c` names the nodes consistently: from any node,
two walks get the same code exactly when they end at the same node. -/
def WeakSoD {V : Type*} {D : ℕ} (G : PortGraph V D) (c : List (Fin D) → ℕ) : Prop :=
  ∀ x (p q : List (Fin D)) y z, follow (net G) x p = some y → follow (net G) x q = some z →
    (c p = c q ↔ y = z)

/-! ## The protocol -/

/-- The phase of an agent. -/
inductive Mode where
  /-- at the home base, ready to pick a new node -/
  | home
  /-- walking to the claimed node -/
  | out
  /-- walking back home -/
  | back
  deriving DecidableEq

/-- The state of an agent: its identifier, its phase, the port path `P` from home to the node
it explores, the stack `stk` of return ports, and the degree `dg` of the explored node. -/
structure St (D : ℕ) where
  /-- the identifier -/
  id : Fin 2
  /-- the phase -/
  mode : Mode
  /-- the path from home to the claimed node -/
  P : List (Fin D)
  /-- the return ports (the last one on top) -/
  stk : List (Fin D)
  /-- the degree of the claimed node, once visited -/
  dg : ℕ

/-- The home whiteboard: the explored nodes (path from home, degree) and the two claims. -/
abbrev Rec (D : ℕ) := List (List (Fin D) × ℕ) × (Option ℕ × Option ℕ)

/-- The claim of agent `i`. -/
def getC (w : Option ℕ × Option ℕ) (i : Fin 2) : Option ℕ := if i.val = 0 then w.1 else w.2

/-- Writing the claim of agent `i`. -/
def putC (w : Option ℕ × Option ℕ) (i : Fin 2) (x : Option ℕ) : Option ℕ × Option ℕ :=
  if i.val = 0 then (x, w.2) else (w.1, x)

@[simp] lemma getC_putC_self (w : Option ℕ × Option ℕ) (i : Fin 2) (x : Option ℕ) :
    getC (putC w i x) i = x := by
  fin_cases i <;> simp [getC, putC]

@[simp] lemma getC_putC_oth (w : Option ℕ × Option ℕ) (i : Fin 2) (x : Option ℕ) :
    getC (putC w i x) (oth i) = getC w (oth i) := by
  fin_cases i <;> simp [getC, putC, oth]

variable {D : ℕ}

/-- The codes of the known nodes: the home base and the explored nodes. -/
def known (c : List (Fin D) → ℕ) (ex : List (List (Fin D) × ℕ)) : List ℕ :=
  c [] :: ex.map (fun e => c e.1)

/-- The edges out of the known nodes, as paths from home (`dh`: the degree of home). -/
def cands (dh : ℕ) (ex : List (List (Fin D) × ℕ)) : List (List (Fin D)) :=
  (([], dh) :: ex).flatMap
    (fun e => ((List.finRange D).filter (fun p => decide (p.val < e.2))).map (fun p => e.1 ++ [p]))

/-- The **frontier**: the edges out of the known nodes whose far end is not known. -/
def frontier (c : List (Fin D) → ℕ) (dh : ℕ) (ex : List (List (Fin D) × ℕ)) :
    List (List (Fin D)) :=
  (cands dh ex).filter (fun q => decide (c q ∉ known c ex))

/-- One atomic action.
* `home`: if `n - 2` nodes besides home are explored, stop with the path of a frontier edge;
  else claim the first frontier edge whose far end the other agent has not claimed and take
  its first port (or wait if there is none).
* `out`: push the entry port; at the claimed node, record its degree and turn back; else take
  the next port of the path.
* `back`: pop a return port and take it; at home (empty stack) add the node to the explored
  list and clear the claim. -/
def actF (n : ℕ) (c : List (Fin D) → ℕ) (s : St D) (v : View (Rec D) D) :
    St D × Rec D × Action D :=
  match s.mode with
  | .home =>
    if n - 2 ≤ v.board.1.length then (s, v.board, .stop ((frontier c v.deg v.board.1).headD []))
    else
      match (frontier c v.deg v.board.1).find?
          (fun q => decide (getC v.board.2 (oth s.id) ≠ some (c q))) with
      | some (p :: rest) =>
        ({ s with mode := .out, P := p :: rest, stk := [] },
          (v.board.1, putC v.board.2 s.id (some (c (p :: rest)))), .go p)
      | _ => (s, v.board, .wait)
  | .out =>
    match v.entry with
    | none => (s, v.board, .wait)
    | some e =>
      if s.stk.length + 1 = s.P.length then ({ s with mode := .back, dg := v.deg }, v.board, .go e)
      else
        match s.P[s.stk.length + 1]? with
        | some p => ({ s with stk := e :: s.stk }, v.board, .go p)
        | none => (s, v.board, .wait)
  | .back =>
    match s.stk with
    | [] => ({ s with mode := .home }, (v.board.1 ++ [(s.P, s.dg)], putC v.board.2 s.id none),
        .wait)
    | e :: rest => ({ s with stk := rest }, v.board, .go e)

/-- The initial state of agent `i`. -/
def st0 (i : Fin 2) : St D := ⟨i, .home, [], [], 0⟩

/-- **The protocol with a sense of direction**: it knows `n`, `D` and the coding `c`. -/
def sodProtocol (n D : ℕ) (c : List (Fin D) → ℕ) : Protocol (St D) (Rec D) D where
  init k := st0 ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := ([], (none, none))
  act s v := actF n c s v

/-! ## Walks -/

section Walk

variable {V : Type*} (G : PortGraph V D)

/-- The node reached from `x` along the ports `ps` (no validity check). -/
def walk : V → List (Fin D) → V
  | x, [] => x
  | x, p :: ps => walk (G.nbr x p) ps

lemma walk_append (x : V) (l₁ l₂ : List (Fin D)) :
    walk G x (l₁ ++ l₂) = walk G (walk G x l₁) l₂ := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons p ps ih => exact ih _

lemma walk_snoc (x : V) (l : List (Fin D)) (p : Fin D) :
    walk G x (l ++ [p]) = G.nbr (walk G x l) p := by
  rw [walk_append]; rfl

lemma walk_take_succ (ps : List (Fin D)) (x : V) (k : ℕ) (hk : k < ps.length) :
    walk G x (ps.take (k + 1)) = G.nbr (walk G x (ps.take k)) ps[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, walk_append]; rfl

lemma follow_eq (ps : List (Fin D)) (x : V)
    (hv : ∀ k (hk : k < ps.length), ps[k].val < G.degree (walk G x (ps.take k))) :
    follow (net G) x ps = some (walk G x ps) := by
  induction ps generalizing x with
  | nil => rfl
  | cons p ps ih =>
    have h0 : p.val < G.degree x := by
      have := hv 0 (by simp); simp only [List.take_zero, walk, List.getElem_cons_zero] at this
      exact this
    have h0' : p.val < (net G).degree x := h0
    simp only [follow, walk, h0', ↓reduceIte]
    refine ih _ (fun k hk => ?_)
    have := hv (k + 1) (by simp; omega)
    simp only [List.take_succ_cons, walk, List.getElem_cons_succ] at this
    exact this

/-- The return ports of a walk: the ports that lead back from `walk x l` to `x`, the first
one on top. -/
def rpath : V → List (Fin D) → List (Fin D)
  | _, [] => []
  | x, p :: ps => rpath (G.nbr x p) ps ++ [G.rev x p]

lemma rpath_snoc (x : V) (l : List (Fin D)) (p : Fin D) :
    rpath G x (l ++ [p]) = G.rev (walk G x l) p :: rpath G x l := by
  induction l generalizing x with
  | nil => rfl
  | cons q l ih => simp [rpath, ih, walk]

lemma rpath_take_succ (ps : List (Fin D)) (x : V) (k : ℕ) (hk : k < ps.length) :
    rpath G x (ps.take (k + 1)) = G.rev (walk G x (ps.take k)) ps[k] :: rpath G x (ps.take k) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  exact rpath_snoc G x _ _

/-- The path `P` from `h` has valid ports. -/
def PathOK (h : V) (P : List (Fin D)) : Prop :=
  ∀ k (hk : k < P.length), P[k].val < G.degree (walk G h (P.take k))

lemma pathOK_snoc {h : V} {l : List (Fin D)} {p : Fin D} (hl : PathOK G h l)
    (hp : p.val < G.degree (walk G h l)) : PathOK G h (l ++ [p]) := by
  intro k hk
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k < l.length
  · rw [List.take_append_of_le_length (by omega), List.getElem_append_left hk']
    exact hl k hk'
  · have hk2 : k = l.length := by omega
    subst hk2
    rw [List.take_left, List.getElem_append_right (le_refl _)]
    simpa using hp

/-- Popping a return port: it is a valid port of the current node, it leads one step back,
and the rest of the stack is the return path of the shorter prefix. -/
lemma rpath_head {h : V} {P : List (Fin D)} (hP : PathOK G h P) {k : ℕ} (hk : k < P.length)
    {e : Fin D} {rest : List (Fin D)} (he : rpath G h (P.take (k + 1)) = e :: rest) :
    e.val < G.degree (walk G h (P.take (k + 1))) ∧
      G.nbr (walk G h (P.take (k + 1))) e = walk G h (P.take k) ∧
      rest = rpath G h (P.take k) := by
  rw [rpath_take_succ G P h k hk] at he
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  rw [walk_take_succ G P h k hk]
  exact ⟨G.rev_valid _ _ (hP k hk), G.rev_spec _ _ (hP k hk), rfl⟩

end Walk

/-! ## Names, the explored list and the frontier -/

section Front

variable {V : Type*} [Fintype V] [DecidableEq V] (G : PortGraph V D) (h b : V)
  (c : List (Fin D) → ℕ)

/-- The known nodes: the home base and the explored nodes. -/
def nodes (ex : List (List (Fin D) × ℕ)) : List V := h :: ex.map (fun e => walk G h e.1)

/-- An explored entry: a valid path from home through safe nodes to a safe node, and the
degree of that node. -/
structure EntOK (ex : List (List (Fin D) × ℕ)) (e : List (Fin D) × ℕ) : Prop where
  valid : PathOK G h e.1
  safe : ∀ k ≤ e.1.length, walk G h (e.1.take k) ≠ b
  deg : e.2 = G.degree (walk G h e.1)
  len : e.1.length ≤ ex.length

/-- The explored list: correct entries, pairwise distinct nodes, none of them home. -/
structure RecOK (ex : List (List (Fin D) × ℕ)) : Prop where
  ent : ∀ e ∈ ex, EntOK G h b ex e
  nodup : (nodes G h ex).Nodup

/-- The path of a trip: valid, through safe nodes, to a node that is not known. -/
structure TripOK (ex : List (List (Fin D) × ℕ)) (P : List (Fin D)) : Prop where
  valid : PathOK G h P
  pos : 1 ≤ P.length
  safe : ∀ k < P.length, walk G h (P.take k) ≠ b
  fresh : walk G h P ∉ nodes G h ex
  len : P.length ≤ ex.length + 1

variable {G h b c}

lemma code_iff (hc : WeakSoD G c) {P Q : List (Fin D)} (hP : PathOK G h P) (hQ : PathOK G h Q) :
    c P = c Q ↔ walk G h P = walk G h Q :=
  hc h P Q _ _ (follow_eq G P h hP) (follow_eq G Q h hQ)

lemma mem_frontier {dh : ℕ} {ex : List (List (Fin D) × ℕ)} {q : List (Fin D)} :
    q ∈ frontier c dh ex ↔
      (∃ e ∈ ([], dh) :: ex, ∃ p : Fin D, p.val < e.2 ∧ e.1 ++ [p] = q) ∧ c q ∉ known c ex := by
  simp only [frontier, cands, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and, decide_eq_true_eq]

lemma entOK_mono {ex ex' : List (List (Fin D) × ℕ)} {e : List (Fin D) × ℕ}
    (he : EntOK G h b ex e) (hl : ex.length ≤ ex'.length) : EntOK G h b ex' e :=
  ⟨he.valid, he.safe, he.deg, he.len.trans hl⟩

/-- The sources of the frontier edges are correct (home included). -/
lemma src_ok (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex)
    {e : List (Fin D) × ℕ} (he : e ∈ ([], G.degree h) :: ex) :
    PathOK G h e.1 ∧ (∀ k ≤ e.1.length, walk G h (e.1.take k) ≠ b) ∧
      e.2 = G.degree (walk G h e.1) ∧ e.1.length ≤ ex.length ∧ walk G h e.1 ∈ nodes G h ex := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨fun k hk => absurd hk (by simp), fun k _ => ?_, rfl, by simp, List.mem_cons_self⟩
    simpa [walk] using hb.symm
  · have := hR.ent e he
    exact ⟨this.valid, this.safe, this.deg, this.len,
      List.mem_cons_of_mem _ (List.mem_map.2 ⟨e, he, rfl⟩)⟩

/-- A frontier edge is a correct trip. -/
lemma frontier_trip (hc : WeakSoD G c) (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)}
    (hR : RecOK G h b ex) {q : List (Fin D)} (hq : q ∈ frontier c (G.degree h) ex) :
    TripOK G h b ex q := by
  obtain ⟨⟨e, he, p, hp, rfl⟩, hk⟩ := mem_frontier.1 hq
  obtain ⟨hv, hs, hd, hl, -⟩ := src_ok hb hR he
  have hq' : PathOK G h (e.1 ++ [p]) := pathOK_snoc G hv (by rw [← hd]; exact hp)
  refine ⟨hq', by simp, fun k hk => ?_, fun hm => ?_, by simp; omega⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [List.take_append_of_le_length (by omega)]
    exact hs k (by omega)
  · apply hk
    rcases List.mem_cons.1 hm with h0 | h0
    · exact List.mem_cons.2 (Or.inl ((code_iff hc hq' (fun k hk => absurd hk (by simp))).2
        (by rw [h0]; rfl)))
    · obtain ⟨e', he', h1⟩ := List.mem_map.1 h0
      exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', he',
        ((code_iff hc (hR.ent e' he').valid hq').2 h1)⟩)

/-- An edge from a known node to an unknown one is a frontier edge. -/
lemma frontier_of_adj (hc : WeakSoD G c) (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)}
    (hR : RecOK G h b ex) {a a' : V} (ha : a ∈ nodes G h ex) (ha' : a' ∉ nodes G h ex)
    (hadj : Adj G a a') : ∃ q ∈ frontier c (G.degree h) ex, walk G h q = a' := by
  obtain ⟨p, hp, rfl⟩ := hadj
  obtain ⟨e, he, hea⟩ : ∃ e ∈ ([], G.degree h) :: ex, walk G h e.1 = a := by
    rcases List.mem_cons.1 ha with h0 | ha
    · exact ⟨([], G.degree h), List.mem_cons_self, h0.symm⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩
  obtain ⟨hv, -, hd, -, -⟩ := src_ok hb hR he
  subst hea
  have hq' : PathOK G h (e.1 ++ [p]) := pathOK_snoc G hv hp
  have hw : walk G h (e.1 ++ [p]) = G.nbr (walk G h e.1) p := walk_snoc G _ _ _
  refine ⟨e.1 ++ [p], mem_frontier.2 ⟨⟨e, he, p, by rw [hd]; exact hp, rfl⟩, fun hm => ?_⟩, hw⟩
  apply ha'
  rw [← hw]
  rcases List.mem_cons.1 hm with h0 | h0
  · have := (code_iff hc hq' (fun k hk => absurd hk (by simp))).1 h0
    rw [this]; exact List.mem_cons_self
  · obtain ⟨e', he', h1⟩ := List.mem_map.1 h0
    have := (code_iff hc (hR.ent e' he').valid hq').1 h1
    rw [← this]
    exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨e', he', rfl⟩)

lemma b_not_mem (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex) :
    b ∉ nodes G h ex := by
  intro hm
  rcases List.mem_cons.1 hm with h0 | h0
  · exact hb h0
  · obtain ⟨e, he, h1⟩ := List.mem_map.1 h0
    have := (hR.ent e he).safe e.1.length le_rfl
    rw [List.take_length] at this
    exact this h1

lemma ex_len (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex) :
    ex.length + 2 ≤ Fintype.card V := by
  have := (List.nodup_cons.2 ⟨b_not_mem hb hR, hR.nodup⟩).length_le_card
  simp [nodes] at this
  omega

/-- An edge across a set, from a walk that starts in it and ends outside. -/
lemma crossing {r : V → V → Prop} (A : V → Prop) {x y : V} (hxy : Relation.ReflTransGen r x y)
    (hx : A x) (hy : ¬ A y) : ∃ a a', A a ∧ ¬ A a' ∧ r a a' := by
  induction hxy with
  | refl => exact absurd hx hy
  | @tail m y' _ hmy ih =>
    by_cases hm : A m
    · exact ⟨m, _, hm, hy, hmy⟩
    · exact ih hm

/-- With `n - 2` explored nodes, every node but the black hole is known. -/
lemma all_known (hb : b ≠ h) {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex)
    (hn : Fintype.card V - 2 ≤ ex.length) (h3 : 3 ≤ Fintype.card V) {y : V} (hy : y ≠ b) :
    y ∈ nodes G h ex := by
  by_contra hm
  have hnd : (y :: b :: nodes G h ex).Nodup :=
    List.nodup_cons.2 ⟨by simp [hy, hm], List.nodup_cons.2 ⟨b_not_mem hb hR, hR.nodup⟩⟩
  have := hnd.length_le_card
  simp [nodes] at this
  omega

/-- **Stopping is correct**: with `n - 2` explored nodes, the first frontier edge leads to
the black hole. -/
lemma stop_ok (hc : WeakSoD G c) (hb : b ≠ h) (h2 : TwoConnected G)
    {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex)
    (hn : Fintype.card V - 2 ≤ ex.length) :
    follow (net G) h ((frontier c (G.degree h) ex).headD []) = some b := by
  obtain ⟨z, hzh, hzb⟩ : ∃ z, z ≠ h ∧ z ≠ b := by
    by_contra hcon
    push Not at hcon
    have : (Finset.univ : Finset V) ⊆ {h, b} := fun z _ => by
      by_cases hz : z = h
      · simp [hz]
      · simp [hcon z hz]
    have := Finset.card_le_card this
    have := Finset.card_le_two (a := h) (b := b)
    have := h2.1
    rw [Finset.card_univ] at *
    omega
  have hpath := h2.2 z h b hzh.symm hzb.symm
  obtain ⟨a, a', ha, ha', hr⟩ := crossing (fun x => x ∈ nodes G h ex) hpath List.mem_cons_self
    (b_not_mem hb hR)
  obtain ⟨q, hq, -⟩ := frontier_of_adj hc hb hR ha ha' hr.2.2
  have hne : frontier c (G.degree h) ex ≠ [] := List.ne_nil_of_mem hq
  obtain ⟨q₀, l, hql⟩ := List.exists_cons_of_ne_nil hne
  have hq₀ : q₀ ∈ frontier c (G.degree h) ex := by rw [hql]; exact List.mem_cons_self
  have hT := frontier_trip hc hb hR hq₀
  rw [hql, List.headD_cons, follow_eq G _ _ hT.valid]
  congr 1
  by_contra hne'
  exact hT.fresh (all_known hb hR hn h2.1 hne')

/-- **Progress is possible**: with fewer than `n - 2` explored nodes, some frontier edge leads
to a node other than the black hole. -/
lemma safe_frontier (hc : WeakSoD G c) (hb : b ≠ h) (h2 : TwoConnected G)
    {ex : List (List (Fin D) × ℕ)} (hR : RecOK G h b ex)
    (hn : ex.length < Fintype.card V - 2) :
    ∃ q ∈ frontier c (G.degree h) ex, walk G h q ≠ b := by
  obtain ⟨y, hy, hyb⟩ : ∃ y, y ∉ nodes G h ex ∧ y ≠ b := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset V) ⊆ (b :: nodes G h ex).toFinset := fun y _ => by
      by_cases hy : y = b
      · simp [hy]
      · have := hcon y
        rw [List.mem_toFinset]
        by_contra hm
        exact hy (this (fun hm' => hm (List.mem_cons_of_mem _ hm')))
    have h1 := Finset.card_le_card hsub
    have h2 := List.toFinset_card_le (b :: nodes G h ex)
    rw [Finset.card_univ] at h1
    have h3 : (b :: nodes G h ex).length = ex.length + 2 := by simp [nodes]
    omega
  have hpath := h2.2 b h y hb.symm hyb
  obtain ⟨a, a', ha, ha', hr⟩ := crossing (fun x => x ∈ nodes G h ex) hpath List.mem_cons_self hy
  obtain ⟨q, hq, hw⟩ := frontier_of_adj hc hb hR ha ha' hr.2.2
  exact ⟨q, hq, by rw [hw]; exact hr.2.1⟩

end Front

/-! ## The invariant -/

section Inv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : PortGraph V D) (h b : V)
  (c : List (Fin D) → ℕ)

/-- The configurations. -/
abbrev Cfg (V : Type*) (D : ℕ) := Config V (St D) (Rec D) D 2

/-- The facts about agent `i`, in state `s` with status `st` at node `x`, entered through
`en`, when the home whiteboard holds `R`.  `m = s.stk.length` is the number of moves of the
current trip done (out) or still to do (back). -/
structure AgOK (i : Fin 2) (s : St D) (st : Status D) (x : V) (en : Option (Fin D)) (R : Rec D) :
    Prop where
  hid : s.id = i
  hcl : getC R.2 i = if s.mode = .home then none else some (c s.P)
  htrip : s.mode ≠ .home → TripOK G h b R.1 s.P
  hhome : s.mode = .home → (st = .here → x = h) ∧ ∀ p, st ≠ .transit p
  hoh : s.mode = .out → st = .here → s.stk.length + 1 ≤ s.P.length ∧
    x = walk G h (s.P.take (s.stk.length + 1)) ∧ x ≠ b ∧
    ∃ e, en = some e ∧ rpath G h (s.P.take (s.stk.length + 1)) = e :: s.stk
  hot : s.mode = .out → ∀ p, st = .transit p → s.stk.length < s.P.length ∧
    x = walk G h (s.P.take s.stk.length) ∧ s.P[s.stk.length]? = some p ∧
    s.stk = rpath G h (s.P.take s.stk.length)
  hbk : s.mode = .back → walk G h s.P ≠ b ∧ s.dg = G.degree (walk G h s.P)
  hbh : s.mode = .back → st = .here → s.stk.length < s.P.length ∧
    x = walk G h (s.P.take s.stk.length) ∧ s.stk = rpath G h (s.P.take s.stk.length)
  hbt : s.mode = .back → ∀ p, st = .transit p → s.stk.length + 1 ≤ s.P.length ∧
    x = walk G h (s.P.take (s.stk.length + 1)) ∧
    p :: s.stk = rpath G h (s.P.take (s.stk.length + 1))
  hdead : st = .dead → s.mode = .out ∧ walk G h s.P = b
  hdone : ∀ o, st = .done o → x = h ∧ s.mode = .home ∧ follow (net G) h o = some b

/-- The facts about agent `i` in `cf`. -/
def AgOf (cf : Cfg V D) (i : Fin 2) : Prop :=
  AgOK G h b c i (cf.state i) (cf.status i) (cf.pos i) (cf.entry i) (cf.board h)

/-- Two agents on trips explore different nodes. -/
def Dist (s₀ s₁ : St D) : Prop :=
  s₀.mode ≠ .home → s₁.mode ≠ .home → walk G h s₀.P ≠ walk G h s₁.P

/-- **The invariant.** -/
structure Inv (cf : Cfg V D) : Prop where
  hrec : RecOK G h b (cf.board h).1
  ag : ∀ i, AgOf G h b c cf i
  dist : ∀ i, Dist G h (cf.state i) (cf.state (oth i))

/-- The position of an agent in its trip. -/
def tau (n : ℕ) (s : St D) : Status D → ℕ
  | .here => match s.mode with
    | .home => 0
    | .out => 2 * s.stk.length + 2
    | .back => 4 * s.P.length - 2 * s.stk.length
  | .transit _ => match s.mode with
    | .home => 0
    | .out => 2 * s.stk.length + 1
    | .back => 4 * s.P.length - 2 * s.stk.length - 1
  | .dead => 4 * n + 3
  | .done _ => 4 * n + 3

/-- **The measure**: the number of explored nodes, and the positions of the two agents. -/
def Phi (cf : Cfg V D) : ℕ :=
  (cf.board h).1.length * (4 * Fintype.card V + 4) +
    tau (Fintype.card V) (cf.state 0) (cf.status 0) +
    tau (Fintype.card V) (cf.state 1) (cf.status 1)

lemma phi_split (cf : Cfg V D) (j : Fin 2) :
    Phi h cf = (cf.board h).1.length * (4 * Fintype.card V + 4) +
      tau (Fintype.card V) (cf.state j) (cf.status j) +
      tau (Fintype.card V) (cf.state (oth j)) (cf.status (oth j)) := by
  unfold Phi
  fin_cases j
  · rfl
  · simp only [Fin.mk_one, oth]; simp; omega

/-- What a step must achieve: the invariant, and a larger measure. -/
def Good (cf cf' : Cfg V D) : Prop := Inv G h b c cf' ∧ Phi h cf < Phi h cf'

/-- Agent `j` waits: at home, fewer than `n - 2` explored nodes, and every frontier edge is
claimed by the other agent. -/
def WaitCond (cf : Cfg V D) (j : Fin 2) : Prop :=
  cf.status j = .here ∧ (cf.state j).mode = .home ∧
    ¬ (Fintype.card V - 2 ≤ (cf.board h).1.length) ∧
    (frontier c (G.degree h) (cf.board h).1).find?
      (fun q => decide (getC (cf.board h).2 (oth j) ≠ some (c q))) = none

variable {G h b c}

lemma agOK_transfer {i : Fin 2} {s : St D} {st : Status D} {x : V} {en : Option (Fin D)}
    {R R' : Rec D} (hA : AgOK G h b c i s st x en R) (hcl : getC R'.2 i = getC R.2 i)
    (hlen : R.1.length ≤ R'.1.length)
    (hfr : s.mode ≠ .home → walk G h s.P ∉ nodes G h R'.1) : AgOK G h b c i s st x en R' := by
  refine ⟨hA.hid, by rw [hcl]; exact hA.hcl, fun hm => ?_, hA.hhome, hA.hoh, hA.hot, hA.hbk,
    hA.hbh, hA.hbt, hA.hdead, hA.hdone⟩
  have := hA.htrip hm
  exact ⟨this.valid, this.pos, this.safe, hfr hm, this.len.trans (by omega)⟩

/-- **Gluing**: a step of agent `j` is good if it leaves the other agent alone, keeps its
claim, does not explore its node, keeps the facts about `j`, keeps the two trips apart and
increases `j`'s part of the measure. -/
lemma good_glue (cf cf' : Cfg V D) (j : Fin 2) (hI : Inv G h b c cf)
    (hst : cf'.state (oth j) = cf.state (oth j)) (hsta : cf'.status (oth j) = cf.status (oth j))
    (hpos : cf'.pos (oth j) = cf.pos (oth j)) (hent : cf'.entry (oth j) = cf.entry (oth j))
    (hcl : getC (cf'.board h).2 (oth j) = getC (cf.board h).2 (oth j))
    (hlen : (cf.board h).1.length ≤ (cf'.board h).1.length)
    (hfr : (cf.state (oth j)).mode ≠ .home →
      walk G h (cf.state (oth j)).P ∉ nodes G h (cf'.board h).1)
    (hrec : RecOK G h b (cf'.board h).1) (hok : AgOf G h b c cf' j)
    (hd : Dist G h (cf'.state j) (cf.state (oth j)))
    (hlt : (cf.board h).1.length * (4 * Fintype.card V + 4) +
        tau (Fintype.card V) (cf.state j) (cf.status j) <
      (cf'.board h).1.length * (4 * Fintype.card V + 4) +
        tau (Fintype.card V) (cf'.state j) (cf'.status j)) :
    Good G h b c cf cf' := by
  have hother : AgOf G h b c cf' (oth j) := by
    unfold AgOf; rw [hst, hsta, hpos, hent]
    exact agOK_transfer (hI.ag (oth j)) hcl hlen hfr
  refine ⟨⟨hrec, fun i => ?_, fun i => ?_⟩, ?_⟩
  · rcases fin2_cases i j with rfl | rfl
    · exact hok
    · exact hother
  · rcases fin2_cases i j with rfl | rfl
    · rw [hst]; exact hd
    · rw [oth_oth, hst]; exact fun h1 h2 h3 => hd h2 h1 h3.symm
  · rw [phi_split h cf j, phi_split h cf' j, hst, hsta]
    omega

/-- Gluing, for a step that leaves the home whiteboard alone. -/
lemma good_glue_same (cf cf' : Cfg V D) (j : Fin 2) (hI : Inv G h b c cf)
    (hst : cf'.state (oth j) = cf.state (oth j)) (hsta : cf'.status (oth j) = cf.status (oth j))
    (hpos : cf'.pos (oth j) = cf.pos (oth j)) (hent : cf'.entry (oth j) = cf.entry (oth j))
    (hbd : cf'.board h = cf.board h) (hok : AgOf G h b c cf' j)
    (hd : Dist G h (cf'.state j) (cf.state (oth j)))
    (hlt : tau (Fintype.card V) (cf.state j) (cf.status j) <
      tau (Fintype.card V) (cf'.state j) (cf'.status j)) :
    Good G h b c cf cf' := by
  refine good_glue cf cf' j hI hst hsta hpos hent (by rw [hbd]) (by rw [hbd])
    (fun hm => by rw [hbd]; exact ((hI.ag (oth j)).htrip hm).fresh) (by rw [hbd]; exact hI.hrec)
    hok hd (by rw [hbd]; omega)

lemma trip_len (hb : b ≠ h) (cf : Cfg V D) (hI : Inv G h b c cf) (i : Fin 2)
    (hm : (cf.state i).mode ≠ .home) : (cf.state i).P.length + 1 ≤ Fintype.card V := by
  have := ((hI.ag i).htrip hm).len
  have := ex_len hb hI.hrec
  omega

end Inv

/-! ## One step of an agent -/

section Step

variable {V : Type*} [Fintype V] [DecidableEq V] {G : PortGraph V D} {h b : V}
  {c : List (Fin D) → ℕ}

/-- `omega` after reducing structure projections. -/
macro "om" : tactic => `(tactic| ((try dsimp only at *) <;> omega))

/-- The protocol, for the graphs of `V`. -/
abbrev Pr (V : Type*) [Fintype V] (D : ℕ) (c : List (Fin D) → ℕ) : Protocol (St D) (Rec D) D :=
  sodProtocol (Fintype.card V) D c

lemma actStep_eq (cf : Cfg V D) (j : Fin 2) (s' : St D) (w' : Rec D) (a : Action D)
    (hr : actF (Fintype.card V) c (cf.state j)
      ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ = (s', w', a)) :
    actStep (net G) (Pr V D c) cf j =
      { cf with state := Function.update cf.state j s'
                board := Function.update cf.board (cf.pos j) w'
                status := Function.update cf.status j (afterAct (net G) (cf.pos j) a) } := by
  have : (Pr V D c).act (cf.state j) (viewOf (net G) cf j) = (s', w', a) := hr
  simp only [actStep, this]
  congr
  exact Subsingleton.elim _ _

lemma afterAct_go' (x : V) (p : Fin D) (hp : p.val < G.degree x) :
    afterAct (net G) x (.go p) = .transit p := by
  simp [afterAct, net, hp]

lemma take_full {P : List (Fin D)} {k : ℕ} (hk : P.length ≤ k) : P.take k = P :=
  List.take_of_length_le hk

variable (hc : WeakSoD G c) (hb : b ≠ h)
include hc hb

/-- An arrival, on the way out. -/
lemma good_out_tr (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2) (p : Fin D)
    (hs : cf.status j = .transit p) (hm : (cf.state j).mode = .out) :
    Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) := by
  have hA := hI.ag j
  have hL := trip_len hb cf hI j (by rw [hm]; nofun)
  have hT := hA.htrip (by rw [hm]; nofun)
  have hd := hI.dist j
  unfold AgOf at hA
  obtain ⟨hlt, hx, hp, hstk⟩ := hA.hot hm p hs
  rw [step_transit _ _ _ cf j p hs]
  unfold arriveStep
  generalize hsd : cf.state j = s at hA hL hT hd hm hlt hx hp hstk
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hp
  have hnb : (net G).nbr (cf.pos j) p = walk G h (s.P.take (s.stk.length + 1)) := by
    rw [hx, ← hp]; exact (walk_take_succ G _ h _ hlt).symm
  rw [hnb]
  by_cases hbd : walk G h (s.P.take (s.stk.length + 1)) = b
  · simp only [hbd, ↓reduceIte]
    have hfull : s.stk.length + 1 = s.P.length := by
      by_contra hne
      exact hT.safe _ (by omega) hbd
    rw [hfull, List.take_length] at hbd
    refine good_glue_same cf _ j hI rfl (Function.update_of_ne (oth_ne j) _ _) rfl rfl rfl ?_
      (by rw [hsd]; exact hd) ?_
    · unfold AgOf
      simp only [Function.update_self, hsd]
      obtain ⟨id, mode, P, stk, dg⟩ := s
      simp only at hm
      subst hm
      exact ⟨hA.hid, hA.hcl, hA.htrip, nofun, fun _ => nofun, fun _ => nofun, nofun, nofun,
        nofun, fun _ => ⟨rfl, hbd⟩, nofun⟩
    · simp only [Function.update_self, hsd, hs, tau, hm]
      omega
  · simp only [hbd, ↓reduceIte]
    refine good_glue_same cf _ j hI rfl (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) (Function.update_of_ne (oth_ne j) _ _) rfl ?_
      (by rw [hsd]; exact hd) ?_
    · unfold AgOf
      simp only [Function.update_self, hsd, hnb]
      obtain ⟨id, mode, P, stk, dg⟩ := s
      simp only at hm hlt hx hp hstk hbd ⊢
      subst hm
      refine ⟨hA.hid, hA.hcl, hA.htrip, nofun, fun _ _ => ⟨by om, rfl, hbd, _, rfl, ?_⟩,
        fun _ => nofun, nofun, nofun, fun _ => nofun, nofun, nofun⟩
      rw [rpath_take_succ G _ h _ hlt, ← hx, hp, ← hstk]
      rfl
    · simp only [Function.update_self, hsd, hs, tau, hm]
      omega

/-- An arrival, on the way back. -/
lemma good_back_tr (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2) (p : Fin D)
    (hs : cf.status j = .transit p) (hm : (cf.state j).mode = .back) :
    Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) := by
  have hA := hI.ag j
  have hT := hA.htrip (by rw [hm]; nofun)
  have hd := hI.dist j
  unfold AgOf at hA
  obtain ⟨hlt, hx, hstk⟩ := hA.hbt hm p hs
  rw [step_transit _ _ _ cf j p hs]
  unfold arriveStep
  generalize hsd : cf.state j = s at hA hT hd hm hlt hx hstk
  obtain ⟨hv, hnb, hrest⟩ := rpath_head G hT.valid (by omega) hstk.symm
  rw [← hx] at hnb
  have hnb' : (net G).nbr (cf.pos j) p = walk G h (s.P.take s.stk.length) := hnb
  have hbd : walk G h (s.P.take s.stk.length) ≠ b := hT.safe _ (by omega)
  rw [hnb']; simp only [hbd, ↓reduceIte]
  refine good_glue_same cf _ j hI rfl (Function.update_of_ne (oth_ne j) _ _)
    (Function.update_of_ne (oth_ne j) _ _) (Function.update_of_ne (oth_ne j) _ _) rfl ?_
    (by rw [hsd]; exact hd) ?_
  · unfold AgOf
    simp only [Function.update_self, hsd, hnb']
    obtain ⟨id, mode, P, stk, dg⟩ := s
    simp only at hm hlt hx hstk hrest ⊢
    subst hm
    exact ⟨hA.hid, hA.hcl, hA.htrip, nofun, nofun, nofun, hA.hbk,
      fun _ _ => ⟨by om, rfl, hrest⟩, fun _ => nofun, nofun, nofun⟩
  · simp only [Function.update_self, hsd, hs, tau, hm]
    omega

/-- An action on the way out. -/
lemma good_out_here (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2)
    (hs : cf.status j = .here) (hm : (cf.state j).mode = .out) :
    Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) := by
  have hA := hI.ag j
  have hL := trip_len hb cf hI j (by rw [hm]; nofun)
  have hT := hA.htrip (by rw [hm]; nofun)
  have hd := hI.dist j
  unfold AgOf at hA
  obtain ⟨hlt, hx, hxb, e, hen, hrp⟩ := hA.hoh hm hs
  rw [step_here _ _ _ cf j hs]
  generalize hsd : cf.state j = s at hA hL hT hd hm hlt hx hrp
  obtain ⟨id, mode, P, stk, dg⟩ := s
  simp only at hm hlt hx hrp hL hT hd
  subst hm
  obtain ⟨hv, -, hrest⟩ := rpath_head G hT.valid (k := stk.length) (by omega) hrp
  rw [← hx] at hv
  have hcl := hA.hcl
  simp only [reduceCtorEq, ↓reduceIte] at hcl
  by_cases hfull : stk.length + 1 = P.length
  · have hr : actF (Fintype.card V) c (cf.state j)
        ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
        (⟨id, .back, P, stk, G.degree (cf.pos j)⟩, cf.board (cf.pos j), .go e) := by
      rw [hsd, hen]; simp [actF, hfull]
    rw [actStep_eq cf j _ _ _ hr, afterAct_go' _ _ hv]
    refine good_glue_same cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) rfl rfl
      (by simp only [Function.update_eq_self])
      ?_ (by simp only [Function.update_self]; exact fun _ h2 => hd (by nofun) h2) ?_
    · unfold AgOf
      simp only [Function.update_self, Function.update_eq_self]
      have hxP : cf.pos j = walk G h P := by rw [hx, hfull, List.take_length]
      refine ⟨hA.hid, by simpa using hcl, fun _ => hT, nofun, nofun, nofun,
        fun _ => ⟨by rw [← hxP]; exact hxb, by rw [hxP]⟩, fun _ => nofun,
        fun _ p' hp' => ?_, nofun, nofun⟩
      cases hp'
      exact ⟨by om, hx, hrp.symm⟩
    · simp only [Function.update_self, hsd, hs, tau]
      om
  · have hlt' : stk.length + 1 < P.length := by omega
    have hr : actF (Fintype.card V) c (cf.state j)
        ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
        (⟨id, .out, P, e :: stk, dg⟩, cf.board (cf.pos j), .go P[stk.length + 1]) := by
      rw [hsd, hen]; simp [actF, hfull, List.getElem?_eq_getElem hlt']
    have hv' : P[stk.length + 1].val < G.degree (cf.pos j) := by
      rw [hx]; exact hT.valid _ hlt'
    rw [actStep_eq cf j _ _ _ hr, afterAct_go' _ _ hv']
    refine good_glue_same cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) rfl rfl
      (by simp only [Function.update_eq_self])
      ?_ (by simp only [Function.update_self]; exact fun _ h2 => hd (by nofun) h2) ?_
    · unfold AgOf
      simp only [Function.update_self, Function.update_eq_self]
      refine ⟨hA.hid, by simpa using hcl, fun _ => hT, nofun, fun _ => nofun,
        fun _ p' hp' => ?_, nofun, nofun, nofun, nofun, nofun⟩
      cases hp'
      simp only [List.length_cons]
      exact ⟨hlt', hx, List.getElem?_eq_getElem hlt', hrp.symm⟩
    · simp only [Function.update_self, hsd, hs, tau, List.length_cons]
      om

omit hc hb in
lemma nodes_snoc (ex : List (List (Fin D) × ℕ)) (e : List (Fin D) × ℕ) :
    nodes G h (ex ++ [e]) = nodes G h ex ++ [walk G h e.1] := by
  simp [nodes]

omit hc hb in
/-- Adding a correct trip to the explored list. -/
lemma recOK_snoc {ex : List (List (Fin D) × ℕ)} {P : List (Fin D)} {dg : ℕ}
    (hR : RecOK G h b ex) (hT : TripOK G h b ex P) (hPb : walk G h P ≠ b)
    (hdg : dg = G.degree (walk G h P)) : RecOK G h b (ex ++ [(P, dg)]) := by
  refine ⟨fun e he => ?_, ?_⟩
  · rcases List.mem_append.1 he with he | he
    · exact entOK_mono (hR.ent e he) (by simp)
    · rw [List.mem_singleton] at he
      subst he
      refine ⟨hT.valid, fun k hk => ?_, hdg, by have := hT.len; simp; omega⟩
      rcases Nat.lt_or_eq_of_le hk with hk | hk
      · exact hT.safe k hk
      · simp only at hk; rw [hk, List.take_length]; exact hPb
  · rw [nodes_snoc]
    exact List.nodup_append.2 ⟨hR.nodup, List.nodup_singleton _,
      fun x hx y hy => by rw [List.mem_singleton] at hy; subst hy; rintro rfl; exact hT.fresh hx⟩

/-- An action on the way back. -/
lemma good_back_here (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2)
    (hs : cf.status j = .here) (hm : (cf.state j).mode = .back) :
    Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) := by
  have hA := hI.ag j
  have hL := trip_len hb cf hI j (by rw [hm]; nofun)
  have hT := hA.htrip (by rw [hm]; nofun)
  have hd := hI.dist j
  unfold AgOf at hA
  obtain ⟨hlt, hx, hrp⟩ := hA.hbh hm hs
  obtain ⟨hPb, hdg⟩ := hA.hbk hm
  rw [step_here _ _ _ cf j hs]
  generalize hsd : cf.state j = s at hA hL hT hd hm hlt hx hrp hPb hdg
  obtain ⟨id, mode, P, stk, dg⟩ := s
  simp only at hm hlt hx hrp hL hT hd hPb hdg
  subst hm
  have hcl := hA.hcl
  simp only [reduceCtorEq, ↓reduceIte] at hcl
  have hid : id = j := hA.hid
  cases stk with
  | nil =>
    -- back home: register the node
    have hxh : cf.pos j = h := by rw [hx]; rfl
    have hr : actF (Fintype.card V) c (cf.state j)
        ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
        (⟨id, .home, P, [], dg⟩, ((cf.board h).1 ++ [(P, dg)], putC (cf.board h).2 j none),
          .wait) := by
      rw [hsd, hxh, hid]; simp [actF]
    rw [actStep_eq cf j _ _ _ hr]
    have hO := hI.ag (oth j)
    unfold AgOf at hO
    refine good_glue cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) rfl rfl
      (by simp [hxh]) (by simp [hxh]) (fun hm' => ?_) ?_ ?_
      (by simp only [Function.update_self]; exact fun h1 => absurd rfl h1) ?_
    · simp only [hxh, Function.update_self, nodes_snoc, List.mem_append, List.mem_singleton,
        not_or]
      exact ⟨(hO.htrip hm').fresh, fun h1 => hd (by nofun) hm' h1.symm⟩
    · simp only [hxh, Function.update_self]
      exact recOK_snoc hI.hrec hT hPb hdg
    · unfold AgOf
      simp only [Function.update_self, hxh]
      exact ⟨hA.hid, by simp, nofun, fun _ => ⟨fun _ => rfl, fun _ => nofun⟩, nofun, nofun,
        nofun, nofun, nofun, nofun, nofun⟩
    · simp only [Function.update_self, hxh, hsd, hs, tau, List.length_append,
        List.length_singleton, afterAct, add_mul, one_mul]
      have := (hA.htrip (by nofun)).len
      om
  | cons e rest =>
    simp only [List.length_cons] at hlt hx hrp
    obtain ⟨hv, -, hrest⟩ := rpath_head G hT.valid (k := rest.length) (by omega) hrp.symm
    rw [← hx] at hv
    have hr : actF (Fintype.card V) c (cf.state j)
        ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
        (⟨id, .back, P, rest, dg⟩, cf.board (cf.pos j), .go e) := by
      rw [hsd]; simp [actF]
    rw [actStep_eq cf j _ _ _ hr, afterAct_go' _ _ hv]
    refine good_glue_same cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) rfl rfl
      (by simp only [Function.update_eq_self])
      ?_ (by simp only [Function.update_self]; exact fun _ h2 => hd (by nofun) h2) ?_
    · unfold AgOf
      simp only [Function.update_self, Function.update_eq_self]
      refine ⟨hA.hid, by simpa using hcl, fun _ => hT, nofun, nofun, nofun,
        fun _ => ⟨hPb, hdg⟩, fun _ => nofun, fun _ p' hp' => ?_, nofun, nofun⟩
      cases hp'
      exact ⟨by om, hx, hrp⟩
    · simp only [Function.update_self, hsd, hs, tau, List.length_cons]
      om

/-- An action at home: stop, claim a node, or wait. -/
lemma good_home_here (h2 : TwoConnected G) (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2)
    (hs : cf.status j = .here) (hm : (cf.state j).mode = .home) :
    (WaitCond G h c cf j ∧ step (net G) b (Pr V D c) cf (j, true) = cf) ∨
      Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) := by
  have hA := hI.ag j
  have hd := hI.dist j
  have hO := hI.ag (oth j)
  unfold AgOf at hA hO
  have hxh : cf.pos j = h := (hA.hhome hm).1 hs
  rw [step_here _ _ _ cf j hs]
  generalize hsd : cf.state j = s at hA hd hm
  obtain ⟨id, mode, P, stk, dg⟩ := s
  simp only at hm hd
  subst hm
  have hid : id = j := hA.hid
  by_cases hstop : Fintype.card V - 2 ≤ (cf.board h).1.length
  · right
    have hr : actF (Fintype.card V) c (cf.state j)
        ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
        (⟨id, .home, P, stk, dg⟩, cf.board (cf.pos j),
          .stop ((frontier c (G.degree h) (cf.board h).1).headD [])) := by
      rw [hsd]; simp [actF, hxh, hstop]
    rw [actStep_eq cf j _ _ _ hr]
    refine good_glue_same cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
      (Function.update_of_ne (oth_ne j) _ _) rfl rfl (by simp only [Function.update_eq_self]) ?_
      (by simp only [Function.update_self]; exact fun h1 => absurd rfl h1) ?_
    · unfold AgOf
      simp only [Function.update_self, Function.update_eq_self, afterAct]
      refine ⟨hA.hid, hA.hcl, nofun, fun _ => ⟨nofun, fun _ => nofun⟩, nofun, nofun, nofun,
        nofun, nofun, nofun, fun o ho => ?_⟩
      cases ho
      exact ⟨hxh, rfl, stop_ok hc hb h2 hI.hrec hstop⟩
    · simp only [Function.update_self, hsd, hs, tau, afterAct]
      om
  · cases hf : (frontier c (G.degree h) (cf.board h).1).find?
        (fun q => decide (getC (cf.board h).2 (oth j) ≠ some (c q))) with
    | none =>
      left
      refine ⟨⟨hs, by rw [hsd], hstop, hf⟩, ?_⟩
      have hr : actF (Fintype.card V) c (cf.state j)
          ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
          (cf.state j, cf.board (cf.pos j), .wait) := by
        rw [hsd]; simp only [actF, hxh, hstop, hid, ↓reduceIte, hf]
      rw [actStep_eq cf j _ _ _ hr]
      simp only [Function.update_eq_self, afterAct, ← hs]
    | some q =>
      have hqm := List.mem_of_find?_eq_some hf
      have hqp := List.find?_some hf
      simp only [ne_eq, decide_eq_true_eq] at hqp
      have hTq := frontier_trip hc hb hI.hrec hqm
      obtain ⟨p, rest, rfl⟩ : ∃ p rest, q = p :: rest := by
        cases q with
        | nil => exact absurd hTq.pos (by simp)
        | cons p rest => exact ⟨p, rest, rfl⟩
      right
      have hr : actF (Fintype.card V) c (cf.state j)
          ⟨G.degree (cf.pos j), cf.board (cf.pos j), cf.entry j⟩ =
          (⟨id, .out, p :: rest, [], dg⟩,
            ((cf.board h).1, putC (cf.board h).2 j (some (c (p :: rest)))), .go p) := by
        rw [hsd]; simp only [actF, hxh, hstop, hid, ↓reduceIte, hf]
      have hv : p.val < G.degree (cf.pos j) := by
        rw [hxh]; have := hTq.valid 0 (by simp); simpa [walk] using this
      rw [actStep_eq cf j _ _ _ hr, afterAct_go' _ _ hv]
      refine good_glue cf _ j hI (Function.update_of_ne (oth_ne j) _ _)
        (Function.update_of_ne (oth_ne j) _ _) rfl rfl (by simp [hxh]) (by simp [hxh])
        (fun hm' => by simp only [hxh, Function.update_self]; exact (hO.htrip hm').fresh)
        (by simp only [hxh, Function.update_self]; exact hI.hrec) ?_ ?_ ?_
      · unfold AgOf
        simp only [Function.update_self, hxh]
        refine ⟨hA.hid, by simp, fun _ => hTq, nofun, fun _ => nofun, fun _ p' hp' => ?_,
          nofun, nofun, nofun, nofun, nofun⟩
        cases hp'
        exact ⟨by simp, by simp [walk], rfl, rfl⟩
      · simp only [Function.update_self]
        intro _ hm' heq
        have hcl' := hO.hcl
        simp only [hm', ↓reduceIte] at hcl'
        apply hqp
        rw [hcl', (code_iff hc (hO.htrip hm').valid hTq.valid).2 heq.symm]
      · simp only [Function.update_self, hxh, hsd, hs, tau]
        om

end Step

/-! ## Every step preserves the invariant and does not decrease the measure -/

section Run

variable {V : Type*} [Fintype V] [DecidableEq V] {G : PortGraph V D} {h b : V}
  {c : List (Fin D) → ℕ}

/-- The agent has stopped or is dead. -/
def Term (st : Status D) : Prop := st = .dead ∨ ∃ o, st = .done o

lemma inv_init : Inv G h b c (init (k := 2) (Pr V D c) h) := by
  refine ⟨⟨fun e he => by simp [init, Pr, sodProtocol] at he, by simp [init, Pr, sodProtocol, nodes]⟩,
    fun i => ?_, fun i => ?_⟩
  · have hid : (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i :=
      Fin.ext (Nat.mod_eq_of_lt i.isLt)
    unfold AgOf
    simp only [init, Pr, sodProtocol, st0, hid]
    exact ⟨rfl, by fin_cases i <;> rfl, nofun, fun _ => ⟨fun _ => rfl, fun _ => nofun⟩, nofun,
      nofun, nofun, nofun, nofun, nofun, nofun⟩
  · intro h1; exact absurd rfl h1

variable (hc : WeakSoD G c) (hb : b ≠ h) (h2 : TwoConnected G)
include hc hb h2

/-- **One step**: the invariant is preserved, the measure does not decrease, and it increases
with every action of an agent that has not stopped, is not dead, and does not wait. -/
lemma step_cases (cf : Cfg V D) (hI : Inv G h b c cf) (e : Fin 2 × Bool) :
    Inv G h b c (step (net G) b (Pr V D c) cf e) ∧
      Phi h cf ≤ Phi h (step (net G) b (Pr V D c) cf e) ∧
      ∀ j, e = (j, true) → ¬ Term (cf.status j) → ¬ WaitCond G h c cf j →
        Phi h cf < Phi h (step (net G) b (Pr V D c) cf e) := by
  obtain ⟨j, x⟩ := e
  cases x with
  | false =>
    simp only [step_false]
    exact ⟨hI, le_rfl, fun j' hj' => by simp at hj'⟩
  | true =>
    have hgood : Good G h b c cf (step (net G) b (Pr V D c) cf (j, true)) →
        Inv G h b c (step (net G) b (Pr V D c) cf (j, true)) ∧
        Phi h cf ≤ Phi h (step (net G) b (Pr V D c) cf (j, true)) ∧
        ∀ j', (j, true) = (j', true) → ¬ Term (cf.status j') → ¬ WaitCond G h c cf j' →
          Phi h cf < Phi h (step (net G) b (Pr V D c) cf (j, true)) :=
      fun hG => ⟨hG.1, hG.2.le, fun _ _ _ _ => hG.2⟩
    cases hs : cf.status j with
    | here =>
      cases hm : (cf.state j).mode with
      | home =>
        rcases good_home_here hc hb h2 cf hI j hs hm with ⟨hw, heq⟩ | hG
        · rw [heq]
          refine ⟨hI, le_rfl, fun j' hj' _ hnw => ?_⟩
          obtain rfl : j = j' := (Prod.mk.inj hj').1
          exact absurd hw hnw
        · exact hgood hG
      | out => exact hgood (good_out_here hc hb cf hI j hs hm)
      | back => exact hgood (good_back_here hc hb cf hI j hs hm)
    | transit p =>
      cases hm : (cf.state j).mode with
      | home => exact absurd hs (((hI.ag j).hhome hm).2 p)
      | out => exact hgood (good_out_tr hc hb cf hI j p hs hm)
      | back => exact hgood (good_back_tr hc hb cf hI j p hs hm)
    | dead =>
      rw [step_dead _ _ _ cf j hs]
      refine ⟨hI, le_rfl, fun j' hj' hnt _ => ?_⟩
      obtain rfl : j = j' := (Prod.mk.inj hj').1
      exact absurd (Or.inl hs) hnt
    | done o =>
      rw [step_done _ _ _ cf j o hs]
      refine ⟨hI, le_rfl, fun j' hj' hnt _ => ?_⟩
      obtain rfl : j = j' := (Prod.mk.inj hj').1
      exact absurd (Or.inr ⟨o, hs⟩) hnt

/-- **The invariant holds along every execution.** -/
lemma inv_run (σ : ℕ → Fin 2 × Bool) : ∀ t, Inv G h b c (run (net G) b h (Pr V D c) σ t)
  | 0 => inv_init
  | t + 1 => (step_cases hc hb h2 _ (inv_run σ t) (σ t)).1

omit hc h2 in
lemma tau_le (cf : Cfg V D) (hI : Inv G h b c cf) (i : Fin 2) :
    tau (Fintype.card V) (cf.state i) (cf.status i) ≤ 4 * Fintype.card V + 3 := by
  have hA := hI.ag i
  unfold AgOf at hA
  have hL := trip_len hb cf hI i
  cases hs : cf.status i with
  | here =>
    cases hm : (cf.state i).mode with
    | home => simp [tau, hm]
    | out =>
      have := (hA.hoh hm hs).1; have := hL (by rw [hm]; nofun); simp only [tau, hm]; omega
    | back => have := hL (by rw [hm]; nofun); simp only [tau, hm]; omega
  | transit p =>
    cases hm : (cf.state i).mode with
    | home => simp [tau, hm]
    | out =>
      have := (hA.hot hm p hs).1; have := hL (by rw [hm]; nofun); simp only [tau, hm]; omega
    | back => have := hL (by rw [hm]; nofun); simp only [tau, hm]; omega
  | dead => simp [tau]
  | done o => simp [tau]

omit hc h2 in
/-- The measure is bounded. -/
lemma phi_le (cf : Cfg V D) (hI : Inv G h b c cf) :
    Phi h cf ≤ Fintype.card V * (4 * Fintype.card V + 4) + 2 * (4 * Fintype.card V + 3) := by
  have h0 := tau_le hb cf hI 0
  have h1 := tau_le hb cf hI 1
  have hE := ex_len hb hI.hrec
  have : (cf.board h).1.length * (4 * Fintype.card V + 4) ≤
      Fintype.card V * (4 * Fintype.card V + 4) := Nat.mul_le_mul_right _ (by omega)
  unfold Phi
  omega

omit hc h2 in
/-- A waiting agent waits for the other agent, which is alive and on a trip. -/
lemma wait_partner (cf : Cfg V D) (hI : Inv G h b c cf) (j : Fin 2)
    (hw : WaitCond G h c cf j) (hc : WeakSoD G c) (h2 : TwoConnected G) :
    (cf.state (oth j)).mode ≠ .home ∧ ¬ Term (cf.status (oth j)) := by
  obtain ⟨-, -, hn, hf⟩ := hw
  obtain ⟨q, hq, hqb⟩ := safe_frontier hc hb h2 hI.hrec (by omega)
  have hcl := List.find?_eq_none.1 hf q hq
  simp only [ne_eq, decide_eq_true_eq, not_not] at hcl
  have hO := hI.ag (oth j)
  unfold AgOf at hO
  have hcl' := hO.hcl
  have hm : (cf.state (oth j)).mode ≠ .home := by
    intro hm; rw [hm, hcl] at hcl'; simp at hcl'
  simp only [hm, ↓reduceIte, hcl, Option.some.injEq] at hcl'
  have hTq := frontier_trip hc hb hI.hrec hq
  have hw : walk G h (cf.state (oth j)).P = walk G h q :=
    (code_iff hc (hO.htrip hm).valid hTq.valid).1 hcl'.symm
  refine ⟨hm, ?_⟩
  rintro (hd | ⟨o, ho⟩)
  · exact hqb (hw ▸ (hO.hdead hd).2)
  · exact hm (hO.hdone o ho).2.1

end Run

/-! ## Fairness -/

/-- A monotone bounded sequence of natural numbers is eventually constant. -/
lemma eventually_const (f : ℕ → ℕ) (hmono : ∀ t, f t ≤ f (t + 1)) (B : ℕ) (hB : ∀ t, f t ≤ B) :
    ∃ T, ∀ t, T ≤ t → f t = f T := by
  have hm : Monotone f := monotone_nat_of_le_succ hmono
  by_contra hcon
  push Not at hcon
  have key : ∀ m, ∃ T, f 0 + m ≤ f T := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨t, ht, hne⟩ := hcon T
      exact ⟨t, by have := hm ht; omega⟩
  obtain ⟨T, hT⟩ := key (B + 1)
  have := hB T
  omega

section Fair

variable {V : Type*} {S W : Type*} {D : ℕ}

/-- The state and the status of agent `j` do not change while it is not scheduled. -/
lemma stable_between (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin 2 × Bool)
    (j : Fin 2) (a : ℕ) :
    ∀ t, a ≤ t → (∀ s, a ≤ s → s < t → σ s ≠ (j, true)) →
      (run N b h P σ t).state j = (run N b h P σ a).state j ∧
      (run N b h P σ t).status j = (run N b h P σ a).status j := by
  intro t hat
  induction t, hat using Nat.le_induction with
  | base => exact fun _ => ⟨rfl, rfl⟩
  | succ t hat ih =>
    intro hns
    obtain ⟨h1, h2⟩ := ih (fun s hs1 hs2 => hns s hs1 (by omega))
    have hne := hns t hat (by omega)
    change (step N b P (run N b h P σ t) (σ t)).state j = _ ∧
      (step N b P (run N b h P σ t) (σ t)).status j = _
    by_cases hj : j = (σ t).1
    · have hf : (σ t).2 = false := by
        by_contra hx
        apply hne
        rw [Bool.not_eq_false] at hx
        rw [hj, ← hx]
      have : σ t = ((σ t).1, false) := by rw [← hf]
      rw [this, step_false]
      exact ⟨h1, h2⟩
    · obtain ⟨-, h3, -, h4⟩ := step_other N b P (run N b h P σ t) (σ t) j hj
      exact ⟨h4.trans h1, h3.trans h2⟩

end Fair

/-! ## The theorems -/

/-- **Two agents with a weak sense of direction locate the black hole on every simple
2-connected graph.**  The protocol `sodProtocol n D c` knows the number of nodes `n`, the
number of port labels `D` and the coding `c` (a weak sense of direction), not the graph, the
home base or the black hole; it works for every position `b ≠ h` of the black hole and every
fair schedule.  (Simplicity, `NoLoops`, is not used.) -/
theorem two_agents_solve_sod {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (h2 : TwoConnected G) (c : List (Fin D) → ℕ)
    (hc : WeakSoD G c) (h b : V) (hb : b ≠ h) :
    Solves G h b (sodProtocol (Fintype.card V) D c) 2 := by
  refine ⟨by norm_num, fun σ hσ => ?_⟩
  set R := run (net G) b h (Pr V D c) σ with hRdef
  have hI : ∀ t, Inv G h b c (R t) := inv_run hc hb h2 σ
  have hstep : ∀ t, R (t + 1) = step (net G) b (Pr V D c) (R t) (σ t) := fun t => rfl
  obtain ⟨T0, hT0⟩ := eventually_const (fun t => Phi h (R t))
    (fun t => by rw [hstep]; exact (step_cases hc hb h2 _ (hI t) (σ t)).2.1) _
    (fun t => phi_le hb _ (hI t))
  have hflat : ∀ t, T0 ≤ t → ∀ i, σ t = (i, true) → ¬ Term ((R t).status i) →
      WaitCond G h c (R t) i := by
    intro t ht i hσt hnt
    by_contra hnw
    have := (step_cases hc hb h2 _ (hI t) (σ t)).2.2 i hσt hnt hnw
    rw [← hstep] at this
    have e1 := hT0 t ht
    have e2 := hT0 (t + 1) (by omega)
    omega
  have hterm : ∀ t, T0 ≤ t → ∀ i, σ t = (i, true) → Term ((R t).status i) := by
    intro t ht i hσt
    by_contra hnt
    obtain ⟨hmo, hnto⟩ := wait_partner hb _ (hI t) i (hflat t ht i hσt hnt) hc h2
    have hex : ∃ t', t + 1 ≤ t' ∧ σ t' = (oth i, true) := hσ (oth i) (t + 1)
    have hspec := Nat.find_spec hex
    have hmin : ∀ s, t ≤ s → s < Nat.find hex → σ s ≠ (oth i, true) := by
      intro s hs1 hs2 heq
      rcases Nat.lt_or_eq_of_le hs1 with hlt | rfl
      · exact Nat.find_min hex hs2 ⟨hlt, heq⟩
      · rw [hσt] at heq
        exact oth_ne i ((Prod.mk.inj heq).1).symm
    obtain ⟨hst, hsta⟩ := stable_between (net G) b h (Pr V D c) σ (oth i) t (Nat.find hex)
      (by omega) hmin
    have hst' : (R (Nat.find hex)).state (oth i) = (R t).state (oth i) := hst
    have hsta' : (R (Nat.find hex)).status (oth i) = (R t).status (oth i) := hsta
    have hT' := hflat (Nat.find hex) (by omega) (oth i) hspec.2 (by rw [hsta']; exact hnto)
    exact hmo (by rw [← hst']; exact hT'.2.1)
  have hstay : ∀ t t', t ≤ t' → ∀ i, Term ((R t).status i) → Term ((R t').status i) := by
    intro t t' htt i hT
    rcases hT with hd | ⟨o, ho⟩
    · exact Or.inl (dead_stable (net G) b (Pr V D c) h σ htt i hd)
    · exact Or.inr ⟨o, (done_stable (net G) b (Pr V D c) h σ htt i o ho).1⟩
  obtain ⟨t₀, ht₀, hσ₀⟩ := hσ 0 T0
  obtain ⟨t₁, ht₁, hσ₁⟩ := hσ 1 T0
  refine ⟨max t₀ t₁, ?_⟩
  have hT : ∀ i, Term ((R (max t₀ t₁)).status i) := by
    intro i
    fin_cases i
    · exact hstay _ _ (le_max_left _ _) 0 (hterm t₀ ht₀ 0 hσ₀)
    · exact hstay _ _ (le_max_right _ _) 1 (hterm t₁ ht₁ 1 hσ₁)
  have hIT := hI (max t₀ t₁)
  refine ⟨?_, fun i hi => ?_⟩
  · by_contra hcon
    push Not at hcon
    have d0 := (hIT.ag 0).hdead (not_not.mp (hcon 0))
    have d1 := (hIT.ag (oth 0)).hdead (not_not.mp (hcon (oth 0)))
    exact hIT.dist 0 (by rw [d0.1]; nofun) (by rw [d1.1]; nofun) (d0.2.trans d1.2.symm)
  · rcases hT i with hd | ⟨o, ho⟩
    · exact absurd hd hi
    · obtain ⟨hx, -, hf⟩ := (hIT.ag i).hdone o ho
      exact ⟨o, ho, by rw [hx]; exact hf⟩

/-! ## The coded protocol -/

/-- The code of a phase. -/
def modeNat : Mode → ℕ
  | .home => 0
  | .out => 1
  | .back => 2

/-- Decoding a phase. -/
def natMode : ℕ → Mode
  | 1 => .out
  | 2 => .back
  | _ => .home

lemma natMode_modeNat (m : Mode) : natMode (modeNat m) = m := by cases m <;> rfl

/-- The code of a state. -/
def encS (s : St D) : ℕ := Encodable.encode (s.id, modeNat s.mode, s.P, s.stk, s.dg)

/-- Decoding a state. -/
def decS (k : ℕ) : St D :=
  match Encodable.decode (α := Fin 2 × ℕ × List (Fin D) × List (Fin D) × ℕ) k with
  | some (i, m, P, stk, dg) => ⟨i, natMode m, P, stk, dg⟩
  | none => st0 0

lemma decS_encS (s : St D) : decS (encS s) = s := by
  obtain ⟨i, m, P, stk, dg⟩ := s
  simp [encS, decS, Encodable.encodek, natMode_modeNat]

/-- The code of a whiteboard content. -/
def encW (w : Rec D) : ℕ := Encodable.encode w

/-- Decoding a whiteboard content. -/
def decW (k : ℕ) : Rec D := (Encodable.decode k).getD ([], (none, none))

lemma decW_encW (w : Rec D) : decW (encW w) = w := by simp [encW, decW, Encodable.encodek]

/-- The protocol with states and whiteboards coded by natural numbers. -/
def sodProtocolCoded (n D : ℕ) (c : List (Fin D) → ℕ) : Protocol ℕ ℕ D :=
  codeProtocol (sodProtocol n D c) encS decS encW decW

/-- **The coded protocol solves every instance.** -/
theorem two_agents_solve_sod_coded {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (h2 : TwoConnected G) (c : List (Fin D) → ℕ)
    (hc : WeakSoD G c) (h b : V) (hb : b ≠ h) :
    Solves G h b (sodProtocolCoded (Fintype.card V) D c) 2 :=
  solves_code _ _ _ _ _ decS_encS decW_encW G h b (two_agents_solve_sod G h2 c hc h b hb)

end MobilityMatters.Papers.BlackHoleSodTwoAgents

namespace MobilityMatters.Papers.BlackHoleSodTwoAgents

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth codeProtocol codeConfig run_code)

/-! ## The number of moves -/

/-- A **move** of agent `i` between two consecutive configurations: it was at a node and is
now in transit (a copy of `Assemble.BlackHole.IsMove`). -/
def IsMove {V : Type*} {D k : ℕ} {S W : Type*} (c c' : Config V S W D k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

/-- The number of moves made before the instant `T` (a copy of
`Assemble.BlackHole.movesBefore`). -/
noncomputable def movesBefore {V : Type*} {D k : ℕ} {S W : Type*} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t =>
    IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1)).card

section Moves

variable {V : Type*} [Fintype V] [DecidableEq V] {G : PortGraph V D} {h b : V}
  {c : List (Fin D) → ℕ} (hc : WeakSoD G c) (hb : b ≠ h) (h2 : TwoConnected G)
include hc hb h2

/-- Every move increases the measure. -/
lemma move_strict (cf : Cfg V D) (hI : Inv G h b c cf) (e : Fin 2 × Bool)
    (hmv : IsMove cf (step (net G) b (Pr V D c) cf e) e.1) :
    Phi h cf < Phi h (step (net G) b (Pr V D c) cf e) := by
  obtain ⟨j, x⟩ := e
  obtain ⟨hs, p, hp⟩ := hmv
  simp only at hs hp
  cases x with
  | false => simp only [step_false] at hp; rw [hs] at hp; cases hp
  | true =>
    by_cases hw : WaitCond G h c cf j
    · rcases good_home_here hc hb h2 cf hI j hs hw.2.1 with ⟨-, heq⟩ | hG
      · rw [heq, hs] at hp; cases hp
      · exact hG.2
    · exact (step_cases hc hb h2 cf hI (j, true)).2.2 j rfl
        (by rw [hs]; rintro (h' | ⟨o, h'⟩) <;> cases h') hw

/-- The moves before `T` are paid for by the growth of the measure. -/
lemma moves_le_phi (σ : ℕ → Fin 2 × Bool) (T : ℕ) :
    movesBefore (net G) b h (Pr V D c) σ T + Phi h (run (net G) b h (Pr V D c) σ 0) ≤
      Phi h (run (net G) b h (Pr V D c) σ T) := by
  classical
  induction T with
  | zero => simp [movesBefore]
  | succ T ih =>
    have hI := inv_run hc hb h2 σ T
    have hle := (step_cases hc hb h2 _ hI (σ T)).2.1
    have hst : run (net G) b h (Pr V D c) σ (T + 1) =
        step (net G) b (Pr V D c) (run (net G) b h (Pr V D c) σ T) (σ T) := rfl
    unfold movesBefore at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hmv
    · rw [Finset.card_insert_of_notMem (by simp)]
      have := move_strict hc hb h2 _ hI (σ T) (by rw [← hst]; exact hmv)
      rw [← hst] at this hle
      omega
    · rw [← hst] at hle
      omega

end Moves

/-- **Two agents with a weak sense of direction locate the black hole with at most
`16 n² + 6` moves**, against every fair schedule (coded protocol). -/
theorem two_agents_solve_sod_moves {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : PortGraph V D) (h2 : TwoConnected G) (c : List (Fin D) → ℕ) (hc : WeakSoD G c)
    (h b : V) (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, Solved (net G) b (run (net G) b h (sodProtocolCoded (Fintype.card V) D c) σ T) ∧
      movesBefore (net G) b h (sodProtocolCoded (Fintype.card V) D c) σ T ≤
        16 * (Fintype.card V) ^ 2 + 6 := by
  obtain ⟨T, hT⟩ := (two_agents_solve_sod_coded G h2 c hc h b hb).2 σ hσ
  refine ⟨T, hT, ?_⟩
  have heq : movesBefore (net G) b h (sodProtocolCoded (Fintype.card V) D c) σ T =
      movesBefore (net G) b h (Pr V D c) σ T := by
    have hr : ∀ t, run (net G) b h (sodProtocolCoded (Fintype.card V) D c) σ t =
        codeConfig encS encW (run (net G) b h (Pr V D c) σ t) :=
      fun t => run_code _ _ _ _ _ decS_encS decW_encW _ _ _ _ t
    classical
    unfold movesBefore
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [hr, hr]
    rfl
  rw [heq]
  have h1 := moves_le_phi hc hb h2 σ T
  have h3 := phi_le hb _ (inv_run hc hb h2 σ T)
  have : Fintype.card V ≤ Fintype.card V ^ 2 := Nat.le_self_pow (by norm_num) _
  nlinarith

end MobilityMatters.Papers.BlackHoleSodTwoAgents
