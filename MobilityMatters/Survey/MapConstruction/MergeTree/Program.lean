module

public import MobilityMatters.Survey.MapConstruction.Model
public import Mathlib.Logic.Equiv.Finset
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic.DeriveCountable
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# MERGE-TREE ([Das2007Map] §4): the program of an agent

Hub task 6809.  The states, the boards and the program of an agent that knows `k`, its coding as a
`Protocol` of `Survey/MapConstruction/Model.lean`, and an abstract system in which an action and
the move it starts are one event.

An agent keeps its territory as a list of `Item`: the closed depth-first walk of its tree, with
the edges out of the tree at the place where the walk meets them.  Merging a territory replaces
one entry by a tree edge, the other list, and the way back.  The state in the `Protocol` is the
code of everything the agent has seen (`Hist`), so memory is NOT MEASURED (as in the model).

| [Das2007Map] | Lean | status |
|---|---|---|
| §3 EXPLORE | `St.look`, `St.try`, `mact` | DEFINED |
| §4 p.41 WRITE-TOKEN, the DEFEATED symbols | `writeT` | DEFINED |
| §4 p.41 COMPARE-TOKEN | `cmp` | DEFINED (two repairs, see `TeamMergeTree.lean`) |
| §4 p.41 "returns to the terminal node", passive state | `handOver`, `passive` | DEFINED |
| §4 p.42 UPDATE-TOKEN, phase `k` | `phase` | DEFINED |
| §4 p.42 COMPLETE-MAP | `complete` | DEFINED |
| the executions of the protocol are those of the abstract system | `ref_run`, `afair`, `moves_eq`, `all_done` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.MergeTree

/-! ## What the agents remember and write -/

/-- One entry of the list an agent keeps of its territory: a closed depth-first walk. -/
inductive Item where
  /-- a node of the territory, at its first visit -/
  | node
  /-- a homebase of the territory -/
  | home
  /-- an edge that is not in the tree: its port here, its port at the far end -/
  | out (p q : ℕ)
  /-- a move along a tree edge: its port here, its port at the far end -/
  | tree (p q : ℕ)
  deriving DecidableEq, Countable

/-- The edges of a complete map: `((label, port), (label, port))`. -/
abbrev Table := List ((ℕ × ℕ) × (ℕ × ℕ))

/-- The symbols on the whiteboards, tagged with the phase. -/
inductive Sym where
  /-- the Token `(phase, node-count, agent-count)` -/
  | tok (r N H : ℕ)
  /-- the symbol DEFEATED -/
  | df (r : ℕ)
  /-- the symbol ADD-ME, with the port of the bridge at this node -/
  | add (r q : ℕ)
  /-- the map handed over by the defeated agent that came through the port `q` -/
  | mail (r q : ℕ) (M : List Item)
  /-- the label of the node -/
  | lab (l : ℕ)
  /-- the final notification: the full map, or failure (`none`) -/
  | fin (x : Option (ℕ × Table))
  deriving Countable

/-- A whiteboard: marked or not, and the symbols on it. -/
abbrev Bd := Bool × Finset Sym

/-- The program of an agent after EXPLORE. -/
inductive Prog where
  /-- terminate with a map -/
  | stop (m : LabelledMap)
  /-- move through a port -/
  | go (p : ℕ) (P : Prog)
  /-- write a symbol -/
  | put (s : Sym) (P : Prog)
  /-- wait until the board satisfies `g`, then go on as it says -/
  | read (g : Finset Sym → Prop) (f : Finset Sym → Prog)

/-- The state of an agent.  The stack of EXPLORE holds, for every tree edge back to the
homebase, its port at the child and its port at the parent. -/
inductive St where
  /-- EXPLORE, at a node of the territory whose ports below `c` are done -/
  | look (st : List (ℕ × ℕ)) (c : ℕ) (acc : List Item)
  /-- EXPLORE, at the far end of the port `c` -/
  | try (st : List (ℕ × ℕ)) (c : ℕ) (acc : List Item)
  /-- after EXPLORE, which returned the list `L` -/
  | run (L : List Item) (P : Prog)

open Classical in
/-- One atomic action, from the state, the degree, the board and the entry port. -/
noncomputable def mact (start : List Item → Prog) (s : St) (d : ℕ) (B : Bd) (e : Option ℕ) :
    St × Bd × Action :=
  match s with
  | .look st c acc =>
    if c < d then
      if st.head?.map Prod.fst = some c then (.look st (c + 1) acc, B, .wait)
      else (.try st c acc, B, .go c)
    else match st with
      | [] => (.run acc (start acc), B, .wait)
      | (q, p) :: st' => (.look st' (p + 1) (acc ++ [.tree q p]), B, .go q)
  | .try st c acc =>
    if B.1 = true then (.look st (c + 1) (acc ++ [.out c (e.getD 0)]), B, .go (e.getD 0))
    else (.look ((e.getD 0, c) :: st) 0 (acc ++ [.tree c (e.getD 0), .node]), (true, B.2), .wait)
  | .run L (.stop m) => (.run L (.stop m), B, .stop m)
  | .run L (.go p P) => (.run L P, B, .go p)
  | .run L (.put s P) => (.run L P, (B.1, insert s B.2), .wait)
  | .run L (.read g f) =>
    if g B.2 then (.run L (f B.2), B, .wait) else (.run L (.read g f), B, .wait)

/-- The initial state: the territory is the homebase. -/
def st0 : St := .look [] 0 [.home, .node]

/-! ## The coding in natural numbers -/

/-- A code for boards. -/
noncomputable def encB (b : Bd) : ℕ := by
  classical
  exact if b = (false, ∅) then 0 else if b = (true, ∅) then 1 else
    (@Encodable.encode Bd (Encodable.ofCountable Bd) b) + 2

/-- Read a board. -/
noncomputable def decB : ℕ → Bd
  | 0 => (false, ∅)
  | 1 => (true, ∅)
  | x + 2 => (@Encodable.decode Bd (Encodable.ofCountable Bd) x).getD (false, ∅)

theorem decB_encB (b : Bd) : decB (encB b) = b := by
  unfold encB
  split_ifs with h h'
  · exact h.symm
  · exact h'.symm
  · simp [decB, @Encodable.encodek Bd (Encodable.ofCountable Bd)]

/-- What an agent has seen: degree, board and entry port at each of its actions. -/
abbrev Hist := List (ℕ × ℕ × Option ℕ)

/-- The state after the observations `h`. -/
noncomputable def replay (start : List Item → Prog) (h : Hist) : St :=
  h.foldl (fun s x => (mact start s x.1 (decB x.2.1) x.2.2).1) st0

/-- **The protocol** that runs the program: its state is the code of what the agent has seen. -/
noncomputable def proto (start : List Item → Prog) : Protocol where
  init := Encodable.encode ([] : Hist)
  act s v :=
    let h : Hist := (Encodable.decode s).getD []
    let r := mact start (replay start h) v.deg (decB v.board) v.entry
    (Encodable.encode (h ++ [(v.deg, v.board, v.entry)]), encB r.2.1, r.2.2)

/-! ## The abstract system: an action and the move it starts are one event -/

/-- An abstract configuration. -/
structure ACfg (n k : ℕ) where
  /-- the node of each agent (the target node while it is in transit) -/
  loc : Fin k → Fin n
  /-- the entry port -/
  ent : Fin k → Option ℕ
  /-- the state -/
  st : Fin k → St
  /-- the boards -/
  bd : Fin n → Bd
  /-- the moves so far -/
  mv : Fin k → ℕ

variable {n k : ℕ}

/-- Where an action leads: node, entry port, number of moves (0 or 1). -/
def dest (G : MapGraph n) (v : Fin n) (e : Option ℕ) : Action → Fin n × Option ℕ × ℕ
  | .go p => match G.port v p with
    | some x => (x.1, some x.2, 1)
    | none => (v, e, 0)
  | _ => (v, e, 0)

/-- One abstract event of the agent `i`. -/
noncomputable def astep (G : MapGraph n) (start : List Item → Prog) (a : ACfg n k) (i : Fin k) :
    ACfg n k :=
  let r := mact start (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)
  let x := dest G (a.loc i) (a.ent i) r.2.2
  { loc := Function.update a.loc i x.1
    ent := Function.update a.ent i x.2.1
    st := Function.update a.st i r.1
    bd := Function.update a.bd (a.loc i) r.2.1
    mv := Function.update a.mv i (a.mv i + x.2.2) }

open Classical in
/-- The initial abstract configuration. -/
noncomputable def ainit (home : Fin k → Fin n) : ACfg n k where
  loc := home
  ent := fun _ => none
  st := fun _ => st0
  bd := fun v => (decide (∃ i, home i = v), ∅)
  mv := fun _ => 0

/-- The abstract configuration describes the configuration. -/
structure Ref (G : MapGraph n) (start : List Item → Prog) (c : Config n k) (a : ACfg n k) :
    Prop where
  board : ∀ v, c.board v = encB (a.bd v)
  state : ∀ i, replay start ((Encodable.decode (c.state i)).getD []) = a.st i
  place : ∀ i, match c.status i with
    | .here => c.pos i = a.loc i ∧ c.entry i = a.ent i
    | .transit p => ∃ q, G.port (c.pos i) p = some (a.loc i, q) ∧ a.ent i = some q
    | .done m => ∃ L, a.st i = .run L (.stop m)

theorem astep_stop (G : MapGraph n) (start : List Item → Prog) (a : ACfg n k) (i : Fin k)
    {L : List Item} {m : LabelledMap} (h : a.st i = .run L (.stop m)) : astep G start a i = a := by
  cases a
  simp only [astep] at *
  simp [h, mact, dest]

theorem ref_init (G : MapGraph n) (start : List Item → Prog) (home : Fin k → Fin n) :
    Ref G start (init (proto start) home) (ainit home) := by
  classical
  refine ⟨fun v => ?_, fun i => ?_, fun i => ⟨rfl, rfl⟩⟩
  · by_cases h : ∃ i, home i = v
    · simp [init, initBoard, ainit, h, encB]
    · simp [init, initBoard, ainit, h, encB]
  · simp [init, proto, ainit, replay]

/-- The abstract event that belongs to an event of the schedule. -/
noncomputable def anext (G : MapGraph n) (start : List Item → Prog) (c : Config n k)
    (a : ACfg n k) (i : Fin k) : ACfg n k :=
  if (c.status i).isTransit = true then a else astep G start a i

theorem ref_step (G : MapGraph n) (start : List Item → Prog) (c : Config n k) (a : ACfg n k)
    (h : Ref G start c a) (i : Fin k) :
    Ref G start (step G (proto start) c i) (anext G start c a i) := by
  have hp := h.place i
  unfold step anext
  cases hs : c.status i with
  | done m =>
    simp only [hs] at hp
    obtain ⟨L, hL⟩ := hp
    simpa [Status.isTransit, astep_stop G start a i hL] using h
  | transit p =>
    simp only [hs] at hp
    obtain ⟨q, hq, he⟩ := hp
    simp only [Status.isTransit, ite_true, arriveStep, hq]
    refine ⟨h.board, h.state, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp [he]
    · simpa [hj] using h.place j
  | here =>
    simp only [hs] at hp
    obtain ⟨h1, h2⟩ := hp
    have hst := h.state i
    have hb := h.board (a.loc i)
    simp only [Status.isTransit, Bool.false_eq_true, ite_false, actStep, astep, proto, viewOf, h1,
      h2, hst, hb, decB_encB]
    generalize hr : mact start (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i) = r
    refine ⟨fun v => ?_, fun j => ?_, fun j => ?_⟩
    · by_cases hv : v = a.loc i
      · subst hv; simp
      · simp [hv, h.board v]
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, Encodable.encodek, Option.getD_some]
        unfold replay at hst ⊢
        rw [List.foldl_append, hst]
        simp [decB_encB, hr]
      · simpa [hj] using h.state j
    · by_cases hj : j = i
      · subst hj
        simp only [Function.update_self]
        cases hx : r.2.2 with
        | wait => simp [afterAct, dest, h1, h2]
        | stop m =>
          simp only [afterAct]
          revert hr hx
          cases a.st j with
          | look st c acc =>
            intro hr hx; subst hr
            simp only [mact] at hx
            split_ifs at hx
            cases st <;> cases hx
          | «try» st c acc =>
            intro hr hx; subst hr
            simp only [mact] at hx
            split_ifs at hx
          | run L P =>
            cases P with
            | stop m' =>
              intro hr hx; subst hr
              simp only [mact] at hx ⊢
              cases hx; exact ⟨L, rfl⟩
            | go p P => intro hr hx; subst hr; simp [mact] at hx
            | put p P => intro hr hx; subst hr; simp [mact] at hx
            | read g f =>
              intro hr hx; subst hr
              simp only [mact] at hx
              split_ifs at hx
        | go p =>
          simp only [afterAct, dest]
          by_cases hd : p < G.deg (a.loc j)
          · obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 ((G.exists_port _ _).2 hd)
            simp only [hd, ite_true, hx']
            exact ⟨x.2, by simp [h1, hx'], rfl⟩
          · have : G.port (a.loc j) p = none := by
              rw [← Option.not_isSome_iff_eq_none, G.exists_port]; exact hd
            simp [hd, this, h1, h2]
      · simpa [hj] using h.place j

/-- The abstract execution. -/
noncomputable def arun (G : MapGraph n) (home : Fin k → Fin n) (start : List Item → Prog)
    (σ : ℕ → Fin k) : ℕ → ACfg n k
  | 0 => ainit home
  | t + 1 => anext G start (run G home (proto start) σ t) (arun G home start σ t) (σ t)

theorem ref_run (G : MapGraph n) (home : Fin k → Fin n) (start : List Item → Prog)
    (σ : ℕ → Fin k) : ∀ t, Ref G start (run G home (proto start) σ t) (arun G home start σ t)
  | 0 => ref_init G start home
  | t + 1 => ref_step G start _ _ (ref_run G home start σ t) (σ t)

/-- An event of another agent leaves the status alone. -/
theorem status_step_ne (G : MapGraph n) (P : Protocol) (c : Config n k) {i j : Fin k}
    (h : j ≠ i) : (step G P c i).status j = c.status j := by
  unfold step
  cases c.status i with
  | here => simp [actStep, h]
  | done m => rfl
  | transit p =>
    simp only [arriveStep]
    cases G.port (c.pos i) p <;> simp [h]

theorem status_step_transit (G : MapGraph n) (P : Protocol) (c : Config n k) {i : Fin k}
    (h : (c.status i).isTransit = true) : ((step G P c i).status i).isTransit = false := by
  unfold step
  cases hs : c.status i with
  | here => simp [hs, Status.isTransit] at h
  | done m => simp [hs, Status.isTransit] at h
  | transit p =>
    simp only [arriveStep]
    cases G.port (c.pos i) p <;> simp [Status.isTransit]

/-- An agent waiting for its first event keeps its status. -/
theorem next_event {σ : ℕ → Fin k} (hσ : Fair σ) (i : Fin k) (t : ℕ) :
    ∃ t', t ≤ t' ∧ σ t' = i ∧ ∀ s, t ≤ s → s < t' → σ s ≠ i := by
  classical
  have h := hσ i t
  refine ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun s h1 h2 h3 => ?_⟩
  exact Nat.find_min h h2 ⟨h1, h3⟩

theorem status_const (G : MapGraph n) (home : Fin k → Fin n) (P : Protocol) (σ : ℕ → Fin k)
    (i : Fin k) (t : ℕ) : ∀ t', t ≤ t' → (∀ s, t ≤ s → s < t' → σ s ≠ i) →
      (run G home P σ t').status i = (run G home P σ t).status i := by
  intro t' h
  induction t', h using Nat.le_induction with
  | base => intro _; rfl
  | succ m hm ih =>
    intro hs
    rw [← ih (fun s h1 h2 => hs s h1 (by omega))]
    exact status_step_ne G P _ (hs m hm (by omega)).symm

/-- **Fairness of the abstract execution**: every agent has an abstract event infinitely often. -/
theorem afair (G : MapGraph n) (home : Fin k → Fin n) (start : List Item → Prog)
    {σ : ℕ → Fin k} (hσ : Fair σ) (i : Fin k) (t : ℕ) :
    ∃ t', t ≤ t' ∧ σ t' = i ∧
      ((run G home (proto start) σ t').status i).isTransit = false := by
  obtain ⟨t1, h1, h2, -⟩ := next_event hσ i t
  by_cases hc : ((run G home (proto start) σ t1).status i).isTransit = true
  · obtain ⟨t2, h3, h4, h5⟩ := next_event hσ i (t1 + 1)
    refine ⟨t2, by omega, h4, ?_⟩
    rw [status_const G home _ σ i (t1 + 1) t2 h3 h5]
    have := status_step_transit G (proto start) _ hc
    simpa [run, h2] using this
  · exact ⟨t1, h1, h2, by simpa using hc⟩

theorem step_move (G : MapGraph n) (start : List Item → Prog) (c : Config n k) (a : ACfg n k)
    (h : Ref G start c a) (i : Fin k) (hs : c.status i = .here) :
    (if ((step G (proto start) c i).status i).isTransit = true then 1 else 0) =
      (dest G (a.loc i) (a.ent i)
        (mact start (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)).2.2).2.2 := by
  have hp := h.place i
  simp only [hs] at hp
  have hst := h.state i
  have hb := h.board (a.loc i)
  simp only [step, hs, actStep, proto, viewOf, hp.1, hp.2, hst, hb, decB_encB,
    Function.update_self]
  generalize mact start _ _ _ _ = r
  cases r.2.2 with
  | wait => simp [afterAct, dest, Status.isTransit]
  | stop m => simp [afterAct, dest, Status.isTransit]
  | go p =>
    simp only [afterAct, dest]
    by_cases hd : p < G.deg (a.loc i)
    · obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 ((G.exists_port _ _).2 hd)
      simp [hd, hx', Status.isTransit]
    · have : G.port (a.loc i) p = none := by
        rw [← Option.not_isSome_iff_eq_none, G.exists_port]; exact hd
      simp [hd, this, Status.isTransit]

/-- The moves of the execution are the moves of the abstract execution. -/
theorem moves_eq (G : MapGraph n) (home : Fin k → Fin n) (start : List Item → Prog)
    (σ : ℕ → Fin k) (T : ℕ) :
    movesBefore G home (proto start) σ T = ∑ i, (arun G home start σ T).mv i := by
  induction T with
  | zero => simp [movesBefore, arun, ainit]
  | succ T ih =>
    have hR := ref_run G home start σ T
    have e1 : movesBefore G home (proto start) σ (T + 1) =
        movesBefore G home (proto start) σ T +
          if ((run G home (proto start) σ T).status (σ T)).isHere = true ∧
            ((run G home (proto start) σ (T + 1)).status (σ T)).isTransit = true then 1 else 0 := by
      unfold movesBefore
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    rw [e1, ih]
    simp only [arun, anext]
    cases hs : (run G home (proto start) σ T).status (σ T) with
    | transit p => simp [Status.isTransit, Status.isHere]
    | done m =>
      have := hR.place (σ T)
      simp only [hs] at this
      obtain ⟨L, hL⟩ := this
      simp [Status.isTransit, Status.isHere, astep_stop G start _ _ hL]
    | here =>
      have h2 := step_move G start _ _ hR (σ T) hs
      simp only [Status.isHere, true_and]
      rw [show run G home (proto start) σ (T + 1) =
        step G (proto start) (run G home (proto start) σ T) (σ T) from rfl, h2]
      simp only [Status.isTransit, Bool.false_eq_true, ite_false, astep]
      rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ T)), Finset.sdiff_singleton_eq_erase]
      omega

/-- Once every program has stopped, every agent terminates with the map of its program. -/
theorem all_done (G : MapGraph n) (home : Fin k → Fin n) (start : List Item → Prog)
    {σ : ℕ → Fin k} (hσ : Fair σ) (T0 : ℕ) (m : Fin k → LabelledMap)
    (h : ∀ i, ∀ t, T0 ≤ t → ∃ L, (arun G home start σ t).st i = .run L (.stop (m i))) :
    ∃ T, ∀ i, (run G home (proto start) σ T).status i = .done (m i) := by
  have stay : ∀ i t, (run G home (proto start) σ t).status i = .done (m i) → ∀ t', t ≤ t' →
      (run G home (proto start) σ t').status i = .done (m i) := by
    intro i t ht t' h'
    induction t', h' using Nat.le_induction with
    | base => exact ht
    | succ s hs ih =>
      by_cases hi : i = σ s
      · subst hi; simp [run, step, ih]
      · rw [run, status_step_ne G _ _ hi, ih]
  have one : ∀ i, ∃ T, (run G home (proto start) σ T).status i = .done (m i) := by
    intro i
    obtain ⟨t, h1, h2, h3⟩ := afair G home start hσ i T0
    obtain ⟨L, hL⟩ := h i t h1
    have hR := ref_run G home start σ t
    have hp := hR.place i
    cases hs : (run G home (proto start) σ t).status i with
    | transit p => simp [hs, Status.isTransit] at h3
    | done m' =>
      simp only [hs] at hp
      obtain ⟨L', hL'⟩ := hp
      rw [hL] at hL'
      cases hL'
      exact ⟨t, hs⟩
    | here =>
      refine ⟨t + 1, ?_⟩
      have hst := (hR.state i).trans hL
      have key : ∀ c : Config n k, c.status i = .here →
          replay start ((Encodable.decode (c.state i)).getD []) = .run L (.stop (m i)) →
          (step G (proto start) c i).status i = .done (m i) := by
        intro c h4 h5
        simp only [step, h4, actStep, proto, h5, mact, afterAct, Function.update_self]
      rw [run, h2]
      exact key _ hs hst
  choose T hT using one
  exact ⟨Finset.univ.sup T, fun i => stay i _ (hT i) _ (Finset.le_sup (Finset.mem_univ i))⟩

/-! ## The program after EXPLORE -/

/-- The node-count of a list. -/
def nodeCount (l : List Item) : ℕ := l.count .node

/-- The agent-count of a list. -/
def homeCount (l : List Item) : ℕ := l.count .home

/-- The Token `a` is smaller than the Token `b`: node-count first, then agent-count. -/
def ltTok (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2

/-- The ports of the moves of a walk. -/
def ports : List Item → List ℕ
  | [] => []
  | .tree p _ :: l => p :: ports l
  | _ :: l => ports l

open Classical in
/-- The Token of phase `r` on a board. -/
noncomputable def getTok (r : ℕ) (B : Finset Sym) : ℕ × ℕ :=
  if h : ∃ x : ℕ × ℕ, Sym.tok r x.1 x.2 ∈ B then h.choose else (0, 0)

open Classical in
/-- The map handed over in phase `r` through the port `q`. -/
noncomputable def getMail (r q : ℕ) (B : Finset Sym) : List Item :=
  if h : ∃ M, Sym.mail r q M ∈ B then h.choose else []

open Classical in
/-- The label on a board. -/
noncomputable def getLab (B : Finset Sym) : ℕ :=
  if h : ∃ l, Sym.lab l ∈ B then h.choose else 0

open Classical in
/-- The final notification on a board. -/
noncomputable def getFin (B : Finset Sym) : Option (ℕ × Table) :=
  if h : ∃ x, Sym.fin x ∈ B then h.choose else none

/-- Wait for the Token of phase `r`. -/
noncomputable def readTok (r : ℕ) (P : ℕ × ℕ → Prog) : Prog :=
  .read (fun B => ∃ x : ℕ × ℕ, Sym.tok r x.1 x.2 ∈ B) fun B => P (getTok r B)

/-- Wait for the symbol DEFEATED of phase `r`. -/
def awaitDf (r : ℕ) (P : Prog) : Prog := .read (fun B => Sym.df r ∈ B) fun _ => P

open Classical in
/-- Is there an ADD-ME symbol of phase `r` for the port `p`? -/
noncomputable def askAdd (r p : ℕ) (P P' : Prog) : Prog :=
  .read (fun _ => True) fun B => if Sym.add r p ∈ B then P else P'

/-- Wait for the map of the agent that comes back through the port `p`. -/
noncomputable def readMail (r p : ℕ) (P : List Item → Prog) : Prog :=
  .read (fun B => ∃ M, Sym.mail r p M ∈ B) fun B => P (getMail r p B)

/-- Wait for a label. -/
noncomputable def readLab (P : ℕ → Prog) : Prog :=
  .read (fun B => ∃ l, Sym.lab l ∈ B) fun B => P (getLab B)

/-- Read the label that is there. -/
noncomputable def seeLab (P : ℕ → Prog) : Prog := .read (fun _ => True) fun B => P (getLab B)

/-- Wait for the final notification. -/
noncomputable def readFin (P : Option (ℕ × Table) → Prog) : Prog :=
  .read (fun B => ∃ x, Sym.fin x ∈ B) fun B => P (getFin B)

/-- Walk along a list. -/
def walkT : List Item → Prog → Prog
  | [], P => P
  | .tree p _ :: l, P => .go p (walkT l P)
  | _ :: l, P => walkT l P

/-- Walk along a list and write the symbol `s` on every node (WRITE-TOKEN, the DEFEATED
symbols, the final notification). -/
def writeT (s : Sym) : List Item → Prog → Prog
  | [], P => .put s P
  | .tree p _ :: l, P => .put s (.go p (writeT s l P))
  | _ :: l, P => writeT s l P

/-- What a defeated agent remembers of its bridge: the list before and after it, its two ports,
and the new list up to it. -/
structure Br where
  /-- the list before the bridge -/
  pre : List Item
  /-- the port of the bridge here -/
  p : ℕ
  /-- the port of the bridge at the far end -/
  q : ℕ
  /-- the new list before the bridge -/
  acc : List Item
  /-- the list after the bridge -/
  post : List Item

open Classical in
/-- **COMPARE-TOKEN** in phase `r` with the Token `t`: walk along `todo`; cross every edge out of
the tree and wait for the Token of the phase.  Smaller Token: wait for DEFEATED, go back, and if
ADD-ME is here, wait for the map and put it in the list.  First larger Token: write ADD-ME, go
back, write DEFEATED on the whole territory, go on. -/
noncomputable def cmp (r : ℕ) (t : ℕ × ℕ) (P : List Item → Option Br → Prog) :
    List Item → List Item → List Item → Option Br → Prog
  | [], _, acc, br => P acc br
  | .out p q :: l, pre, acc, br =>
    .go p <| readTok r fun x =>
      if ltTok x t then
        awaitDf r <| .go q <| askAdd r p
          (readMail r p fun M =>
            cmp r t P l (pre ++ [.out p q]) (acc ++ .tree p q :: (M ++ [.tree q p])) br)
          (cmp r t P l (pre ++ [.out p q]) (acc ++ [.out p q]) br)
      else if ltTok t x ∧ br = none then
        .put (.add r q) <| .go q <| writeT (.df r) (l ++ pre) <|
          cmp r t P l (pre ++ [.out p q]) (acc ++ [.out p q]) (some ⟨pre, p, q, acc, l⟩)
      else .go q <| cmp r t P l (pre ++ [.out p q]) (acc ++ [.out p q]) br
  | .tree p q :: l, pre, acc, br => .go p (cmp r t P l (pre ++ [.tree p q]) (acc ++ [.tree p q]) br)
  | .node :: l, pre, acc, br => cmp r t P l (pre ++ [.node]) (acc ++ [.node]) br
  | .home :: l, pre, acc, br => cmp r t P l (pre ++ [.home]) (acc ++ [.home]) br

/-- The port table read as a function. -/
def look (tb : Table) (l p : ℕ) : Option (ℕ × ℕ) := tb.lookup (l, p)

/-- The label reached from `l` through the ports `ps`. -/
def follow (tb : Table) : ℕ → List ℕ → ℕ
  | l, [] => l
  | l, p :: ps => follow tb (((look tb l p).map Prod.fst).getD l) ps

/-- The map of a table with `N` nodes, with the homebase `h`. -/
noncomputable def mapOf (N : ℕ) (tb : Table) (h : ℕ) : LabelledMap where
  nodes := Finset.range N
  deg l := sInf {p | look tb l p = none}
  port := look tb
  home := h

/-- The empty map: the output of an agent that reports failure. -/
def noMap : LabelledMap := ⟨∅, fun _ => 0, fun _ _ => none, 0⟩

/-- A **passive** agent waits for the final notification; it finds its homebase in the map by
the ports `ps` of its way back. -/
noncomputable def passive (ps : List ℕ) : Prog :=
  readFin fun x => match x with
    | none => .stop noMap
    | some (N, tb) => readLab fun l => .stop (mapOf N tb (follow tb l ps))

/-- A defeated agent goes to its bridge, crosses it, and hands over its list `acc`, cut at the
bridge. -/
noncomputable def handOver (r : ℕ) (acc : List Item) (b : Br) : Prog :=
  walkT b.pre <| .go b.p <| .put (.mail r b.q (acc.drop (b.acc.length + 1) ++ b.acc)) <|
    passive (b.q :: ports b.post)

/-- COMPLETE-MAP, first walk: number the nodes. -/
def labT : List Item → ℕ → Prog → Prog
  | [], _, P => P
  | .node :: l, c, P => .put (.lab c) (labT l (c + 1) P)
  | .tree p _ :: l, c, P => .go p (labT l c P)
  | _ :: l, c, P => labT l c P

/-- COMPLETE-MAP, second walk: cross every edge and read the label at the far end. -/
noncomputable def scan (P : Table → Prog) : List Item → ℕ → Table → Prog
  | [], _, tb => P tb
  | .tree p q :: l, c, tb => .go p <| seeLab fun x =>
      scan P l x (tb ++ [((c, p), (x, q))])
  | .out p q :: l, c, tb => .go p <| seeLab fun x => .go q <|
      scan P l c (tb ++ [((c, p), (x, q))])
  | _ :: l, c, tb => scan P l c tb

/-- **COMPLETE-MAP**: number the nodes, read the far end of every edge, write the full map on
every node, terminate. -/
noncomputable def complete (L : List Item) : Prog :=
  labT L 0 <| seeLab fun x =>
    scan (fun tb => writeT (.fin (some (nodeCount L, tb))) L
      (.stop (mapOf (nodeCount L) tb x))) L x []

/-- **The phases** of MERGE-TREE, with `f` phases left before phase `k`: with agent-count `k`
the agent is the leader; in phase `k` it reports failure to its territory; otherwise
WRITE-TOKEN, COMPARE-TOKEN and UPDATE-TOKEN. -/
noncomputable def phase (k : ℕ) : ℕ → ℕ → List Item → Prog
  | 0, _, L => if homeCount L = k then complete L else writeT (.fin none) L (.stop noMap)
  | f + 1, r, L => if homeCount L = k then complete L else
      writeT (.tok r (nodeCount L) (homeCount L)) L <|
        cmp r (nodeCount L, homeCount L)
          (fun acc br => match br with
            | none => phase k f (r + 1) acc
            | some b => handOver r acc b) L [] [] none

/-- The program of an agent that knows `k`, after EXPLORE. -/
noncomputable def start (k : ℕ) (L : List Item) : Prog := phase k (k - 1) 0 L

end MobilityMatters.Survey.MapConstruction.MergeTree
