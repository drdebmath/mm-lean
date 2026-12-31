module

public import MobilityMatters.Survey.MapConstruction.MergeTree.Walk
public import Mathlib.Order.WellFounded

@[expose] public section

/-!
# Explore-and-Capture ([Das2007Map] §6): the program of an agent

Hub task 6810.  The states, the boards and the program of an agent that knows `n` (and that
`gcd(n, k) = 1`), its coding as a `Protocol` of `Survey/MapConstruction/Model.lean`, and an
abstract system in which an action and the move it starts are one event.  The lists of the agents
(`Item`), the Tokens and COMPLETE-MAP are those of `MergeTree/Program.lean` (hub task 6809).

The abstract configuration also records, for the proofs only, what no agent sees: the territory of
every agent in every phase with the names of its nodes (`gh`), the edge through which an agent was
defeated (`br`), and its last phase (`ph`).

| [Das2007Map] | Lean | status |
|---|---|---|
| p.45, STEP 1: EXPLORE with the phase number as mark; marks of smaller phases are overwritten | `St.look`, `St.try`, `cact` | DEFINED |
| p.45, `n_i = n`: leader, COMPLETE-MAP | `St.post` with `MergeTree.complete` | DEFINED |
| p.45, STEP 2: write the Token | `St.tokw` | DEFINED |
| pp.45-46, STEP 3: compare, ADD-ME, DEFEATED, Win-Count, abort at a higher mark | `St.cmp`, `St.far`, `St.ret`, `St.dfw` | DEFINED (Win-Count: zero or not) |
| p.46: a passive agent returns to its homebase and waits for the map | `St.home`, `MergeTree.passive []` | DEFINED |
| not in the paper: an agent whose homebase already carries a mark of the new phase becomes passive | `St.start` | DEFINED (our repair, see `TeamCapture.lean`) |
| the executions of the protocol are those of the abstract system | `ref_run`, `afair`, `moves_eq`, `all_done` | PROVED |
| if every event that changes something lowers a well-founded rank, the execution comes to rest | `freeze` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree (Item Prog Sym GItem Key opp proj nodeCount homeCount ltTok complete passive Hist)

/-! ## What the agents remember and write -/

/-- The symbols of the phases, with their phase. -/
inductive CSym where
  /-- the Token `(phase, node-count, agent-count)` -/
  | tok (r N H : ℕ)
  /-- the symbol `DEFEATED[r]` -/
  | df (r : ℕ)
  /-- the symbol `ADD-ME[r]` -/
  | add (r : ℕ)
  deriving DecidableEq, Countable

/-- A whiteboard. -/
structure Bd where
  /-- the explored mark: the largest phase that marked the node, `0` if none -/
  mark : ℕ
  /-- the node is a homebase (marked before the start, p.37) -/
  isHome : Bool
  /-- the symbols of the phases -/
  sy : Finset CSym
  /-- the symbols of COMPLETE-MAP -/
  fin : Finset Sym
  deriving Countable

/-- The board with one more symbol. -/
def Bd.put (b : Bd) (s : CSym) : Bd := { b with sy := insert s b.sy }

/-- The state of an agent.  `L` is the list of its territory, `w` says that its Win-Count is
positive. -/
inductive St where
  /-- at the homebase, about to begin the phase `r` -/
  | start (r : ℕ)
  /-- EXPLORE, at a node of the territory whose ports below `c` are done -/
  | look (r : ℕ) (st : List (ℕ × ℕ)) (c : ℕ) (acc : List Item)
  /-- EXPLORE, at the far end of the port `c` -/
  | try (r : ℕ) (st : List (ℕ × ℕ)) (c : ℕ) (acc : List Item)
  /-- writing the Token along `l` -/
  | tokw (r : ℕ) (L l : List Item)
  /-- STEP 3, with `pre` done and `l` to do -/
  | cmp (r : ℕ) (L pre l : List Item) (w : Bool)
  /-- STEP 3, at the far end of the edge `(p, q)` -/
  | far (r : ℕ) (L pre : List Item) (p q : ℕ) (l : List Item) (w : Bool)
  /-- STEP 3, back from the far end of the edge `(p, q)` -/
  | ret (r : ℕ) (L pre : List Item) (p q : ℕ) (l : List Item) (w : Bool)
  /-- writing DEFEATED along `t`, then home along `l` -/
  | dfw (r : ℕ) (t l : List Item)
  /-- on the way to the homebase along `l` -/
  | home (l : List Item)
  /-- the leader in COMPLETE-MAP, or a passive agent at its homebase -/
  | post (P : Prog)

/-- The move of one entry of a walk. -/
def mvI : Item → Action
  | .tree p _ => .go p
  | _ => .wait

/-- The first entries for a new node: the node, and the homebase if it is one. -/
def acc0 (b : Bd) : List Item := .node :: if b.isHome = true then [.home] else []

/-- The Token of a list. -/
def cntI (L : List Item) : ℕ × ℕ := (nodeCount L, homeCount L)

/-- There is a Token of phase `r`. -/
def HasTok (r : ℕ) (B : Finset CSym) : Prop := ∃ x : ℕ × ℕ, CSym.tok r x.1 x.2 ∈ B

open Classical in
/-- The Token of phase `r` on a board. -/
noncomputable def getT (r : ℕ) (B : Finset CSym) : ℕ × ℕ :=
  if h : HasTok r B then h.choose else (0, 0)

theorem getT_mem {r : ℕ} {B : Finset CSym} (h : HasTok r B) :
    CSym.tok r (getT r B).1 (getT r B).2 ∈ B := by
  unfold getT; rw [dite_eq_left h]; exact h.choose_spec

open Classical in
/-- One atomic action of an agent that knows `n`, from the state, the degree, the board and the
entry port. -/
noncomputable def cact (n : ℕ) (s : St) (d : ℕ) (b : Bd) (e : Option ℕ) : St × Bd × Action :=
  match s with
  | .start r =>
    if r ≤ b.mark then (.post (passive []), b, .wait)
    else (.look r [] 0 (acc0 b), { b with mark := r }, .wait)
  | .look r st c acc =>
    if c < d then
      if st.head?.map Prod.fst = some c then (.look r st (c + 1) acc, b, .wait)
      else (.try r st c acc, b, .go c)
    else match st with
      | [] => (if nodeCount acc = n then .post (complete acc) else .tokw r acc acc, b, .wait)
      | (q, p) :: st' => (.look r st' (p + 1) (acc ++ [.tree q p]), b, .go q)
  | .try r st c acc =>
    if r ≤ b.mark then (.look r st (c + 1) (acc ++ [.out c (e.getD 0)]), b, .go (e.getD 0))
    else (.look r ((e.getD 0, c) :: st) 0 (acc ++ .tree c (e.getD 0) :: acc0 b),
      { b with mark := r }, .wait)
  | .tokw r L [] => (.cmp r L [] L false, b.put (.tok r (nodeCount L) (homeCount L)), .wait)
  | .tokw r L (x :: l) => (.tokw r L l, b.put (.tok r (nodeCount L) (homeCount L)), mvI x)
  | .cmp r _ _ [] w => (if w = true then .start (r + 1) else .post (passive []), b, .wait)
  | .cmp r L pre (.out p q :: l) w => (.far r L pre p q l w, b, .go p)
  | .cmp r L pre (x :: l) w => (.cmp r L (pre ++ [x]) l w, b, mvI x)
  | .far r L pre p q l w =>
    if HasTok r b.sy then
      if ltTok (cntI L) (getT r b.sy) then (.dfw r (l ++ pre) l, b.put (.add r), .go q)
      else if ltTok (getT r b.sy) (cntI L) ∧ CSym.df r ∉ b.sy then
        (.far r L pre p q l w, b, .wait)
      else (.ret r L pre p q l w, b, .go q)
    else if r < b.mark then (.dfw r (l ++ pre) l, b, .go q)
    else (.far r L pre p q l w, b, .wait)
  | .ret r L pre p q l w =>
    (.cmp r L (pre ++ [.out p q]) l (w || decide (CSym.add r ∈ b.sy)), b, .wait)
  | .dfw r [] l => (.home l, b.put (.df r), .wait)
  | .dfw r (x :: t) l => (.dfw r t l, b.put (.df r), mvI x)
  | .home [] => (.post (passive []), b, .wait)
  | .home (x :: l) => (.home l, b, mvI x)
  | .post (.stop m) => (.post (.stop m), b, .stop m)
  | .post (.go p P) => (.post P, b, .go p)
  | .post (.put s P) => (.post P, { b with fin := insert s b.fin }, .wait)
  | .post (.read g f) =>
    if g b.fin then (.post (f b.fin), b, .wait) else (.post (.read g f), b, .wait)

/-- The initial state: phase 1 of EXPLORE, at the homebase, which is marked. -/
def st0 : St := .look 1 [] 0 [.node, .home]

theorem cact_stop {n : ℕ} {s : St} {d : ℕ} {b : Bd} {e : Option ℕ} {m : LabelledMap}
    (h : (cact n s d b e).2.2 = .stop m) : (cact n s d b e).1 = .post (.stop m) := by
  have hm : ∀ x, mvI x ≠ .stop m := by intro x; cases x <;> simp [mvI]
  unfold cact at h
  split at h <;> (try split_ifs at h) <;> (try split at h) <;>
    first
      | (exact absurd h (hm _))
      | (cases h; done)
      | (simp only [Action.stop.injEq] at h; subst h; rfl)

/-! ## The coding in natural numbers -/

/-- A code for boards; the model's initial boards `0` and `1` are a free node and a homebase. -/
noncomputable def encB (b : Bd) : ℕ := by
  classical
  exact if b = ⟨0, false, ∅, ∅⟩ then 0 else if b = ⟨1, true, ∅, ∅⟩ then 1 else
    (@Encodable.encode Bd (Encodable.ofCountable Bd) b) + 2

/-- Read a board. -/
noncomputable def decB : ℕ → Bd
  | 0 => ⟨0, false, ∅, ∅⟩
  | 1 => ⟨1, true, ∅, ∅⟩
  | x + 2 => (@Encodable.decode Bd (Encodable.ofCountable Bd) x).getD ⟨0, false, ∅, ∅⟩

theorem decB_encB (b : Bd) : decB (encB b) = b := by
  unfold encB
  split_ifs with h h'
  · exact h.symm
  · exact h'.symm
  · simp [decB, @Encodable.encodek Bd (Encodable.ofCountable Bd)]

/-- The state after the observations `h`. -/
noncomputable def replay (n : ℕ) (h : Hist) : St :=
  h.foldl (fun s x => (cact n s x.1 (decB x.2.1) x.2.2).1) st0

/-- **The protocol** that runs the program: its state is the code of what the agent has seen. -/
noncomputable def proto (n : ℕ) : Protocol where
  init := Encodable.encode ([] : Hist)
  act s v :=
    let h : Hist := (Encodable.decode s).getD []
    let r := cact n (replay n h) v.deg (decB v.board) v.entry
    (Encodable.encode (h ++ [(v.deg, v.board, v.entry)]), encB r.2.1, r.2.2)

/-! ## The abstract system: an action and the move it starts are one event -/

/-- An abstract configuration; `gh`, `br`, `ph` are for the proofs only. -/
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
  /-- the territory of an agent in a phase -/
  gh : Fin k → ℕ → List (GItem n k)
  /-- the port through which an agent was defeated in a phase -/
  br : Fin k → ℕ → Option (Fin n × ℕ)
  /-- the last phase an agent has begun -/
  ph : Fin k → ℕ

variable {n k : ℕ}

open Classical in
/-- The entry for the homebase at `v`, if there is one. -/
noncomputable def homL (home : Fin k → Fin n) (v : Fin n) : List (GItem n k) :=
  if h : ∃ j, home j = v then [(false, .hom h.choose)] else []

/-- What an action adds to a territory, and in which phase. -/
noncomputable def gx (G : MapGraph n) (home : Fin k → Fin n) (s : St) (v : Fin n) (e : Option ℕ)
    (b : Bd) : ℕ × List (GItem n k) :=
  match s with
  | .start r => (r, if r ≤ b.mark then [] else (false, .node v) :: homL home v)
  | .look r ((q, _) :: _) c _ => (r, if c < G.deg v then [] else [(true, .dart (v, q))])
  | .try r _ _ _ => (r, if r ≤ b.mark then [(false, .dart (opp G (v, e.getD 0)))]
      else (true, .dart (opp G (v, e.getD 0))) :: (false, .node v) :: homL home v)
  | _ => (0, [])

/-- The last phase after an action. -/
def gp (s : St) (b : Bd) (p : ℕ) : ℕ :=
  match s with
  | .start r => if r ≤ b.mark then p else r
  | _ => p

open Classical in
/-- The bridges after an action. -/
noncomputable def gb (G : MapGraph n) (s : St) (v : Fin n) (b : Bd)
    (o : ℕ → Option (Fin n × ℕ)) : ℕ → Option (Fin n × ℕ) :=
  match s with
  | .far r L _ _ q _ _ => if HasTok r b.sy ∧ ltTok (cntI L) (getT r b.sy) then
      Function.update o r (some (opp G (v, q))) else o
  | _ => o

/-- One abstract event of the agent `i`. -/
noncomputable def astep (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (i : Fin k) :
    ACfg n k :=
  let b := a.bd (a.loc i)
  let r := cact n (a.st i) (G.deg (a.loc i)) b (a.ent i)
  let x := MergeTree.dest G (a.loc i) (a.ent i) r.2.2
  let y := gx G home (a.st i) (a.loc i) (a.ent i) b
  { loc := Function.update a.loc i x.1
    ent := Function.update a.ent i x.2.1
    st := Function.update a.st i r.1
    bd := Function.update a.bd (a.loc i) r.2.1
    mv := Function.update a.mv i (a.mv i + x.2.2)
    gh := Function.update a.gh i (Function.update (a.gh i) y.1 (a.gh i y.1 ++ y.2))
    br := Function.update a.br i (gb G (a.st i) (a.loc i) b (a.br i))
    ph := Function.update a.ph i (gp (a.st i) b (a.ph i)) }

open Classical in
/-- The initial abstract configuration. -/
noncomputable def ainit (home : Fin k → Fin n) : ACfg n k where
  loc := home
  ent := fun _ => none
  st := fun _ => st0
  bd := fun v => if ∃ i, home i = v then ⟨1, true, ∅, ∅⟩ else ⟨0, false, ∅, ∅⟩
  mv := fun _ => 0
  gh := fun i r => if r = 1 then (false, .node (home i)) :: homL home (home i) else []
  br := fun _ _ => none
  ph := fun _ => 1

/-- The abstract configuration describes the configuration. -/
structure Ref (G : MapGraph n) (c : Config n k) (a : ACfg n k) : Prop where
  board : ∀ v, c.board v = encB (a.bd v)
  state : ∀ i, replay n ((Encodable.decode (c.state i)).getD []) = a.st i
  place : ∀ i, match c.status i with
    | .here => c.pos i = a.loc i ∧ c.entry i = a.ent i
    | .transit p => ∃ q, G.port (c.pos i) p = some (a.loc i, q) ∧ a.ent i = some q
    | .done m => a.st i = .post (.stop m)

theorem astep_stop (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) (i : Fin k)
    {m : LabelledMap} (h : a.st i = .post (.stop m)) : astep G home a i = a := by
  cases a
  simp only [astep] at *
  simp [h, cact, MergeTree.dest, gx, gb, gp]

theorem ref_init (G : MapGraph n) (home : Fin k → Fin n) :
    Ref G (init (proto n) home) (ainit home) := by
  classical
  refine ⟨fun v => ?_, fun i => ?_, fun i => ⟨rfl, rfl⟩⟩
  · by_cases h : ∃ i, home i = v
    · simp [init, initBoard, ainit, h, encB]
    · simp [init, initBoard, ainit, h, encB]
  · simp [init, proto, ainit, replay]

/-- The abstract event that belongs to an event of the schedule. -/
noncomputable def anext (G : MapGraph n) (home : Fin k → Fin n) (c : Config n k)
    (a : ACfg n k) (i : Fin k) : ACfg n k :=
  if (c.status i).isTransit = true then a else astep G home a i

theorem ref_step (G : MapGraph n) (home : Fin k → Fin n) (c : Config n k) (a : ACfg n k)
    (h : Ref G c a) (i : Fin k) :
    Ref G (step G (proto n) c i) (anext G home c a i) := by
  have hp := h.place i
  unfold step anext
  cases hs : c.status i with
  | done m =>
    simp only [hs] at hp
    simpa [Status.isTransit, astep_stop G home a i hp] using h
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
    generalize hr : cact n (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i) = r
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
        | wait => simp [afterAct, MergeTree.dest, h1, h2]
        | stop m =>
          simp only [afterAct]
          rw [← hr] at hx ⊢
          exact cact_stop hx
        | go p =>
          simp only [afterAct, MergeTree.dest]
          by_cases hd : p < G.deg (a.loc j)
          · obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 ((G.exists_port _ _).2 hd)
            simp only [hd, ite_true, hx']
            exact ⟨x.2, by simp [h1, hx'], rfl⟩
          · have : G.port (a.loc j) p = none := by
              rw [← Option.not_isSome_iff_eq_none, G.exists_port]; exact hd
            simp [hd, this, h1, h2]
      · simpa [hj] using h.place j

/-- The abstract execution. -/
noncomputable def arun (G : MapGraph n) (home : Fin k → Fin n) (σ : ℕ → Fin k) : ℕ → ACfg n k
  | 0 => ainit home
  | t + 1 => anext G home (run G home (proto n) σ t) (arun G home σ t) (σ t)

theorem ref_run (G : MapGraph n) (home : Fin k → Fin n)
    (σ : ℕ → Fin k) : ∀ t, Ref G (run G home (proto n) σ t) (arun G home σ t)
  | 0 => ref_init G home
  | t + 1 => ref_step G home _ _ (ref_run G home σ t) (σ t)

/-- **Fairness of the abstract execution**: every agent has an abstract event infinitely often. -/
theorem afair (G : MapGraph n) (home : Fin k → Fin n) (P : Protocol)
    {σ : ℕ → Fin k} (hσ : Fair σ) (i : Fin k) (t : ℕ) :
    ∃ t', t ≤ t' ∧ σ t' = i ∧ ((run G home P σ t').status i).isTransit = false := by
  obtain ⟨t1, h1, h2, -⟩ := MergeTree.next_event hσ i t
  by_cases hc : ((run G home P σ t1).status i).isTransit = true
  · obtain ⟨t2, h3, h4, h5⟩ := MergeTree.next_event hσ i (t1 + 1)
    refine ⟨t2, by omega, h4, ?_⟩
    rw [MergeTree.status_const G home _ σ i (t1 + 1) t2 h3 h5]
    have := MergeTree.status_step_transit G P _ hc
    simpa [run, h2] using this
  · exact ⟨t1, h1, h2, by simpa using hc⟩

theorem step_move (G : MapGraph n) (c : Config n k) (a : ACfg n k)
    (h : Ref G c a) (i : Fin k) (hs : c.status i = .here) :
    (if ((step G (proto n) c i).status i).isTransit = true then 1 else 0) =
      (MergeTree.dest G (a.loc i) (a.ent i)
        (cact n (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)).2.2).2.2 := by
  have hp := h.place i
  simp only [hs] at hp
  have hst := h.state i
  have hb := h.board (a.loc i)
  simp only [step, hs, actStep, proto, viewOf, hp.1, hp.2, hst, hb, decB_encB,
    Function.update_self]
  generalize cact n _ _ _ _ = r
  cases r.2.2 with
  | wait => simp [afterAct, MergeTree.dest, Status.isTransit]
  | stop m => simp [afterAct, MergeTree.dest, Status.isTransit]
  | go p =>
    simp only [afterAct, MergeTree.dest]
    by_cases hd : p < G.deg (a.loc i)
    · obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.1 ((G.exists_port _ _).2 hd)
      simp [hd, hx', Status.isTransit]
    · have : G.port (a.loc i) p = none := by
        rw [← Option.not_isSome_iff_eq_none, G.exists_port]; exact hd
      simp [hd, this, Status.isTransit]

/-- The moves of the execution are the moves of the abstract execution. -/
theorem moves_eq (G : MapGraph n) (home : Fin k → Fin n) (σ : ℕ → Fin k) (T : ℕ) :
    movesBefore G home (proto n) σ T = ∑ i, (arun G home σ T).mv i := by
  induction T with
  | zero => simp [movesBefore, arun, ainit]
  | succ T ih =>
    have hR := ref_run G home σ T
    have e1 : movesBefore G home (proto n) σ (T + 1) =
        movesBefore G home (proto n) σ T +
          if ((run G home (proto n) σ T).status (σ T)).isHere = true ∧
            ((run G home (proto n) σ (T + 1)).status (σ T)).isTransit = true then 1 else 0 := by
      unfold movesBefore
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    rw [e1, ih]
    simp only [arun, anext]
    cases hs : (run G home (proto n) σ T).status (σ T) with
    | transit p => simp [Status.isTransit, Status.isHere]
    | done m =>
      have := hR.place (σ T)
      simp only [hs] at this
      simp [Status.isTransit, Status.isHere, astep_stop G home _ _ this]
    | here =>
      have h2 := step_move G _ _ hR (σ T) hs
      simp only [Status.isHere, true_and]
      rw [show run G home (proto n) σ (T + 1) =
        step G (proto n) (run G home (proto n) σ T) (σ T) from rfl, h2]
      simp only [Status.isTransit, Bool.false_eq_true, ite_false, astep]
      rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (σ T)), Finset.sdiff_singleton_eq_erase]
      omega

/-- Once every program has stopped, every agent terminates with the map of its program. -/
theorem all_done (G : MapGraph n) (home : Fin k → Fin n)
    {σ : ℕ → Fin k} (hσ : Fair σ) (T0 : ℕ) (m : Fin k → LabelledMap)
    (h : ∀ i, ∀ t, T0 ≤ t → (arun G home σ t).st i = .post (.stop (m i))) :
    ∃ T, T0 ≤ T ∧ ∀ i, (run G home (proto n) σ T).status i = .done (m i) := by
  have stay : ∀ i t, (run G home (proto n) σ t).status i = .done (m i) → ∀ t', t ≤ t' →
      (run G home (proto n) σ t').status i = .done (m i) := by
    intro i t ht t' h'
    induction t', h' using Nat.le_induction with
    | base => exact ht
    | succ s hs ih =>
      by_cases hi : i = σ s
      · subst hi; simp [run, step, ih]
      · rw [run, MergeTree.status_step_ne G _ _ hi, ih]
  have one : ∀ i, ∃ T, (run G home (proto n) σ T).status i = .done (m i) := by
    intro i
    obtain ⟨t, h1, h2, h3⟩ := afair G home (proto n) hσ i T0
    have hL := h i t h1
    have hR := ref_run G home σ t
    have hp := hR.place i
    cases hs : (run G home (proto n) σ t).status i with
    | transit p => simp [hs, Status.isTransit] at h3
    | done m' =>
      simp only [hs] at hp
      rw [hL] at hp
      cases hp
      exact ⟨t, hs⟩
    | here =>
      refine ⟨t + 1, ?_⟩
      have hst := (hR.state i).trans hL
      have key : ∀ c : Config n k, c.status i = .here →
          replay n ((Encodable.decode (c.state i)).getD []) = .post (.stop (m i)) →
          (step G (proto n) c i).status i = .done (m i) := by
        intro c h4 h5
        simp only [step, h4, actStep, proto, h5, cact, afterAct, Function.update_self]
      rw [run, h2]
      exact key _ hs hst
  choose T hT using one
  exact ⟨max T0 (Finset.univ.sup T), le_max_left _ _, fun i =>
    stay i _ (hT i) _ ((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _))⟩

/-! ## Coming to rest -/

/-- An event of another agent leaves the state of an agent alone. -/
theorem astep_ne (G : MapGraph n) (home : Fin k → Fin n) (a : ACfg n k) {i j : Fin k}
    (h : j ≠ i) : (astep G home a i).st j = a.st j ∧ (astep G home a i).loc j = a.loc j ∧
      (astep G home a i).ent j = a.ent j ∧ (astep G home a i).mv j = a.mv j ∧
      (astep G home a i).gh j = a.gh j ∧ (astep G home a i).br j = a.br j ∧
      (astep G home a i).ph j = a.ph j := by
  simp [astep, h]

/-- **The execution comes to rest**: if every event changes nothing or lowers the rank of the
agent in a well-founded order, then from some time on nothing changes. -/
theorem freeze (G : MapGraph n) (home : Fin k → Fin n) {σ : ℕ → Fin k} (hσ : Fair σ)
    {W : Type*} {R : W → W → Prop} (hR : WellFounded R) (μ : St → W)
    (h : ∀ t i, astep G home (arun G home σ t) i = arun G home σ t ∨
      R (μ ((astep G home (arun G home σ t) i).st i)) (μ ((arun G home σ t).st i))) :
    ∃ T, (∀ t, T ≤ t → arun G home σ t = arun G home σ T) ∧
      ∀ i, astep G home (arun G home σ T) i = arun G home σ T := by
  have hmin : ∀ i, ∃ T, ∀ t, ¬ R (μ ((arun G home σ t).st i)) (μ ((arun G home σ T).st i)) := by
    intro i
    obtain ⟨_, ⟨T, rfl⟩, hT⟩ := hR.has_min (Set.range fun t => μ ((arun G home σ t).st i))
      ⟨_, ⟨0, rfl⟩⟩
    exact ⟨T, fun t => hT _ ⟨t, rfl⟩⟩
  choose T hT using hmin
  -- the event at `t`, if it is not an arrival
  have next : ∀ t, arun G home σ (t + 1) = arun G home σ t ∨
      arun G home σ (t + 1) = astep G home (arun G home σ t) (σ t) := by
    intro t; rw [arun, anext]; split_ifs <;> simp
  have keep : ∀ i t, T i ≤ t → μ ((arun G home σ t).st i) = μ ((arun G home σ (T i)).st i) := by
    intro i t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t _ ih =>
      rcases next t with h1 | h1
      · rw [h1, ih]
      · by_cases hi : i = σ t
        · rcases h t (σ t) with h2 | h2
          · rw [h1, h2, ih]
          · rw [← h1, ← hi, ih] at h2; exact (hT i _ h2).elim
        · rw [h1, (astep_ne G home _ hi).1, ih]
  have still : ∀ t, Finset.univ.sup T ≤ t → arun G home σ (t + 1) = arun G home σ t := by
    intro t ht
    rcases next t with h1 | h1
    · exact h1
    · rcases h t (σ t) with h2 | h2
      · rw [h1, h2]
      · rw [← h1, keep _ t ((Finset.le_sup (Finset.mem_univ _)).trans ht)] at h2
        exact (hT _ _ h2).elim
  have all : ∀ t, Finset.univ.sup T ≤ t → arun G home σ t = arun G home σ (Finset.univ.sup T) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih => rw [still t ht, ih]
  refine ⟨_, all, fun i => ?_⟩
  obtain ⟨t, h1, h2, h3⟩ := afair G home (proto n) hσ i (Finset.univ.sup T)
  have h4 := still t h1
  rw [arun, anext, h2, h3] at h4
  simp only [Bool.false_eq_true, ite_false] at h4
  rw [all t h1] at h4
  exact h4

end MobilityMatters.Survey.MapConstruction.Capture
