module

public import MobilityMatters.Papers.BlackHoleModel

@[expose] public section

/-!
# Ignorance-R: the repaired protocol of `proof/bhs-ignorance-repair.md`, §3

Asynchronous agents with whiteboards that know only `n` explore an arbitrary simple
2-connected graph by cautious walk.  The home base keeps a **directory**: one entry per
registered node, with a path from the home base to it (`fwd`), the way back (`bwd`) and the
number of requests for that node not yet taken (`req`, two at the start).  An agent waiting at
the home base takes a request for a named node, walks there, explores its unexplored ports one
at a time by cautious walk, registers every new node it finds at the home base and walks back,
and walks home when its node has no unexplored port left.  An agent that waits at the home base
and reads `n − 1` entries stops, reporting the walk through all the registered nodes.

This file: the states, the whiteboards, the protocol (`ignoranceR`, the table of §3.2), and the
path lemmas used by the proofs (`SafeP`, `follow` and `trace` of an append, the covering walk
of a directory).

## Encoding choices (all equivalent to §3.2 on the reachable configurations)

* "the whiteboard is blank" is read as `visited = false` (an unvisited whiteboard is the initial
  one: `IgnoranceRInvariants`);
* the ports `p`, `q` of a state are `Option (Fin D)` (`Fin 0` is empty); the new entry is
  `(fwd ++ p.toList, q.toList ++ bwd, 2)`;
* the first entry with a request is found by `takeReq`.
-/

namespace MobilityMatters.Papers.IgnoranceR

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

/-! ## States and whiteboards -/

/-- The state of a port of a visited node. -/
inductive PState
  | unexplored
  | dangerous
  | explored
  deriving DecidableEq

/-- An entry of the directory: a path from the home base to the node (`fwd`), the way back
(`bwd`), and the number of requests for the node not yet taken. -/
structure Entry (D : ℕ) where
  fwd : List (Fin D)
  bwd : List (Fin D)
  req : ℕ

/-- A whiteboard: the node has been visited; the state of each port; the directory (used at the
home base only). -/
structure RBoard (D : ℕ) where
  visited : Bool
  port : Fin D → PState
  dir : List (Entry D)

/-- The initial whiteboard. -/
def blank (D : ℕ) : RBoard D := ⟨false, fun _ => .unexplored, []⟩

/-- The whiteboard of the home base after the first action. -/
def homeInit (D : ℕ) : RBoard D := ⟨true, fun _ => .unexplored, [⟨[], [], 2⟩]⟩

/-- The whiteboard of a node found by an agent that entered it through the port `q`. -/
def newBoard {D : ℕ} (q : Fin D) : RBoard D :=
  ⟨true, Function.update (fun _ => .unexplored) q .explored, []⟩

/-- The modes of an agent. -/
inductive RMode
  | W
  | GO
  | X
  | OUT
  | BACK
  | BACKNEW
  | REG
  | RET
  | HOME
  deriving DecidableEq

/-- The state of an agent: its mode; the directory entry of its node (`fwd`, `bwd`); the ports
it still has to walk (`todo`); its pending port `p` and the port `q` of the far end. -/
structure RState (D : ℕ) where
  mode : RMode
  fwd : List (Fin D)
  bwd : List (Fin D)
  todo : List (Fin D)
  p : Option (Fin D)
  q : Option (Fin D)

/-- The initial state of every agent. -/
def initState (D : ℕ) : RState D := ⟨.W, [], [], [], none, none⟩

/-! ## The functions read by the table -/

/-- Take the first request of the directory: the entry (as it was) and the new directory. -/
def takeReq {D : ℕ} : List (Entry D) → Option (Entry D × List (Entry D))
  | [] => none
  | e :: es =>
    if 0 < e.req then some (e, { e with req := e.req - 1 } :: es)
    else (takeReq es).map (fun r => (r.1, e :: r.2))

/-- The walk through the registered nodes: every `fwd ++ bwd`, in the order of the directory. -/
def walkOf {D : ℕ} (d : List (Entry D)) : List (Fin D) := d.flatMap (fun e => e.fwd ++ e.bwd)

/-- An unexplored port of the node (the least one). -/
def firstUnexp {D : ℕ} (deg : ℕ) (port : Fin D → PState) : Option (Fin D) :=
  (List.finRange D).find? (fun p => decide (p.val < deg) && decide (port p = .unexplored))

/-- Set a port of a whiteboard. -/
def setPort {D : ℕ} (B : RBoard D) (p : Fin D) (st : PState) : RBoard D :=
  { B with port := Function.update B.port p st }

/-- Mark the pending port explored (nothing if there is none). -/
def markExplored {D : ℕ} (B : RBoard D) : Option (Fin D) → RBoard D
  | none => B
  | some p => setPort B p .explored

/-- The new directory entry written by a registrar. -/
def newEntry {D : ℕ} (s : RState D) : Entry D := ⟨s.fwd ++ s.p.toList, s.q.toList ++ s.bwd, 2⟩

/-! ## The protocol: the table of §3.2 -/

/-- One atomic action of Ignorance-R, for agents that know `n`. -/
def actR {D : ℕ} (n : ℕ) (s : RState D) (v : View (RBoard D) D) :
    RState D × RBoard D × Action D :=
  match s.mode with
  | .W =>
    let B := if v.board.visited then v.board else homeInit D
    if B.dir.length = n - 1 then (s, B, .stop (walkOf B.dir))
    else
      match takeReq B.dir with
      | some (e, d') =>
        ({ s with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }, { B with dir := d' },
          .wait)
      | none => (s, B, .wait)
  | .GO =>
    match s.todo with
    | t :: ts => ({ s with todo := ts }, v.board, .go t)
    | [] => ({ s with mode := .X }, v.board, .wait)
  | .RET =>
    match s.todo with
    | t :: ts => ({ s with todo := ts }, v.board, .go t)
    | [] => ({ s with mode := .X }, v.board, .wait)
  | .X =>
    match firstUnexp v.deg v.board.port with
    | some p => ({ s with mode := .OUT, p := some p }, setPort v.board p .dangerous, .go p)
    | none => ({ s with mode := .HOME, todo := s.bwd }, v.board, .wait)
  | .OUT =>
    match v.entry with
    | none => (s, v.board, .wait)
    | some q =>
      if v.board.visited then ({ s with mode := .BACK }, setPort v.board q .explored, .go q)
      else ({ s with mode := .BACKNEW, q := some q }, newBoard q, .go q)
  | .BACK => ({ s with mode := .X }, markExplored v.board s.p, .wait)
  | .BACKNEW => ({ s with mode := .REG, todo := s.bwd }, markExplored v.board s.p, .wait)
  | .REG =>
    match s.todo with
    | t :: ts => ({ s with todo := ts }, v.board, .go t)
    | [] =>
      ({ s with mode := .RET, todo := s.fwd }, { v.board with dir := v.board.dir ++ [newEntry s] },
        .wait)
  | .HOME =>
    match s.todo with
    | t :: ts => ({ s with todo := ts }, v.board, .go t)
    | [] => ({ s with mode := .W }, v.board, .wait)

/-- **Ignorance-R** for agents that know `n`, with ports `Fin D`. -/
def ignoranceR (n D : ℕ) : Protocol (RState D) (RBoard D) D where
  init _ := initState D
  board0 := blank D
  act := actR n

/-! ## Lemmas on the functions of the table -/

section TableLemmas

variable {D : ℕ}

lemma takeReq_some {d : List (Entry D)} {e : Entry D} {d' : List (Entry D)}
    (h : takeReq d = some (e, d')) :
    ∃ j, ∃ hj : j < d.length, d[j] = e ∧ 0 < e.req ∧
      d' = d.set j { e with req := e.req - 1 } := by
  induction d generalizing e d' with
  | nil => simp [takeReq] at h
  | cons a es ih =>
    unfold takeReq at h
    split_ifs at h with ha
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨0, by simp, rfl, ha, by simp⟩
    · cases hr : takeReq es with
      | none => rw [hr] at h; simp at h
      | some r =>
        rw [hr] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨j, hj, hje, hreq, hd⟩ := ih (e := r.1) (d' := r.2) (by rw [hr])
        exact ⟨j + 1, by simp; omega, by simpa using hje, hreq, by simp [hd]⟩

lemma takeReq_none {d : List (Entry D)} (h : takeReq d = none) : ∀ e ∈ d, e.req = 0 := by
  induction d with
  | nil => simp
  | cons a es ih =>
    unfold takeReq at h
    split_ifs at h with ha
    cases hr : takeReq es with
    | none =>
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · omega
      · exact ih hr e he
    | some r => rw [hr] at h; simp at h

lemma firstUnexp_some {deg : ℕ} {port : Fin D → PState} {p : Fin D}
    (h : firstUnexp deg port = some p) : p.val < deg ∧ port p = .unexplored := by
  have := List.find?_some h
  simpa using this

lemma firstUnexp_none {deg : ℕ} {port : Fin D → PState} (h : firstUnexp deg port = none) :
    ∀ p : Fin D, p.val < deg → port p ≠ .unexplored := by
  intro p hp hu
  rw [firstUnexp, List.find?_eq_none] at h
  have := h p (List.mem_finRange p)
  simp [hp, hu] at this

end TableLemmas

/-! ## Paths that avoid the black hole -/

section Paths

variable {V : Type*} {D : ℕ} (N : Net V D) (b : V)

/-- The ports `ps` lead from `x` to `y`, and no node of the walk (the two ends included) is the
black hole `b`. -/
def SafeP : V → List (Fin D) → V → Prop
  | x, [], y => x = y ∧ x ≠ b
  | x, p :: ps, y => x ≠ b ∧ p.val < N.degree x ∧ SafeP (N.nbr x p) ps y

variable {N b}

lemma safeP_nil {x y : V} : SafeP N b x [] y ↔ x = y ∧ x ≠ b := Iff.rfl

lemma safeP_cons {x y : V} {p : Fin D} {ps : List (Fin D)} :
    SafeP N b x (p :: ps) y ↔ x ≠ b ∧ p.val < N.degree x ∧ SafeP N b (N.nbr x p) ps y := Iff.rfl

lemma safeP_src {x y : V} {ps : List (Fin D)} (h : SafeP N b x ps y) : x ≠ b := by
  cases ps with
  | nil => exact h.2
  | cons p ps => exact h.1

lemma safeP_tgt {x y : V} {ps : List (Fin D)} (h : SafeP N b x ps y) : y ≠ b := by
  induction ps generalizing x with
  | nil => exact h.1 ▸ h.2
  | cons p ps ih => exact ih h.2.2

lemma safeP_follow {x y : V} {ps : List (Fin D)} (h : SafeP N b x ps y) :
    follow N x ps = some y := by
  induction ps generalizing x with
  | nil => simp [follow, h.1]
  | cons p ps ih => simp [follow, h.2.1, ih h.2.2]

lemma safeP_append {x z : V} {ps qs : List (Fin D)} :
    SafeP N b x (ps ++ qs) z ↔ ∃ y, SafeP N b x ps y ∧ SafeP N b y qs z := by
  induction ps generalizing x with
  | nil =>
    simp only [List.nil_append, safeP_nil]
    constructor
    · intro h; exact ⟨x, ⟨rfl, safeP_src h⟩, h⟩
    · rintro ⟨y, ⟨rfl, -⟩, h⟩; exact h
  | cons p ps ih =>
    simp only [List.cons_append, safeP_cons, ih]
    constructor
    · rintro ⟨h1, h2, y, h3, h4⟩; exact ⟨y, ⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨y, ⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, y, h3, h4⟩

lemma safeP_unique {x y y' : V} {ps : List (Fin D)} (h : SafeP N b x ps y)
    (h' : follow N x ps = some y') : y = y' := by
  rw [safeP_follow h] at h'; exact Option.some.inj h'

lemma follow_append (x : V) (ps qs : List (Fin D)) :
    follow N x (ps ++ qs) = (follow N x ps).bind (fun y => follow N y qs) := by
  induction ps generalizing x with
  | nil => simp [follow]
  | cons p ps ih =>
    simp only [List.cons_append, follow]
    split_ifs <;> simp [ih]

lemma follow_append_of {x y : V} {ps : List (Fin D)} (h : follow N x ps = some y)
    (qs : List (Fin D)) : follow N x (ps ++ qs) = follow N y qs := by
  rw [follow_append, h]; rfl

lemma follow_single (x : V) (p : Fin D) (hp : p.val < N.degree x) :
    follow N x [p] = some (N.nbr x p) := by
  simp [follow, hp]

lemma trace_head {x : V} {ps : List (Fin D)} {w : List V} (h : trace N x ps = some w) :
    x ∈ w := by
  cases ps with
  | nil => simp [trace] at h; simp [← h]
  | cons p ps =>
    simp only [trace] at h
    split_ifs at h
    · obtain ⟨w', -, rfl⟩ := Option.map_eq_some_iff.mp h
      simp

/-- The trace of a safe path followed by another walk. -/
lemma trace_append_safe {x y : V} {ps : List (Fin D)} (hs : SafeP N b x ps y) {qs : List (Fin D)}
    {w' : List V} (ht : trace N y qs = some w') (hb : b ∉ w') :
    ∃ w, trace N x (ps ++ qs) = some w ∧ b ∉ w ∧ x ∈ w ∧ ∀ z ∈ w', z ∈ w := by
  induction ps generalizing x with
  | nil =>
    obtain ⟨rfl, -⟩ := hs
    exact ⟨w', by simpa using ht, hb, trace_head ht, fun z hz => hz⟩
  | cons p ps ih =>
    obtain ⟨hxb, hp, hs'⟩ := hs
    obtain ⟨w, hw, hbw, -, hsub⟩ := ih hs'
    refine ⟨x :: w, ?_, ?_, by simp, fun z hz => List.mem_cons_of_mem _ (hsub z hz)⟩
    · simp [trace, hp, hw]
    · simp only [List.mem_cons, not_or]; exact ⟨Ne.symm hxb, hbw⟩

/-- **The walk of a directory**: if every entry is a safe closed walk from `h` through its node,
the concatenation is a walk from `h` that avoids `b` and passes through every node of the
entries. -/
lemma trace_walkOf {h : V} (hh : h ≠ b) (d : List (Entry D))
    (hd : ∀ e ∈ d, ∃ u, SafeP N b h e.fwd u ∧ SafeP N b u e.bwd h) :
    ∃ w, trace N h (walkOf d) = some w ∧ b ∉ w ∧ h ∈ w ∧
      ∀ e ∈ d, ∀ u, follow N h e.fwd = some u → u ∈ w := by
  induction d with
  | nil =>
    refine ⟨[h], by simp [walkOf, trace], by simpa using Ne.symm hh, by simp, by simp⟩
  | cons e d ih =>
    obtain ⟨w₀, h₀, hb₀, hh₀, hall₀⟩ := ih (fun e' he' => hd e' (List.mem_cons_of_mem _ he'))
    obtain ⟨u, hf, hbk⟩ := hd e (List.mem_cons_self ..)
    obtain ⟨w₁, h₁, hb₁, hu₁, hsub₁⟩ := trace_append_safe hbk h₀ hb₀
    obtain ⟨w₂, h₂, hb₂, hh₂, hsub₂⟩ := trace_append_safe hf h₁ hb₁
    refine ⟨w₂, ?_, hb₂, hh₂, ?_⟩
    · have : walkOf (e :: d) = e.fwd ++ (e.bwd ++ walkOf d) := by simp [walkOf]
      rw [this, h₂]
    · intro e' he' u' hu'
      rcases List.mem_cons.mp he' with rfl | he'
      · rw [safeP_follow hf] at hu'
        cases hu'
        exact hsub₂ _ hu₁
      · exact hsub₂ _ (hsub₁ _ (hall₀ e' he' u' hu'))

end Paths

end MobilityMatters.Papers.IgnoranceR
