module

public import MobilityMatters.Papers.BlackHoleRingTwoAgents

@[expose] public section

/-!
# Two agents locate the black hole on a ring with `O(n log n)` moves (DIVIDE)

[Dobrev2007Ring], Algorithm DIVIDE (Theorem 2): two co-located agents that know `n` locate the
black hole on a ring of `n` nodes with `2 n log n + O(n)` moves.  This file formalises a
symmetric version of DIVIDE in the asynchronous whiteboard model of `BlackHoleModel`, on every
labelled ring `ringL n hn lab` (oriented or not), and proves

* **correctness**: every fair execution reaches a solved configuration;
* **cost**: the number of moves made, at every instant of every execution, is at most the
  initial potential `3 (n - 1) + 2 n (1 + ⌈log₂ ⌈(n - 1)/2⌉⌉) ≤ 2 n ⌊log₂ n⌋ + 5 n`
  (`moves_le`, `psi_init_le`); with correctness: `divide_moves`, and for the protocol coded
  by natural numbers, `divide_coded_moves`, `divide_coded_solves`.

## The protocol (`actD`)

Agent `i` measures positions along the ring in its own direction (the direction of the port
`i` of the home base): the node at line coordinate `y : ℤ` is `pt i y`, its own side is
`y > 0`, its partner's side `y < 0`.  The explored part of the ring is the arc from the
partner's frontier `-R_j` to its own frontier `R_i`; each agent explores only outwards from
its own frontier, with **cautious walk**, up to its **quota** `q_i` (a distance on its side).

Whiteboards: for each node and each agent `j`, a mark (`0` unexplored, `1` active, `2` safe)
of the link leading outwards on `j`'s side, and a message for `j` (`0` none, `1` final,
`q + 2`: the new quota `q`).

* `atF` (at its frontier `R`): read the message (`1`: stop, the black hole is the next node
  outwards; `q + 2`: adopt the quota `q`; consume it).  If `R < q`: mark the outward link
  active and step out (`probe`); else the quota is **complete**: walk inwards (`go`).
* `probe` (at `R + 1`, alive): step back (`ret`).
* `ret` (at `R`): mark the link safe, read and consume the message, `R := R + 1`, step out
  to the new frontier (`atF`).
* `go`: walk inwards through home onto the partner's side while the partner's marks are
  safe; at the partner's frontier `L` (its mark is not safe), let `u = n - 1 - R - L` be the
  number of unexplored nodes.  If `u ≤ 1` the black hole is the next node: write the final
  message and stop reporting it.  Else write the quota `L + ⌈u/2⌉` for the partner and take
  `R + ⌊u/2⌋` (**the split**), and walk back (`back`) to its own frontier.
* `back`: walk outwards to its own frontier, then `atF`.

Every action of an agent is a move or a stop: the protocol never waits.

## The proof

The invariant `Inv` says that the whiteboards are a function `boardOf` of the frontiers,
the frontier marks `A` and the messages `G`; that each agent is where its state says
(`AgOK`); and the arithmetic facts `Glob`: the effective quotas `eqv` (the message if any,
else the agent's quota) **partition** the unexplored nodes (`eq_0 + eq_1 = n - 1`), so the
black hole lies in exactly one assigned part; at most one agent probes into it.

The potential `Psi` = (the moves left in each agent's current task) + `3` × (the unexplored
nodes not being probed) + `2n` × (an upper bound on the number of splits to come,
`⌈log₂⌉` of the larger remaining assignment).  Every move decreases it, no event increases
it (`step_inv`); so the moves are at most `Psi` of the initial configuration (`moves_le`),
and, every action being a move or a stop, every agent eventually stops or dies (`live`); at
most one dies (`not_both_dead`), and a stopped agent reports a path to the black hole
(`AgOK.hdone`): `divide_moves`, `divide_solves`.
-/

namespace MobilityMatters.Papers.BlackHoleRingDivide

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleRingTwoAgents

/-! ## The protocol -/

/-- The task of an agent. -/
inductive Mode where
  | atF
  | probe
  | ret
  | go
  | back
  deriving DecidableEq

/-- The state of an agent: its identifier, its task, its frontier `R` (the number of safe
nodes found on its side), its quota `q`, and its offset `d` from the frontier during the
walks `go` and `back` (it stands at line coordinate `R - d`). -/
structure St where
  /-- the identifier -/
  id : Fin 2
  /-- the task -/
  mode : Mode
  /-- the frontier -/
  R : ℕ
  /-- the quota -/
  q : ℕ
  /-- the offset during a walk -/
  d : ℕ
  deriving DecidableEq

/-- A whiteboard: for each agent, the mark of the outward link on its side and a message. -/
@[ext] structure WB where
  /-- the mark of the outward link of the agent (`0`, `1` active, `2` safe) -/
  mark : Fin 2 → ℕ
  /-- the message for the agent (`0` none, `1` final, `q + 2` the quota `q`) -/
  msg : Fin 2 → ℕ

/-- The direction of the last arrival of an agent in a task: `true` = outwards. -/
def arr : Mode → Bool
  | .atF => true
  | .probe => true
  | .ret => false
  | .go => false
  | .back => true

/-- The port leading outwards (`out = true`) or inwards, read off the entry port. -/
def port (s : St) (en : Option (Fin 2)) (out : Bool) : Fin 2 :=
  match en with
  | none => s.id
  | some e => if out = arr s.mode then oth e else e

/-- The quota read off a message. -/
def quota (g q : ℕ) : ℕ := if 2 ≤ g then g - 2 else q

/-- **One atomic action of DIVIDE.** -/
def actD (n : ℕ) (s : St) (en : Option (Fin 2)) (w : WB) : St × WB × Action 2 :=
  match s.mode with
  | .atF =>
    if w.msg s.id = 1 then (s, w, .stop [port s en true])
    else if s.R < quota (w.msg s.id) s.q then
      ({ s with mode := .probe, q := quota (w.msg s.id) s.q },
        ⟨Function.update w.mark s.id 1, Function.update w.msg s.id 0⟩, .go (port s en true))
    else ({ s with mode := .go, q := quota (w.msg s.id) s.q, d := 1 },
        ⟨w.mark, Function.update w.msg s.id 0⟩, .go (port s en false))
  | .probe => ({ s with mode := .ret }, w, .go (port s en false))
  | .ret =>
    if w.msg s.id = 1 then (s, w, .stop [port s en true])
    else ({ s with mode := .atF, R := s.R + 1, q := quota (w.msg s.id) s.q },
        ⟨Function.update w.mark s.id 2, Function.update w.msg s.id 0⟩, .go (port s en true))
  | .go =>
    if s.d < s.R ∨ w.mark (oth s.id) = 2 then ({ s with d := s.d + 1 }, w, .go (port s en false))
    else if n - 1 - s.R - (s.d - s.R) ≤ 1 then
      (s, ⟨w.mark, Function.update w.msg (oth s.id) 1⟩, .stop [port s en false])
    else ({ s with mode := if s.d = 1 then .atF else .back,
                   q := s.R + (n - 1 - s.R - (s.d - s.R)) / 2, d := s.d - 1 },
        ⟨w.mark, Function.update w.msg (oth s.id)
          ((s.d - s.R) + (n - 1 - s.R - (s.d - s.R) + 1) / 2 + 2)⟩,
        .go (port s en true))
  | .back => ({ s with mode := if s.d = 1 then .atF else .back, d := s.d - 1 }, w,
      .go (port s en true))

/-- The initial state of agent `i`: at its frontier `0`, with half of the `n - 1` unexplored
nodes as its quota. -/
def st0 (n : ℕ) (i : Fin 2) : St :=
  ⟨i, .atF, 0, if i.val = 0 then (n - 1) / 2 else n - 1 - (n - 1) / 2, 0⟩

/-- **The protocol DIVIDE for the rings of `n` nodes.** -/
def divideProtocol (n : ℕ) : Protocol St WB 2 where
  init k := st0 n ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩
  board0 := ⟨fun _ => 0, fun _ => 0⟩
  act s v := actD n s v.entry v.board

/-! ## Geometry of the ring -/

section Geo

variable {n : ℕ} (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)

/-- The node at line coordinate `y` for agent `i`. -/
def pt (i : Fin 2) (y : ℤ) : ZMod n := h + dir (lab h) i * (y : ZMod n)

/-- The distance of a node from home on the side of agent `i`. -/
def dist (i : Fin 2) (x : ZMod n) : ℕ := (dir (lab h) i * (x - h)).val

lemma pt_nat (i : Fin 2) (d : ℕ) : pt lab h i (d : ℤ) = node lab h i d := by
  simp [pt, node]

lemma pt_neg (i : Fin 2) (d : ℕ) : pt lab h i (-(d : ℤ)) = node lab h (oth i) d := by
  simp only [pt, node, dir_oth]; push_cast; ring

@[simp] lemma pt_zero (i : Fin 2) : pt lab h i 0 = h := by simp [pt]

lemma dist_pt_nat [NeZero n] (i : Fin 2) {d : ℕ} (hd : d < n) :
    dist lab h i (pt lab h i d) = d := by
  simp only [dist, pt, add_sub_cancel_left, ← mul_assoc, dir_mul_self, one_mul, Int.cast_natCast]
  exact ZMod.val_natCast_of_lt hd

lemma dist_pt_neg [NeZero n] (i : Fin 2) {d : ℕ} (hd : d < n) :
    dist lab h (oth i) (pt lab h i (-(d : ℤ))) = d := by
  rw [pt_neg, ← pt_nat]; exact dist_pt_nat lab h _ hd

lemma pt_dist [NeZero n] (i : Fin 2) (x : ZMod n) : pt lab h i (dist lab h i x) = x := by
  simp only [pt, dist, Int.cast_natCast, ZMod.natCast_zmod_val, ← mul_assoc,
    dir_mul_self, one_mul]
  ring

lemma dist_lt [NeZero n] (i : Fin 2) (x : ZMod n) : dist lab h i x < n := ZMod.val_lt _

lemma dist_eq_iff [NeZero n] (i : Fin 2) (x : ZMod n) {d : ℕ} (hd : d < n) :
    dist lab h i x = d ↔ x = pt lab h i d := by
  constructor
  · intro hx; rw [← hx, pt_dist]
  · rintro rfl; exact dist_pt_nat lab h i hd

/-- Stepping on: if the port `e` of the node `pt y` leads to `pt (y - δ)`, its other port
leads to `pt (y + δ)`. -/
lemma nbr_oth_pt (i : Fin 2) (y δ : ℤ) (e : Fin 2)
    (he : (RN hn lab).nbr (pt lab h i y) e = pt lab h i (y - δ)) :
    (RN hn lab).nbr (pt lab h i y) (oth e) = pt lab h i (y + δ) := by
  rw [rn_nbr_oth, he]; simp only [pt]; push_cast; ring

/-- The port `i` of home leads to `pt i 1`. -/
lemma nbr_home_pt (i : Fin 2) : (RN hn lab).nbr h i = pt lab h i 1 := by
  rw [rn_nbr_home, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl, pt_nat]

lemma nbr_rev_pt (x : ZMod n) (p : Fin 2) :
    (RN hn lab).nbr ((RN hn lab).nbr x p) ((RN hn lab).rev x p) = x := rn_rev hn lab x p

/-- The distance of the black hole on the side of agent `i`. -/
abbrev β (i : Fin 2) : ℕ := bh lab h b i

lemma pt_beta [NeZero n] (i : Fin 2) : pt lab h i (β lab h b i) = b := by
  rw [pt_nat]; exact (node_eq_b_iff lab h b i (bh_lt lab h b i)).2 rfl

/-- The nodes strictly between the two sides' distances of the black hole are not the black
hole. -/
lemma pt_ne_b [NeZero n] (hb : b ≠ h) (i : Fin 2) (y : ℤ)
    (h1 : -((β lab h b (oth i) : ℕ) : ℤ) < y) (h2 : y < β lab h b i) : pt lab h i y ≠ b := by
  intro hy
  have hs : β lab h b i + β lab h b (oth i) = n := bh_sum lab h b hb i
  have hB := pt_beta lab h b i
  rw [← hB] at hy
  simp only [pt, add_right_inj] at hy
  have h3 : ((y - (β lab h b i : ℤ) : ℤ) : ZMod n) = 0 := by
    have := congrArg (fun z => dir (lab h) i * z) hy
    simp only [← mul_assoc, dir_mul_self, one_mul] at this
    push_cast; rw [this]; push_cast; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  obtain ⟨k, hk⟩ := h3
  have : k = 0 := by
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (n : ℤ) * k ≤ - n := by nlinarith
      omega
    · exact hk0
    · have : (n : ℤ) ≤ n * k := by nlinarith
      omega
  subst this; omega

end Geo

/-! ## The whiteboards -/

section Board

variable {n : ℕ} (lab : ZMod n → Fin 2) (h : ZMod n)

/-- The whiteboards determined by the frontiers `R`, the marks `A` of the frontier links and
the messages `G`: the links inside an agent's explored part are safe, its frontier link has
the mark `A`, its frontier node holds the message `G`, and nothing else is written. -/
def boardOf (R A G : Fin 2 → ℕ) (x : ZMod n) : WB :=
  ⟨fun j => if dist lab h j x < R j then 2 else if dist lab h j x = R j then A j else 0,
   fun j => if dist lab h j x = R j then G j else 0⟩

variable [NeZero n]

lemma boardOf_mark_front (R A G : Fin 2 → ℕ) (k : Fin 2) (hk : R k < n) :
    (boardOf lab h R A G (pt lab h k (R k))).mark k = A k := by
  simp [boardOf, dist_pt_nat lab h k hk]

lemma boardOf_msg_front (R A G : Fin 2 → ℕ) (k : Fin 2) (hk : R k < n) :
    (boardOf lab h R A G (pt lab h k (R k))).msg k = G k := by
  simp [boardOf, dist_pt_nat lab h k hk]

/-- The partner's mark, read at line coordinate `-L`. -/
lemma boardOf_mark_neg (R A G : Fin 2 → ℕ) (i : Fin 2) {L : ℕ} (hL : L < n) :
    (boardOf lab h R A G (pt lab h i (-(L : ℤ)))).mark (oth i) =
      if L < R (oth i) then 2 else if L = R (oth i) then A (oth i) else 0 := by
  simp [boardOf, dist_pt_neg lab h i hL]

/-- Writing the mark and the message of agent `k` at its frontier. -/
lemma boardOf_set (R A G : Fin 2 → ℕ) (k : Fin 2) (hk : R k < n) (a g : ℕ) :
    Function.update (boardOf lab h R A G) (pt lab h k (R k))
      ⟨Function.update (boardOf lab h R A G (pt lab h k (R k))).mark k a,
       Function.update (boardOf lab h R A G (pt lab h k (R k))).msg k g⟩ =
    boardOf lab h R (Function.update A k a) (Function.update G k g) := by
  funext x
  by_cases hx : x = pt lab h k (R k)
  · subst hx
    rw [Function.update_self]
    refine WB.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = k
      · subst hj; simp [boardOf, dist_pt_nat lab h _ hk]
      · simp [boardOf, Function.update_of_ne hj]
    · by_cases hj : j = k
      · subst hj; simp [boardOf, dist_pt_nat lab h _ hk]
      · simp [boardOf, Function.update_of_ne hj]
  · rw [Function.update_of_ne hx]
    have hd : dist lab h k x ≠ R k := fun h' => hx ((dist_eq_iff lab h k x hk).1 h')
    refine WB.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = k
      · subst hj; simp [boardOf, hd]
      · simp [boardOf, Function.update_of_ne hj]
    · by_cases hj : j = k
      · subst hj; simp [boardOf, hd]
      · simp [boardOf, Function.update_of_ne hj]

/-- Writing only the message of agent `k` at the frontier of `k`. -/
lemma boardOf_set_msg (R A G : Fin 2 → ℕ) (k : Fin 2) (hk : R k < n) (g : ℕ) :
    Function.update (boardOf lab h R A G) (pt lab h k (R k))
      ⟨(boardOf lab h R A G (pt lab h k (R k))).mark,
       Function.update (boardOf lab h R A G (pt lab h k (R k))).msg k g⟩ =
    boardOf lab h R A (Function.update G k g) := by
  have := boardOf_set lab h R A G k hk (A k) g
  rw [Function.update_eq_self] at this
  rw [← this, ← boardOf_mark_front lab h R A G k hk, Function.update_eq_self]

/-- Marking the frontier link of `k` safe and consuming its message: the frontier advances. -/
lemma boardOf_adv (R A G : Fin 2 → ℕ) (k : Fin 2) (hk : R k + 1 < n) :
    Function.update (boardOf lab h R A G) (pt lab h k (R k))
      ⟨Function.update (boardOf lab h R A G (pt lab h k (R k))).mark k 2,
       Function.update (boardOf lab h R A G (pt lab h k (R k))).msg k 0⟩ =
    boardOf lab h (Function.update R k (R k + 1)) (Function.update A k 0)
      (Function.update G k 0) := by
  funext x
  by_cases hx : x = pt lab h k (R k)
  · subst hx
    rw [Function.update_self]
    refine WB.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = k
      · subst hj; simp [boardOf, dist_pt_nat lab h _ (show R j < n by omega)]
      · simp [boardOf, Function.update_of_ne hj]
    · by_cases hj : j = k
      · subst hj; simp [boardOf, dist_pt_nat lab h _ (show R j < n by omega)]
      · simp [boardOf, Function.update_of_ne hj]
  · rw [Function.update_of_ne hx]
    have hd : dist lab h k x ≠ R k := fun h' => hx ((dist_eq_iff lab h k x (by omega)).1 h')
    refine WB.ext (funext fun j => ?_) (funext fun j => ?_)
    · by_cases hj : j = k
      · subst hj
        simp only [boardOf, Function.update_self]
        split_ifs <;> omega
      · simp [boardOf, Function.update_of_ne hj]
    · by_cases hj : j = k
      · subst hj
        simp only [boardOf, Function.update_self]
        split_ifs <;> omega
      · simp [boardOf, Function.update_of_ne hj]

end Board

/-! ## The invariant -/

/-- The configurations of DIVIDE on a ring. -/
abbrev Cfg (n : ℕ) := Config (ZMod n) St WB 2 2

/-- The line coordinate of the node where an agent stands (or, in transit, is heading). -/
def tgt (s : St) : ℤ :=
  match s.mode with
  | .atF => s.R
  | .probe => s.R + 1
  | .ret => s.R
  | .go => (s.R : ℤ) - s.d
  | .back => (s.R : ℤ) - s.d

/-- `+1` outwards, `-1` inwards. -/
def sgn (o : Bool) : ℤ := if o then 1 else -1

/-- The effective quota of an agent: `R + 1` after the final message (the black hole is next),
the quota of a pending message, else its own quota. -/
def eqv (G q R : ℕ) : ℕ := if G = 1 then R + 1 else quota G q

/-- The arithmetic part of the invariant, on the frontiers `R`, marks `A`, messages `G`,
quotas `q` and the distances `B` of the black hole. -/
structure Glob (n : ℕ) (R A G q B : Fin 2 → ℕ) : Prop where
  hR : ∀ k, R k + 1 ≤ B k
  hA : ∀ k, A k ≤ 1
  hq : ∀ k, R k ≤ eqv (G k) (q k) (R k)
  hq1 : ∀ k, 1 ≤ eqv (G k) (q k) (R k)
  hact : ∀ k, A k = 1 → R k + 1 ≤ eqv (G k) (q k) (R k)
  hsum : ∀ k, eqv (G k) (q k) (R k) + eqv (G (oth k)) (q (oth k)) (R (oth k)) = n - 1
  hfin : ∀ k, G k = 1 → B k = R k + 1

section Inv

variable {n : ℕ} (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)

/-- The facts about agent `i`, in state `s` with status `st` at node `x`, entered through
`en`; `A`, `G` are its frontier mark and message, `Ro` the partner's frontier. -/
structure AgOK (i : Fin 2) (s : St) (st : Status 2) (x : ZMod n) (en : Option (Fin 2))
    (A G Ro : ℕ) : Prop where
  hid : s.id = i
  hhere : st = .here → x = pt lab h i (tgt s) ∧
    ((en = none ∧ s.mode = .atF ∧ s.R = 0) ∨
      ∃ e, en = some e ∧ (RN hn lab).nbr x e = pt lab h i (tgt s - sgn (arr s.mode)))
  htr : ∀ p, st = .transit p → x = pt lab h i (tgt s - sgn (arr s.mode)) ∧
    (RN hn lab).nbr x p = pt lab h i (tgt s)
  hatF : s.mode = .atF → A = 0
  hprobe : s.mode = .probe → A = 1 ∧ (st = .here → s.R + 2 ≤ β lab h b i)
  hret : s.mode = .ret → A = 1 ∧ s.R + 2 ≤ β lab h b i
  hgo : s.mode = .go → A = 0 ∧ G = 0 ∧ s.q = s.R ∧ 1 ≤ s.R ∧ 1 ≤ s.d ∧ s.d ≤ s.R + Ro
  hback : s.mode = .back → A = 0 ∧ 1 ≤ s.d ∧ s.d ≤ s.R + Ro
  hdead : st = .dead → s.mode = .probe ∧ β lab h b i = s.R + 1
  hdone : ∀ o, st = .done o → follow (RN hn lab) x o = some b

/-- The frontier of agent `k`. -/
def Rof (c : Cfg n) (k : Fin 2) : ℕ := (c.state k).R

/-- The quota of agent `k`. -/
def qof (c : Cfg n) (k : Fin 2) : ℕ := (c.state k).q

/-- The mark of the frontier link of agent `k`. -/
def Aof (c : Cfg n) (k : Fin 2) : ℕ := (c.board (pt lab h k (Rof c k))).mark k

/-- The message at the frontier of agent `k`. -/
def Gof (c : Cfg n) (k : Fin 2) : ℕ := (c.board (pt lab h k (Rof c k))).msg k

/-- **The invariant.** -/
structure Inv (c : Cfg n) : Prop where
  board : c.board = boardOf lab h (Rof c) (Aof lab h c) (Gof lab h c)
  ag : ∀ i, AgOK hn lab h b i (c.state i) (c.status i) (c.pos i) (c.entry i) (Aof lab h c i)
    (Gof lab h c i) (Rof c (oth i))
  glob : Glob n (Rof c) (Aof lab h c) (Gof lab h c) (qof c) (β lab h b)

end Inv

/-! ## The potential -/

/-- The moves left in the current task of an agent. -/
def actv (n : ℕ) (s : St) : Status 2 → ℕ
  | .here | .transit _ =>
    match s.mode with
    | .atF => 0
    | .probe => 2
    | .ret => 1
    | .go => 2 * n - s.d
    | .back => s.d
  | _ => 0

/-- A bound on the number of splits to come, from the modes and the remaining assignments. -/
def Fv (m0 m1 : Mode) (a0 a1 : ℕ) : ℕ :=
  if m0 = .go then Nat.clog 2 a1 else if m1 = .go then Nat.clog 2 a0
  else 1 + Nat.clog 2 (max a0 a1)

/-- The potential, from its ingredients. -/
def PsiV (n : ℕ) (s : Fin 2 → St) (st : Fin 2 → Status 2) (R A G : Fin 2 → ℕ) : ℕ :=
  actv n (s 0) (st 0) + actv n (s 1) (st 1) + 3 * (n - 1 - (R 0 + R 1 + A 0 + A 1)) +
    2 * n * Fv (s 0).mode (s 1).mode (eqv (G 0) (s 0).q (R 0) - R 0)
      (eqv (G 1) (s 1).q (R 1) - R 1)

/-- **The potential** of a configuration. -/
def Psi {n : ℕ} (lab : ZMod n → Fin 2) (h : ZMod n) (c : Cfg n) : ℕ :=
  PsiV n c.state c.status (Rof c) (Aof lab h c) (Gof lab h c)

lemma sum2 (f : Fin 2 → ℕ) (i : Fin 2) : f 0 + f 1 = f i + f (oth i) := by
  fin_cases i <;> simp [oth] <;> omega

lemma Fv_sym (m : Fin 2 → Mode) (a : Fin 2 → ℕ) (i : Fin 2)
    (hm : ¬ (m i = .go ∧ m (oth i) = .go)) :
    Fv (m 0) (m 1) (a 0) (a 1) =
      if m i = .go then Nat.clog 2 (a (oth i)) else if m (oth i) = .go then Nat.clog 2 (a i)
      else 1 + Nat.clog 2 (max (a i) (a (oth i))) := by
  fin_cases i
  · rfl
  · simp only [Fv, oth, Fin.isValue]
    change _ = if m 1 = .go then Nat.clog 2 (a 0) else if m 0 = .go then Nat.clog 2 (a 1)
      else 1 + Nat.clog 2 (max (a 1) (a 0))
    simp only [oth, Fin.isValue] at hm
    change ¬ (m 1 = .go ∧ m 0 = .go) at hm
    by_cases h0 : m 0 = .go <;> by_cases h1 : m 1 = .go <;> simp [h0, h1, max_comm] at hm ⊢

lemma PsiV_sym (n : ℕ) (s : Fin 2 → St) (st : Fin 2 → Status 2) (R A G : Fin 2 → ℕ)
    (i : Fin 2) (hm : ¬ ((s i).mode = .go ∧ (s (oth i)).mode = .go)) :
    PsiV n s st R A G = actv n (s i) (st i) + actv n (s (oth i)) (st (oth i)) +
      3 * (n - 1 - (R i + R (oth i) + A i + A (oth i))) +
      2 * n * (if (s i).mode = .go then
          Nat.clog 2 (eqv (G (oth i)) (s (oth i)).q (R (oth i)) - R (oth i))
        else if (s (oth i)).mode = .go then Nat.clog 2 (eqv (G i) (s i).q (R i) - R i)
        else 1 + Nat.clog 2 (max (eqv (G i) (s i).q (R i) - R i)
          (eqv (G (oth i)) (s (oth i)).q (R (oth i)) - R (oth i)))) := by
  unfold PsiV
  rw [Fv_sym (fun k => (s k).mode) (fun k => eqv (G k) (s k).q (R k) - R k) i hm]
  have e1 := sum2 (fun k => actv n (s k) (st k)) i
  have e2 := sum2 R i
  have e3 := sum2 A i
  have e4 : R 0 + R 1 + A 0 + A 1 = R i + R (oth i) + A i + A (oth i) := by omega
  rw [e4]
  omega

/-! ## Basic facts -/

lemma eqv_zero (q R : ℕ) : eqv 0 q R = q := by simp [eqv, quota]

lemma eqv_of_ne (G q R : ℕ) (hG : G ≠ 1) : eqv G q R = quota G q := by simp [eqv, hG]

lemma quota_zero (q : ℕ) : quota 0 q = q := by simp [quota]

section Step

variable {n : ℕ} [NeZero n] (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)

/-- The facts about an agent survive a change of its message (when it is not in a `go` walk)
and a growth of the partner's frontier. -/
lemma AgOK.mono {i : Fin 2} {s : St} {st : Status 2} {x : ZMod n} {en : Option (Fin 2)}
    {A G Ro G' Ro' : ℕ} (H : AgOK hn lab h b i s st x en A G Ro)
    (hG : s.mode = .go → G' = G) (hR : Ro ≤ Ro') : AgOK hn lab h b i s st x en A G' Ro' where
  hid := H.hid
  hhere := H.hhere
  htr := H.htr
  hatF := H.hatF
  hprobe := H.hprobe
  hret := H.hret
  hgo := fun hm => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H.hgo hm
    exact ⟨h1, by rw [hG hm]; exact h2, h3, h4, h5, by omega⟩
  hback := fun hm => by
    obtain ⟨h1, h2, h3⟩ := H.hback hm
    exact ⟨h1, h2, by omega⟩
  hdead := H.hdead
  hdone := H.hdone

lemma bsum (hb : b ≠ h) (i : Fin 2) : β lab h b i + β lab h b (oth i) = n :=
  bh_sum lab h b hb i

variable {lab h b}

/-- **Not both agents walk to split.** -/
lemma not_both_go (hb : b ≠ h) {c : Cfg n} (hI : Inv hn lab h b c) (i : Fin 2) :
    ¬ ((c.state i).mode = .go ∧ (c.state (oth i)).mode = .go) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, g1, q1, -⟩ := (hI.ag i).hgo h1
  obtain ⟨-, g2, q2, -⟩ := (hI.ag (oth i)).hgo h2
  have hs := hI.glob.hsum i
  have r1 := hI.glob.hR i
  have r2 := hI.glob.hR (oth i)
  have := bsum lab h b hb i
  rw [g1, g2, eqv_zero, eqv_zero] at hs
  simp only [qof, Rof] at hs r1 r2 q1 q2
  omega

/-- The frontiers are below `n`. -/
lemma R_lt (hb : b ≠ h) {c : Cfg n} (hI : Inv hn lab h b c) (k : Fin 2) : Rof c k + 1 < n := by
  have := hI.glob.hR k
  have := hI.glob.hR (oth k)
  have := bsum lab h b hb k
  omega

/-- The unexplored nodes not being probed: no truncation. -/
lemma RA_le {c : Cfg n} (hI : Inv hn lab h b c) (i : Fin 2) :
    Rof c i + Aof lab h c i ≤ eqv (Gof lab h c i) (qof c i) (Rof c i) := by
  have := hI.glob.hA i
  have := hI.glob.hq i
  have := hI.glob.hact i
  rcases Nat.lt_or_ge (Aof lab h c i) 1 with h1 | h1
  · omega
  · have := this (by omega); omega

/-- One action of agent `i`. -/
lemma step_act (c : Cfg n) (i : Fin 2) (hs : c.status i = .here) :
    step (RN hn lab) b (divideProtocol n) c (i, true) =
      { c with
        state := Function.update c.state i (actD n (c.state i) (c.entry i) (c.board (c.pos i))).1
        board := Function.update c.board (c.pos i)
          (actD n (c.state i) (c.entry i) (c.board (c.pos i))).2.1
        status := Function.update c.status i (afterAct (RN hn lab) (c.pos i)
          (actD n (c.state i) (c.entry i) (c.board (c.pos i))).2.2) } := by
  rw [step_here _ _ _ c i hs]
  simp only [actStep]
  congr
  exact Subsingleton.elim _ _

/-- **The glue**: a step that changes agent `i` (state `s'`) and the whiteboards to
`boardOf R' A' G'`, keeps the other agent and its frontier mark, changes its message only
when it is not walking to split, and preserves the arithmetic, preserves the invariant. -/
lemma inv_of (hb : b ≠ h) (c c' : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2) (s' : St)
    (R' A' G' : Fin 2 → ℕ)
    (hst : c'.state = Function.update c.state i s')
    (hsto : c'.status (oth i) = c.status (oth i)) (hpos : c'.pos (oth i) = c.pos (oth i))
    (hent : c'.entry (oth i) = c.entry (oth i))
    (hRi : R' i = s'.R) (hRo : R' (oth i) = Rof c (oth i)) (hlt : ∀ k, R' k < n)
    (hbd : c'.board = boardOf lab h R' A' G')
    (hAo : A' (oth i) = Aof lab h c (oth i))
    (hGo : (c.state (oth i)).mode = .go → G' (oth i) = Gof lab h c (oth i))
    (hmono : Rof c i ≤ s'.R)
    (hok : AgOK hn lab h b i s' (c'.status i) (c'.pos i) (c'.entry i) (A' i) (G' i)
      (R' (oth i)))
    (hglob : Glob n R' A' G' (Function.update (qof c) i s'.q) (β lab h b)) :
    Inv hn lab h b c' ∧ Rof c' = R' ∧ Aof lab h c' = A' ∧ Gof lab h c' = G' := by
  have hR : Rof c' = R' := by
    funext k
    rcases fin2_cases k i with rfl | rfl
    · simp [Rof, hst, hRi]
    · simp [Rof, hst, Function.update_of_ne (oth_ne i), hRo]
  have hA : Aof lab h c' = A' := by
    funext k; simp only [Aof, hR, hbd]; exact boardOf_mark_front lab h R' A' G' k (hlt k)
  have hG : Gof lab h c' = G' := by
    funext k; simp only [Gof, hR, hbd]; exact boardOf_msg_front lab h R' A' G' k (hlt k)
  have hq : qof c' = Function.update (qof c) i s'.q := by
    funext k
    rcases fin2_cases k i with rfl | rfl
    · simp [qof, hst]
    · simp [qof, hst, Function.update_of_ne (oth_ne i)]
  refine ⟨⟨by rw [hR, hA, hG]; exact hbd, fun k => ?_, by rw [hR, hA, hG, hq]; exact hglob⟩,
    hR, hA, hG⟩
  rw [hR, hA, hG]
  rcases fin2_cases k i with rfl | rfl
  · rw [hst, Function.update_self]; exact hok
  · rw [hst, Function.update_of_ne (oth_ne i), hsto, hpos, hent, hAo, oth_oth]
    refine (hI.ag (oth i)).mono hn lab h b (fun hm => hGo hm) ?_
    rw [hRi, oth_oth]; exact hmono

/-- **The port rule**: from the node where the agent stands, the port it chooses outwards
(`o = true`) or inwards leads one step in that direction. -/
lemma port_ok (i : Fin 2) (s : St) (x : ZMod n) (en : Option (Fin 2)) (o : Bool)
    (hid : s.id = i) (hx : x = pt lab h i (tgt s))
    (hen : (en = none ∧ s.mode = .atF ∧ s.R = 0) ∨
      ∃ e, en = some e ∧ (RN hn lab).nbr x e = pt lab h i (tgt s - sgn (arr s.mode)))
    (ho : en = none → o = true) :
    (RN hn lab).nbr x (port s en o) = pt lab h i (tgt s + sgn o) := by
  rcases hen with ⟨rfl, hm, hR⟩ | ⟨e, rfl, he⟩
  · have := ho rfl; subst this
    have ht : tgt s = 0 := by simp [tgt, hm, hR]
    rw [hx, ht, pt_zero]
    simp only [port, hid, sgn, ite_true, zero_add]
    exact nbr_home_pt hn lab h i
  · simp only [port]
    rw [hx] at he ⊢
    by_cases hoa : o = arr s.mode
    · rw [if_pos hoa, nbr_oth_pt hn lab h i _ _ e he, hoa]
    · rw [if_neg hoa, he]
      congr 1
      cases o <;> cases ha : arr s.mode <;> simp_all [sgn] <;> ring

/-- `omega` after unfolding the parameters. -/
macro "divide_omega" : tactic =>
  `(tactic| ((try simp only [Rof, qof] at *) <;> (try dsimp only at *) <;> omega))

/-- What one event of agent `i` achieves: the invariant, and the potential pays for the
move (an action is a move or a stop). -/
def GoodH (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n) (c c' : Cfg n) (i : Fin 2) :
    Prop :=
  Inv hn lab h b c' ∧
    (((∃ p, c'.status i = .transit p) ∧ Psi lab h c' + 1 ≤ Psi lab h c) ∨
      ((∃ o, c'.status i = .done o) ∧ Psi lab h c' ≤ Psi lab h c))

/-- **The core of an action**: from the protocol's output, the facts needed for `GoodH`. -/
lemma here_core (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (s' : St) (w' : WB) (a : Action 2)
    (hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) = (s', w', a))
    (R' A' G' : Fin 2 → ℕ) (hRi : R' i = s'.R) (hRo : R' (oth i) = Rof c (oth i))
    (hlt : ∀ k, R' k < n)
    (hbd : Function.update c.board (c.pos i) w' = boardOf lab h R' A' G')
    (hAo : A' (oth i) = Aof lab h c (oth i))
    (hGo : (c.state (oth i)).mode = .go → G' (oth i) = Gof lab h c (oth i))
    (hmono : Rof c i ≤ s'.R)
    (hok : AgOK hn lab h b i s' (afterAct (RN hn lab) (c.pos i) a) (c.pos i) (c.entry i) (A' i)
      (G' i) (R' (oth i)))
    (hglob : Glob n R' A' G' (Function.update (qof c) i s'.q) (β lab h b))
    (hpsi : ((∃ p, a = .go p) ∧
        PsiV n (Function.update c.state i s')
          (Function.update c.status i (afterAct (RN hn lab) (c.pos i) a)) R' A' G' + 1 ≤
          Psi lab h c) ∨
      ((∃ o, a = .stop o) ∧
        PsiV n (Function.update c.state i s')
          (Function.update c.status i (afterAct (RN hn lab) (c.pos i) a)) R' A' G' ≤
          Psi lab h c)) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hstep : step (RN hn lab) b (divideProtocol n) c (i, true) =
      { c with state := Function.update c.state i s'
               board := Function.update c.board (c.pos i) w'
               status := Function.update c.status i (afterAct (RN hn lab) (c.pos i) a) } := by
    rw [step_act hn (lab := lab) (b := b) c i hs, hact]
  rw [hstep]
  obtain ⟨hI', hR', hA', hG'⟩ := inv_of hn hb c
    { c with state := Function.update c.state i s'
             board := Function.update c.board (c.pos i) w'
             status := Function.update c.status i (afterAct (RN hn lab) (c.pos i) a) }
    hI i s' R' A' G' rfl
    (by simp [Function.update_of_ne (oth_ne i)]) rfl rfl hRi hRo hlt hbd hAo hGo hmono
    (by simpa using hok) hglob
  refine ⟨hI', ?_⟩
  unfold Psi
  rw [hR', hA', hG']
  rcases hpsi with ⟨⟨p, rfl⟩, hP⟩ | ⟨⟨o, rfl⟩, hP⟩
  · exact Or.inl ⟨⟨p, by simp [afterAct_go]⟩, hP⟩
  · exact Or.inr ⟨⟨o, by simp [afterAct_stop]⟩, hP⟩

omit [NeZero n] in
lemma PsiV_upd (S : Fin 2 → St) (ST : Fin 2 → Status 2) (i : Fin 2) (s' : St) (st' : Status 2)
    (R' A' G' : Fin 2 → ℕ) (hm : ¬ (s'.mode = .go ∧ (S (oth i)).mode = .go)) :
    PsiV n (Function.update S i s') (Function.update ST i st') R' A' G' =
      actv n s' st' + actv n (S (oth i)) (ST (oth i)) +
      3 * (n - 1 - (R' i + R' (oth i) + A' i + A' (oth i))) +
      2 * n * (if s'.mode = .go then
          Nat.clog 2 (eqv (G' (oth i)) (S (oth i)).q (R' (oth i)) - R' (oth i))
        else if (S (oth i)).mode = .go then Nat.clog 2 (eqv (G' i) s'.q (R' i) - R' i)
        else 1 + Nat.clog 2 (max (eqv (G' i) s'.q (R' i) - R' i)
          (eqv (G' (oth i)) (S (oth i)).q (R' (oth i)) - R' (oth i)))) := by
  rw [PsiV_sym n _ _ R' A' G' i (by simpa [Function.update_of_ne (oth_ne i)] using hm)]
  simp [Function.update_of_ne (oth_ne i)]

lemma Psi_sym (hb : b ≠ h) {c : Cfg n} (hI : Inv hn lab h b c) (i : Fin 2) :
    Psi lab h c = actv n (c.state i) (c.status i) + actv n (c.state (oth i)) (c.status (oth i)) +
      3 * (n - 1 - (Rof c i + Rof c (oth i) + Aof lab h c i + Aof lab h c (oth i))) +
      2 * n * (if (c.state i).mode = .go then
          Nat.clog 2 (eqv (Gof lab h c (oth i)) (qof c (oth i)) (Rof c (oth i)) - Rof c (oth i))
        else if (c.state (oth i)).mode = .go then
          Nat.clog 2 (eqv (Gof lab h c i) (qof c i) (Rof c i) - Rof c i)
        else 1 + Nat.clog 2 (max (eqv (Gof lab h c i) (qof c i) (Rof c i) - Rof c i)
          (eqv (Gof lab h c (oth i)) (qof c (oth i)) (Rof c (oth i)) - Rof c (oth i)))) :=
  PsiV_sym n _ _ _ _ _ i (not_both_go hn hb hI i)

omit [NeZero n] in
/-- Stopping keeps the facts about an agent. -/
lemma AgOK.toDone {i : Fin 2} {s : St} {st : Status 2} {x : ZMod n} {en : Option (Fin 2)}
    {A G Ro : ℕ} (H : AgOK hn lab h b i s st x en A G Ro) (o : List (Fin 2))
    (ho : follow (RN hn lab) x o = some b) : AgOK hn lab h b i s (.done o) x en A G Ro where
  hid := H.hid
  hhere := (fun h' => by cases h')
  htr := (fun _ h' => by cases h')
  hatF := H.hatF
  hprobe := fun hm => ⟨(H.hprobe hm).1, (fun h' => by cases h')⟩
  hret := H.hret
  hgo := H.hgo
  hback := H.hback
  hdead := (fun h' => by cases h')
  hdone := fun o' h' => by cases h'; exact ho

/-! ### The actions at the frontier -/

/-- At the frontier with the final message: stop, reporting the next node outwards. -/
lemma case_atF_stop (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .atF) (hg : Gof lab h c i = 1) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  have ht : tgt (c.state i) = (Rof c i : ℤ) := by simp [tgt, hm, Rof]
  have hmsg : (c.board (c.pos i)).msg (c.state i).id = 1 := by
    rw [hid, hx, ht]; exact hg
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      (c.state i, c.board (c.pos i), .stop [port (c.state i) (c.entry i) true]) := by
    simp only [actD, hm, hmsg, ite_true]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) true hid hx hen (fun _ => rfl)
  rw [ht] at hp
  have hfin := hI.glob.hfin i hg
  have hbb : (RN hn lab).nbr (c.pos i) (port (c.state i) (c.entry i) true) = b := by
    rw [hp]; simp only [sgn, ite_true]
    have := pt_beta lab h b i
    rw [hfin] at this; push_cast at this; exact this
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c) (Gof lab h c) rfl rfl
    (fun k => by have := R_lt hn hb hI k; omega)
    (by rw [Function.update_eq_self]; exact hI.board) rfl (fun _ => rfl) le_rfl ?_
    (by rw [show (c.state i).q = qof c i from rfl, Function.update_eq_self]; exact hI.glob) ?_
  · simp only [afterAct_stop]
    exact (hI.ag i).toDone hn _ (by rw [follow_one, hbb])
  · right
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by rw [hm]; simp), Psi_sym hn hb hI i, hm]
    simp [afterAct_stop, actv, hs, hm, qof]

omit [NeZero n] in
/-- The arithmetic invariant after a change of agent `i`'s parameters only. -/
lemma glob_upd (hG : Glob n R A G q B) (i : Fin 2) (R' A' G' q' : Fin 2 → ℕ)
    (hR : R' (oth i) = R (oth i)) (hA : A' (oth i) = A (oth i)) (hGo : G' (oth i) = G (oth i))
    (hq : q' (oth i) = q (oth i))
    (h1 : R' i + 1 ≤ B i) (h2 : A' i ≤ 1) (h3 : R' i ≤ eqv (G' i) (q' i) (R' i))
    (h4 : 1 ≤ eqv (G' i) (q' i) (R' i)) (h5 : A' i = 1 → R' i + 1 ≤ eqv (G' i) (q' i) (R' i))
    (h6 : eqv (G' i) (q' i) (R' i) = eqv (G i) (q i) (R i)) (h7 : G' i = 1 → B i = R' i + 1) :
    Glob n R' A' G' q' B := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
    fun k => ?_⟩ <;> rcases fin2_cases k i with rfl | rfl
  all_goals first
    | assumption
    | (rw [hR]; exact hG.hR _)
    | (rw [hA]; exact hG.hA _)
    | (rw [hR, hGo, hq]; exact hG.hq _)
    | (rw [hR, hGo, hq]; exact hG.hq1 _)
    | (rw [hR, hA, hGo, hq]; exact hG.hact _)
    | (rw [hGo, hR]; exact hG.hfin _)
    | skip
  · rw [h6, hR, hGo, hq]; exact hG.hsum k
  · rw [oth_oth, h6, hR, hGo, hq, add_comm]; exact hG.hsum _

/-- At the frontier, below the quota: mark the link active and probe. -/
lemma case_atF_probe (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .atF) (hg : Gof lab h c i ≠ 1)
    (hl : Rof c i < quota (Gof lab h c i) (qof c i)) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  have ht : tgt (c.state i) = (Rof c i : ℤ) := by simp [tgt, hm, Rof]
  have hmsg : (c.board (c.pos i)).msg i = Gof lab h c i := by
    rw [hx, ht]; rfl
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with mode := .probe, q := quota (Gof lab h c i) (qof c i) },
        ⟨Function.update (c.board (c.pos i)).mark i 1, Function.update (c.board (c.pos i)).msg i 0⟩,
        .go (port (c.state i) (c.entry i) true)) := by
    simp only [actD, hm, hid, hmsg, hg, ite_false]
    rw [if_pos (show (c.state i).R < quota (Gof lab h c i) (c.state i).q from hl)]; rfl
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) true hid hx hen (fun _ => rfl)
  rw [ht] at hp
  have hA0 := (hI.ag i).hatF hm
  have hlt := R_lt hn hb hI
  have hE : eqv (Gof lab h c i) (qof c i) (Rof c i) = quota (Gof lab h c i) (qof c i) :=
    eqv_of_ne _ _ _ hg
  have hRA := RA_le hn hI (oth i)
  have hsum := hI.glob.hsum i
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Function.update (Aof lab h c) i 1)
    (Function.update (Gof lab h c) i 0) rfl rfl (fun k => by have := hlt k; omega) ?_
    (by simp [Function.update_of_ne (oth_ne i)]) (fun _ => by simp [Function.update_of_ne (oth_ne i)])
    le_rfl ?_ ?_ ?_
  · rw [hx, ht, hI.board]
    exact boardOf_set lab h _ _ _ i (by have := hlt i; omega) 1 0
  · simp only [afterAct_go]
    refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by cases h'),
      fun _ => ⟨(by simp), (fun h' => by cases h')⟩, (fun h' => by cases h'), (fun h' => by cases h'),
      (fun h' => by cases h'), (fun h' => by cases h'), (fun _ h' => by cases h')⟩
    cases h'
    refine ⟨?_, ?_⟩
    · rw [hx, ht]; simp [tgt, arr, sgn, Rof]
    · rw [hp]; simp [tgt, sgn, Rof]
  · refine glob_upd hI.glob i _ _ _ _ rfl (by simp [Function.update_of_ne (oth_ne i)])
      (by simp [Function.update_of_ne (oth_ne i)]) (by simp [Function.update_of_ne (oth_ne i), qof])
      (hI.glob.hR i) (by simp) ?_ ?_ ?_ ?_ (by simp)
    all_goals simp only [Function.update_self, eqv_zero]
    · omega
    · have := hI.glob.hq1 i; omega
    · intro; omega
    · rw [hE]
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by simp), Psi_sym hn hb hI i]
    rw [hE] at hsum
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, eqv_zero, hE, reduceCtorEq, ite_false]
    simp only [qof] at *
    rw [hA0]
    split_ifs <;> omega

/-- At the frontier, quota complete: walk inwards to split. -/
lemma case_atF_go (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .atF) (hg : Gof lab h c i ≠ 1)
    (hl : ¬ Rof c i < quota (Gof lab h c i) (qof c i)) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  have ht : tgt (c.state i) = (Rof c i : ℤ) := by simp [tgt, hm, Rof]
  have hmsg : (c.board (c.pos i)).msg i = Gof lab h c i := by
    rw [hx, ht]; rfl
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with mode := .go, q := quota (Gof lab h c i) (qof c i), d := 1 },
        ⟨(c.board (c.pos i)).mark, Function.update (c.board (c.pos i)).msg i 0⟩,
        .go (port (c.state i) (c.entry i) false)) := by
    simp only [actD, hm, hid, hmsg, hg, ite_false]
    rw [if_neg (show ¬ (c.state i).R < quota (Gof lab h c i) (c.state i).q from hl)]; rfl
  have hE : eqv (Gof lab h c i) (qof c i) (Rof c i) = quota (Gof lab h c i) (qof c i) :=
    eqv_of_ne _ _ _ hg
  have hq := hI.glob.hq i
  have hq1 := hI.glob.hq1 i
  have hRQ : Rof c i = quota (Gof lab h c i) (qof c i) := by omega
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) false hid hx hen (by
    intro hn0
    rcases hen with ⟨-, -, h0⟩ | ⟨e, he, -⟩
    · exfalso; simp only [Rof] at hRQ hE hq1; omega
    · rw [hn0] at he; cases he)
  rw [ht] at hp
  have hA0 := (hI.ag i).hatF hm
  have hlt := R_lt hn hb hI
  have hsum := hI.glob.hsum i
  have hRo := hI.glob.hR (oth i)
  have hRi := hI.glob.hR i
  have hbs := bsum lab h b hb i
  -- the partner is not walking to split
  have hjgo : (c.state (oth i)).mode ≠ .go := by
    intro hj
    obtain ⟨-, g2, q2, -⟩ := (hI.ag (oth i)).hgo hj
    rw [g2, eqv_zero] at hsum
    simp only [qof, Rof] at hsum q2 hRQ hE hRo hRi
    omega
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c)
    (Function.update (Gof lab h c) i 0) rfl rfl (fun k => by have := hlt k; omega) ?_ rfl
    (fun _ => by simp [Function.update_of_ne (oth_ne i)]) le_rfl ?_ ?_ ?_
  · rw [hx, ht, hI.board]
    exact boardOf_set_msg lab h _ _ _ i (by have := hlt i; omega) 0
  · simp only [afterAct_go]
    refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by cases h'),
      (fun h' => by cases h'), (fun h' => by cases h'), fun _ => ?_, (fun h' => by cases h'),
      (fun h' => by cases h'), (fun _ h' => by cases h')⟩
    · cases h'
      refine ⟨?_, ?_⟩
      · rw [hx, ht]; simp [tgt, arr, sgn, Rof]
      · rw [hp]; simp [tgt, sgn, Rof]; ring_nf
    · refine ⟨hA0, by simp, ?_, ?_, le_rfl, ?_⟩ <;> simp only [Rof, qof] at * <;>
        (try dsimp only) <;> omega
  · refine glob_upd hI.glob i _ _ _ _ rfl rfl
      (by simp [Function.update_of_ne (oth_ne i)]) (by simp [Function.update_of_ne (oth_ne i), qof])
      hRi (hI.glob.hA i) ?_ ?_ ?_ ?_ (by simp)
    all_goals simp only [Function.update_self, eqv_zero]
    · omega
    · omega
    · intro h1; rw [hA0] at h1; cases h1
    · rw [hE]
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by simp [hjgo]), Psi_sym hn hb hI i]
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, eqv_zero, hE, reduceCtorEq, ite_false, ite_true, hjgo]
    simp only [qof] at *
    rw [← hRQ, Nat.sub_self, Nat.zero_max]
    have : 1 ≤ n := by omega
    have : 2 * n * (1 + Nat.clog 2 (eqv (Gof lab h c (oth i)) (c.state (oth i)).q (Rof c (oth i))
        - Rof c (oth i))) = 2 * n + 2 * n * Nat.clog 2 (eqv (Gof lab h c (oth i))
        (c.state (oth i)).q (Rof c (oth i)) - Rof c (oth i)) := by ring
    omega

/-- An agent that is not at its initial position entered its node by a port. -/
lemma entry_some {i : Fin 2} {s : St} {x : ZMod n} {en : Option (Fin 2)} (hm : s.mode ≠ .atF)
    (hen : (en = none ∧ s.mode = .atF ∧ s.R = 0) ∨
      ∃ e, en = some e ∧ (RN hn lab).nbr x e = pt lab h i (tgt s - sgn (arr s.mode))) :
    en = none → False := by
  intro h0
  rcases hen with ⟨-, h1, -⟩ | ⟨e, he, -⟩
  · exact hm h1
  · rw [h0] at he; cases he

/-! ### The cautious step -/

/-- Back from a probe: step back to the frontier. -/
lemma case_probe (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .probe) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA1, hR2⟩ := (hI.ag i).hprobe hm
  have hR2 := hR2 hs
  have ht : tgt (c.state i) = (Rof c i : ℤ) + 1 := by simp [tgt, hm, Rof]
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with mode := .ret }, c.board (c.pos i),
        .go (port (c.state i) (c.entry i) false)) := by
    simp only [actD, hm]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) false hid hx hen
    (fun h0 => (entry_some hn (by rw [hm]; simp) hen h0).elim)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c) (Gof lab h c) rfl rfl
    (fun k => by have := hlt k; omega)
    (by rw [Function.update_eq_self]; exact hI.board) rfl (fun _ => rfl) le_rfl ?_
    (by rw [show (c.state i).q = qof c i from rfl, Function.update_eq_self]; exact hI.glob) ?_
  · simp only [afterAct_go]
    refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by cases h'),
      (fun h' => by cases h'), fun _ => ⟨hA1, hR2⟩, (fun h' => by cases h'),
      (fun h' => by cases h'), (fun h' => by cases h'), (fun _ h' => by cases h')⟩
    cases h'
    refine ⟨?_, ?_⟩
    · rw [hx, ht]; simp [tgt, arr, sgn, Rof]
    · rw [hp]; simp [tgt, sgn, Rof]
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by simp), Psi_sym hn hb hI i]
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, reduceCtorEq, ite_false]
    simp only [qof] at *
    split_ifs <;> omega

/-- Back at the frontier: mark the link safe, read the message, advance. -/
lemma case_ret (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .ret) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA1, hR2⟩ := (hI.ag i).hret hm
  have ht : tgt (c.state i) = (Rof c i : ℤ) := by simp [tgt, hm, Rof]
  have hmsg : (c.board (c.pos i)).msg i = Gof lab h c i := by
    rw [hx, ht]; rfl
  have hg : Gof lab h c i ≠ 1 := fun h1 => by
    have := hI.glob.hfin i h1; simp only [Rof] at this; omega
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with
          mode := .atF, R := (c.state i).R + 1, q := quota (Gof lab h c i) (qof c i) },
        ⟨Function.update (c.board (c.pos i)).mark i 2, Function.update (c.board (c.pos i)).msg i 0⟩,
        .go (port (c.state i) (c.entry i) true)) := by
    simp only [actD, hm, hid, hmsg, hg, ite_false]; rfl
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) true hid hx hen (fun _ => rfl)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  have hE : eqv (Gof lab h c i) (qof c i) (Rof c i) = quota (Gof lab h c i) (qof c i) :=
    eqv_of_ne _ _ _ hg
  have hact1 := hI.glob.hact i hA1
  have hq1 := hI.glob.hq1 i
  have hbs := bsum lab h b hb i
  have hRo := hI.glob.hR (oth i)
  refine here_core hn hb c hI i hs _ _ _ hact (Function.update (Rof c) i (Rof c i + 1))
    (Function.update (Aof lab h c) i 0) (Function.update (Gof lab h c) i 0) (by simp [Rof])
    (by simp [Function.update_of_ne (oth_ne i)]) ?_ ?_
    (by simp [Function.update_of_ne (oth_ne i)]) (fun _ => by simp [Function.update_of_ne (oth_ne i)])
    (by simp [Rof]) ?_ ?_ ?_
  · intro k
    rcases fin2_cases k i with rfl | rfl
    · simp only [Function.update_self]; simp only [Rof] at *; omega
    · simp only [Function.update_of_ne (oth_ne i)]; have := hlt (oth i); omega
  · rw [hx, ht, hI.board]
    exact boardOf_adv lab h _ _ _ i (by simp only [Rof] at *; omega)
  · simp only [afterAct_go]
    refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, fun _ => by simp,
      (fun h' => by cases h'), (fun h' => by cases h'), (fun h' => by cases h'),
      (fun h' => by cases h'), (fun h' => by cases h'), (fun _ h' => by cases h')⟩
    cases h'
    refine ⟨?_, ?_⟩
    · rw [hx, ht]; simp [tgt, arr, sgn, Rof]
    · rw [hp]; simp [tgt, sgn, Rof]
  · refine glob_upd hI.glob i _ _ _ _ (by simp [Function.update_of_ne (oth_ne i)])
      (by simp [Function.update_of_ne (oth_ne i)]) (by simp [Function.update_of_ne (oth_ne i)])
      (by simp [Function.update_of_ne (oth_ne i), qof]) ?_ (by simp) ?_ ?_ (by simp) ?_ (by simp)
    all_goals simp only [Function.update_self, eqv_zero]
    · simp only [Rof] at *; omega
    · rw [hE] at hact1; exact hact1
    · rw [hE] at hq1; exact hq1
    · rw [hE]
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by simp), Psi_sym hn hb hI i]
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, eqv_zero, hE, reduceCtorEq, ite_false]
    rw [hE] at hact1
    simp only [qof] at *
    have m1 := Nat.mul_le_mul_left (2 * n)
      (Nat.clog_mono_right 2 (show quota (Gof lab h c i) (c.state i).q - (Rof c i + 1) ≤
        quota (Gof lab h c i) (c.state i).q - Rof c i by omega))
    have m2 := Nat.mul_le_mul_left (2 * n)
      (Nat.clog_mono_right 2 (max_le_max_right
        (eqv (Gof lab h c (oth i)) (c.state (oth i)).q (Rof c (oth i)) - Rof c (oth i))
        (show quota (Gof lab h c i) (c.state i).q - (Rof c i + 1) ≤
          quota (Gof lab h c i) (c.state i).q - Rof c i by omega)))
    rw [hA1]
    split_ifs <;> (try simp only [Nat.mul_add, Nat.mul_one] at *) <;> omega

/-- Walking back to the frontier. -/
lemma case_back (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .back) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA0, hd1, hd2⟩ := (hI.ag i).hback hm
  have ht : tgt (c.state i) = (Rof c i : ℤ) - (c.state i).d := by simp [tgt, hm, Rof]
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with
          mode := if (c.state i).d = 1 then .atF else .back, d := (c.state i).d - 1 },
        c.board (c.pos i),
        .go (port (c.state i) (c.entry i) true)) := by
    simp only [actD, hm]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) true hid hx hen (fun _ => rfl)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c) (Gof lab h c) rfl rfl
    (fun k => by have := hlt k; omega)
    (by rw [Function.update_eq_self]; exact hI.board) rfl (fun _ => rfl) le_rfl ?_
    (by rw [show (c.state i).q = qof c i from rfl, Function.update_eq_self]; exact hI.glob) ?_
  · simp only [afterAct_go]
    by_cases hd : (c.state i).d = 1
    · refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, fun _ => hA0,
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by cases h'), (fun _ h' => by cases h')⟩
      cases h'
      refine ⟨?_, ?_⟩
      · rw [hx, ht]; simp [tgt, arr, sgn, Rof, hd]
      · rw [hp]; simp [tgt, sgn, Rof, hd]
    · refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), fun _ => ⟨hA0, by dsimp only; omega, by dsimp only; omega⟩,
        (fun h' => by cases h'), (fun _ h' => by cases h')⟩
      cases h'
      refine ⟨?_, ?_⟩
      · rw [hx, ht]; simp only [tgt, arr, sgn, Rof, hd, ite_false]
        congr 1; push_cast [Nat.cast_sub hd1]; ring
      · rw [hp]; simp only [tgt, sgn, Rof, hd, ite_false, ite_true]
        congr 1; push_cast [Nat.cast_sub hd1]; ring
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (by by_cases hd : (c.state i).d = 1 <;> simp [hd]),
      Psi_sym hn hb hI i]
    by_cases hd : (c.state i).d = 1 <;>
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, hd, reduceCtorEq, ite_false, ite_true] <;>
    simp only [qof] at * <;>
    split_ifs <;> omega

/-- One split halves the remaining assignment: `⌈log₂ u⌉ = ⌈log₂ ⌈u/2⌉⌉ + 1`. -/
lemma clog_half (u : ℕ) (hu2 : 2 ≤ u) : Nat.clog 2 u = Nat.clog 2 ((u + 1) / 2) + 1 := by
  have : u + 2 - 1 = u + 1 := by omega
  rw [Nat.clog_of_two_le (by norm_num) hu2, this]

omit [NeZero n] in
lemma fin2_forall {P : Fin 2 → Prop} (i : Fin 2) (h1 : P i) (h2 : P (oth i)) : ∀ k, P k := by
  intro k; rcases fin2_cases k i with rfl | rfl
  · exact h1
  · exact h2

omit [NeZero n] in
lemma pt_sub_n (i : Fin 2) (y : ℤ) : pt lab h i (y - n) = pt lab h i y := by
  simp [pt]

omit [NeZero n] in
/-- The arithmetic invariant after a split by agent `i` (walking to split, `G i = 0`,
`q i = R i`) at the partner's frontier, with `u ≥ 2` unexplored nodes. -/
lemma glob_split (hG : Glob n R A G q B) (i : Fin 2) (hGi : G i = 0) (hqi : q i = R i)
    (hR1 : 1 ≤ R i) (u : ℕ) (hu : u = n - 1 - R i - R (oth i)) (hu2 : 2 ≤ u) :
    Glob n R A (Function.update G (oth i) (R (oth i) + (u + 1) / 2 + 2))
      (Function.update q i (R i + u / 2)) B := by
  have hE : ∀ x y, eqv (R (oth i) + (u + 1) / 2 + 2) x y = R (oth i) + (u + 1) / 2 := by
    intro x y; simp only [eqv, quota]; split_ifs <;> omega
  have hs := hG.hsum i
  rw [hGi, eqv_zero, hqi] at hs
  have u1 : Function.update G (oth i) (R (oth i) + (u + 1) / 2 + 2) i = 0 := by
    rw [Function.update_of_ne (oth_ne i).symm, hGi]
  have u2 : Function.update q i (R i + u / 2) i = R i + u / 2 := Function.update_self _ _ _
  have u3 : Function.update q i (R i + u / 2) (oth i) = q (oth i) :=
    Function.update_of_ne (oth_ne i) _ _
  have u4 : Function.update G (oth i) (R (oth i) + (u + 1) / 2 + 2) (oth i) =
      R (oth i) + (u + 1) / 2 + 2 := Function.update_self _ _ _
  have hA0 := hG.hA
  refine ⟨hG.hR, hG.hA, fin2_forall i ?_ ?_, fin2_forall i ?_ ?_, fin2_forall i ?_ ?_,
    fin2_forall i ?_ ?_, fin2_forall i ?_ ?_⟩
  all_goals simp only [u1, u2, u3, u4, oth_oth, hE, eqv_zero]
  all_goals first | omega | (intro; omega)

/-! ### The walk to the partner's frontier, and the split -/

/-- The walk to split goes on (inside its own part, or across a safe link of the partner). -/
lemma case_go_on (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .go)
    (hc : (c.state i).d < (c.state i).R ∨ (c.board (c.pos i)).mark (oth i) = 2) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA0, hG0, hqR, hR1, hd1, hd2⟩ := (hI.ag i).hgo hm
  have ht : tgt (c.state i) = (Rof c i : ℤ) - (c.state i).d := by simp [tgt, hm, Rof]
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with d := (c.state i).d + 1 }, c.board (c.pos i),
        .go (port (c.state i) (c.entry i) false)) := by
    simp only [actD, hm, hid]; rw [if_pos hc]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) false hid hx hen
    (fun h0 => (entry_some hn (by rw [hm]; simp) hen h0).elim)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  have hRo := hI.glob.hR (oth i)
  have hRi := hI.glob.hR i
  have hbs := bsum lab h b hb i
  have hA := hI.glob.hA (oth i)
  -- the next node is still explored
  have hd3 : (c.state i).d + 1 ≤ (c.state i).R + Rof c (oth i) := by
    rcases hc with hc | hc
    · omega
    · by_contra hcon
      have hdR : (c.state i).R ≤ (c.state i).d := by omega
      have hxL : c.pos i = pt lab h i (-(((c.state i).d - (c.state i).R : ℕ) : ℤ)) := by
        rw [hx, ht]; congr 1; push_cast [Nat.cast_sub hdR]; simp only [Rof]; ring
      rw [hxL, hI.board, boardOf_mark_neg lab h _ _ _ i (by have := hlt (oth i); simp only [Rof] at this hd2; omega)] at hc
      split_ifs at hc <;> omega
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c) (Gof lab h c) rfl rfl
    (fun k => by have := hlt k; omega)
    (by rw [Function.update_eq_self]; exact hI.board) rfl (fun _ => rfl) le_rfl ?_
    (by rw [show (c.state i).q = qof c i from rfl, Function.update_eq_self]; exact hI.glob) ?_
  · simp only [afterAct_go]
    refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by simp [hm] at h'),
      (fun h' => by simp [hm] at h'), (fun h' => by simp [hm] at h'),
      fun _ => ⟨hA0, hG0, hqR, hR1, by dsimp only; omega, by dsimp only; omega⟩,
      (fun h' => by simp [hm] at h'), (fun h' => by cases h'), (fun _ h' => by cases h')⟩
    cases h'
    refine ⟨?_, ?_⟩
    · rw [hx, ht]; simp only [tgt, arr, sgn, Rof, hm]; push_cast; ring_nf
    · rw [hp]; simp only [tgt, sgn, Rof, hm]; push_cast; ring_nf
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (fun h' => not_both_go hn hb hI i ⟨hm, h'.2⟩),
      Psi_sym hn hb hI i]
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, actv, hs,
      hm, ite_true]
    simp only [qof, Rof] at *
    omega

/-- At the partner's frontier with one unexplored node: it is the black hole; write the final
message for the partner and stop. -/
lemma case_go_stop (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .go)
    (hc : ¬ ((c.state i).d < (c.state i).R ∨ (c.board (c.pos i)).mark (oth i) = 2))
    (hu : n - 1 - (c.state i).R - ((c.state i).d - (c.state i).R) ≤ 1) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA0, hG0, hqR, hR1, hd1, hd2⟩ := (hI.ag i).hgo hm
  have ht : tgt (c.state i) = (Rof c i : ℤ) - (c.state i).d := by simp [tgt, hm, Rof]
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      (c.state i, ⟨(c.board (c.pos i)).mark, Function.update (c.board (c.pos i)).msg (oth i) 1⟩,
        .stop [port (c.state i) (c.entry i) false]) := by
    simp only [actD, hm, hid]; rw [if_neg hc, if_pos hu]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) false hid hx hen
    (fun h0 => (entry_some hn (by rw [hm]; simp) hen h0).elim)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  have hRo := hI.glob.hR (oth i)
  have hRi := hI.glob.hR i
  have hbs := bsum lab h b hb i
  have hA := hI.glob.hA (oth i)
  have hsum := hI.glob.hsum i
  rw [hG0, eqv_zero] at hsum
  have hjgo : (c.state (oth i)).mode ≠ .go := fun h' => not_both_go hn hb hI i ⟨hm, h'⟩
  push Not at hc
  obtain ⟨hdR, hmk⟩ := hc
  have hxL : c.pos i = pt lab h i (-(((c.state i).d - (c.state i).R : ℕ) : ℤ)) := by
    rw [hx, ht]; congr 1; push_cast [Nat.cast_sub hdR]; simp only [Rof]; ring
  rw [hxL, hI.board, boardOf_mark_neg lab h _ _ _ i (by have := hlt (oth i); simp only [Rof] at this hd2; divide_omega)] at hmk
  have hL : (c.state i).d - (c.state i).R = Rof c (oth i) := by
    split_ifs at hmk with h1 h2
    · exact absurd rfl hmk
    · exact h2
    · simp only [Rof] at *; divide_omega
  simp only [qof, Rof] at *
  -- the black hole is the next node on the partner's side
  have hbj : β lab h b (oth i) = (c.state (oth i)).R + 1 := by divide_omega
  have hxj : c.pos i = pt lab h (oth i) (Rof c (oth i)) := by
    rw [hxL, hL, pt_neg, pt_nat] <;> rfl
  have hbb : (RN hn lab).nbr (c.pos i) (port (c.state i) (c.entry i) false) = b := by
    rw [hp, ← pt_beta lab h b i, ← pt_sub_n i (β lab h b i : ℤ)]
    congr 1
    simp only [sgn, Bool.false_eq_true, ite_false]
    have : ((β lab h b i : ℕ) : ℤ) = n - ((β lab h b (oth i) : ℕ) : ℤ) := by divide_omega
    rw [this, hbj]; push_cast; divide_omega
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c)
    (Function.update (Gof lab h c) (oth i) 1) rfl rfl (fun k => by have := hlt k; divide_omega) ?_ rfl
    (fun h' => absurd h' hjgo) le_rfl ?_ ?_ ?_
  · rw [hxj, hI.board]
    exact boardOf_set_msg lab h _ _ _ (oth i) (by have := hlt (oth i); divide_omega) 1
  · simp only [afterAct_stop, Function.update_of_ne (oth_ne i).symm]
    exact ((hI.ag i).mono hn lab h b (fun _ => rfl) le_rfl).toDone hn _
      (by rw [follow_one, hbb])
  · rw [show (c.state i).q = qof c i from rfl, Function.update_eq_self]
    refine glob_upd hI.glob (oth i) _ _ _ _ (by rw [oth_oth]) (by rw [oth_oth])
      (by rw [oth_oth, Function.update_of_ne (oth_ne i).symm]) (by rw [oth_oth])
      (hI.glob.hR _) (hI.glob.hA _) ?_ ?_ ?_ ?_ ?_
    all_goals simp only [Function.update_self, eqv, ite_true]
    · divide_omega
    · divide_omega
    · intro; divide_omega
    · have := hI.glob.hsum (oth i)
      rw [oth_oth, hG0, eqv_zero] at this
      simp only [qof, Rof, eqv] at this ⊢
      divide_omega
    · intro; divide_omega
  · right
    refine ⟨⟨_, rfl⟩, ?_⟩
    rw [PsiV_upd _ _ i _ _ _ _ _ (fun h' => hjgo h'.2), Psi_sym hn hb hI i]
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_stop, actv, hs,
      hm, ite_true, Function.update_of_ne (oth_ne i).symm]
    have hEj : eqv (Gof lab h c (oth i)) (c.state (oth i)).q (Rof c (oth i)) =
        Rof c (oth i) + 1 := by simp only [qof, Rof] at *; divide_omega
    simp only [eqv, ite_true] at hEj ⊢
    simp only [qof, Rof] at *
    rw [hEj]
    divide_omega

/-- At the partner's frontier with `u ≥ 2` unexplored nodes: split them, write the partner's
new quota, and walk back. -/
lemma case_go_split (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) (hm : (c.state i).mode = .go)
    (hc : ¬ ((c.state i).d < (c.state i).R ∨ (c.board (c.pos i)).mark (oth i) = 2))
    (hu : ¬ n - 1 - (c.state i).R - ((c.state i).d - (c.state i).R) ≤ 1) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  have hid := (hI.ag i).hid
  obtain ⟨hx, hen⟩ := (hI.ag i).hhere hs
  obtain ⟨hA0, hG0, hqR, hR1, hd1, hd2⟩ := (hI.ag i).hgo hm
  have ht : tgt (c.state i) = (Rof c i : ℤ) - (c.state i).d := by simp [tgt, hm, Rof]
  have hact : actD n (c.state i) (c.entry i) (c.board (c.pos i)) =
      ({ c.state i with
          mode := if (c.state i).d = 1 then .atF else .back,
          q := (c.state i).R + (n - 1 - (c.state i).R - ((c.state i).d - (c.state i).R)) / 2,
          d := (c.state i).d - 1 },
        ⟨(c.board (c.pos i)).mark, Function.update (c.board (c.pos i)).msg (oth i)
          (((c.state i).d - (c.state i).R) +
            (n - 1 - (c.state i).R - ((c.state i).d - (c.state i).R) + 1) / 2 + 2)⟩,
        .go (port (c.state i) (c.entry i) true)) := by
    simp only [actD, hm, hid]; rw [if_neg hc, if_neg hu]
  have hp := port_ok hn i (c.state i) (c.pos i) (c.entry i) true hid hx hen (fun _ => rfl)
  rw [ht] at hp
  have hlt := R_lt hn hb hI
  have hRo := hI.glob.hR (oth i)
  have hRi := hI.glob.hR i
  have hbs := bsum lab h b hb i
  have hA := hI.glob.hA (oth i)
  have hsum := hI.glob.hsum i
  rw [hG0, eqv_zero] at hsum
  have hjgo : (c.state (oth i)).mode ≠ .go := fun h' => not_both_go hn hb hI i ⟨hm, h'⟩
  push Not at hc
  obtain ⟨hdR, hmk⟩ := hc
  have hxL : c.pos i = pt lab h i (-(((c.state i).d - (c.state i).R : ℕ) : ℤ)) := by
    rw [hx, ht]; congr 1; push_cast [Nat.cast_sub hdR]; simp only [Rof]; ring
  rw [hxL, hI.board, boardOf_mark_neg lab h _ _ _ i (by have := hlt (oth i); simp only [Rof] at this hd2; divide_omega)] at hmk
  have hL : (c.state i).d - (c.state i).R = Rof c (oth i) := by
    split_ifs at hmk with h1 h2
    · exact absurd rfl hmk
    · exact h2
    · simp only [Rof] at *; divide_omega
  have hxj : c.pos i = pt lab h (oth i) (Rof c (oth i)) := by
    rw [hxL, hL, pt_neg, pt_nat] <;> rfl
  rw [hL] at hact hu
  set u := n - 1 - (c.state i).R - Rof c (oth i) with hudef
  clear_value u
  have hu2 : 2 ≤ u := by divide_omega
  have hglob := glob_split hI.glob i hG0 hqR hR1 u (by simp only [Rof]; divide_omega) hu2
  refine here_core hn hb c hI i hs _ _ _ hact (Rof c) (Aof lab h c)
    (Function.update (Gof lab h c) (oth i) (Rof c (oth i) + (u + 1) / 2 + 2)) rfl rfl
    (fun k => by have := hlt k; divide_omega) ?_ rfl (fun h' => absurd h' hjgo) le_rfl ?_ ?_ ?_
  · rw [hxj, hI.board]
    exact boardOf_set_msg lab h _ _ _ (oth i) (by have := hlt (oth i); divide_omega) _
  · simp only [afterAct_go, Function.update_of_ne (oth_ne i).symm]
    by_cases hd : (c.state i).d = 1
    · refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, fun _ => hA0,
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by cases h'), (fun _ h' => by cases h')⟩
      cases h'
      refine ⟨?_, ?_⟩
      · rw [hx, ht]; simp [tgt, arr, sgn, Rof, hd]
      · rw [hp]; simp [tgt, sgn, Rof, hd]
    · refine ⟨hid, (fun h' => by cases h'), fun p' h' => ?_, (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), (fun h' => by simp [hd] at h'),
        (fun h' => by simp [hd] at h'), fun _ => ⟨hA0, by dsimp only; divide_omega, by dsimp only; divide_omega⟩,
        (fun h' => by cases h'), (fun _ h' => by cases h')⟩
      cases h'
      refine ⟨?_, ?_⟩
      · rw [hx, ht]; simp only [tgt, arr, sgn, Rof, hd, ite_false]
        congr 1; push_cast [Nat.cast_sub hd1]; ring
      · rw [hp]; simp only [tgt, sgn, Rof, hd, ite_false, ite_true]
        congr 1; push_cast [Nat.cast_sub hd1]; ring
  · exact hglob
  · left
    refine ⟨⟨_, rfl⟩, ?_⟩
    have hmode : ¬ ((if (c.state i).d = 1 then Mode.atF else Mode.back) = .go) := by
      split_ifs <;> simp
    rw [PsiV_upd _ _ i _ _ _ _ _ (fun h' => hmode h'.1), Psi_sym hn hb hI i]
    have hEj : ∀ x, eqv (Rof c (oth i) + (u + 1) / 2 + 2) x (Rof c (oth i)) =
        Rof c (oth i) + (u + 1) / 2 := by
      intro x; simp only [eqv, quota]; split_ifs <;> divide_omega
    have hEj0 := hI.glob.hsum (oth i)
    rw [oth_oth, hG0, eqv_zero] at hEj0
    have hclog : Nat.clog 2 u = Nat.clog 2 ((u + 1) / 2) + 1 := clog_half u hu2
    simp only [Function.update_self, Function.update_of_ne (oth_ne i), afterAct_go, hs,
      hm, ite_true, Function.update_of_ne (oth_ne i).symm, hEj, hmode, ite_false, hjgo, hG0,
      eqv_zero]
    simp only [qof, Rof] at *
    have e1 : eqv (Gof lab h c (oth i)) (c.state (oth i)).q (c.state (oth i)).R -
        (c.state (oth i)).R = u := by divide_omega
    have e2 : (c.state i).R + u / 2 - (c.state i).R = u / 2 := by divide_omega
    have e3 : (c.state (oth i)).R + (u + 1) / 2 - (c.state (oth i)).R = (u + 1) / 2 := by divide_omega
    rw [e1, e2, e3, hclog, max_eq_right (show u / 2 ≤ (u + 1) / 2 by omega)]
    have hdn : (c.state i).d ≤ n := by omega
    by_cases hd : (c.state i).d = 1
    · simp only [actv, hd, hm, ite_true]
      simp only [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [actv, hd, hm, ite_false]
      simp only [Nat.mul_add, Nat.mul_one]
      omega

/-! ### Arrivals -/

/-- Where an agent heads is not the black hole, except at the end of a probe into it. -/
lemma tgt_ne_b (hb : b ≠ h) {c : Cfg n} (hI : Inv hn lab h b c) (i : Fin 2)
    (hnb : ¬ ((c.state i).mode = .probe ∧ β lab h b i = (c.state i).R + 1)) (hst : c.status i ≠ .dead)
    (hst' : ∀ o, c.status i ≠ .done o) :
    pt lab h i (tgt (c.state i)) ≠ b := by
  have hRi := hI.glob.hR i
  have hRo := hI.glob.hR (oth i)
  have hbs := bsum lab h b hb i
  simp only [Rof] at hRi hRo
  have H := hI.ag i
  apply pt_ne_b lab h b hb i
  · cases hm : (c.state i).mode <;> simp only [tgt, hm]
    · omega
    · omega
    · omega
    · have := (H.hgo hm).2.2.2.2.2; simp only [Rof] at this; omega
    · have := (H.hback hm).2.2; simp only [Rof] at this; omega
  · cases hm : (c.state i).mode <;> simp only [tgt, hm]
    · omega
    · have : (c.state i).R + 1 ≠ β lab h b i := fun h' => hnb ⟨hm, h'.symm⟩
      omega
    · omega
    · have := (H.hgo hm).2.2.2.2.1; omega
    · have := (H.hback hm).2.1; omega

omit [NeZero n] in
/-- The potential does not grow when only the status of agent `i` changes, with no more
moves left in its task. -/
lemma psi_le_of (c c' : Cfg n) (i : Fin 2) (hst : c'.state = c.state) (hbd : c'.board = c.board)
    (hsto : c'.status (oth i) = c.status (oth i))
    (ha : actv n (c.state i) (c'.status i) ≤ actv n (c.state i) (c.status i)) :
    Psi lab h c' ≤ Psi lab h c := by
  have hR : Rof c' = Rof c := by funext k; simp [Rof, hst]
  have hA : Aof lab h c' = Aof lab h c := by funext k; simp only [Aof, hR, hbd]
  have hG : Gof lab h c' = Gof lab h c := by funext k; simp only [Gof, hR, hbd]
  unfold Psi PsiV
  rw [hR, hA, hG, hst]
  have e1 := sum2 (fun k => actv n (c.state k) (c'.status k)) i
  have e2 := sum2 (fun k => actv n (c.state k) (c.status k)) i
  rw [e1, e2, hsto]
  omega

/-- **An arrival**: into the black hole only at the end of a probe into it. -/
lemma case_transit (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2) (p : Fin 2)
    (hs : c.status i = .transit p) :
    Inv hn lab h b (step (RN hn lab) b (divideProtocol n) c (i, true)) ∧
      Psi lab h (step (RN hn lab) b (divideProtocol n) c (i, true)) ≤ Psi lab h c ∧
      ((step (RN hn lab) b (divideProtocol n) c (i, true)).status i = .here ∨
        (step (RN hn lab) b (divideProtocol n) c (i, true)).status i = .dead) := by
  obtain ⟨hx, hnb⟩ := (hI.ag i).htr p hs
  have H := hI.ag i
  rw [step_transit _ _ _ c i p hs]
  unfold arriveStep
  by_cases hB : (RN hn lab).nbr (c.pos i) p = b
  · rw [if_pos hB]
    have hpr : (c.state i).mode = .probe ∧ β lab h b i = (c.state i).R + 1 := by
      by_contra hcon
      exact tgt_ne_b hn hb hI i hcon (by rw [hs]; simp) (fun o => by rw [hs]; simp)
        (hnb ▸ hB)
    refine ⟨⟨hI.board, fin2_forall i ?_ ?_, hI.glob⟩, ?_, Or.inr (by simp)⟩
    · simp only [Function.update_self]
      exact { H with
        hhere := fun h' => by cases h'
        htr := fun _ h' => by cases h'
        hprobe := fun hm => ⟨(H.hprobe hm).1, fun h' => by cases h'⟩
        hdead := fun _ => hpr
        hdone := fun _ h' => by cases h' }
    · simp only [Function.update_of_ne (oth_ne i)]; exact hI.ag (oth i)
    · exact psi_le_of c _ i rfl rfl (by simp [Function.update_of_ne (oth_ne i)])
        (by simp [actv])
  · rw [if_neg hB]
    refine ⟨⟨hI.board, fin2_forall i ?_ ?_, hI.glob⟩, ?_, Or.inl (by simp)⟩
    · simp only [Function.update_self]
      exact { H with
        hhere := fun _ => ⟨hnb, Or.inr ⟨_, rfl, by rw [nbr_rev_pt hn lab]; exact hx⟩⟩
        htr := fun _ h' => by cases h'
        hprobe := fun hm => ⟨(H.hprobe hm).1, fun _ => by
          have hR := hI.glob.hR i
          simp only [Rof] at hR
          have : (c.state i).R + 1 ≠ β lab h b i := by
            intro h'
            apply hB
            rw [hnb]
            have := pt_beta lab h b i
            rw [← h'] at this
            simp only [tgt, hm]; push_cast at this ⊢; exact this
          omega⟩
        hdead := fun h' => by cases h'
        hdone := fun _ h' => by cases h' }
    · simp only [Function.update_of_ne (oth_ne i)]; exact hI.ag (oth i)
    · exact psi_le_of c _ i rfl rfl (by simp [Function.update_of_ne (oth_ne i)])
        (by simp [actv, hs])

/-! ### One event -/

/-- Every action of an agent achieves `GoodH`. -/
lemma here_good (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (i : Fin 2)
    (hs : c.status i = .here) :
    GoodH hn lab h b c (step (RN hn lab) b (divideProtocol n) c (i, true)) i := by
  cases hm : (c.state i).mode
  · by_cases hg : Gof lab h c i = 1
    · exact case_atF_stop hn hb c hI i hs hm hg
    · by_cases hl : Rof c i < quota (Gof lab h c i) (qof c i)
      · exact case_atF_probe hn hb c hI i hs hm hg hl
      · exact case_atF_go hn hb c hI i hs hm hg hl
  · exact case_probe hn hb c hI i hs hm
  · exact case_ret hn hb c hI i hs hm
  · by_cases hc : (c.state i).d < (c.state i).R ∨ (c.board (c.pos i)).mark (oth i) = 2
    · exact case_go_on hn hb c hI i hs hm hc
    · by_cases hu : n - 1 - (c.state i).R - ((c.state i).d - (c.state i).R) ≤ 1
      · exact case_go_stop hn hb c hI i hs hm hc hu
      · exact case_go_split hn hb c hI i hs hm hc hu
  · exact case_back hn hb c hI i hs hm

end Step

/-! ## Executions -/

/-- A **move** of agent `i` between two consecutive configurations: it was at a node and is
now in transit (a copy of `Assemble.BlackHole.IsMove`). -/
def IsMove {V S W : Type*} {D k : ℕ} (c c' : Config V S W D k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

/-- The number of moves made before the instant `T` (a copy of
`Assemble.BlackHole.movesBefore`). -/
noncomputable def movesBefore {V S W : Type*} {D k : ℕ} (N : Net V D) (b h : V)
    (P : Protocol S W D) (σ : ℕ → Fin k × Bool) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range T).filter (fun t =>
    IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1)).card

section Run

variable {n : ℕ} [NeZero n] (hn : 3 ≤ n) {lab : ZMod n → Fin 2} {h b : ZMod n}

/-- **One event** preserves the invariant, does not increase the potential, and decreases
it when it is a move. -/
lemma step_inv (hb : b ≠ h) (c : Cfg n) (hI : Inv hn lab h b c) (e : Fin 2 × Bool) :
    Inv hn lab h b (step (RN hn lab) b (divideProtocol n) c e) ∧
      Psi lab h (step (RN hn lab) b (divideProtocol n) c e) ≤ Psi lab h c ∧
      (IsMove c (step (RN hn lab) b (divideProtocol n) c e) e.1 →
        Psi lab h (step (RN hn lab) b (divideProtocol n) c e) + 1 ≤ Psi lab h c) := by
  obtain ⟨i, x⟩ := e
  cases x with
  | false =>
    simp only [step_false]
    exact ⟨hI, le_rfl, fun ⟨h1, p, h2⟩ => by rw [h1] at h2; cases h2⟩
  | true =>
    cases hs : c.status i with
    | here =>
      obtain ⟨hI', hP⟩ := here_good hn hb c hI i hs
      rcases hP with ⟨_, hP⟩ | ⟨⟨o, ho⟩, hP⟩
      · exact ⟨hI', by omega, fun _ => hP⟩
      · exact ⟨hI', hP, fun ⟨_, p, h2⟩ => by simp only at h2; rw [ho] at h2; cases h2⟩
    | transit p =>
      obtain ⟨hI', hP, -⟩ := case_transit hn hb c hI i p hs
      exact ⟨hI', hP, fun ⟨h1, _⟩ => by simp only at h1; rw [hs] at h1; cases h1⟩
    | dead =>
      rw [step_dead _ _ _ c i hs]
      exact ⟨hI, le_rfl, fun ⟨h1, _⟩ => by simp only at h1; rw [hs] at h1; cases h1⟩
    | done o =>
      rw [step_done _ _ _ c i o hs]
      exact ⟨hI, le_rfl, fun ⟨h1, _⟩ => by simp only at h1; rw [hs] at h1; cases h1⟩

lemma init_state (i : Fin 2) :
    (init (k := 2) (divideProtocol n) h : Cfg n).state i = st0 n i := by
  have hid : (⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp [init, divideProtocol, hid]

/-- The invariant holds at the start. -/
lemma inv_init (hb : b ≠ h) : Inv hn lab h b (init (k := 2) (divideProtocol n) h) := by
  have hR : Rof (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Rof, init_state, st0]
  have hA : Aof lab h (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Aof, init, divideProtocol]
  have hG : Gof lab h (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Gof, init, divideProtocol]
  have hq : qof (init (k := 2) (divideProtocol n) h : Cfg n) =
      fun k => if k.val = 0 then (n - 1) / 2 else n - 1 - (n - 1) / 2 := by
    funext k; simp [qof, init_state, st0]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [hR, hA, hG]
    funext x
    simp only [boardOf]
    refine WB.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [init, divideProtocol]
  · rw [hA, hG, hR, init_state]
    refine ⟨rfl, fun _ => ⟨by simp [init, tgt, st0], Or.inl ⟨rfl, rfl, rfl⟩⟩,
      fun _ h' => by simp [init] at h', fun _ => rfl, fun h' => by simp [st0] at h',
      fun h' => by simp [st0] at h', fun h' => by simp [st0] at h', fun h' => by simp [st0] at h',
      fun h' => by simp [init] at h', fun _ h' => by simp [init] at h'⟩
  · rw [hR, hA, hG, hq]
    have hp := fun k => bh_pos lab h b hb k
    refine ⟨fun k => hp k, fun k => by simp, fun k => by simp, fun k => ?_, fun k => by simp,
      fun k => ?_, fun k => by simp⟩
    · fin_cases k <;> simp [eqv_zero] <;> omega
    · fin_cases k <;> simp [eqv_zero, oth] <;> omega

/-- The invariant holds along every execution. -/
lemma inv_run (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, Inv hn lab h b (run (RN hn lab) b h (divideProtocol n) σ t)
  | 0 => inv_init hn hb
  | t + 1 => (step_inv hn hb _ (inv_run hb σ t) (σ t)).1

/-- **The moves are paid for by the potential.** -/
lemma moves_le (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (T : ℕ) :
    movesBefore (RN hn lab) b h (divideProtocol n) σ T +
        Psi lab h (run (RN hn lab) b h (divideProtocol n) σ T) ≤
      Psi lab h (run (RN hn lab) b h (divideProtocol n) σ 0) := by
  classical
  induction T with
  | zero => simp [movesBefore]
  | succ T ih =>
    obtain ⟨-, hle, hmv⟩ := step_inv hn hb _ (inv_run hn hb σ T) (σ T)
    have hst : run (RN hn lab) b h (divideProtocol n) σ (T + 1) =
        step (RN hn lab) b (divideProtocol n) (run (RN hn lab) b h (divideProtocol n) σ T)
          (σ T) := rfl
    unfold movesBefore at ih ⊢
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hm
    · rw [Finset.card_insert_of_notMem (by simp)]
      rw [← hst] at hmv hle
      have := hmv hm
      omega
    · rw [← hst] at hle
      omega

/-- The agent has stopped or died. -/
def Term (st : Status 2) : Prop := st = .dead ∨ ∃ o, st = .done o

/-- `1` when the agent stands at a node. -/
def kap (st : Status 2) : ℕ := if st = .here then 1 else 0

lemma step_not_mine (c : Cfg n) (e : Fin 2 × Bool) (i : Fin 2) (he : e ≠ (i, true)) :
    (step (RN hn lab) b (divideProtocol n) c e).status i = c.status i := by
  by_cases hi : i = e.1
  · obtain ⟨j, x⟩ := e
    simp only at hi
    subst hi
    cases x with
    | false => simp
    | true => exact absurd rfl he
  · exact (step_other (RN hn lab) b (divideProtocol n) c e i hi).2.1

/-- **Progress**: unless agent `i` has stopped or died, its events are paid for by the
potential: at most two events per move. -/
lemma live (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (i : Fin 2) :
    ∀ t, Term ((run (RN hn lab) b h (divideProtocol n) σ t).status i) ∨
      count σ i t + 2 * Psi lab h (run (RN hn lab) b h (divideProtocol n) σ t) ≤
        2 * Psi lab h (run (RN hn lab) b h (divideProtocol n) σ 0) +
          kap ((run (RN hn lab) b h (divideProtocol n) σ t).status i) := by
  intro t
  induction t with
  | zero => right; simp [count, kap, init]
  | succ t ih =>
    have hI := inv_run hn (lab := lab) hb σ t
    set c := run (RN hn lab) b h (divideProtocol n) σ t with hc
    have hst : run (RN hn lab) b h (divideProtocol n) σ (t + 1) =
        step (RN hn lab) b (divideProtocol n) c (σ t) := rfl
    rw [hst, count_succ]
    obtain ⟨-, hle, -⟩ := step_inv hn hb c hI (σ t)
    by_cases he : σ t = (i, true)
    · rw [if_pos he, he]
      rw [he] at hle
      rcases ih with ht | ih
      · left
        rcases ht with hd | ⟨o, ho⟩
        · exact Or.inl (step_dead_stable _ _ _ c _ i hd)
        · exact Or.inr ⟨o, (step_done_stable _ _ _ c _ i o ho).1⟩
      · cases hs : c.status i with
        | here =>
          obtain ⟨-, hP⟩ := here_good hn hb c hI i hs
          rcases hP with ⟨⟨p, hp⟩, hP⟩ | ⟨⟨o, ho⟩, -⟩
          · right
            rw [hp]
            simp only [kap, hs, ite_true, reduceCtorEq, ite_false] at ih ⊢
            omega
          · exact Or.inl (Or.inr ⟨o, ho⟩)
        | transit p =>
          obtain ⟨-, -, hh | hd⟩ := case_transit hn hb c hI i p hs
          · right
            rw [hh]
            simp only [kap, hs, ite_true, reduceCtorEq, ite_false] at ih ⊢
            omega
          · exact Or.inl (Or.inl hd)
        | dead => exact Or.inl (Or.inl (step_dead_stable _ _ _ c _ i hs))
        | done o => exact Or.inl (Or.inr ⟨o, (step_done_stable _ _ _ c _ i o hs).1⟩)
    · rw [if_neg he, step_not_mine hn c (σ t) i he]
      rcases ih with ht | ih
      · exact Or.inl ht
      · right; omega

/-- **At most one agent dies**: the two probed nodes lie in the two disjoint assignments. -/
lemma not_both_dead (hb : b ≠ h) {c : Cfg n} (hI : Inv hn lab h b c) :
    ¬ (c.status 0 = .dead ∧ c.status (oth 0) = .dead) := by
  rintro ⟨h0, h1⟩
  obtain ⟨m0, b0⟩ := (hI.ag 0).hdead h0
  obtain ⟨m1, b1⟩ := (hI.ag (oth 0)).hdead h1
  have a0 := hI.glob.hact 0 ((hI.ag 0).hprobe m0).1
  have a1 := hI.glob.hact (oth 0) ((hI.ag (oth 0)).hprobe m1).1
  have hs := hI.glob.hsum 0
  have := bsum lab h b hb 0
  simp only [Rof] at a0 a1 hs
  omega

/-- The potential at the start: `3 (n - 1) + 2 n (1 + ⌈log₂ ⌈(n-1)/2⌉⌉)`, at most
`2 n ⌊log₂ n⌋ + 5 n`. -/
lemma psi_init_le :
    Psi lab h (init (k := 2) (divideProtocol n) h : Cfg n) ≤ 2 * n * Nat.log 2 n + 5 * n := by
  have hR : Rof (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Rof, init_state, st0]
  have hA : Aof lab h (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Aof, init, divideProtocol]
  have hG : Gof lab h (init (k := 2) (divideProtocol n) h : Cfg n) = fun _ => 0 := by
    funext k; simp [Gof, init, divideProtocol]
  unfold Psi PsiV
  rw [hR, hA, hG]
  simp [init, divideProtocol, st0, actv, eqv_zero, Fv]
  have hmax : max ((n - 1) / 2) (n - 1 - (n - 1) / 2) ≤ 2 ^ Nat.log 2 n := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    rw [pow_succ] at this
    have : max ((n - 1) / 2) (n - 1 - (n - 1) / 2) ≤ n - 1 - (n - 1) / 2 := by
      rw [max_le_iff]; omega
    omega
  have hc := Nat.mul_le_mul_left (2 * n) (Nat.clog_le_of_le_pow hmax)
  have : 2 * n * (1 + Nat.clog 2 (max ((n - 1) / 2) (n - 1 - (n - 1) / 2))) =
      2 * n + 2 * n * Nat.clog 2 (max ((n - 1) / 2) (n - 1 - (n - 1) / 2)) := by ring
  omega

end Run

/-! ## The theorems -/

/-- **DIVIDE locates the black hole with `O(n log n)` moves** ([Dobrev2007Ring], Theorem 2,
in its symmetric form): on every ring of `n ≥ 3` nodes, whatever its port labelling, the home
base and the black hole `b ≠ h`, against every fair schedule, the two agents reach a solved
configuration, and the number of moves made before it — indeed at any instant — is at most
`2 n ⌊log₂ n⌋ + 5 n`. -/
theorem divide_moves (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n) (hb : b ≠ h)
    (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, Solved (RN hn lab) b (run (RN hn lab) b h (divideProtocol n) σ T) ∧
      movesBefore (RN hn lab) b h (divideProtocol n) σ T ≤ 2 * n * Nat.log 2 n + 5 * n := by
  haveI : NeZero n := ⟨by omega⟩
  set M := Psi lab h (run (RN hn lab) b h (divideProtocol n) σ 0) with hM
  obtain ⟨t₀, h₀⟩ := count_unbounded σ hσ 0 (2 * M + 2)
  obtain ⟨t₁, h₁⟩ := count_unbounded σ hσ 1 (2 * M + 2)
  refine ⟨max t₀ t₁, ?_, ?_⟩
  · set T := max t₀ t₁
    have hc : ∀ i : Fin 2, 2 * M + 2 ≤ count σ i T := by
      intro i
      fin_cases i
      · exact h₀.trans (count_mono σ 0 (le_max_left _ _))
      · exact h₁.trans (count_mono σ 1 (le_max_right _ _))
    have hI := inv_run hn (lab := lab) hb σ T
    have hterm : ∀ i, Term ((run (RN hn lab) b h (divideProtocol n) σ T).status i) := by
      intro i
      refine (live hn hb σ i T).resolve_right ?_
      intro hl
      have := hc i
      have : kap ((run (RN hn lab) b h (divideProtocol n) σ T).status i) ≤ 1 := by
        unfold kap; split_ifs <;> omega
      omega
    have halive : ∃ i, Alive (run (RN hn lab) b h (divideProtocol n) σ T) i := by
      by_contra hcon
      push Not at hcon
      exact not_both_dead hn hb hI ⟨not_not.mp (hcon 0), not_not.mp (hcon (oth 0))⟩
    refine ⟨halive, fun i hi => ?_⟩
    rcases hterm i with hd | ⟨o, ho⟩
    · exact absurd hd hi
    · exact ⟨o, ho, (hI.ag i).hdone o ho⟩
  · have h1 := moves_le hn (lab := lab) hb σ (max t₀ t₁)
    have h2 : M ≤ 2 * n * Nat.log 2 n + 5 * n := psi_init_le
    omega

/-- **Two agents running DIVIDE solve black hole search on every labelled ring.** -/
theorem divide_solves (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)
    (hb : b ≠ h) : Solves (ringL n hn lab) h b (divideProtocol n) 2 := by
  refine ⟨by norm_num, fun σ hσ => ?_⟩
  obtain ⟨T, hT, -⟩ := divide_moves n hn lab h b hb σ hσ
  exact ⟨T, hT⟩

/-! ## The coded protocol -/

/-- The code of a task. -/
def Mode.code : Mode → ℕ
  | .atF => 0
  | .probe => 1
  | .ret => 2
  | .go => 3
  | .back => 4

/-- Decoding a task. -/
def Mode.decode : ℕ → Mode
  | 0 => .atF
  | 1 => .probe
  | 2 => .ret
  | 3 => .go
  | _ => .back

lemma Mode.decode_code (m : Mode) : Mode.decode m.code = m := by cases m <;> rfl

/-- The code of a state. -/
def encS (s : St) : ℕ :=
  Nat.pair s.id.val (Nat.pair s.mode.code (Nat.pair s.R (Nat.pair s.q s.d)))

/-- Decoding a state. -/
def decS (k : ℕ) : St :=
  ⟨⟨k.unpair.1 % 2, Nat.mod_lt _ (by norm_num)⟩, Mode.decode k.unpair.2.unpair.1,
    k.unpair.2.unpair.2.unpair.1, k.unpair.2.unpair.2.unpair.2.unpair.1,
    k.unpair.2.unpair.2.unpair.2.unpair.2⟩

lemma decS_encS (s : St) : decS (encS s) = s := by
  obtain ⟨⟨i, hi⟩, m, R, q, d⟩ := s
  simp [encS, decS, Nat.unpair_pair, Nat.mod_eq_of_lt hi, Mode.decode_code]

/-- The code of a whiteboard. -/
def encW (w : WB) : ℕ := Nat.pair (Nat.pair (w.mark 0) (w.mark 1)) (Nat.pair (w.msg 0) (w.msg 1))

/-- Decoding a whiteboard. -/
def decW (k : ℕ) : WB :=
  ⟨fun j => if j.val = 0 then k.unpair.1.unpair.1 else k.unpair.1.unpair.2,
   fun j => if j.val = 0 then k.unpair.2.unpair.1 else k.unpair.2.unpair.2⟩

lemma decW_encW (w : WB) : decW (encW w) = w := by
  refine WB.ext (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases j <;>
    simp [encW, decW, Nat.unpair_pair]

/-- **DIVIDE with states and whiteboards coded by natural numbers.** -/
def divideProtocolCoded (n : ℕ) : Protocol ℕ ℕ 2 :=
  codeProtocol (divideProtocol n) encS decS encW decW

/-- **The coded DIVIDE: correctness and the move bound** `2 n ⌊log₂ n⌋ + 5 n`. -/
theorem divide_coded_moves (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)
    (hb : b ≠ h) (σ : ℕ → Fin 2 × Bool) (hσ : Fair σ) :
    ∃ T, Solved (RN hn lab) b (run (RN hn lab) b h (divideProtocolCoded n) σ T) ∧
      movesBefore (RN hn lab) b h (divideProtocolCoded n) σ T ≤ 2 * n * Nat.log 2 n + 5 * n := by
  obtain ⟨T, hT, hm⟩ := divide_moves n hn lab h b hb σ hσ
  have hr : ∀ t, run (RN hn lab) b h (divideProtocolCoded n) σ t =
      codeConfig encS encW (run (RN hn lab) b h (divideProtocol n) σ t) :=
    fun t => run_code _ _ _ _ _ decS_encS decW_encW _ _ _ _ t
  refine ⟨T, by rw [hr]; exact hT, ?_⟩
  have heq : movesBefore (RN hn lab) b h (divideProtocolCoded n) σ T =
      movesBefore (RN hn lab) b h (divideProtocol n) σ T := by
    classical
    unfold movesBefore
    congr 1
    apply Finset.filter_congr
    intro t _
    rw [hr, hr]
    rfl
  rw [heq]; exact hm

/-- **The coded DIVIDE solves every labelled ring.** -/
theorem divide_coded_solves (n : ℕ) (hn : 3 ≤ n) (lab : ZMod n → Fin 2) (h b : ZMod n)
    (hb : b ≠ h) : Solves (ringL n hn lab) h b (divideProtocolCoded n) 2 :=
  solves_code _ _ _ _ _ decS_encS decW_encW _ h b (divide_solves n hn lab h b hb)

end MobilityMatters.Papers.BlackHoleRingDivide
