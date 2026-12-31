module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.DynamicWhiteboards
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Black hole search, `dynamic-whiteboards`: three agents fail ([Kaur2026Dynamic], Theorem 4.1, `μ = 1`)

Hub task 6382.  Model `Models.model_dynamic_whiteboards` (engine `Assemble/BlackHoleDynamic.lean`):
synchronous rounds, at most one missing edge per round, whiteboards, blind agents, co-located start,
the agents know the port bound but neither the graph nor its size; goal = some agent terminates with
a path to the black hole and every agent that terminates outputs such a path.

| source | Lean name | status |
|---|---|---|
| [Kaur2026Dynamic] Theorem 4.1 (p. 21) with `f = 1`: the row `lb_Kaur2026Dynamic_dynamic_whiteboards_0` | `obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0` | PROVED (uniform statement; proof differs from the paper's, see below) |
| the same for one program: at most three agents do not solve both `K_3` and the 4-ring | `three_agents_fail` | PROVED |
| non-vacuity of the row (`QuestionOn.Met`): two agents meet the goal on the admitted instance `K_3` | `row_met` | PROVED |
| `K_3` alone (oriented port labelling) is solved by two agents whose program is written for it | `two_agents_solve_K3`, `tri_ok` | PROVED (not in the paper) |
| Theorem 4.1 for `f ≥ 2` (`2f + 1` agents, `K_{f+2}`) | none | NOT STATED |

## Where the proof differs from the paper

The paper's proof (pp. 21-22) plays on `K_{f+2}` only.  In this model `K_3` alone does not give the
bound: a program that may assume the graph is the oriented `K_3` solves it with two agents
(`two_agents_solve_K3`).  An agent that comes out of the first move alive knows by elimination where
the black hole is, and if one agent is blocked while the other one should be returning, the other one
is dead.  The row is the uniform statement: one program must solve every admitted graph.  The proof
uses this and refutes a program on `K_3` (the oriented 3-ring) and the oriented 4-ring together.
Agents on them have the same views as long as they have not gone round.

## The proof

The schedule is computed from the program, by recursion on the round.

1. While only one port of the home base is tried, that edge is missing (`phase1`).  Nobody can
   terminate, since the black hole may be at either neighbour (`nostop1`).  So at a first time `T`
   both ports are tried (`exists_both`), and no edge at the home base is missing in that round.
2. Among at most three agents, either one agent waits at `T` and each port is taken by one agent, or
   nobody waits and some port `q` is taken by one agent `r` only.  Put the black hole of the 3-ring
   behind the other port: the agents that took it die, and `r` is alone at `g q`.
3. Whenever `r` tries to return, its edge is missing.  If it goes on instead, it enters the black
   hole.  While it does neither it cannot terminate (`lone_nostop`): on the 4-ring, with the edge
   between it and the home base missing for ever, the black hole may be at either of the two other
   nodes.
4. The waiting agent is blocked at the home base.  This fails only if it goes to the black hole
   in a round in which `r` tries to return (`Clash`); then it dies and `r` is left alone (`run3`).
   If this happens for one of the two choices of `q` before the waiting agent terminates, nobody
   terminates in that world (`doomed`).  Otherwise the waiting agent has the same history in both
   worlds and terminates in both with the same output, but the black holes differ.

## Declared deviations and readings

* **D6 (order of whiteboard writes).**  The engine applies writes in identifier order.  The proof
  does not use which writer wins: the histories that are compared contain the same writes in the
  same order, and the other whiteboards are never read by the agents in question.
* Agents are blind (D3): a missing edge is learnt only by a failed move.  The proof uses it.
* The agents know the port bound `D = 2` (E4), and have identifiers and unbounded memory and
  whiteboards (E2, E3): this only makes the lower bound stronger.
* Terminated agents are invisible to the others (E8): the bound is for such agents.

[Kaur2026Dynamic]: `papers/Kaur2026Dynamic.pdf`
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicWhiteboardsLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.BlackHoleModel (net follow Action NoLoops)
open MobilityMatters.Papers.BlackHoleSyncModel (SStatus SConfig mateIds writers)
open MobilityMatters.Papers.BlackHoleRingTwoAgents (oth)
open MobilityMatters.Assemble.BlackHoleDynamic
open MobilityMatters.Survey.BlackHoleSearch.Models

variable {n k : ℕ}

/-! ## The oriented ring: nodes, edges, one round -/

/-- The neighbour of the home base `0` through the port `p`: `1` or `-1`. -/
def g (p : Fin 2) : ZMod n := if p = 0 then 1 else -1

/-- The name (for `ringCut`) of the edge at the port `p` of `x`. -/
def ecut (x : ZMod n) (p : Fin 2) : ZMod n := if p = 0 then x else x - 1

/-- Removing the edge at the port `p` of `x` blocks that port. -/
theorem cut_self (x : ZMod n) (p : Fin 2) : ringCut (ecut x p) x p = true := by
  fin_cases p <;> simp [ringCut, ecut]

/-- The port `p` of the home base leads to `g p`. -/
theorem nbr_zero (hn : 3 ≤ n) (p : Fin 2) : (oring n hn).nbr 0 p = g p := by
  fin_cases p <;> simp [oring, Papers.BlackHoleRingTwoAgents.ringL, g]

/-- An edge left through `p` is entered through the other port. -/
theorem rev_eq (hn : 3 ≤ n) (x : ZMod n) (p : Fin 2) : (oring n hn).rev x p = oth p := by
  fin_cases p <;> simp [oring, Papers.BlackHoleRingTwoAgents.ringL, oth]

/-- A port is `q` or the other port. -/
theorem port_cases (p q : Fin 2) : p = q ∨ p = oth q := by
  revert p q; decide

/-- One round of blind agents with whiteboards on the oriented ring, the edge `e` missing. -/
def rd (hn : 3 ≤ n) (b e : ZMod n) (A : DProtocol ℕ 2) (c : DConfig (ZMod n) ℕ 2 k) :
    DConfig (ZMod n) ℕ 2 k :=
  dround (oring n hn) b (ringCut e) .whiteboards .blind A c

/-- The action of the agent `i` in the configuration `c`. -/
def ract (hn : 3 ≤ n) (e : ZMod n) (A : DProtocol ℕ 2) (c : DConfig (ZMod n) ℕ 2 k)
    (i : Fin k) : Action 2 :=
  (dres (oring n hn) (ringCut e) .blind A c i).2.2.2

section round
variable (hn : 3 ≤ n) (b e : ZMod n) (A : DProtocol ℕ 2) (c : DConfig (ZMod n) ℕ 2 k) (i : Fin k)

/-- An agent that is not active keeps its status in a round. -/
theorem rd_off (h : c.base.status i ≠ .here) :
    (rd hn b e A c).base.status i = c.base.status i := by
  simp [rd, dround, dmoveOf, h]

/-- An agent that is not active keeps its node in a round. -/
theorem rd_off_pos (h : c.base.status i ≠ .here) :
    (rd hn b e A c).base.pos i = c.base.pos i := by
  simp [rd, dround, dmoveOf, h]

/-- The round of an agent that waits. -/
theorem rd_wait (h : c.base.status i = .here) (ha : ract hn e A c i = .wait) :
    (rd hn b e A c).base.pos i = c.base.pos i ∧ (rd hn b e A c).base.status i = .here ∧
      (rd hn b e A c).base.entry i = c.base.entry i ∧ (rd hn b e A c).failed i = false := by
  unfold ract at ha
  simp [rd, dround, dmoveOf, h, ha, dafter]

/-- The round of an agent that terminates. -/
theorem rd_stop (h : c.base.status i = .here) {w : List (Fin 2)}
    (ha : ract hn e A c i = .stop w) :
    (rd hn b e A c).base.pos i = c.base.pos i ∧
      (rd hn b e A c).base.status i = .done w := by
  unfold ract at ha
  simp [rd, dround, dmoveOf, h, ha, dafter]

/-- The round of an agent whose move is blocked: it stays and learns that the move failed. -/
theorem rd_block (h : c.base.status i = .here) {p : Fin 2} (ha : ract hn e A c i = .go p)
    (hp : ringCut e (c.base.pos i) p = true) :
    (rd hn b e A c).base.pos i = c.base.pos i ∧ (rd hn b e A c).base.status i = .here ∧
      (rd hn b e A c).base.entry i = c.base.entry i ∧ (rd hn b e A c).failed i = true := by
  unfold ract at ha
  have hd : p.val < (oring n hn).degree (c.base.pos i) := p.isLt
  simp [rd, dround, dmoveOf, h, ha, dafter, hp, hd]

/-- The round of an agent whose move succeeds; it dies if it enters the black hole. -/
theorem rd_pass (h : c.base.status i = .here) {p : Fin 2} (ha : ract hn e A c i = .go p)
    (hp : ringCut e (c.base.pos i) p = false) :
    (rd hn b e A c).base.pos i = (oring n hn).nbr (c.base.pos i) p ∧
      (rd hn b e A c).base.status i =
        (if (oring n hn).nbr (c.base.pos i) p = b then .dead else .here) ∧
      (rd hn b e A c).base.entry i = some (oth p) ∧ (rd hn b e A c).failed i = false := by
  unfold ract at ha
  have hd : p.val < (oring n hn).degree (c.base.pos i) := p.isLt
  simp [rd, dround, dmoveOf, h, ha, dafter, hp, hd, rev_eq]

/-- The new state of an active agent. -/
theorem rd_state (h : c.base.status i = .here) :
    (rd hn b e A c).base.state i = (dres (oring n hn) (ringCut e) .blind A c i).1 := by
  simp [rd, dround, h]

/-- The whiteboard of a node without active agents does not change. -/
theorem board_idle (x : ZMod n) (h : ∀ i, c.base.status i = .here → c.base.pos i ≠ x) :
    (rd hn b e A c).base.board x = c.base.board x := by
  have : writers c.base x = [] := by
    unfold writers
    rw [List.filter_eq_nil_iff]
    intro i _
    simpa using h i
  simp [rd, dround, newBoard, this]

end round

/-! ## Cells: what a group of agents at one node lives through while it is blocked -/

/-- The part of a configuration that the agents at one node read. -/
structure Cell (k : ℕ) where
  /-- the states -/
  st : Fin k → ℕ
  /-- the last move failed -/
  fl : Fin k → Bool
  /-- the entry ports -/
  en : Fin k → Option (Fin 2)
  /-- the whiteboard -/
  bd : ℕ

/-- The view of `i` in a cell whose agents are those of `s`. -/
def cview (s : Fin k → Bool) (z : Cell k) (i : Fin k) : DView ℕ 2 :=
  ⟨2, z.bd, z.en i, ((List.finRange k).filter (fun j => decide (j ≠ i ∧ s j = true))).map z.st,
    z.fl i, fun _ => true, 1⟩

/-- The result of the rule of `i` in a cell. -/
def cact (A : DProtocol ℕ 2) (s : Fin k → Bool) (z : Cell k) (i : Fin k) :
    ℕ × ℕ × PebOp × Action 2 := A.act (z.st i) (cview s z i)

/-- The action is a move. -/
def goes : Action 2 → Bool
  | .go _ => true
  | _ => false

/-- One round of a cell in which every move fails. -/
def cstep (A : DProtocol ℕ 2) (s : Fin k → Bool) (z : Cell k) : Cell k where
  st i := (cact A s z i).1
  fl i := goes (cact A s z i).2.2.2
  en := z.en
  bd := match ((List.finRange k).filter s).getLast? with
    | none => z.bd
    | some j => (cact A s z j).2.1

/-- The cell after `u` rounds. -/
def iter (A : DProtocol ℕ 2) (s : Fin k → Bool) (z : Cell k) : ℕ → Cell k
  | 0 => z
  | u + 1 => cstep A s (iter A s z u)

/-- The active agents at `x` are those of `s`, and they and the whiteboard are as in `z`. -/
structure Match (c : DConfig (ZMod n) ℕ 2 k) (x : ZMod n) (s : Fin k → Bool) (z : Cell k) :
    Prop where
  board : c.base.board x = z.bd
  inn : ∀ i, s i = true → c.base.status i = .here ∧ c.base.pos i = x ∧
    c.base.entry i = z.en i ∧ c.base.state i = z.st i ∧ c.failed i = z.fl i ∧ c.held i = 1
  out : ∀ i, c.base.status i = .here → c.base.pos i = x → s i = true

section cell
variable {hn : 3 ≤ n} {b e : ZMod n} {A : DProtocol ℕ 2} {c : DConfig (ZMod n) ℕ 2 k}
  {x : ZMod n} {s s' : Fin k → Bool} {z : Cell k}

/-- An agent of a matched cell computes what the cell computes. -/
theorem Match.dres (h : Match c x s z) {i : Fin k} (hi : s i = true) :
    dres (oring n hn) (ringCut e) .blind A c i = cact A s z i := by
  obtain ⟨_, h2, h3, h4, h5, h6⟩ := h.inn i hi
  have hm : (mateIds c.base i).map c.base.state =
      ((List.finRange k).filter (fun j => decide (j ≠ i ∧ s j = true))).map z.st := by
    have hf : mateIds c.base i =
        (List.finRange k).filter (fun j => decide (j ≠ i ∧ s j = true)) := by
      unfold mateIds
      refine List.filter_congr fun j _ => ?_
      rw [decide_eq_decide, h2]
      exact and_congr_right fun _ => ⟨fun ⟨a, b⟩ => h.out j a b,
        fun a => ⟨(h.inn j a).1, (h.inn j a).2.1⟩⟩
    rw [hf]
    refine List.map_congr_left fun j hj => ?_
    have := (List.mem_filter.1 hj).2
    exact (h.inn j (of_decide_eq_true this).2).2.2.2.1
  unfold Assemble.BlackHoleDynamic.dres cact dview cview
  rw [hm, h2, h3, h4, h5, h6, h.board]
  rfl

/-- The action of an agent of a matched cell is the action computed in the cell. -/
theorem Match.ract (h : Match c x s z) {i : Fin k} (hi : s i = true) :
    ract hn e A c i = (cact A s z i).2.2.2 := by
  unfold DynamicWhiteboardsLower.ract; rw [h.dres hi]

/-- The agent `i` of the cell waits, or its move is blocked. -/
def Stays (A : DProtocol ℕ 2) (s : Fin k → Bool) (z : Cell k) (e x : ZMod n) (i : Fin k) : Prop :=
  (cact A s z i).2.2.2 = .wait ∨
    ∃ p, (cact A s z i).2.2.2 = .go p ∧ ringCut e x p = true

/-- An agent of a matched cell that waits or is blocked stays active at its node. -/
theorem Match.stay (h : Match c x s z) {i : Fin k} (hi : s i = true) (hs : Stays A s z e x i) :
    (rd hn b e A c).base.pos i = x ∧ (rd hn b e A c).base.status i = .here ∧
      (rd hn b e A c).base.entry i = z.en i ∧
      (rd hn b e A c).failed i = goes (cact A s z i).2.2.2 := by
  obtain ⟨h1, h2, h3, -⟩ := h.inn i hi
  have ha := h.ract (hn := hn) (e := e) (A := A) hi
  rcases hs with hw | ⟨p, hp, hc⟩
  · have := rd_wait hn b e A c i h1 (ha.trans hw)
    rw [h2, h3] at this
    rw [hw]; exact this
  · have := rd_block hn b e A c i h1 (ha.trans hp) (by rw [h2]; exact hc)
    rw [h2, h3] at this
    rw [hp]; exact this

/-- **One round of a cell.**  The agents of `s'` stay, no other active agent is at `x` after
the round: the new configuration matches the next cell. -/
theorem Match.step (h : Match c x s z) (hs : ∀ i, s' i = true → s i = true ∧ Stays A s z e x i)
    (ho : ∀ i, (rd hn b e A c).base.status i = .here → (rd hn b e A c).base.pos i = x →
      s' i = true) :
    Match (rd hn b e A c) x s' (cstep A s z) where
  board := by
    have hw : writers c.base x = (List.finRange k).filter s := by
      unfold writers
      refine List.filter_congr fun j _ => ?_
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact ⟨fun ⟨a, b⟩ => h.out j a b, fun a => ⟨(h.inn j a).1, (h.inn j a).2.1⟩⟩
    show newBoard .whiteboards c
      (fun j => (Assemble.BlackHoleDynamic.dres (oring n hn) (ringCut e) .blind A c j).2.2.1)
      (fun j => (Assemble.BlackHoleDynamic.dres (oring n hn) (ringCut e) .blind A c j).2.1) x = _
    unfold newBoard cstep
    simp only [hw]
    cases hl : ((List.finRange k).filter s).getLast? with
    | none => exact h.board
    | some j =>
      have hj : s j = true := (List.mem_filter.1 (List.mem_of_getLast? hl)).2
      simp only [h.dres hj]
  inn := by
    intro i hi
    obtain ⟨hsi, hst⟩ := hs i hi
    obtain ⟨p1, p2, p3, p4⟩ := h.stay (hn := hn) (b := b) hsi hst
    refine ⟨p2, p1, p3, ?_, p4, (h.inn i hsi).2.2.2.2.2⟩
    rw [rd_state hn b e A c i (h.inn i hsi).1, h.dres hsi]
    rfl
  out := ho

end cell

/-! ## The runs, and what a solver gives -/

/-- The run on the oriented ring from the home base `0`, the edge `e t` missing in round `t`. -/
def run (k : ℕ) (hn : 3 ≤ n) (b : ZMod n) (e : ℕ → ZMod n) (A : DProtocol ℕ 2) (t : ℕ) :
    DConfig (ZMod n) ℕ 2 k :=
  drun (oring n hn) b 0 (ringMiss e) .whiteboards 1 .blind A t

/-- The protocol with `k` agents solves the oriented ring of `n` nodes. -/
def Sol (A : DProtocol ℕ 2) (k n : ℕ) (hn : 3 ≤ n) : Prop :=
  DSolves 1 (oring n hn) 0 .whiteboards 1 .blind A k

section sol
variable {hn : 3 ≤ n} {b : ZMod n} {e : ℕ → ZMod n} {A : DProtocol ℕ 2}

/-- In every run of a solver, each terminated agent outputs a path to the black hole. -/
theorem Sol.sound (h : Sol A k n hn) (hb : b ≠ 0) (e : ℕ → ZMod n) :
    Sound (oring n hn) b (run k hn b e A) :=
  (h b hb _ (ring_single_admissible n hn e 1 le_rfl)).choose_spec.2

/-- In a solved run somebody terminates. -/
theorem Sol.done (h : Sol A k n hn) (hb : b ≠ 0) (e : ℕ → ZMod n) :
    ∃ t i w, (run k hn b e A t).base.status i = .done w := by
  obtain ⟨T, ⟨i, w, hi, -⟩, -⟩ := h b hb _ (ring_single_admissible n hn e 1 le_rfl)
  exact ⟨T, i, w, hi⟩

/-- An agent of a matched cell that terminates outputs a path to the black hole. -/
theorem Sol.stop (h : Sol A k n hn) (hb : b ≠ 0) {t : ℕ} {x : ZMod n} {s : Fin k → Bool}
    {z : Cell k} (hm : Match (run k hn b e A t) x s z) {i : Fin k} (hi : s i = true)
    {w : List (Fin 2)} (ha : (cact A s z i).2.2.2 = .stop w) :
    follow (net (oring n hn)) x w = some b := by
  obtain ⟨h1, h2, -⟩ := hm.inn i hi
  obtain ⟨p1, p2⟩ := rd_stop hn b (e t) A _ i h1 ((hm.ract hi).trans ha)
  have := h.sound hb e (t + 1) i w p2
  rw [show (run k hn b e A (t + 1)).base.pos i = x from p1.trans h2] at this
  exact this

end sol

/-! ## Phase 1: everybody blocked at the home base -/

/-- All the agents. -/
def all : Fin k → Bool := fun _ => true

/-- The initial cell. -/
def z00 (A : DProtocol ℕ 2) : Cell k := ⟨fun i => A.init i.val, fun _ => false, fun _ => none, A.board0⟩

/-- The cell of the home base at the time `t` of phase 1. -/
def z0 (k : ℕ) (A : DProtocol ℕ 2) (t : ℕ) : Cell k := iter A all (z00 A) t

/-- The action of `i` at the time `t` of phase 1. -/
def a0 (k : ℕ) (A : DProtocol ℕ 2) (t : ℕ) (i : Fin k) : Action 2 := (cact A all (z0 k A t) i).2.2.2

/-- Both ports of the home base are tried at the time `t`. -/
def Both (k : ℕ) (A : DProtocol ℕ 2) (t : ℕ) : Prop := ∀ p, ∃ i, a0 k A t i = .go p

open Classical in
/-- The port tried at the time `t` of phase 1 (when at most one is). -/
noncomputable def pp (k : ℕ) (A : DProtocol ℕ 2) (t : ℕ) : Fin 2 :=
  if ∃ i, a0 k A t i = .go 0 then 0 else 1

/-- When only one port is tried in phase 1, `pp` is that port. -/
theorem pp_eq {A : DProtocol ℕ 2} {t : ℕ} (h : ¬ Both k A t) {i : Fin k} {p : Fin 2}
    (hp : a0 k A t i = .go p) : p = pp k A t := by
  unfold pp
  obtain rfl | rfl : p = 0 ∨ p = 1 := by clear * -; revert p; decide
  · rw [ite_eq_left ⟨i, hp⟩]
  · rw [ite_eq_right]
    rintro ⟨j, hj⟩
    refine h fun p => ?_
    obtain rfl | rfl : p = 0 ∨ p = 1 := by clear * -; revert p; decide
    exacts [⟨j, hj⟩, ⟨i, hp⟩]

/-- While every move of the agents at the home base is blocked, the run is the cell `z0`. -/
theorem phase1 (hn : 3 ≤ n) (b : ZMod n) (e : ℕ → ZMod n) (A : DProtocol ℕ 2) (N : ℕ)
    (h : ∀ t < N, ∀ i, Stays A all (z0 k A t) (e t) 0 i) : ∀ t ≤ N,
    Match (run k hn b e A t) 0 all (z0 k A t) ∧
      ∀ x ≠ 0, (run k hn b e A t).base.board x = A.board0 := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨⟨rfl, fun i _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨hm, hB⟩ := ih (by omega)
    refine ⟨hm.step (hn := hn) (b := b) (e := e t) (fun i _ => ⟨rfl, h t (by omega) i⟩)
      (fun _ _ _ => rfl), fun x hx => ?_⟩
    refine (board_idle hn b (e t) A _ x fun i _ => ?_).trans (hB x hx)
    exact fun h' => hx (h'.symm.trans (hm.inn i rfl).2.1)

/-- The schedule of phase 1 blocks every move. -/
theorem stays1 {A : DProtocol ℕ 2} {t : ℕ} (hB : ¬ Both k A t)
    (hs : ∀ i w, a0 k A t i ≠ .stop w) (i : Fin k) :
    Stays A all (z0 k A t) (ecut (0 : ZMod n) (pp k A t)) 0 i := by
  cases ha : a0 k A t i with
  | wait => exact Or.inl ha
  | stop w => exact absurd ha (hs i w)
  | go p => exact Or.inr ⟨p, ha, by rw [pp_eq hB ha]; exact cut_self _ _⟩

/-- In phase 1 nobody terminates: the black hole may be at either neighbour. -/
theorem nostop1 {A : DProtocol ℕ 2} (hS : Sol A k 3 le_rfl) (t : ℕ) :
    (∀ s < t, ¬ Both k A s) → ∀ i w, a0 k A t i ≠ .stop w := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro hB i w ha
    have key : ∀ b : ZMod 3, b ≠ 0 → follow (net (oring 3 le_rfl)) 0 w = some b := by
      intro b hb
      have hm := (phase1 le_rfl b (fun t => ecut 0 (pp k A t)) A t
        (fun s hs => stays1 (hB s hs) (ih s hs fun s' h' => hB s' (h'.trans hs))) t le_rfl).1
      exact hS.stop hb hm rfl ha
    have h1 := key 1 (by decide)
    rw [key 2 (by decide)] at h1
    exact absurd h1 (by decide)

/-- Both ports are tried at some time: otherwise nobody ever terminates. -/
theorem exists_both {A : DProtocol ℕ 2} (hS : Sol A k 3 le_rfl) : ∃ T, Both k A T := by
  by_contra hB
  push Not at hB
  obtain ⟨t, i, w, h⟩ := hS.done (b := 1) (by decide) (fun t => ecut 0 (pp k A t))
  have hm := (phase1 le_rfl 1 (fun t => ecut 0 (pp k A t)) A t
    (fun s _ => stays1 (hB s) (nostop1 hS s fun s' _ => hB s')) t le_rfl).1
  rw [(hm.inn i rfl).1] at h
  cases h

/-! ## The round in which both ports are tried -/

/-- Only the agent `r`. -/
def only (r : Fin k) : Fin k → Bool := fun i => decide (i = r)

/-- Membership in the group of the agent `r` alone. -/
theorem only_iff {r i : Fin k} : only r i = true ↔ i = r := by simp [only]

/-- The agents that wait at the time `T`. -/
def Wt (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) : Fin k → Bool := fun i => !goes (a0 k A T i)

/-- The cell of the agent `r` after it left through the port `q` at the time `T`. -/
def zr (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (r : Fin k) (q : Fin 2) : Cell k :=
  ⟨fun _ => (cact A all (z0 k A T) r).1, fun _ => false, fun _ => some (oth q), A.board0⟩

/-- **The round `T`.**  Both ports of the home base are tried and no edge at the home base is
missing.  Afterwards the waiting agents are a cell at the home base, the only agent `r` that left
through `q` is a cell at `g q`, and the others are at `g (oth q)`, dead if the black hole is there. -/
theorem phaseT {hn : 3 ≤ n} {b e : ZMod n} {A : DProtocol ℕ 2} {T : ℕ}
    {c : DConfig (ZMod n) ℕ 2 k} (hm : Match c 0 all (z0 k A T))
    (hB : ∀ x ≠ 0, c.base.board x = A.board0) (hcut : ∀ p, ringCut e 0 p = false)
    (hns : ∀ i w, a0 k A T i ≠ .stop w) {r : Fin k} {q : Fin 2} (hr : a0 k A T r = .go q)
    (hu : ∀ i, a0 k A T i = .go q → i = r) (hg : ∀ p, (g p : ZMod n) ≠ 0)
    (hgg : (g (oth q) : ZMod n) ≠ g q) (hb : g q ≠ b) :
    Match (rd hn b e A c) 0 (Wt k A T) (z0 k A (T + 1)) ∧
      Match (rd hn b e A c) (g q) (only r) (zr k A T r q) ∧
      ∀ i, i ≠ r → Wt k A T i = false → (rd hn b e A c).base.pos i = g (oth q) ∧
        (rd hn b e A c).base.status i = if g (oth q) = b then .dead else .here := by
  have go : ∀ i p, a0 k A T i = .go p → (rd hn b e A c).base.pos i = g p ∧
      (rd hn b e A c).base.status i = (if g p = b then .dead else .here) ∧
      (rd hn b e A c).base.entry i = some (oth p) ∧ (rd hn b e A c).failed i = false := by
    intro i p hp
    obtain ⟨h1, h2, -⟩ := hm.inn i rfl
    have := rd_pass hn b e A c i h1 ((hm.ract rfl).trans hp) (by rw [h2]; exact hcut p)
    rwa [h2, nbr_zero] at this
  have wt : ∀ i, Wt k A T i = true → a0 k A T i = .wait := by
    intro i hi
    cases ha : a0 k A T i with
    | wait => rfl
    | stop w => exact absurd ha (hns i w)
    | go p => simp [Wt, ha, goes] at hi
  have nw : ∀ i, Wt k A T i = false → ∃ p, a0 k A T i = .go p := by
    intro i hi
    cases ha : a0 k A T i with
    | wait => simp [Wt, ha, goes] at hi
    | stop w => exact absurd ha (hns i w)
    | go p => exact ⟨p, rfl⟩
  have oths : ∀ i, i ≠ r → Wt k A T i = false → a0 k A T i = .go (oth q) := by
    intro i hi hw
    obtain ⟨p, hp⟩ := nw i hw
    rcases port_cases p q with rfl | rfl
    · exact absurd (hu i hp) hi
    · exact hp
  refine ⟨?_, ⟨?_, ?_, ?_⟩, fun i hi hw => ?_⟩
  · refine hm.step (fun i hi => ⟨rfl, Or.inl (wt i hi)⟩) fun i _ hp => ?_
    by_contra hw
    obtain ⟨p, hp'⟩ := nw i (by simpa using hw)
    rw [(go i p hp').1] at hp
    exact hg p hp
  · refine (board_idle hn b e A c _ fun i _ => ?_).trans (hB _ (hg q))
    rw [(hm.inn i rfl).2.1]; exact (hg q).symm
  · intro i hi
    obtain rfl := only_iff.1 hi
    obtain ⟨h1, h2, h3, h4⟩ := go i q hr
    refine ⟨by rw [h2, ite_eq_right hb], h1, h3, ?_, h4, (hm.inn i rfl).2.2.2.2.2⟩
    rw [rd_state hn b e A c i (hm.inn i rfl).1, hm.dres rfl]
    rfl
  · intro i _ hp
    rw [only_iff]
    by_contra hi
    cases hw : Wt k A T i with
    | true =>
      rw [(hm.stay (hn := hn) (b := b) (e := e) (A := A) rfl (Or.inl (wt i hw))).1] at hp
      exact hg q hp.symm
    | false =>
      rw [(go i _ (oths i hi hw)).1] at hp
      exact hgg hp
  · obtain ⟨h1, h2, -⟩ := go i _ (oths i hi hw)
    exact ⟨h1, h2⟩

/-! ## The agent alone behind the port `q` never terminates (4-ring) -/

/-- The action of `r` in round `u` after the time `T`, while it is blocked. -/
def aR (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (r : Fin k) (q : Fin 2) (u : ℕ) : Action 2 :=
  (cact A (only r) (iter A (only r) (zr k A T r q) u) r).2.2.2

/-- The schedule on the 4-ring: the edge `{0, g q}` is missing for ever after `T`. -/
noncomputable def e4 (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (q : Fin 2) (t : ℕ) : ZMod 4 :=
  if t < T then ecut 0 (pp k A t) else if t = T then ecut (g q) q else ecut 0 q

/-- **An agent that is alone and never succeeds to return does not terminate**, as long as it
does not go on: on the 4-ring the black hole may be at either of the other two nodes. -/
theorem lone_nostop {A : DProtocol ℕ 2} (hS3 : Sol A k 3 le_rfl) (hS4 : Sol A k 4 (by norm_num))
    {T : ℕ} (hT : ∀ s < T, ¬ Both k A s) {r : Fin k} {q : Fin 2} (hr : a0 k A T r = .go q)
    (hu : ∀ i, a0 k A T i = .go q → i = r) (u : ℕ) :
    (∀ s < u, aR k A T r q s ≠ .go q) → ∀ w, aR k A T r q u ≠ .stop w := by
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hq w ha
    have key : ∀ b : ZMod 4, (b = g (oth q) ∨ b = 2) →
        follow (net (oring 4 (by norm_num))) (g q) w = some b := by
      intro b hb
      have hb0 : b ≠ 0 := by
        rcases hb with rfl | rfl
        · clear * -; revert q; decide
        · decide
      have hbq : g q ≠ b := by
        rcases hb with rfl | rfl <;> (clear * -; revert q; decide)
      have inv : ∀ v ≤ u, Match (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)) (g q) (only r)
          (iter A (only r) (zr k A T r q) v) ∧ ∀ i, i ≠ r →
          (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.status i = .here →
          (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.pos i = 0 ∨
          ((run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.pos i = g (oth q) ∧ b = 2) := by
        intro v
        induction v with
        | zero =>
          intro _
          obtain ⟨hm, hB⟩ := phase1 (by norm_num) b (e4 k A T q) A T (fun s hs => by
            rw [e4, ite_eq_left hs]
            exact stays1 (hT s hs) (nostop1 hS3 s fun s' h' => hT s' (h'.trans hs))) T le_rfl
          obtain ⟨h1, h2, h3⟩ := phaseT (hn := by norm_num) (b := b) (e := e4 k A T q T) hm hB
            (by rw [e4, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; clear * -; revert q; decide)
            (nostop1 hS3 T hT) hr hu (by decide) (by clear * -; revert q; decide) hbq
          refine ⟨h2, fun i hi hh => ?_⟩
          cases hw : Wt k A T i with
          | true => exact Or.inl (h1.inn i hw).2.1
          | false =>
            obtain ⟨p1, p2⟩ := h3 i hi hw
            refine Or.inr ⟨p1, ?_⟩
            rcases hb with rfl | rfl
            · rw [ite_eq_left rfl] at p2
              exact absurd (p2.symm.trans hh) (by simp)
            · rfl
        | succ v iv =>
          intro hv
          obtain ⟨hm, hO⟩ := iv (by omega)
          have he : e4 k A T q (T + 1 + v) = ecut 0 q := by
            rw [e4, ite_eq_right (by omega), ite_eq_right (by omega)]
          have hO' : ∀ i, i ≠ r →
              (rd (by norm_num) b (ecut 0 q) A
                (run k (by norm_num) b (e4 k A T q) A (T + 1 + v))).base.status i = .here →
              (rd (by norm_num) b (ecut 0 q) A
                (run k (by norm_num) b (e4 k A T q) A (T + 1 + v))).base.pos i = 0 ∨
              ((rd (by norm_num) b (ecut 0 q) A
                (run k (by norm_num) b (e4 k A T q) A (T + 1 + v))).base.pos i = g (oth q) ∧
                b = 2) := by
            intro i hi hh
            by_cases hs : (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.status i = .here
            swap
            · rw [rd_off _ _ _ _ _ _ hs] at hh
              exact absurd hh hs
            have hp := hO i hi hs
            cases hc : ract (by norm_num) (ecut 0 q) A
              (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)) i with
            | wait =>
              rw [(rd_wait _ b _ _ _ _ hs hc).1]; exact hp
            | stop w' =>
              rw [(rd_stop _ b _ _ _ _ hs hc).2] at hh
              cases hh
            | go p =>
              cases hx : ringCut (ecut 0 q)
                ((run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.pos i) p with
              | true => rw [(rd_block _ b _ _ _ _ hs hc hx).1]; exact hp
              | false =>
                obtain ⟨p1, p2, -⟩ := rd_pass _ b _ _ _ _ hs hc hx
                rw [p2] at hh
                rw [p1]
                have hne : (oring 4 (by norm_num)).nbr
                    ((run k (by norm_num) b (e4 k A T q) A (T + 1 + v)).base.pos i) p ≠ b :=
                  fun h' => by rw [ite_eq_left h'] at hh; cases hh
                rcases hp with hp | ⟨hp, hb2⟩
                · rw [hp] at hx hne ⊢
                  rcases port_cases p q with rfl | rfl
                  · rw [cut_self] at hx; cases hx
                  · rw [nbr_zero] at hne ⊢
                    rcases hb with rfl | rfl
                    · exact absurd rfl hne
                    · exact Or.inr ⟨rfl, rfl⟩
                · subst hb2
                  rw [hp] at hne ⊢
                  rcases port_cases p q with rfl | rfl
                  · left; clear * -; revert p; decide
                  · exact absurd (by clear * -; revert q; decide) hne
          have hM := hm.step (hn := by norm_num) (b := b) (e := ecut 0 q) (s' := only r) (A := A)
            (fun i hi => ⟨hi, by
              obtain rfl := only_iff.1 hi
              cases hc : aR k A T i q v with
              | wait => exact Or.inl hc
              | stop w' => exact absurd hc (ih v (by omega) (fun s hs => hq s (by omega)) w')
              | go p =>
                rcases port_cases p q with rfl | rfl
                · exact absurd hc (hq v (by omega))
                · exact Or.inr ⟨_, hc, by clear * -; revert q; decide⟩⟩)
            (fun i hh hp => by
              rw [only_iff]
              by_contra hi
              rcases hO' i hi hh with h0 | ⟨h0, -⟩ <;> rw [h0] at hp <;>
                (clear * - hp; revert q; decide))
          have hrun : run k (by norm_num) b (e4 k A T q) A (T + 1 + (v + 1)) =
              rd (by norm_num) b (ecut 0 q) A
                (run k (by norm_num) b (e4 k A T q) A (T + 1 + v)) := by
            rw [← he]; rfl
          rw [hrun]
          exact ⟨hM, hO'⟩
      exact hS4.stop hb0 (inv u le_rfl).1 (only_iff.2 rfl) ha
    have h1 := key _ (Or.inl rfl)
    rw [key 2 (Or.inr rfl)] at h1
    clear * - h1
    revert q; decide

/-! ## The 3-ring with the black hole behind the other port -/

/-- The action of the waiting agent `i` in round `u` after `T`, while it is blocked. -/
def aW (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (u : ℕ) (i : Fin k) : Action 2 :=
  (cact A (Wt k A T) (iter A (Wt k A T) (z0 k A (T + 1)) u) i).2.2.2

open Classical in
/-- The port tried by the waiting agent. -/
noncomputable def pw (k : ℕ) (A : DProtocol ℕ 2) (T u : ℕ) : Fin 2 :=
  if ∃ i, Wt k A T i = true ∧ aW k A T u i = .go 0 then 0 else 1

/-- The agent `r` tries to return while the waiting agent goes to the black hole. -/
def Clash (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (r : Fin k) (q : Fin 2) (u : ℕ) : Prop :=
  aR k A T r q u = .go (oth q) ∧ ∃ i, Wt k A T i = true ∧ aW k A T u i = .go (oth q)

open Classical in
/-- The missing edge in round `u` after `T`: the edge of `r` if it tries to return, else the
edge the waiting agent tries. -/
noncomputable def e3' (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (r : Fin k) (q : Fin 2) (u : ℕ) :
    ZMod 3 :=
  if aR k A T r q u = .go (oth q) then ecut 0 q else ecut 0 (pw k A T u)

/-- The schedule on the 3-ring. -/
noncomputable def e3 (k : ℕ) (A : DProtocol ℕ 2) (T : ℕ) (r : Fin k) (q : Fin 2) (t : ℕ) :
    ZMod 3 :=
  if t < T then ecut 0 (pp k A t) else if t = T then ecut (g q) q
  else e3' k A T r q (t - (T + 1))

/-- **The run on the 3-ring with the black hole at `g (oth q)`**: every agent is dead, or blocked
alone at `g q`, or blocked at the home base. -/
theorem run3 {A : DProtocol ℕ 2} (hS3 : Sol A k 3 le_rfl) (hS4 : Sol A k 4 (by norm_num))
    {T : ℕ} (hT : ∀ s < T, ¬ Both k A s) {r : Fin k} {q : Fin 2} (hr : a0 k A T r = .go q)
    (hu : ∀ i, a0 k A T i = .go q → i = r)
    (hW : ∀ i j, Wt k A T i = true → Wt k A T j = true → i = j) (u : ℕ) :
    (∀ u' < u, (∀ s < u', ¬ Clash k A T r q s) → ∀ i w, Wt k A T i = true →
      aW k A T u' i ≠ .stop w) →
    (∀ i, i ≠ r → Wt k A T i = false →
      (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)).base.status i = .dead) ∧
    ((run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)).base.status r = .dead ∨
      Match (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)) (g q) (only r)
        (iter A (only r) (zr k A T r q) u) ∧ ∀ s < u, aR k A T r q s ≠ .go q) ∧
    ((Match (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)) 0 (Wt k A T)
        (iter A (Wt k A T) (z0 k A (T + 1)) u) ∧ ∀ s < u, ¬ Clash k A T r q s) ∨
      (∃ s < u, Clash k A T r q s) ∧ ∀ i, Wt k A T i = true →
        (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)).base.status i = .dead) := by
  have hrW : Wt k A T r = false := by simp [Wt, hr, goes]
  induction u with
  | zero =>
    intro _
    obtain ⟨hm, hB⟩ := phase1 le_rfl (g (oth q)) (e3 k A T r q) A T (fun s hs => by
      rw [e3, ite_eq_left hs]
      exact stays1 (hT s hs) (nostop1 hS3 s fun s' h' => hT s' (h'.trans hs))) T le_rfl
    obtain ⟨h1, h2, h3⟩ := phaseT (hn := le_rfl) (b := g (oth q)) (e := e3 k A T r q T) hm hB
      (by rw [e3, ite_eq_right (lt_irrefl _), ite_eq_left rfl]; clear * -; revert q; decide)
      (nostop1 hS3 T hT) hr hu (by decide) (by clear * -; revert q; decide)
      (by clear * -; revert q; decide)
    refine ⟨fun i hi hw => ?_, Or.inr ⟨h2, fun s hs => absurd hs (Nat.not_lt_zero _)⟩,
      Or.inl ⟨h1, fun s hs => absurd hs (Nat.not_lt_zero _)⟩⟩
    have := (h3 i hi hw).2
    rwa [ite_eq_left rfl] at this
  | succ u ih =>
    intro hns
    obtain ⟨hO, hR, hWt⟩ := ih fun u' h' => hns u' (by omega)
    have hrun : run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + (u + 1)) =
        rd le_rfl (g (oth q)) (e3' k A T r q u) A
          (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)) := by
      have he : e3 k A T r q (T + 1 + u) = e3' k A T r q u := by
        rw [e3, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      rw [← he]; rfl
    rw [hrun]
    generalize run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u) = c at hO hR hWt ⊢
    have dead : ∀ i, c.base.status i = .dead →
        (rd le_rfl (g (oth q)) (e3' k A T r q u) A c).base.status i = .dead := by
      intro i hi
      rw [rd_off _ _ _ _ _ _ (by rw [hi]; simp), hi]
    -- the agent `r`
    have hR' : (rd le_rfl (g (oth q)) (e3' k A T r q u) A c).base.status r = .dead ∨
        Match c (g q) (only r) (iter A (only r) (zr k A T r q) u) ∧
          (∀ s < u, aR k A T r q s ≠ .go q) ∧ aR k A T r q u ≠ .go q ∧
          Stays A (only r) (iter A (only r) (zr k A T r q) u) (e3' k A T r q u) (g q) r := by
      rcases hR with hd | ⟨hm, hq⟩
      · exact Or.inl (dead r hd)
      cases hc : aR k A T r q u with
      | wait => exact Or.inr ⟨hm, hq, by simp, Or.inl hc⟩
      | stop w => exact absurd hc (lone_nostop hS3 hS4 hT hr hu u hq w)
      | go p =>
        have hro : only r r = true := only_iff.2 rfl
        rcases port_cases p q with rfl | rfl
        · left
          have hE : e3' k A T r p u = ecut 0 (pw k A T u) := by
            rw [e3', ite_eq_right]; rw [hc]
            clear * -; intro h; injection h with h; revert p; decide
          obtain ⟨h1, h2, -⟩ := hm.inn r hro
          have := (rd_pass le_rfl (g (oth p)) (e3' k A T r p u) A c r h1
            ((hm.ract hro).trans hc) (by
              rw [h2, hE]; generalize pw k A T u = p'; clear * -; revert p p'; decide)).2.1
          rw [this, h2, ite_eq_left]
          clear * -; revert p; decide
        · refine Or.inr ⟨hm, hq, ?_, Or.inr ⟨_, hc, ?_⟩⟩
          · clear * -; intro h; injection h with h; revert q; decide
          · rw [e3', ite_eq_left hc]; clear * -; revert q; decide
    -- the waiting agent
    have hW' : ((∃ s < u + 1, Clash k A T r q s) ∧ ∀ i, Wt k A T i = true →
          (rd le_rfl (g (oth q)) (e3' k A T r q u) A c).base.status i = .dead) ∨
        Match c 0 (Wt k A T) (iter A (Wt k A T) (z0 k A (T + 1)) u) ∧
          (∀ s < u, ¬ Clash k A T r q s) ∧ ¬ Clash k A T r q u ∧
          ∀ i, Wt k A T i = true →
            Stays A (Wt k A T) (iter A (Wt k A T) (z0 k A (T + 1)) u) (e3' k A T r q u) 0 i := by
      rcases hWt with ⟨hm, hq⟩ | ⟨⟨s, hs, hcs⟩, hd⟩
      swap
      · exact Or.inl ⟨⟨s, by omega, hcs⟩, fun i hi => dead i (hd i hi)⟩
      by_cases hc : Clash k A T r q u
      · refine Or.inl ⟨⟨u, by omega, hc⟩, ?_⟩
        intro i hi
        obtain ⟨hc1, j, hj, hc2⟩ := hc
        obtain rfl := hW i j hi hj
        obtain ⟨h1, h2, -⟩ := hm.inn i hi
        have := (rd_pass le_rfl (g (oth q)) (e3' k A T r q u) A c i h1
          ((hm.ract hi).trans hc2) (by
            rw [h2, e3', ite_eq_left hc1]; clear * -; revert q; decide)).2.1
        rw [this, h2, nbr_zero, ite_eq_left rfl]
      · refine Or.inr ⟨hm, hq, hc, fun i hi => ?_⟩
        cases ha : aW k A T u i with
        | wait => exact Or.inl ha
        | stop w => exact absurd ha (hns u (by omega) hq i w hi)
        | go p =>
          refine Or.inr ⟨p, ha, ?_⟩
          by_cases hc1 : aR k A T r q u = .go (oth q)
          · rw [e3', ite_eq_left hc1]
            rcases port_cases p q with rfl | rfl
            · exact cut_self _ _
            · exact absurd ⟨hc1, i, hi, ha⟩ hc
          · have hp : p = pw k A T u := by
              unfold pw
              obtain rfl | rfl : p = 0 ∨ p = 1 := by clear * -; revert p; decide
              · rw [ite_eq_left ⟨i, hi, ha⟩]
              · rw [ite_eq_right]
                rintro ⟨j, hj, hj'⟩
                obtain rfl := hW i j hi hj
                rw [ha] at hj'
                injection hj' with h
                exact absurd h (by decide)
            rw [e3', ite_eq_right hc1, ← hp]
            exact cut_self _ _
    have hgq : (g q : ZMod 3) ≠ 0 := by clear * -; revert q; decide
    have hO' : ∀ i, i ≠ r → Wt k A T i = false →
        (rd le_rfl (g (oth q)) (e3' k A T r q u) A c).base.status i = .dead :=
      fun i hi hw => dead i (hO i hi hw)
    refine ⟨hO', ?_, ?_⟩
    · rcases hR' with hd | ⟨hm, h1, h2, h3⟩
      · exact Or.inl hd
      refine Or.inr ⟨hm.step (fun i hi => ⟨hi, by obtain rfl := only_iff.1 hi; exact h3⟩)
        fun i hh hp => ?_, fun s hs => ?_⟩
      · rw [only_iff]
        by_contra hi
        cases hw : Wt k A T i with
        | false => rw [hO' i hi hw] at hh; cases hh
        | true =>
          rcases hW' with ⟨-, hd⟩ | ⟨hm', -, -, h4⟩
          · rw [hd i hw] at hh; cases hh
          · rw [(hm'.stay (hn := le_rfl) (b := g (oth q)) hw (h4 i hw)).1] at hp
            exact hgq hp.symm
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
        exacts [h1 s h, h2]
    · rcases hW' with hd | ⟨hm, h1, h2, h3⟩
      · exact Or.inr hd
      refine Or.inl ⟨hm.step (fun i hi => ⟨hi, h3 i hi⟩) fun i hh hp => ?_, fun s hs => ?_⟩
      · by_contra hw
        have hw : Wt k A T i = false := by simpa using hw
        by_cases hi : i = r
        · subst hi
          rcases hR' with hd | ⟨hm', -, -, h4⟩
          · rw [hd] at hh; cases hh
          · rw [(hm'.stay (hn := le_rfl) (b := g (oth q)) (only_iff.2 rfl) h4).1] at hp
            exact hgq hp
        · rw [hO' i hi hw] at hh; cases hh
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs with h | rfl
        exacts [h1 s h, h2]

/-- If the waiting agent never terminates before a clash, nobody terminates on the 3-ring with
the black hole at `g (oth q)`: the protocol does not solve it. -/
theorem doomed {A : DProtocol ℕ 2} (hS3 : Sol A k 3 le_rfl) (hS4 : Sol A k 4 (by norm_num))
    {T : ℕ} (hT : ∀ s < T, ¬ Both k A s) {r : Fin k} {q : Fin 2} (hr : a0 k A T r = .go q)
    (hu : ∀ i, a0 k A T i = .go q → i = r)
    (hW : ∀ i j, Wt k A T i = true → Wt k A T j = true → i = j)
    (h : ∀ u, (∀ s < u, ¬ Clash k A T r q s) → ∀ i w, Wt k A T i = true →
      aW k A T u i ≠ .stop w) : False := by
  obtain ⟨t, i, w, hd⟩ := hS3.done (b := g (oth q)) (by clear * -; revert q; decide)
    (e3 k A T r q)
  rcases Nat.lt_or_ge T t with ht | ht
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ht)
    obtain ⟨h1, h2, h3⟩ := run3 hS3 hS4 hT hr hu hW u fun u' _ => h u'
    change (run k le_rfl (g (oth q)) (e3 k A T r q) A (T + 1 + u)).base.status i = _ at hd
    by_cases hi : i = r
    · subst hi
      rcases h2 with h2 | ⟨h2, -⟩
      · rw [h2] at hd; cases hd
      · rw [(h2.inn i (only_iff.2 rfl)).1] at hd; cases hd
    cases hw : Wt k A T i with
    | false => rw [h1 i hi hw] at hd; cases hd
    | true =>
      rcases h3 with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [(h3.inn i hw).1] at hd; cases hd
      · rw [h3 i hw] at hd; cases hd
  · have hm := (phase1 le_rfl (g (oth q)) (e3 k A T r q) A T (fun s hs => by
      rw [e3, ite_eq_left hs]
      exact stays1 (hT s hs) (nostop1 hS3 s fun s' h' => hT s' (h'.trans hs))) t ht).1
    rw [(hm.inn i rfl).1] at hd; cases hd

/-- **At most three agents fail**: no protocol of at most three agents solves both the 3-ring
`K_3` and the 4-ring when one edge may be missing in every round. -/
theorem three_agents_fail (A : DProtocol ℕ 2) (hk : k ≤ 3) (hS3 : Sol A k 3 le_rfl)
    (hS4 : Sol A k 4 (by norm_num)) : False := by
  classical
  have hex := exists_both hS3
  obtain ⟨hB, hT⟩ : Both k A (Nat.find hex) ∧ ∀ s < Nat.find hex, ¬ Both k A s :=
    ⟨Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  generalize Nat.find hex = T at hB hT
  obtain ⟨i0, h0⟩ := hB 0
  obtain ⟨i1, h1⟩ := hB 1
  have h01 : i0 ≠ i1 := by
    rintro rfl
    rw [h0] at h1; injection h1 with h; exact absurd h (by decide)
  have four : ∀ a b c d : Fin k, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → False := by
    intro a b c d
    simp only [Ne, Fin.ext_iff]
    omega
  have ne01 : ∀ {i j}, a0 k A T i = .go 0 → a0 k A T j = .go 1 → i ≠ j := by
    rintro i _ hi hj rfl
    rw [hi] at hj; injection hj with h; exact absurd h (by decide)
  have new : ∀ {i j p}, Wt k A T i = true → a0 k A T j = .go p → i ≠ j := by
    rintro i _ p hi hj rfl
    simp [Wt, hj, goes] at hi
  by_cases hw : ∃ w, Wt k A T w = true
  · obtain ⟨w, hw⟩ := hw
    have hW : ∀ i j, Wt k A T i = true → Wt k A T j = true → i = j := by
      intro i j hi hj
      by_contra hij
      exact four i j i0 i1 hij (new hi h0) (new hi h1) (new hj h0) (new hj h1) h01
    have hq : ∀ q : Fin 2, ∃ r, a0 k A T r = .go q ∧ ∀ i, a0 k A T i = .go q → i = r := by
      intro q
      obtain rfl | rfl : q = 0 ∨ q = 1 := by clear * -; revert q; decide
      · refine ⟨i0, h0, fun i hi => ?_⟩
        by_contra hne
        exact four w i i0 i1 (new hw hi) (new hw h0) (new hw h1) hne (ne01 hi h1) h01
      · refine ⟨i1, h1, fun i hi => ?_⟩
        by_contra hne
        exact four w i i1 i0 (new hw hi) (new hw h1) (new hw h0) hne (ne01 h0 hi).symm h01.symm
    choose r hr hu using hq
    have hst : ∀ q, ∃ u, (∀ s < u, ¬ Clash k A T (r q) q s) ∧
        ∃ i o, Wt k A T i = true ∧ aW k A T u i = .stop o := by
      intro q
      by_contra hno
      refine doomed hS3 hS4 hT (hr q) (hu q) hW fun u hc i o hi ho => ?_
      exact hno ⟨u, hc, i, o, hi, ho⟩
    have hE : ∃ u, ∃ i o, Wt k A T i = true ∧ aW k A T u i = .stop o :=
      let ⟨u, _, h⟩ := hst 0; ⟨u, h⟩
    obtain ⟨i, o, hi, ho⟩ := Nat.find_spec hE
    have key : ∀ q, follow (net (oring 3 le_rfl)) 0 o = some (g (oth q)) := by
      intro q
      obtain ⟨u, hc, hs⟩ := hst q
      have hle := Nat.find_min' hE hs
      have h3 := (run3 hS3 hS4 hT (hr q) (hu q) hW (Nat.find hE)
        fun u' hu' _ j w' hj hj' => Nat.find_min hE hu' ⟨j, w', hj, hj'⟩).2.2
      rcases h3 with ⟨hm, -⟩ | hd
      · exact hS3.stop (by clear * -; revert q; decide) hm hi ho
      · obtain ⟨⟨s, hs', hcs⟩, -⟩ := hd
        exact absurd hcs (hc s (by omega))
    have h := key 0
    rw [key 1] at h
    exact absurd h (by decide)
  · push Not at hw
    have hW : ∀ i j, Wt k A T i = true → Wt k A T j = true → i = j :=
      fun i _ hi => absurd hi (hw i)
    by_cases hu0 : ∀ i, a0 k A T i = .go 0 → i = i0
    · exact doomed hS3 hS4 hT h0 hu0 hW fun _ _ i _ hi => absurd hi (hw i)
    · push Not at hu0
      obtain ⟨j0, hj0, hne0⟩ := hu0
      refine doomed hS3 hS4 hT h1 (fun i hi => ?_) hW fun _ _ i _ hi => absurd hi (hw i)
      by_contra hne
      exact four i i1 j0 i0 hne (ne01 hj0 hi).symm (ne01 h0 hi).symm (ne01 hj0 h1).symm
        h01.symm hne0

/-! ## The row -/

/-- The oriented ring of `m + 3` nodes as an instance of the model. -/
def ringInst (m : ℕ) : DGraphInst where
  n := m + 3
  D := 2
  G := (oring (m + 3) (by omega) : PortGraph (ZMod (m + 3)) 2)
  h := (0 : ZMod (m + 3))
  noLoops := Papers.BlackHoleRingTwoAgents.ringL_noLoops (n := m + 3) (by omega) (fun _ => 0)

/-- The ring instances are admitted. -/
theorem ringInst_admitted (alg : model_dynamic_whiteboards.Algo) (m : ℕ) :
    model_dynamic_whiteboards.admits alg (ringInst m) :=
  ring_footprint_connected (m + 3) (by omega)

/-- **The row.** -/
theorem obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0 :
    Claims.black_hole_search.obligation_lb_Kaur2026Dynamic_dynamic_whiteboards_0_at_model := by
  rintro ⟨alg, hk, -, -, -, -, hall⟩
  have h3 := hall (ringInst 0) (ringInst_admitted alg 0) trivial
  have h4 := hall (ringInst 1) (ringInst_admitted alg 1) trivial
  exact three_agents_fail ((alg : NoneAlgo).P 2) (hk (ringInst 0)) h3 h4

/-! ## Non-degeneracy: two agents solve `K_3` alone -/

/-- A two-agent program for the oriented 3-ring alone. -/
def triProto : DProtocol ℕ 2 where
  init i := i
  board0 := 0
  act s v :=
    let i : Fin 2 := if s % 2 = 0 then 0 else 1
    if s < 2 then (s + 2, 0, .keep, .go i)
    else if s < 4 then
      match v.entry with
      | none => (s + 4, 0, .keep, .go i)
      | some p => (s + 2, 0, .keep, .go p)
    else if s < 6 then (s, 0, .keep, .stop [if v.failed then i else oth i])
    else (s, 0, .keep, .stop [if v.entry = none ∧ v.mates = [] then oth i else i])

/-- The sets of missing ports of a round on the 3-ring: one edge, or none. -/
def cut3 (j : Fin 4) : ZMod 3 → Fin 2 → Bool :=
  fun x p => if j = 3 then false else ringCut (j.val : ZMod 3) x p

/-- An admissible round removes one edge of the 3-ring, or none. -/
theorem admissible3 {miss : ℕ → ZMod 3 → Fin 2 → Bool}
    (h : Admissible 1 (oring 3 le_rfl) miss) (t : ℕ) : ∃ j, miss t = cut3 j := by
  have hs := fun x p => h.symm t x p p.isLt
  have hc := h.count t
  have he : missingEnds (oring 3 le_rfl) (miss t) =
      ((Finset.univ.filter fun xp : ZMod 3 × Fin 2 => miss t xp.1 xp.2 = true : Finset _) :
        Set (ZMod 3 × Fin 2)) := by
    ext xp
    simp only [missingEnds, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    exact ⟨fun a => a.2, fun a => ⟨xp.2.isLt, a⟩⟩
  rw [he, Set.ncard_coe_finset] at hc
  revert hs hc
  generalize miss t = f
  revert f
  decide +kernel

/-- Three rounds of `triProto` against the cuts `j0 j1 j2`. -/
def tri (b : ZMod 3) (j0 j1 j2 : Fin 4) : DConfig (ZMod 3) ℕ 2 2 :=
  dround (oring 3 le_rfl) b (cut3 j2) .whiteboards .blind triProto
    (dround (oring 3 le_rfl) b (cut3 j1) .whiteboards .blind triProto
      (dround (oring 3 le_rfl) b (cut3 j0) .whiteboards .blind triProto
        (dinit triProto 0 .whiteboards 1)))

/-- After three rounds an agent has terminated, the other one too or it is dead, and the outputs
are right. -/
theorem tri_ok : ∀ b : ZMod 3, b ≠ 0 → ∀ j0 j1 j2 : Fin 4,
    (∀ i, (tri b j0 j1 j2).base.status i = .dead ∨
      ∃ p : Fin 2, (tri b j0 j1 j2).base.status i = .done [p] ∧
        follow (net (oring 3 le_rfl)) ((tri b j0 j1 j2).base.pos i) [p] = some b) ∧
    ∃ i, (tri b j0 j1 j2).base.status i ≠ .dead := by
  decide +kernel

/-- An agent that is not active keeps its status and its node. -/
theorem off_stable {D S : Type*} [DecidableEq D] {d m : ℕ} (G : PortGraph D d) (b h : D)
    (miss : ℕ → D → Fin d → Bool) (A : DProtocol S d) (t : ℕ) (i : Fin m)
    (hi : (drun G b h miss .whiteboards 1 .blind A t).base.status i ≠ .here) (s : ℕ) :
    (drun G b h miss .whiteboards 1 .blind A (t + s)).base.status i =
        (drun G b h miss .whiteboards 1 .blind A t).base.status i ∧
      (drun G b h miss .whiteboards 1 .blind A (t + s)).base.pos i =
        (drun G b h miss .whiteboards 1 .blind A t).base.pos i := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ s ih =>
    have hs : (drun G b h miss .whiteboards 1 .blind A (t + s)).base.status i ≠ .here := by
      rw [ih.1]; exact hi
    rw [← ih.1, ← ih.2]
    show (dround G b (miss (t + s)) .whiteboards .blind A _).base.status i = _ ∧
      (dround G b (miss (t + s)) .whiteboards .blind A _).base.pos i = _
    simp [dround, dmoveOf, hs]

/-- **Two agents solve `K_3` alone** (oriented labelling, a program written for this graph):
`K_3` by itself does not give the bound, the program must not know the graph. -/
theorem two_agents_solve_K3 : Sol triProto 2 3 le_rfl := by
  intro b hb miss hadm
  obtain ⟨j0, h0⟩ := admissible3 hadm 0
  obtain ⟨j1, h1⟩ := admissible3 hadm 1
  obtain ⟨j2, h2⟩ := admissible3 hadm 2
  have hr : drun (k := 2) (oring 3 le_rfl) b 0 miss .whiteboards 1 .blind triProto 3 =
      tri b j0 j1 j2 := by
    simp only [drun, h0, h1, h2]; rfl
  obtain ⟨hall, i, hi⟩ := tri_ok b hb j0 j1 j2
  rw [← hr] at hall hi
  refine ⟨3, ?_, ?_⟩
  · rcases hall i with h | ⟨p, h, h'⟩
    · exact absurd h hi
    · exact ⟨i, [p], h, h'⟩
  · intro t i w hd
    have hoff : (drun (k := 2) (oring 3 le_rfl) b 0 miss .whiteboards 1 .blind triProto
        3).base.status i ≠ .here := by
      rcases hall i with h | ⟨p, h, -⟩ <;> rw [h] <;> simp
    have back : (drun (k := 2) (oring 3 le_rfl) b 0 miss .whiteboards 1 .blind triProto
          3).base.status i = .done w ∧
        (drun (k := 2) (oring 3 le_rfl) b 0 miss .whiteboards 1 .blind triProto 3).base.pos i =
        (drun (k := 2) (oring 3 le_rfl) b 0 miss .whiteboards 1 .blind triProto t).base.pos i := by
      rcases le_total 3 t with ht | ht
      · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
        have := off_stable (oring 3 le_rfl) b 0 miss triProto 3 i hoff s
        exact ⟨this.1.symm.trans hd, this.2.symm⟩
      · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le ht
        have := off_stable (oring 3 le_rfl) b 0 miss triProto t i (by rw [hd]; simp) s
        rw [← hs] at this
        exact ⟨this.1.trans hd, this.2⟩
    rcases hall i with h | ⟨p, h, h'⟩
    · rw [back.1] at h; cases h
    · rw [back.1] at h
      injection h with h
      rw [back.2] at h'
      rw [h]; exact h'

/-- **The class of the row is met** (so it is inhabited, and the model is not degenerate): two
agents meet the goal on the admitted instance `K_3`. -/
theorem row_met : QuestionOn.Met model_dynamic_whiteboards (fun _ => True) := by
  classical
  let alg : NoneAlgo :=
    ⟨fun D => if h : D = 2 then h ▸ triProto else ⟨fun _ => 0, 0, fun s _ => (s, 0, .keep, .wait)⟩, 2⟩
  exact ⟨alg, ringInst 0, ringInst_admitted alg 0, trivial, two_agents_solve_K3⟩

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicWhiteboardsLower
