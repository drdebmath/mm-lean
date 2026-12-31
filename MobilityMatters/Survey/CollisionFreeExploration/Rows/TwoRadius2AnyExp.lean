module

public import MobilityMatters.Survey.CollisionFreeExploration.Rows.TwoRadius2Time
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2ViewExpDef

@[expose] public section

/-!
# Collision-free exploration, `two-radius-2`: any single-agent exploration (hub task 7354)

Two identical agents with vision of radius 2 on an anonymous connected port-labelled graph with
`n ≥ 3` nodes, told a bound `N ≥ n`, adversarial wake-up (`Models.model_two_radius_2`).
Since hub task 7355 the parameter `P` is an exploration that reads the whole radius-2 view with the
other agent left out (`TwoRadius2ViewExp`, `Lemmas/TwoRadius2ViewExpDef.lean`), not only the degree
and the entry port; the rows for it are in `Rows/TwoRadius2ViewExp.lean`.
`Rows/TwoRadius2Time.lean` has the time for the one route built into `r2Algo`. Here the
single-agent exploration is a parameter, as in the source: "Our algorithm uses a black-box
procedure called Exp. This is any deterministic algorithm that makes a single robot explore the
graph and then terminate, by returning the port number that should be taken at each step. We denote
by R(N) the time of exploration using Exp for one robot" ([Papin2026Deterministic] §2.2, printed
p. 3, PDF p. 4). For every such procedure `P` and every bound `R` on its time, one algorithm solves
every admitted instance, and both agents have stopped `5 R(N) + 19` rounds after the later wake-up.

| source | Lean name | status |
|---|---|---|
| `Exp` and `R(N)` ([Papin2026Deterministic] §2.2) | `TwoRadius2ViewExp`, `TwoRadius2ViewExp.ExploresWithin` (of `Lemmas/TwoRadius2ViewExpDef.lean`) | DEFINED there |
| an `Exp` that reads the degree and the entry port only (`TwoRadius2TimeExp` of `Rows/TwoRadius2Time.lean`) is an instance, with the same `R(N)` | `twoRadius2AnyExp_toView`, `twoRadius2AnyExp_toView_explores` | PROVED |
| the algorithm with `Exp` as a parameter (architecture of [Papin2026Deterministic] §4.1, printed p. 5; the handshake is that of `r2Algo`) | `twoRadius2AnyExp_algo` | DEFINED; admitted: `twoRadius2AnyExp_admissible` |
| phases 1 and 2, no stop before an approach, approach within `R(N)` rounds | `twoRadius2AnyExp_era`, `twoRadius2AnyExp_approach` | PROVED for every `P` |
| the handshake is that of `r2Algo` on the instance that starts at the approach | `twoRadius2AnyExp_sim` | PROVED for every `P` |
| phases 3 and 4, `4 R(N) + 3` rounds | `twoRadius2AnyExp_phase` | PROVED for every `P` |
| [Papin2026Deterministic] Theorem 9.1 (PDF p. 12), `6 R(N) + O(1)` | `twoRadius2AnyExp_main`, `twoRadius2AnyExp_time` (`5 R(N) + 19`) | PROVED for every `P` |
| the same as a claim, for a `P` that reads the degree and the entry port | `twoRadius2AnyExp_papin` | PROVED for every `TwoRadius2TimeExp` |
| [Bhagat2025Deterministic] Theorem 3.1 (p. 15), `O(R(N) log N)` | `twoRadius2AnyExp_bhagat` | PROVED for every `TwoRadius2TimeExp`, from `twoRadius2AnyExp_claim`; the algorithm is not that of the source |

## The proof

The handshake of `r2Algo` (modes 2 to 4 of its machine `tr`) does not use the route. So nothing of
the family `Lemmas/TwoRadius2*.lean` is copied or changed. In the handshake the agents run `tr`
itself, on views whose entry port is hidden until the agent has moved in the handshake
(`twoRadius2AnyExp_mask`). Then the run from the first approach `T` to the joint start is, round by
round, the run of `r2Algo` on the instance that starts from the nodes at `T`, with wake-ups
`max T wake` (`twoRadius2AnyExp_sim`), and the accepted lemmas on `r2Algo` apply to that instance.
The exploration, the wait (`2 R(N)` rounds) and the synchronised phase (`P` restarted and, when it
is over, continued by port `0` and back) are proved here; the two rounds of a step are safe by
`TwoRadius2Joint.block_safe`.

## What is needed from the exploration

Only `P.ExploresWithin R`, on the connected graphs with proper ports and `2 ≤ n ≤ N`:

1. every node is visited within `R N` rounds: in the source ("explore the graph");
2. the procedure is over after `R N` rounds: in the source ("and then terminate");
3. every port returned is a port of the node: in the source ("the port number that should be
   taken").

`P` reads the view and is told `N`, as in the source (Algorithm 1, line 9). The agents show it their
view with the other agent left out and, after the restart, with the entry port of the restarted run
(`twoRadius2ViewExp_bare`, `TwoRadius2ViewExp.ask`), so `P` is asked only about views that it has
when it is alone (`twoRadius2AnyExp_bare`). There is no condition on the
states: any type, also an infinite one or the whole history (the source: "Robots are
computationally unbounded", printed p. 3). `R` need not be the least bound.

**The agents know `R(N)`.** The algorithm uses the value `R N`: the agents wait `2 R(N)` rounds and
run the synchronised phase for `2 R(N) + 1` steps. The source does the same: its Algorithm 1
(printed p. 6, PDF p. 7) runs phase 1 while `t < R(N)`, phase 2 while `t < 2R(N)` and phases 3 and 4
while `t, t' < R(N)`. So nothing is added here. The counters differ from the source: a fixed number
of steps instead of `t` and `t'`, and a wait of `2 R(N)` rounds after the end of `P` instead of up
to round `2 R(N)`. No other hypothesis is used: `WellFormed axes_two_radius_2 w`
is the class of instances of the variant. `twoRadius2AnyExp_builtin` shows that the hypothesis on
`P` and `R` can be satisfied.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2AnyExp

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2PreJoint
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Joint
open MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2Time
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef

variable (P : TwoRadius2ViewExp) (R : ℕ → ℕ)

/-! ## The algorithm -/

/-- The procedure `P` continued for ever: when it is over, the agent goes through port `0` and
back, again and again (`inr none`: on the last node of `P`; `inr (some e)`: next to it). -/
def twoRadius2AnyExp_pad (N : ℕ) : P.Conf ⊕ Option ℕ → View → ℕ × (ℕ → P.Conf ⊕ Option ℕ)
  | .inl s, u =>
    match P.ask N s u with
    | some (p, f) => (p, fun e => .inl (f e))
    | none => (0, fun e => .inr (some e))
  | .inr none, _ => (0, fun e => .inr (some e))
  | .inr (some e), _ => (e, fun _ => .inr none)

/-- The memory of an agent: exploring with `P` (its state as a function of the entry port),
waiting, in the handshake of `r2Algo` (its memory, and whether the agent has moved since the
handshake began), in the synchronised phase (round, route, the other's place when blocked), done. -/
inductive twoRadius2AnyExp_St : Type
  | expl (f : ℕ → P.Conf)
  | wait (c : ℕ)
  | hand (m : Mem) (h : Bool)
  | joint (c : ℕ) (f : ℕ → P.Conf ⊕ Option ℕ) (o : Option (List ℕ))
  | done

/-- The target of port `p` is ours in case the other is at the end of `o`: priority of
[Papin2026Deterministic] Definition 4.1. -/
def twoRadius2AnyExp_prio (v : View) (p : ℕ) (o : List ℕ) : Bool :=
  match adjPort v [p] o with
  | none => true
  | some q => decide (entAt v [p] < q)

/-- Phase A of a step: whether the agent takes port `p`. -/
def twoRadius2AnyExp_even (v : View) (p : ℕ) : Bool :=
  match otherAt v with
  | none => true
  | some o => !(occAt v [p]) && twoRadius2AnyExp_prio v p o

/-- Phase B of a step, for an agent blocked in phase A by the other at the end of `o`. -/
def twoRadius2AnyExp_odd (v : View) (p : ℕ) (o : List ℕ) : Bool := occAt v o || !(occAt v [p])

/-- The view with the entry port hidden unless `h`. -/
def twoRadius2AnyExp_mask (h : Bool) (v : View) : View := { v with entry := if h then v.entry else none }

/-- Whether the action crosses an edge at a node of degree `d`. -/
def twoRadius2AnyExp_moved (a : CFAction) (d : ℕ) : Bool :=
  match a with
  | .move p => decide (p < d)
  | _ => false

/-- Round `c` of the synchronised phase, of `J` steps of two rounds. -/
def twoRadius2AnyExp_joint (J N c : ℕ) (f : ℕ → P.Conf ⊕ Option ℕ) (o : Option (List ℕ)) (v : View) :
    twoRadius2AnyExp_St P × CFAction :=
  if 2 * J ≤ c then (.done, .stop) else
  if c % 2 = 0 then
    if twoRadius2AnyExp_even v (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).1 = true then
      (.joint (c + 1) (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).2 none,
        .move (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).1)
    else (.joint (c + 1) f (otherAt v), .stay)
  else
    match o with
    | some o =>
      if twoRadius2AnyExp_odd v (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).1 o = true then
        (.joint (c + 1) (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).2 none,
          .move (twoRadius2AnyExp_pad P N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v)).1)
      else (.joint (c + 1) f none, .stay)
    | none => (.joint (c + 1) f none, .stay)

/-- The first round of the handshake: the first observation of `r2Algo`. -/
def twoRadius2AnyExp_obs (v : View) : twoRadius2AnyExp_St P × CFAction := (.hand (startObs Mem.init v).1 false, .stay)

/-- **One round of the algorithm** for the procedure `P` with time `R` and the bound `N`. -/
noncomputable def twoRadius2AnyExp_tr (N : ℕ) : twoRadius2AnyExp_St P → View → twoRadius2AnyExp_St P × CFAction
  | .expl f, v =>
    if (otherAt v).isSome = true then twoRadius2AnyExp_obs P v else
    match P.ask N (f (v.entry.getD 0)) (twoRadius2ViewExp_bare v) with
    | some (p, f') => (.expl f', .move p)
    | none => (.wait 0, .stay)
  | .wait c, v =>
    if (otherAt v).isSome = true then twoRadius2AnyExp_obs P v
    else if 2 * R N ≤ c then (.done, .stop) else (.wait (c + 1), .stay)
  | .hand m h, v =>
    if m.mode = 4 ∧ 3 ≤ m.cnt then
      twoRadius2AnyExp_joint P (2 * R N + 1) N 0 (fun _ => .inl (P.start N)) none v
    else (.hand (tr N m (twoRadius2AnyExp_mask h v)).1 (h || twoRadius2AnyExp_moved (tr N m (twoRadius2AnyExp_mask h v)).2 v.deg),
      (tr N m (twoRadius2AnyExp_mask h v)).2)
  | .joint c f o, v => twoRadius2AnyExp_joint P (2 * R N + 1) N c f o v
  | .done, _ => (.done, .stop)

/-- The rounds folded over a history. -/
noncomputable def twoRadius2AnyExp_machine (N : ℕ) (h : List View) : twoRadius2AnyExp_St P × CFAction :=
  h.foldl (fun s v => twoRadius2AnyExp_tr P R N s.1 v) (.expl (fun _ => P.start N), .stay)

/-- One more view is one more round. -/
theorem twoRadius2AnyExp_machine_snoc (N : ℕ) (h : List View) (v : View) :
    twoRadius2AnyExp_machine P R N (h ++ [v]) = twoRadius2AnyExp_tr P R N (twoRadius2AnyExp_machine P R N h).1 v := by
  simp [twoRadius2AnyExp_machine, List.foldl_append]

/-- **The algorithm** for a single-agent exploration `P` with time `R`: no pebbles. -/
noncomputable def twoRadius2AnyExp_algo : CFAlgo where
  colours := 0
  oracle := fun _ _ => 0
  act := fun K h => (twoRadius2AnyExp_machine P R (K.bound.getD 0) h).2

/-- The algorithm is admitted by the variant. -/
theorem twoRadius2AnyExp_admissible : Admissible axes_two_radius_2 (twoRadius2AnyExp_algo P R) :=
  ⟨fun _ _ => le_refl 0, fun _ => rfl⟩

/-! ## The run -/

/-- The state of agent `i` at the start of round `t`. -/
noncomputable def twoRadius2AnyExp_st (w : CFInstance) (t : ℕ) (i : Fin w.k) : AState w.g.n :=
  run axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t i

/-- The memory of agent `i` at the start of round `t`. -/
noncomputable def twoRadius2AnyExp_mem (w : CFInstance) (t : ℕ) (i : Fin w.k) : twoRadius2AnyExp_St P :=
  (twoRadius2AnyExp_machine P R w.bound (twoRadius2AnyExp_st P R w t i).hist).1

/-- The view of agent `i` in round `t` (no pebbles, so it is written with `r2Algo`). -/
noncomputable def twoRadius2AnyExp_view (w : CFInstance) (t : ℕ) (i : Fin w.k) : View :=
  viewAt axes_two_radius_2 r2Algo w (fun j => (twoRadius2AnyExp_st P R w t j).pos) i (twoRadius2AnyExp_st P R w t i).entry

/-- Agent `i` acts in round `t`. -/
def twoRadius2AnyExp_act (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  w.wake i ≤ t ∧ (twoRadius2AnyExp_st P R w t i).stopped = false

/-- An agent that does not act keeps its state. -/
theorem twoRadius2AnyExp_st_idle (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : ¬ twoRadius2AnyExp_act P R w t i) :
    twoRadius2AnyExp_st P R w (t + 1) i = twoRadius2AnyExp_st P R w t i := by
  have h' : t < w.wake i ∨ (twoRadius2AnyExp_st P R w t i).stopped = true := by
    unfold twoRadius2AnyExp_act at h
    by_cases h1 : w.wake i ≤ t
    · right; simpa [h1] using h
    · left; omega
  simp only [twoRadius2AnyExp_st] at h' ⊢
  show step axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t (run axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t) i = _
  unfold step
  rw [ite_eq_left h']

/-- An agent that does not act keeps its memory. -/
theorem twoRadius2AnyExp_mem_idle (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : ¬ twoRadius2AnyExp_act P R w t i) :
    twoRadius2AnyExp_mem P R w (t + 1) i = twoRadius2AnyExp_mem P R w t i := by
  unfold twoRadius2AnyExp_mem; rw [twoRadius2AnyExp_st_idle P R w t i h]

/-- The state after a round of an acting agent. -/
theorem twoRadius2AnyExp_st_act (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : twoRadius2AnyExp_act P R w t i) :
    twoRadius2AnyExp_st P R w (t + 1) i = applyAct w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t i).entry
      ((twoRadius2AnyExp_st P R w t i).hist ++ [twoRadius2AnyExp_view P R w t i])
      (twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i)).2 := by
  have h' : ¬ (t < w.wake i ∨ (twoRadius2AnyExp_st P R w t i).stopped = true) := by
    unfold twoRadius2AnyExp_act at h; rintro (h1 | h1) <;> [omega; simp [h.2] at h1]
  simp only [twoRadius2AnyExp_st] at h' ⊢
  show step axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t (run axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t) i = _
  unfold step
  rw [ite_eq_right h']
  show applyAct _ _ _ _
    (twoRadius2AnyExp_machine P R ((know axes_two_radius_2 w i).bound.getD 0) _).2 = _
  rw [twoRadius2AnyExp_machine_snoc]; rfl

/-- The memory after a round of an acting agent. -/
theorem twoRadius2AnyExp_mem_act (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : twoRadius2AnyExp_act P R w t i) :
    twoRadius2AnyExp_mem P R w (t + 1) i = (twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i)).1 := by
  unfold twoRadius2AnyExp_mem
  rw [twoRadius2AnyExp_st_act P R w t i h, applyAct_hist, twoRadius2AnyExp_machine_snoc]

variable {P R}

/-- A round in which the agent stays. -/
theorem twoRadius2AnyExp_stay {w : CFInstance} {t : ℕ} {i : Fin w.k} (h : twoRadius2AnyExp_act P R w t i) {x : twoRadius2AnyExp_St P}
    (hx : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) = (x, .stay)) :
    twoRadius2AnyExp_mem P R w (t + 1) i = x ∧ (twoRadius2AnyExp_st P R w (t + 1) i).pos = (twoRadius2AnyExp_st P R w t i).pos ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).entry = (twoRadius2AnyExp_st P R w t i).entry ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).stopped = false := by
  rw [twoRadius2AnyExp_mem_act P R w t i h, twoRadius2AnyExp_st_act P R w t i h, hx]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A round in which the agent stops. -/
theorem twoRadius2AnyExp_stop {w : CFInstance} {t : ℕ} {i : Fin w.k} (h : twoRadius2AnyExp_act P R w t i) {x : twoRadius2AnyExp_St P}
    (hx : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) = (x, .stop)) :
    (twoRadius2AnyExp_st P R w (t + 1) i).pos = (twoRadius2AnyExp_st P R w t i).pos ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).stopped = true := by
  rw [twoRadius2AnyExp_st_act P R w t i h, hx]
  exact ⟨rfl, rfl⟩

/-- A round in which the agent crosses an edge. -/
theorem twoRadius2AnyExp_move {w : CFInstance} {t : ℕ} {i : Fin w.k} (h : twoRadius2AnyExp_act P R w t i) {x : twoRadius2AnyExp_St P}
    {p : ℕ} (hx : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) = (x, .move p))
    (hp : p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos) :
    twoRadius2AnyExp_mem P R w (t + 1) i = x ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).pos = w.g.nbr (twoRadius2AnyExp_st P R w t i).pos p ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).entry = some (w.g.back (twoRadius2AnyExp_st P R w t i).pos p) ∧
      (twoRadius2AnyExp_st P R w (t + 1) i).stopped = false := by
  rw [twoRadius2AnyExp_mem_act P R w t i h, twoRadius2AnyExp_st_act P R w t i h, hx]
  exact ⟨rfl, by simp [applyAct, CFGraph.after, hp], by simp [applyAct, hp], rfl⟩

/-- In one round an agent stays or crosses one edge. -/
theorem twoRadius2AnyExp_pos_succ (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    (twoRadius2AnyExp_st P R w (t + 1) i).pos = (twoRadius2AnyExp_st P R w t i).pos ∨
      ∃ p, p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos ∧
        (twoRadius2AnyExp_st P R w (t + 1) i).pos = w.g.nbr (twoRadius2AnyExp_st P R w t i).pos p := by
  by_cases ha : twoRadius2AnyExp_act P R w t i
  · rw [twoRadius2AnyExp_st_act P R w t i ha, applyAct_pos]
    generalize (twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i)).2 = a
    cases a with
    | stay => left; rfl
    | stop => left; rfl
    | move p =>
      simp only [CFGraph.after]
      by_cases hpd : p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos
      · right; exact ⟨p, hpd, by simp [hpd]⟩
      · left; simp [hpd]
  · left; rw [twoRadius2AnyExp_st_idle P R w t i ha]

/-- A stopped agent keeps its state. -/
theorem twoRadius2AnyExp_stopped_add (w : CFInstance) (t : ℕ) (i : Fin w.k)
    (h : (twoRadius2AnyExp_st P R w t i).stopped = true) (s : ℕ) :
    twoRadius2AnyExp_st P R w (t + s) i = twoRadius2AnyExp_st P R w t i :=
  run_add_of_stopped axes_two_radius_2 (twoRadius2AnyExp_algo P R) w t i h s

/-! ## Reading the view -/

/-- The instance on the same graph with other starts and wake-ups. -/
abbrev twoRadius2AnyExp_snap (w : CFInstance) (q : Fin w.k → Fin w.g.n) (u : Fin w.k → ℕ) : CFInstance :=
  { w with start := q, wake := u }

/-- The view, but for the entry port, is the first view of `r2Algo` on the instance that starts
from the present nodes. -/
theorem twoRadius2AnyExp_view_snap (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    twoRadius2AnyExp_view P R w t i =
      { viewOf (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w t j).pos) w.wake) 0 i with
        entry := (twoRadius2AnyExp_st P R w t i).entry } := rfl

/-- The view with the other agent left out is the view of an agent alone. -/
theorem twoRadius2AnyExp_bare (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    twoRadius2ViewExp_bare (twoRadius2AnyExp_view P R w t i) =
      twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_st P R w t i).pos none :=
  twoRadius2ViewExp_bare_viewCore w.g _ _ _

/-- The other agent is in view exactly within distance 2. -/
theorem twoRadius2AnyExp_near_iff (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2) (hij : j ≠ i) :
    (otherAt (twoRadius2AnyExp_view P R w t i)).isSome = true ↔
      Near w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos := by
  rw [twoRadius2AnyExp_view_snap]
  exact otherAt_viewOf_isSome_iff (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w t j).pos) w.wake) 0 i j hk hij

/-- The other agent is on the end of a walk of the view. -/
theorem twoRadius2AnyExp_occ_iff (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2) (hij : j ≠ i)
    (ws : List ℕ) :
    occAt (twoRadius2AnyExp_view P R w t i) ws = true ↔ ws.length ≤ 2 ∧
      w.g.endNode (twoRadius2AnyExp_st P R w t i).pos ws = some (twoRadius2AnyExp_st P R w t j).pos := by
  rw [twoRadius2AnyExp_view_snap]
  exact occAt_viewOf_iff (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w t j).pos) w.wake) 0 i j hk hij ws

/-- The priority test reads `PrioG`. -/
theorem twoRadius2AnyExp_prio_iff (w : CFInstance) (hp : w.g.PortsOk) (t : ℕ) (i j : Fin w.k) (p : ℕ)
    (hpv : p < w.g.deg (st w t i).pos) (o : List ℕ) (hlen : o.length ≤ 2)
    (hend : w.g.endNode (st w t i).pos o = some (st w t j).pos) :
    twoRadius2AnyExp_prio (viewOf w t i) p o = true ↔ PrioG w.g (st w t i).pos (st w t j).pos p := by
  unfold twoRadius2AnyExp_prio
  cases h : adjPort (viewOf w t i) [p] o with
  | none =>
    simp only [true_iff]
    intro q hq hqb
    have h1 := (adjPort_viewOf_eq_some w hp t i p hpv o q).2 ⟨hq, hlen, by rw [hend, hqb]⟩
    rw [h] at h1
    cases h1
  | some q =>
    obtain ⟨hq, -, hq2⟩ := (adjPort_viewOf_eq_some w hp t i p hpv o q).1 h
    have hxq := Option.some.inj (hq2.symm.trans hend)
    simp only [decide_eq_true_iff]
    rw [entAt_viewOf_one _ _ _ _ hpv]
    constructor
    · intro hlt q' hq' hb
      rw [hp.2.2 _ q' q hq' hq (hb.trans hxq.symm)]
      exact hlt
    · intro hP
      exact hP q hq hxq

/-- Phase A reads `EvenMove`, on the run of `r2Algo`. -/
theorem twoRadius2AnyExp_even_viewOf (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2) (t : ℕ)
    (i j : Fin w.k) (hij : j ≠ i) (p : ℕ) (hpv : p < w.g.deg (st w t i).pos) :
    twoRadius2AnyExp_even (viewOf w t i) p = true ↔ EvenMove w.g (st w t i).pos (st w t j).pos p := by
  have hiff := otherAt_viewOf_isSome_iff w t i j hk hij
  have hocc := occAt_viewOf_iff w t i j hk hij [p]
  rw [endNode_one _ _ _ hpv] at hocc
  unfold twoRadius2AnyExp_even
  obtain ho | ⟨o, ho⟩ := Option.eq_none_or_eq_some (otherAt (viewOf w t i))
  · simp only [ho, true_iff]
    exact Or.inl (fun h => by simpa [ho] using hiff.2 h)
  · have hN : Near w.g (st w t i).pos (st w t j).pos := hiff.1 (by simp [ho])
    obtain ⟨hlen, hend⟩ := otherAt_viewOf_some w t i j hk hij o ho
    have hprio := twoRadius2AnyExp_prio_iff w hp t i j p hpv o hlen hend
    have hoc : occAt (viewOf w t i) [p] = false ↔ w.g.nbr (st w t i).pos p ≠ (st w t j).pos := by
      constructor
      · intro h he
        rw [hocc.2 ⟨by simp, by rw [he]⟩] at h
        cases h
      · intro h
        cases h1 : occAt (viewOf w t i) [p] with
        | false => rfl
        | true => exact absurd (Option.some.inj (hocc.1 h1).2) h
    simp only [ho, Bool.and_eq_true, Bool.not_eq_true']
    rw [hoc, hprio]
    constructor
    · exact Or.inr
    · rintro (h | h)
      · exact absurd hN h
      · exact h

/-- Phase A reads `EvenMove`. -/
theorem twoRadius2AnyExp_even_iff (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2) (t : ℕ)
    (i j : Fin w.k) (hij : j ≠ i) (p : ℕ) (hpv : p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos) :
    twoRadius2AnyExp_even (twoRadius2AnyExp_view P R w t i) p = true ↔
      EvenMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos p := by
  rw [twoRadius2AnyExp_view_snap]
  exact twoRadius2AnyExp_even_viewOf (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w t j).pos) w.wake) hp hk 0 i j hij p hpv

/-- Phase B: the other has not moved, or it is not on the target. -/
theorem twoRadius2AnyExp_odd_iff (w : CFInstance) (hk : w.k = 2) (t : ℕ) (i j : Fin w.k) (hij : j ≠ i)
    (p : ℕ) (hpv : p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos) (o : List ℕ)
    (ho : otherAt (twoRadius2AnyExp_view P R w t i) = some o)
    (hpos : (twoRadius2AnyExp_st P R w (t + 1) i).pos = (twoRadius2AnyExp_st P R w t i).pos) :
    twoRadius2AnyExp_odd (twoRadius2AnyExp_view P R w (t + 1) i) p o = true ↔
      ((twoRadius2AnyExp_st P R w (t + 1) j).pos = (twoRadius2AnyExp_st P R w t j).pos ∨
        w.g.nbr (twoRadius2AnyExp_st P R w t i).pos p ≠ (twoRadius2AnyExp_st P R w (t + 1) j).pos) := by
  have h0 : occAt (twoRadius2AnyExp_view P R w t i) o = true := by
    unfold otherAt at ho; exact List.find?_some ho
  obtain ⟨hlen, hend⟩ := (twoRadius2AnyExp_occ_iff w t i j hk hij o).1 h0
  have h1 := twoRadius2AnyExp_occ_iff (P := P) (R := R) w (t + 1) i j hk hij o
  have h2 := twoRadius2AnyExp_occ_iff (P := P) (R := R) w (t + 1) i j hk hij [p]
  rw [hpos, hend] at h1
  rw [hpos, endNode_one _ _ _ hpv] at h2
  have h1' : occAt (twoRadius2AnyExp_view P R w (t + 1) i) o = true ↔
      (twoRadius2AnyExp_st P R w (t + 1) j).pos = (twoRadius2AnyExp_st P R w t j).pos :=
    ⟨fun h => (Option.some.inj (h1.1 h).2).symm, fun h => h1.2 ⟨hlen, by rw [h]⟩⟩
  have h2' : occAt (twoRadius2AnyExp_view P R w (t + 1) i) [p] = true ↔
      w.g.nbr (twoRadius2AnyExp_st P R w t i).pos p = (twoRadius2AnyExp_st P R w (t + 1) j).pos :=
    ⟨fun h => Option.some.inj (h2.1 h).2, fun h => h2.2 ⟨by simp, by rw [h]⟩⟩
  unfold twoRadius2AnyExp_odd
  rw [Bool.or_eq_true, h1', Bool.not_eq_true', ← Bool.not_eq_true, h2']

/-! ## One agent alone -/

/-- One round further. -/
theorem twoRadius2AnyExp_run_succ (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ) :
    P.run g N v (s + 1) = P.next g N (P.run g N v s) :=
  Function.iterate_succ_apply' _ _ _

/-- Once the procedure is over the agent stays. -/
theorem twoRadius2AnyExp_run_end {g : CFGraph} {N : ℕ} {v : Fin g.n} {s : ℕ}
    (h : P.ask N (P.run g N v s).2 (twoRadius2ViewExp_solo g (P.run g N v s).1 none) = none) (s' : ℕ) (hs : s ≤ s') :
    P.run g N v s' = P.run g N v s := by
  induction hs with
  | refl => rfl
  | step _ ih => rw [twoRadius2AnyExp_run_succ, ih]; simp only [TwoRadius2ViewExp.next_ask, h]

/-- **Exploration and wait**: the agent is where `P` alone is, `t - wake` rounds after the start;
it explores, or waits (the procedure was over after `e ≤ R` rounds), or has stopped. -/
def twoRadius2AnyExp_Pre (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  (twoRadius2AnyExp_st P R w t i).pos = (P.run w.g w.bound (w.start i) (t - w.wake i)).1 ∧
  ((∃ f, twoRadius2AnyExp_mem P R w t i = .expl f ∧
      f ((twoRadius2AnyExp_st P R w t i).entry.getD 0) = (P.run w.g w.bound (w.start i) (t - w.wake i)).2 ∧
      (twoRadius2AnyExp_st P R w t i).stopped = false ∧ t - w.wake i ≤ R w.bound) ∨
    (P.ask w.bound (P.run w.g w.bound (w.start i) (t - w.wake i)).2
        (twoRadius2ViewExp_solo w.g (P.run w.g w.bound (w.start i) (t - w.wake i)).1 none) = none ∧
      ((∃ c e, twoRadius2AnyExp_mem P R w t i = .wait c ∧ (twoRadius2AnyExp_st P R w t i).stopped = false ∧
          c ≤ 2 * R w.bound ∧ e ≤ R w.bound ∧ t = w.wake i + e + 1 + c) ∨
        ((twoRadius2AnyExp_st P R w t i).stopped = true ∧ w.wake i + 2 * R w.bound + 2 ≤ t))))

/-- One round of an agent that sees nobody. -/
theorem twoRadius2AnyExp_pre_step (hR : P.ExploresWithin R) {w : CFInstance}
    (hw : WellFormed axes_two_radius_2 w) {t : ℕ} {i : Fin w.k} (h : twoRadius2AnyExp_Pre P R w t i)
    (hs : twoRadius2AnyExp_act P R w t i → (otherAt (twoRadius2AnyExp_view P R w t i)).isSome = false) :
    twoRadius2AnyExp_Pre P R w (t + 1) i := by
  have hn3 : 3 ≤ w.g.n := hw.2.2.2.1.2
  obtain ⟨-, hEnd, hport⟩ :=
    hR.ask w.g hw.1 hw.2.1 (by omega) w.bound (hw.2.2.2.2.1 rfl) (w.start i)
  obtain ⟨hpos, hc⟩ := h
  by_cases ha : twoRadius2AnyExp_act P R w t i
  · have ho := hs ha
    have hwk := ha.1
    have hsu : t + 1 - w.wake i = (t - w.wake i) + 1 := by omega
    rcases hc with ⟨f, hm, hf, hst, hle⟩ | ⟨hend, hc⟩
    · cases hP : P.ask w.bound (P.run w.g w.bound (w.start i) (t - w.wake i)).2
          (twoRadius2ViewExp_solo w.g (P.run w.g w.bound (w.start i) (t - w.wake i)).1 none) with
      | none =>
        have htr : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) = (.wait 0, .stay) := by
          rw [hm]
          simp only [twoRadius2AnyExp_tr, ho, Bool.false_eq_true, ↓reduceIte]
          rw [show (twoRadius2AnyExp_view P R w t i).entry = (twoRadius2AnyExp_st P R w t i).entry from rfl, hf,
            twoRadius2AnyExp_bare w t i, hpos, hP]
        obtain ⟨h1, h2, h3, h4⟩ := twoRadius2AnyExp_stay ha htr
        have hx := twoRadius2AnyExp_run_end hP (t + 1 - w.wake i) (by omega)
        refine ⟨by rw [h2, hpos, hx], Or.inr ⟨by rw [hx]; exact hP,
          Or.inl ⟨0, t - w.wake i, h1, h4, by omega, hle, by omega⟩⟩⟩
      | some r =>
        obtain ⟨p, f'⟩ := r
        have hp := hport _ _ _ hP
        have htr : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) =
            (.expl f', .move p) := by
          rw [hm]
          simp only [twoRadius2AnyExp_tr, ho, Bool.false_eq_true, ↓reduceIte]
          rw [show (twoRadius2AnyExp_view P R w t i).entry = (twoRadius2AnyExp_st P R w t i).entry from rfl, hf,
            twoRadius2AnyExp_bare w t i, hpos, hP]
        obtain ⟨h1, h2, h3, h4⟩ := twoRadius2AnyExp_move ha htr (by rw [hpos]; exact hp)
        have hx : P.run w.g w.bound (w.start i) (t + 1 - w.wake i) =
            (w.g.nbr (P.run w.g w.bound (w.start i) (t - w.wake i)).1 p,
              f' (w.g.back (P.run w.g w.bound (w.start i) (t - w.wake i)).1 p)) := by
          rw [hsu, twoRadius2AnyExp_run_succ]; simp only [TwoRadius2ViewExp.next_ask, hP]
        have hlt : t - w.wake i ≠ R w.bound := fun h => by rw [h, hEnd] at hP; cases hP
        exact ⟨by rw [h2, hpos, hx], Or.inl ⟨f', h1, by rw [h3, hx, hpos]; rfl, h4, by omega⟩⟩
    · have hx := twoRadius2AnyExp_run_end hend (t + 1 - w.wake i) (by omega)
      rcases hc with ⟨c, e, hm, hst, hc, he, ht⟩ | ⟨hst, -⟩
      · by_cases h2R : 2 * R w.bound ≤ c
        · have htr : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) =
              (.done, .stop) := by
            rw [hm]; simp only [twoRadius2AnyExp_tr, ho, Bool.false_eq_true, ↓reduceIte, h2R]
          obtain ⟨h2, h4⟩ := twoRadius2AnyExp_stop ha htr
          exact ⟨by rw [h2, hpos, hx], Or.inr ⟨by rw [hx]; exact hend,
            Or.inr ⟨h4, by omega⟩⟩⟩
        · have htr : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) =
              (.wait (c + 1), .stay) := by
            rw [hm]; simp only [twoRadius2AnyExp_tr, ho, Bool.false_eq_true, ↓reduceIte, h2R]
          obtain ⟨h1, h2, h3, h4⟩ := twoRadius2AnyExp_stay ha htr
          exact ⟨by rw [h2, hpos, hx], Or.inr ⟨by rw [hx]; exact hend,
            Or.inl ⟨c + 1, e, h1, h4, by omega, he, by omega⟩⟩⟩
      · have h1 := ha.2
        rw [hst] at h1
        cases h1
  · unfold twoRadius2AnyExp_Pre
    rw [twoRadius2AnyExp_st_idle P R w t i ha, twoRadius2AnyExp_mem_idle P R w t i ha]
    by_cases hwk : t < w.wake i
    · rw [show t + 1 - w.wake i = t - w.wake i by omega]
      refine ⟨hpos, ?_⟩
      rcases hc with h | ⟨-, ⟨c, e, -, -, -, -, ht⟩ | ⟨-, ht⟩⟩
      · exact Or.inl h
      · omega
      · omega
    · have hst : (twoRadius2AnyExp_st P R w t i).stopped = true := by
        unfold twoRadius2AnyExp_act at ha
        cases h : (twoRadius2AnyExp_st P R w t i).stopped with
        | true => rfl
        | false => exact absurd ⟨by omega, h⟩ ha
      rcases hc with ⟨f, -, -, h, -⟩ | ⟨hend, ⟨c, e, -, h, -⟩ | ⟨-, ht⟩⟩
      · rw [hst] at h; cases h
      · rw [hst] at h; cases h
      · have hx := twoRadius2AnyExp_run_end hend (t + 1 - w.wake i) (by omega)
        exact ⟨by rw [hpos, hx], Or.inr ⟨by rw [hx]; exact hend, Or.inr ⟨hst, by omega⟩⟩⟩

/-- Some acting agent has the other within distance 2 in round `t`. -/
def twoRadius2AnyExp_Seen (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (w : CFInstance) (t : ℕ) : Prop :=
  ∃ i j : Fin w.k, j ≠ i ∧ twoRadius2AnyExp_act P R w t i ∧
    Near w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos

/-- **The exploration era**: up to the first approach both agents are in exploration or wait, or
have stopped, and they are on distinct nodes. -/
theorem twoRadius2AnyExp_era (hR : P.ExploresWithin R) (w : CFInstance)
    (hw : WellFormed axes_two_radius_2 w) : ∀ t, (∀ t' < t, ¬ twoRadius2AnyExp_Seen P R w t') →
      (∀ i, twoRadius2AnyExp_Pre P R w t i) ∧
        ∀ i j : Fin w.k, i ≠ j → (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨fun i => ?_, fun i j hij h => hij (hw.2.2.1 h)⟩
    unfold twoRadius2AnyExp_Pre
    rw [Nat.zero_sub]
    exact ⟨rfl, Or.inl ⟨fun _ => P.start w.bound, rfl, rfl, rfl, Nat.zero_le _⟩⟩
  | succ t ih =>
    intro hno
    obtain ⟨hpre, hd⟩ := ih (fun t' ht' => hno t' (by omega))
    have hn := hno t (by omega)
    refine ⟨fun i => twoRadius2AnyExp_pre_step hR hw (hpre i) (fun ha => ?_), fun i j hij => ?_⟩
    · obtain ⟨j, hj⟩ := other_exists w hk i
      cases h : (otherAt (twoRadius2AnyExp_view P R w t i)).isSome with
      | false => rfl
      | true => exact absurd ⟨i, j, hj, ha, (twoRadius2AnyExp_near_iff w t i j hk hj).1 h⟩ hn
    · by_cases hN : Near w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos
      · have h1 : ¬ twoRadius2AnyExp_act P R w t i := fun h => hn ⟨i, j, Ne.symm hij, h, hN⟩
        have h2 : ¬ twoRadius2AnyExp_act P R w t j := fun h => hn ⟨j, i, hij, h, near_symm w.g hw.1 hN⟩
        rw [twoRadius2AnyExp_st_idle P R w t i h1, twoRadius2AnyExp_st_idle P R w t j h2]
        exact hd i j hij
      · exact ne_of_not_near w.g hw.1 hN (twoRadius2AnyExp_pos_succ w t i) (twoRadius2AnyExp_pos_succ w t j)

/-- **The first approach**: at the first round `T` in which an acting agent `i` sees the other,
the other has not stopped, and `T` is at most `R(N)` rounds after the later wake-up. -/
theorem twoRadius2AnyExp_approach (hR : P.ExploresWithin R) (w : CFInstance)
    (hw : WellFormed axes_two_radius_2 w) (T : ℕ) (hmin : ∀ t' < T, ¬ twoRadius2AnyExp_Seen P R w t')
    (i j : Fin w.k) (hij : j ≠ i) (ha : twoRadius2AnyExp_act P R w T i)
    (hN : Near w.g (twoRadius2AnyExp_st P R w T i).pos (twoRadius2AnyExp_st P R w T j).pos) :
    (twoRadius2AnyExp_st P R w T j).stopped = false ∧ T ≤ lastWake w + R w.bound := by
  have hn3 : 3 ≤ w.g.n := hw.2.2.2.1.2
  have hE : ∀ a, _ := fun a =>
    hR.ask w.g hw.1 hw.2.1 (by omega) w.bound (hw.2.2.2.2.1 rfl) (w.start a)
  have hera : ∀ q ≤ T, _ := fun q hq => twoRadius2AnyExp_era hR w hw q (fun t' ht' => hmin t' (by omega))
  have hlate : ∀ q ≤ T, ∀ a, w.wake a + R w.bound ≤ q →
      (twoRadius2AnyExp_st P R w q a).pos = (P.run w.g w.bound (w.start a) (R w.bound)).1 := by
    intro q hq a hqa
    rw [((hera q hq).1 a).1, twoRadius2AnyExp_run_end (hE a).2.1 (q - w.wake a) (by omega)]
  have key : ∀ q ≤ T, w.wake i + R w.bound ≤ q → w.wake j + R w.bound ≤ q → q = T := by
    intro q hq h1 h2
    by_contra hne
    refine hmin q (by omega) ⟨i, j, hij, ⟨by omega, ?_⟩, ?_⟩
    · cases h : (twoRadius2AnyExp_st P R w q i).stopped with
      | false => rfl
      | true =>
        have h3 := twoRadius2AnyExp_stopped_add w q i h (T - q)
        rw [show q + (T - q) = T by omega] at h3
        have h4 := ha.2
        rw [h3, h] at h4
        cases h4
    · rw [hlate q hq i h1, hlate q hq j h2, ← hlate T le_rfl i (by omega),
        ← hlate T le_rfl j (by omega)]
      exact hN
  constructor
  · cases hst : (twoRadius2AnyExp_st P R w T j).stopped with
    | false => rfl
    | true =>
      exfalso
      have hT : w.wake j + 2 * R w.bound + 2 ≤ T := by
        rcases ((hera T le_rfl).1 j).2 with ⟨f, -, -, h, -⟩ | ⟨-, ⟨c, e, -, h, -⟩ | ⟨-, h⟩⟩
        · rw [hst] at h; cases h
        · rw [hst] at h; cases h
        · exact h
      obtain ⟨s, hs, hv⟩ := (hE j).1 (w.start i)
      have hwi : w.wake i < w.wake j + s := by
        by_contra hge
        have hq : w.wake j + s ≤ T := by omega
        have h1 := ((hera _ hq).1 i).1
        have h2 := ((hera _ hq).1 j).1
        rw [show w.wake j + s - w.wake i = 0 by omega] at h1
        rw [show w.wake j + s - w.wake j = s by omega, hv] at h2
        exact (hera _ hq).2 i j (Ne.symm hij) (h1.trans h2.symm)
      have := key (w.wake j + 2 * R w.bound) (by omega) (by omega) (by omega)
      omega
  · by_contra hlt
    have h1 : w.wake i ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ i)
    have h2 : w.wake j ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ j)
    have := key (lastWake w + R w.bound) (by omega) (by omega) (by omega)
    omega

/-! ## The handshake, transferred from `r2Algo` -/

/-- `RowsTwoRadius2Time.twoRadius2Time_jointStart` for a first approach that is not later than the
last wake-up; and the agent that then sleeps wakes within distance 2 of the other. -/
theorem twoRadius2AnyExp_js (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (T0 : ℕ)
    (hmin : ∀ t' < T0 + 1, ∀ i, Low w t' i) (A : Fin w.k) (hA : ¬ Low w (T0 + 1) A)
    (hT0 : T0 ≤ lastWake w) :
    (∃ t1, t1 ≤ lastWake w + 16 ∧ JointStart w t1) ∧
      ∀ i j, j ≠ i → T0 + 1 ≤ w.wake i →
        Near w.g (st w (w.wake i) i).pos (st w (w.wake i) j).pos := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  obtain ⟨B, hBA⟩ := other_exists w hk A
  have hAB : A ≠ B := Ne.symm hBA
  have haA : Active w T0 A := by
    by_contra hi
    apply hA
    unfold Low
    rw [memAt_succ_idle w T0 A hi]
    exact hmin T0 (by omega) A
  obtain ⟨hd, hnear, hOA, hB⟩ := first_approach w hw T0 hmin A B hAB hA
  have hwB : w.wake B ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ B)
  have hposB : T0 + 1 ≤ w.wake B →
      ∀ r, r ≤ w.wake B → (st w r B).pos = (st w (T0 + 1) B).pos := by
    intro hwk r hr
    rw [st_of_le_wake w B r hr, st_of_le_wake w B (T0 + 1) hwk]
  have hnS : T0 + 1 ≤ w.wake B →
      Near w.g (st w (w.wake B) B).pos (st w (w.wake B) A).pos := by
    intro hwk
    rw [hposB hwk _ le_rfl]
    apply near_symm w.g hp
    rcases TwoRadius2Frozen.frozen_cycle w hw (T0 + 1) A B hAB hd hnear hOA (w.wake B)
        (fun r _ h2 => hposB hwk r h2) with ⟨-, hr⟩ | ⟨p, -, hsf, hr⟩
    · rw [hr _ hwk (by omega)]; exact hnear
    · rw [hr _ hwk (by omega)]
      split
      · exact hsf.2.2.1
      · exact hnear
  refine ⟨?_, ?_⟩
  · have finish : ∀ s, s ≤ lastWake w + 14 →
        TwoRadius2Depart.Settled w s A B (st w (T0 + 1) A).pos (st w (T0 + 1) B).pos →
        ∃ t1, t1 ≤ lastWake w + 16 ∧ JointStart w t1 := fun s hs h =>
      ⟨s + 2, by omega, (TwoRadius2Handshake.settled_tail w hk s A B hAB _ _ h).2⟩
    rcases hB with hB | ⟨hwk, -⟩ | hB
    · obtain ⟨s, hs, h⟩ := twoRadius2Time_handshake w hw (T0 + 1) (T0 + 1) (T0 + 1) A B hAB hd
        hnear hOA (Or.inl ⟨rfl, rfl⟩) (fun r h1 h2 => by rw [show r = T0 + 1 by omega]) hB
      exact finish s (by omega) h
    · have haB : Active w (w.wake B) B := ⟨le_rfl, by rw [st_of_le_wake w B _ le_rfl]⟩
      have ho := (otherAt_viewOf_isSome_iff w (w.wake B) B A hk hAB).2 (hnS hwk)
      have htr : tr w.bound (memAt w (w.wake B) B) (viewOf w (w.wake B) B) =
          startObs Mem.init (viewOf w (w.wake B) B) := by
        rw [memAt_of_le_wake w B _ le_rfl]
        simp only [tr, upd, Mem.init, ho]
        rfl
      have hm1 : memAt w (w.wake B + 1) B = (startObs Mem.init (viewOf w (w.wake B) B)).1 := by
        rw [memAt_succ_active w _ B haB, htr]
      have hp1 : (st w (w.wake B + 1) B).pos = (st w (w.wake B) B).pos := by
        rw [pos_succ_active w _ B haB, htr]; rfl
      obtain ⟨s, hs, h⟩ := twoRadius2Time_handshake w hw (T0 + 1) (w.wake B + 1) (w.wake B) A B
        hAB hd hnear hOA (Or.inr ⟨hwk, rfl⟩)
        (fun r _ h2 => by
          rcases (show r ≤ w.wake B ∨ r = w.wake B + 1 by omega) with h | rfl
          · exact hposB hwk r h
          · rw [hp1]; exact hposB hwk _ le_rfl)
        (by rw [hm1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      exact finish s (by omega) h
    · exact absurd hB (TwoRadius2NoStop.no_stopped_at_approach w hw (T0 + 1) hmin A B hAB hA)
  · intro i j hij hwk
    by_cases hi : i = A
    · subst hi
      have := haA.1
      omega
    · obtain rfl : i = B := other_eq w hk hBA hi
      obtain rfl : j = A := other_eq w hk hAB hij
      exact hnS hwk

/-- A step of the synchronised phase of `r2Algo` stays in it or ends. -/
theorem twoRadius2AnyExp_mode_joint (N : ℕ) (m : Mem) (v : View) (h : 5 ≤ m.mode) :
    5 ≤ (jointStep N m v).1.mode := by
  have hj := jt_mode N m v
  unfold jointStep
  split
  · show 5 ≤ 6; omega
  · dsimp only
    have hj' : 5 ≤ (jointTarget N m v).2.mode := by omega
    repeat' split
    all_goals first
      | exact h
      | exact hj'

/-- The synchronised phase of `r2Algo` never returns to the handshake. -/
theorem twoRadius2AnyExp_mode (N : ℕ) (m0 : Mem) (v : View)
    (h : 5 ≤ m0.mode ∨ (m0.mode = 4 ∧ 3 ≤ m0.cnt)) : 5 ≤ (tr N m0 v).1.mode := by
  have hm := (upd_field m0 v).1
  have hc := (upd_field m0 v).2.1
  unfold tr
  generalize upd m0 v = m at hm hc ⊢
  dsimp only
  split
  · omega
  · omega
  · omega
  · omega
  · have h3 : 3 ≤ m.cnt := by omega
    unfold settleStep
    rw [ite_eq_left h3]
    exact twoRadius2AnyExp_mode_joint N _ v (le_refl 5)
  · exact twoRadius2AnyExp_mode_joint N _ v (by omega)
  · rename_i h0 h1 h2 h3 h4 h5
    rcases h with h | h
    · show 5 ≤ m.mode
      omega
    · exact (h4 (hm.trans h.1)).elim

/-- Before the joint start of `r2Algo` no agent has finished the settling. -/
theorem twoRadius2AnyExp_not_settled (w : CFInstance) (t1 : ℕ) (hJ : JointStart w t1) (t : ℕ) (ht : t < t1)
    (i : Fin w.k) (ha : Active w t i) : ¬ ((memAt w t i).mode = 4 ∧ 3 ≤ (memAt w t i).cnt) := by
  intro h
  have key : ∀ s, 5 ≤ (memAt w (t + 1 + s) i).mode := by
    intro s
    induction s with
    | zero =>
      show 5 ≤ (memAt w (t + 1) i).mode
      rw [memAt_succ_active w t i ha]; exact twoRadius2AnyExp_mode _ _ _ (Or.inr h)
    | succ s ih =>
      show 5 ≤ (memAt w (t + 1 + s + 1) i).mode
      by_cases hs : Active w (t + 1 + s) i
      · rw [memAt_succ_active w _ i hs]; exact twoRadius2AnyExp_mode _ _ _ (Or.inl ih)
      · rw [memAt_succ_idle w _ i hs]; exact ih
  have h1 := key (t1 - (t + 1))
  rw [show t + 1 + (t1 - (t + 1)) = t1 by omega, (hJ i).2.1] at h1
  omega

/-- **The simulation**: agent `i` of the run is on the node of the run of `r2Algo` on `w'`; it has
not begun the handshake in either run, or it has in both, with the same memory. -/
def twoRadius2AnyExp_Sim (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (w : CFInstance) (q : Fin w.k → Fin w.g.n)
    (u : Fin w.k → ℕ) (t : ℕ) (i : Fin w.k) : Prop :=
  (st (twoRadius2AnyExp_snap w q u) t i).pos = (twoRadius2AnyExp_st P R w t i).pos ∧
  ((t ≤ u i ∧ (twoRadius2AnyExp_st P R w t i).stopped = false ∧
      ((∃ f, twoRadius2AnyExp_mem P R w t i = .expl f) ∨ ∃ c, twoRadius2AnyExp_mem P R w t i = .wait c)) ∨
    ∃ h, twoRadius2AnyExp_mem P R w t i = .hand (memAt (twoRadius2AnyExp_snap w q u) t i) h ∧ u i ≤ t ∧ w.wake i ≤ t ∧
      (twoRadius2AnyExp_st P R w t i).stopped = (st (twoRadius2AnyExp_snap w q u) t i).stopped ∧
      (st (twoRadius2AnyExp_snap w q u) t i).entry = if h then (twoRadius2AnyExp_st P R w t i).entry else none)

/-- The views of the two runs agree up to the hidden entry port. -/
theorem twoRadius2AnyExp_sim_view (w : CFInstance) (q : Fin w.k → Fin w.g.n) (u : Fin w.k → ℕ) (t : ℕ)
    (i : Fin w.k) (h : Bool)
    (hpos : ∀ j, (st (twoRadius2AnyExp_snap w q u) t j).pos = (twoRadius2AnyExp_st P R w t j).pos)
    (he : (st (twoRadius2AnyExp_snap w q u) t i).entry = if h then (twoRadius2AnyExp_st P R w t i).entry else none) :
    viewOf (twoRadius2AnyExp_snap w q u) t i = twoRadius2AnyExp_mask h (twoRadius2AnyExp_view P R w t i) := by
  have h1 : (fun j => (st (twoRadius2AnyExp_snap w q u) t j).pos) = fun j => (twoRadius2AnyExp_st P R w t j).pos :=
    funext hpos
  unfold viewOf
  rw [h1, he]
  rfl

/-- **The handshake is that of `r2Algo`** up to the joint start `t1` of `r2Algo` on the instance
that starts in round `T` from the present nodes. -/
theorem twoRadius2AnyExp_sim (w : CFInstance) (hk : w.k = 2) (q : Fin w.k → Fin w.g.n) (T t1 : ℕ)
    (hq : ∀ i, q i = (twoRadius2AnyExp_st P R w T i).pos)
    (hT : ∀ i, (twoRadius2AnyExp_st P R w T i).stopped = false ∧
      ((∃ f, twoRadius2AnyExp_mem P R w T i = .expl f) ∨ ∃ c, twoRadius2AnyExp_mem P R w T i = .wait c))
    (hJ : JointStart (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t1)
    (hnear : ∀ i j : Fin w.k, j ≠ i →
      Near w.g (st (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) (max T (w.wake i)) i).pos
        (st (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) (max T (w.wake i)) j).pos) :
    ∀ d, T + d ≤ t1 → ∀ i, twoRadius2AnyExp_Sim P R w q (fun j => max T (w.wake j)) (T + d) i := by
  intro d
  induction d with
  | zero =>
    intro _ i
    refine ⟨?_, Or.inl ⟨le_max_left _ _, hT i⟩⟩
    rw [st_of_le_wake (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) i (T + 0) (le_max_left _ _)]
    exact hq i
  | succ d ih =>
    intro hd
    have ih := ih (by omega)
    generalize htt : T + d = t at ih
    have hTt : T ≤ t := by omega
    have ht1 : t < t1 := by omega
    show ∀ i, twoRadius2AnyExp_Sim P R w q (fun j => max T (w.wake j)) (T + d + 1) i
    rw [htt]
    intro i
    obtain ⟨j, hj⟩ := other_exists w hk i
    obtain ⟨hpos, hc⟩ := ih i
    have hpall : ∀ j, _ := fun j => (ih j).1
    rcases hc with ⟨hle, hst, hm⟩ | ⟨h, hm, hu, hwk, hst, he⟩
    · rcases Nat.lt_or_ge t (max T (w.wake i)) with hlt | hge
      · have hi1 : ¬ Active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i := fun h => by
          have h1 : max T (w.wake i) ≤ t := h.1
          omega
        have hi2 : ¬ twoRadius2AnyExp_act P R w t i := fun h => by have h1 := h.1; omega
        unfold twoRadius2AnyExp_Sim
        rw [st_succ_idle (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i hi1, twoRadius2AnyExp_st_idle P R w t i hi2, twoRadius2AnyExp_mem_idle P R w t i hi2]
        exact ⟨hpos, Or.inl ⟨hlt, hst, hm⟩⟩
      · have hteq : t = max T (w.wake i) := le_antisymm hle hge
        have hs0 := st_of_le_wake (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) i t hle
        have hm0 := memAt_of_le_wake (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) i t hle
        have ha1 : Active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i :=
          ⟨hge, by rw [hs0]⟩
        have ha2 : twoRadius2AnyExp_act P R w t i := ⟨by omega, hst⟩
        have hN := hnear i j hj
        rw [← hteq, hpall i, hpall j] at hN
        have ho := (twoRadius2AnyExp_near_iff w t i j hk hj).2 hN
        have htr : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) (twoRadius2AnyExp_view P R w t i) =
            twoRadius2AnyExp_obs P (twoRadius2AnyExp_view P R w t i) := by
          rcases hm with ⟨f, hm⟩ | ⟨c, hm⟩ <;> rw [hm] <;> simp only [twoRadius2AnyExp_tr, ho, ↓reduceIte]
        obtain ⟨h1, h2, h3, h4⟩ := twoRadius2AnyExp_stay ha2 htr
        have hv := twoRadius2AnyExp_sim_view w q _ t i false hpall (by rw [hs0]; rfl)
        have ho' : (otherAt (viewOf (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)).isSome =
            true := by rw [hv]; exact ho
        have htr' : tr w.bound (memAt (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)
            (viewOf (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i) =
            startObs Mem.init (viewOf (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i) := by
          rw [hm0]
          simp only [tr, upd, Mem.init, ho']
          rfl
        have hst' := st_succ_active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i ha1
        have hme' := memAt_succ_active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i ha1
        rw [show (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)).bound = w.bound from rfl, htr'] at hst' hme'
        have hu1 : max T (w.wake i) ≤ t + 1 := by omega
        refine ⟨?_, Or.inr ⟨false, ?_, hu1, by omega, ?_, ?_⟩⟩
        · rw [h2, hst']; exact hpos
        · rw [h1, hme', hv]; rfl
        · rw [h4, hst']; rfl
        · rw [hst', hs0]; rfl
    · have hs1 : (st (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i).stopped = false := by
        cases hx : (st (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i).stopped with
        | false => rfl
        | true =>
          have h1 := TwoRadius2NoStop.stopped_later
            (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) i t hx t1 ht1.le
          have h2 := (hJ i).1.2
          rw [h1] at h2
          cases h2
      have ha1 : Active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i := ⟨hu, hs1⟩
      have ha2 : twoRadius2AnyExp_act P R w t i := ⟨hwk, hst.trans hs1⟩
      have hno := twoRadius2AnyExp_not_settled _ t1 hJ t ht1 i ha1
      have hv := twoRadius2AnyExp_sim_view w q _ t i h hpall he
      have hst' := st_succ_active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i ha1
      have hme' := memAt_succ_active (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i ha1
      have hst2 := twoRadius2AnyExp_st_act P R w t i ha2
      have hme2 := twoRadius2AnyExp_mem_act P R w t i ha2
      rw [hm] at hst2 hme2
      simp only [twoRadius2AnyExp_tr, hno, ↓reduceIte, ← hv] at hst2 hme2
      rw [show (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)).bound = w.bound from rfl] at hst' hme'
      have hu1 : max T (w.wake i) ≤ t + 1 := Nat.le_succ_of_le hu
      refine ⟨?_, Or.inr ⟨_, hme2.trans (by rw [hme']), hu1, by omega, ?_, ?_⟩⟩
      · rw [hst', hst2, applyAct_pos, applyAct_pos, hpos]
      · rw [hst', hst2]
        generalize (tr w.bound (memAt (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)
          (viewOf (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)).2 = a
        cases a <;> rfl
      · rw [hst', hst2]
        generalize (tr w.bound (memAt (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)
          (viewOf (twoRadius2AnyExp_snap w q fun j => max T (w.wake j)) t i)).2 = a
        have hdg : (twoRadius2AnyExp_view P R w t i).deg = w.g.deg (twoRadius2AnyExp_st P R w t i).pos := rfl
        cases a with
        | stay => simpa [applyAct, twoRadius2AnyExp_moved] using he
        | stop => simpa [applyAct, twoRadius2AnyExp_moved] using he
        | move p =>
          by_cases hpd : p < w.g.deg (twoRadius2AnyExp_st P R w t i).pos
          · simp [applyAct, twoRadius2AnyExp_moved, hdg, hpos, hpd]
          · simpa [applyAct, twoRadius2AnyExp_moved, hdg, hpos, hpd] using he

/-! ## The route of the synchronised phase -/

/-- One move of the continued procedure. -/
def twoRadius2AnyExp_next (P : TwoRadius2ViewExp) (g : CFGraph) (N : ℕ) (x : Fin g.n × (P.Conf ⊕ Option ℕ)) :
    Fin g.n × (P.Conf ⊕ Option ℕ) :=
  (g.nbr x.1 (twoRadius2AnyExp_pad P N x.2 (twoRadius2ViewExp_solo g x.1 none)).1,
    (twoRadius2AnyExp_pad P N x.2 (twoRadius2ViewExp_solo g x.1 none)).2 (g.back x.1 (twoRadius2AnyExp_pad P N x.2 (twoRadius2ViewExp_solo g x.1 none)).1))

/-- The continued procedure after `s` moves from `a`. -/
def twoRadius2AnyExp_walk (P : TwoRadius2ViewExp) (g : CFGraph) (N : ℕ) (a : Fin g.n) (s : ℕ) :
    Fin g.n × (P.Conf ⊕ Option ℕ) := (twoRadius2AnyExp_next P g N)^[s] (a, .inl (P.start N))

/-- One move further. -/
theorem twoRadius2AnyExp_walk_succ (g : CFGraph) (N : ℕ) (a : Fin g.n) (s : ℕ) :
    twoRadius2AnyExp_walk P g N a (s + 1) = twoRadius2AnyExp_next P g N (twoRadius2AnyExp_walk P g N a s) :=
  Function.iterate_succ_apply' _ _ _

/-- **The continued procedure takes only ports of its node.** -/
theorem twoRadius2AnyExp_walk_port (hR : P.ExploresWithin R) (g : CFGraph) (hg : g.PortsOk)
    (hc : g.Connected) (hn : 2 ≤ g.n) (N : ℕ) (hN : g.n ≤ N) (a : Fin g.n) (s : ℕ) :
    (twoRadius2AnyExp_pad P N (twoRadius2AnyExp_walk P g N a s).2 (twoRadius2ViewExp_solo g (twoRadius2AnyExp_walk P g N a s).1 none)).1 <
      g.deg (twoRadius2AnyExp_walk P g N a s).1 := by
  have hdeg := deg_pos' g hc hn
  obtain ⟨-, -, hport⟩ := hR.ask g hg hc hn N hN a
  have key : ∀ x : Fin g.n × (P.Conf ⊕ Option ℕ),
      ((∃ r, x = ((P.run g N a r).1, .inl (P.run g N a r).2)) ∨ x.2 = .inr none ∨
        ∃ e, e < g.deg x.1 ∧ x.2 = .inr (some e)) →
      (twoRadius2AnyExp_pad P N x.2 (twoRadius2ViewExp_solo g x.1 none)).1 < g.deg x.1 ∧
      ((∃ r, twoRadius2AnyExp_next P g N x = ((P.run g N a r).1, .inl (P.run g N a r).2)) ∨
        (twoRadius2AnyExp_next P g N x).2 = .inr none ∨
        ∃ e, e < g.deg (twoRadius2AnyExp_next P g N x).1 ∧ (twoRadius2AnyExp_next P g N x).2 = .inr (some e)) := by
    rintro ⟨u, y⟩ (⟨r, hx⟩ | hx | ⟨e, he, hx⟩)
    · rw [hx]
      cases hP : P.ask N (P.run g N a r).2 (twoRadius2ViewExp_solo g (P.run g N a r).1 none) with
      | none =>
        simp only [twoRadius2AnyExp_next, twoRadius2AnyExp_pad, hP]
        exact ⟨hdeg _, Or.inr (Or.inr ⟨_, (hg.1 _ 0 (hdeg _)).1, rfl⟩)⟩
      | some z =>
        obtain ⟨p, f⟩ := z
        have hp := hport _ _ _ hP
        have hs : P.run g N a (r + 1) =
            (g.nbr (P.run g N a r).1 p, f (g.back (P.run g N a r).1 p)) := by
          rw [twoRadius2AnyExp_run_succ]; simp only [TwoRadius2ViewExp.next_ask, hP]
        simp only [twoRadius2AnyExp_next, twoRadius2AnyExp_pad, hP]
        exact ⟨hp, Or.inl ⟨r + 1, by rw [hs]⟩⟩
    · dsimp only at hx
      subst hx
      exact ⟨hdeg _, Or.inr (Or.inr ⟨_, (hg.1 _ 0 (hdeg _)).1, rfl⟩)⟩
    · dsimp only at hx he
      subst hx
      exact ⟨he, Or.inr (Or.inl rfl)⟩
  have hinv : ∀ s, ((∃ r, twoRadius2AnyExp_walk P g N a s = ((P.run g N a r).1, .inl (P.run g N a r).2)) ∨
      (twoRadius2AnyExp_walk P g N a s).2 = .inr none ∨
      ∃ e, e < g.deg (twoRadius2AnyExp_walk P g N a s).1 ∧ (twoRadius2AnyExp_walk P g N a s).2 = .inr (some e)) := by
    intro s
    induction s with
    | zero => exact Or.inl ⟨0, rfl⟩
    | succ s ih => rw [twoRadius2AnyExp_walk_succ]; exact (key _ ih).2
  exact (key _ (hinv s)).1

/-- The continued procedure visits every node within `R N` moves. -/
theorem twoRadius2AnyExp_walk_covers (hR : P.ExploresWithin R) (g : CFGraph) (hg : g.PortsOk)
    (hc : g.Connected) (hn : 2 ≤ g.n) (N : ℕ) (hN : g.n ≤ N) (a u : Fin g.n) :
    ∃ s ≤ R N, (twoRadius2AnyExp_walk P g N a s).1 = u := by
  classical
  obtain ⟨hcov, -, -⟩ := hR.ask g hg hc hn N hN a
  obtain ⟨s0, hs0, hv0⟩ := hcov u
  have hE : ∃ s, (P.run g N a s).1 = u := ⟨s0, hv0⟩
  have hv := Nat.find_spec hE
  have hle := (Nat.find_min' hE hv0).trans hs0
  have hmin : ∀ r < Nat.find hE, (P.run g N a r).1 ≠ u := fun r hr => Nat.find_min hE hr
  generalize Nat.find hE = s at hv hle hmin
  have hlive : ∀ r ≤ s, twoRadius2AnyExp_walk P g N a r = ((P.run g N a r).1, .inl (P.run g N a r).2) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      rw [twoRadius2AnyExp_walk_succ, ih (by omega)]
      cases hP : P.ask N (P.run g N a r).2 (twoRadius2ViewExp_solo g (P.run g N a r).1 none) with
      | none =>
        refine absurd ?_ (hmin r (by omega))
        rw [← twoRadius2AnyExp_run_end hP s (by omega)]
        exact hv
      | some z =>
        obtain ⟨p, f⟩ := z
        rw [twoRadius2AnyExp_run_succ]
        simp only [twoRadius2AnyExp_next, twoRadius2AnyExp_pad, hP, TwoRadius2ViewExp.next_ask]
  exact ⟨s, hle, by rw [hlive s le_rfl]; exact hv⟩

/-! ## The synchronised phase -/

/-- Agent `i` begins step `m` of the synchronised phase, begun in round `t0`, after `s` moves of
its route. -/
def twoRadius2AnyExp_J (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (w : CFInstance) (t0 t m : ℕ) (i : Fin w.k)
    (s : ℕ) : Prop :=
  twoRadius2AnyExp_act P R w t i ∧
  (twoRadius2AnyExp_st P R w t i).pos = (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).1 ∧
  ∃ f o, f ((twoRadius2AnyExp_st P R w t i).entry.getD 0) =
      (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).2 ∧
    ∀ v, twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w t i) v =
      twoRadius2AnyExp_joint P (2 * R w.bound + 1) w.bound (2 * m) f o v

/-- **One step (two rounds) of an agent** whose planned port is `q`. -/
theorem twoRadius2AnyExp_two (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2) (t0 t m : ℕ)
    (hm : m < 2 * R w.bound + 1) (i j : Fin w.k) (hij : j ≠ i) (s q : ℕ)
    (hJ : twoRadius2AnyExp_J P R w t0 t m i s)
    (hqe : q = (twoRadius2AnyExp_pad P w.bound (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).2
      (twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).1 none)).1)
    (hq : q < w.g.deg (twoRadius2AnyExp_st P R w t i).pos) :
    ((EvenMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos q ∧
        (twoRadius2AnyExp_st P R w (t + 1) i).pos = w.g.nbr (twoRadius2AnyExp_st P R w t i).pos q) ∨
      (¬ EvenMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos q ∧
        (twoRadius2AnyExp_st P R w (t + 1) i).pos = (twoRadius2AnyExp_st P R w t i).pos)) ∧
    ((OddMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos (twoRadius2AnyExp_st P R w (t + 1) j).pos q ∧
        (twoRadius2AnyExp_st P R w (t + 2) i).pos = w.g.nbr (twoRadius2AnyExp_st P R w t i).pos q) ∨
      (¬ OddMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos
          (twoRadius2AnyExp_st P R w (t + 1) j).pos q ∧
        (twoRadius2AnyExp_st P R w (t + 2) i).pos = (twoRadius2AnyExp_st P R w (t + 1) i).pos)) ∧
    (((twoRadius2AnyExp_st P R w (t + 2) i).pos = w.g.nbr (twoRadius2AnyExp_st P R w t i).pos q ∧
        twoRadius2AnyExp_J P R w t0 (t + 2) (m + 1) i (s + 1)) ∨
      ((twoRadius2AnyExp_st P R w (t + 2) i).pos = (twoRadius2AnyExp_st P R w t i).pos ∧
        twoRadius2AnyExp_J P R w t0 (t + 2) (m + 1) i s)) := by
  obtain ⟨ha, hpos, f, o, hf, htr⟩ := hJ
  have hwk := ha.1
  have hsucc := twoRadius2AnyExp_walk_succ (P := P) w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s
  unfold twoRadius2AnyExp_next at hsucc
  rw [← hqe] at hsucc
  obtain ⟨r, hr⟩ : ∃ r, r = twoRadius2AnyExp_pad P w.bound (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).2
      (twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s).1 none) := ⟨_, rfl⟩
  rw [← hr] at hqe hsucc
  subst hqe
  have hc0 : ¬ 2 * (2 * R w.bound + 1) ≤ 2 * m := by omega
  have hc1 : ¬ 2 * (2 * R w.bound + 1) ≤ 2 * m + 1 := by omega
  have hc2 : 2 * m % 2 = 0 := by omega
  have hc3 : ¬ (2 * m + 1) % 2 = 0 := by omega
  have hpad : twoRadius2AnyExp_pad P w.bound (f ((twoRadius2AnyExp_view P R w t i).entry.getD 0)) (twoRadius2ViewExp_bare (twoRadius2AnyExp_view P R w t i)) =
      r := by
    rw [show (twoRadius2AnyExp_view P R w t i).entry = (twoRadius2AnyExp_st P R w t i).entry from rfl, hf,
      twoRadius2AnyExp_bare w t i, hpos, hr]
  have h0 := htr (twoRadius2AnyExp_view P R w t i)
  unfold twoRadius2AnyExp_joint at h0
  rw [ite_eq_right hc0, ite_eq_left hc2, hpad] at h0
  have hev := twoRadius2AnyExp_even_iff w hp hk t i j hij r.1 hq
  by_cases hE : EvenMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos r.1
  · rw [ite_eq_left (hev.2 hE)] at h0
    obtain ⟨m1, p1, e1, s1⟩ := twoRadius2AnyExp_move ha h0 hq
    have ha1 : twoRadius2AnyExp_act P R w (t + 1) i := ⟨by omega, s1⟩
    have h1 : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w (t + 1) i) (twoRadius2AnyExp_view P R w (t + 1) i) =
        (.joint (2 * m + 1 + 1) r.2 none, .stay) := by
      rw [m1]
      simp only [twoRadius2AnyExp_tr, twoRadius2AnyExp_joint, hc1, hc3, ↓reduceIte]
    obtain ⟨m2, p2, e2, s2⟩ := twoRadius2AnyExp_stay ha1 h1
    refine ⟨Or.inl ⟨hE, p1⟩, Or.inr ⟨fun h => h.2.1 hE, p2⟩, Or.inl ⟨p2.trans p1, ?_⟩⟩
    refine ⟨⟨by omega, s2⟩, ?_, r.2, none, ?_, fun v => ?_⟩
    · rw [hsucc]; exact (p2.trans p1).trans (by rw [hpos])
    · rw [hsucc]
      show r.2 ((twoRadius2AnyExp_st P R w (t + 1 + 1) i).entry.getD 0) = _
      rw [e2, e1, hpos]; rfl
    · show twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w (t + 1 + 1) i) v = _
      rw [m2]; rfl
  · have hN : Near w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos :=
      by_contra fun h => hE (Or.inl h)
    obtain ⟨ws, hws⟩ := Option.isSome_iff_exists.1 ((twoRadius2AnyExp_near_iff w t i j hk hij).2 hN)
    rw [ite_eq_right (fun h => hE (hev.1 h)), hws] at h0
    obtain ⟨m1, p1, e1, s1⟩ := twoRadius2AnyExp_stay ha h0
    have ha1 : twoRadius2AnyExp_act P R w (t + 1) i := ⟨by omega, s1⟩
    have hodd := twoRadius2AnyExp_odd_iff w hk t i j hij r.1 hq ws hws p1
    have hpad1 : twoRadius2AnyExp_pad P w.bound (f ((twoRadius2AnyExp_view P R w (t + 1) i).entry.getD 0))
        (twoRadius2ViewExp_bare (twoRadius2AnyExp_view P R w (t + 1) i)) = r := by
      rw [show (twoRadius2AnyExp_view P R w (t + 1) i).entry = (twoRadius2AnyExp_st P R w (t + 1) i).entry from rfl, e1, hf,
        twoRadius2AnyExp_bare w (t + 1) i, p1,
        hpos, hr]
    have h1 : twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w (t + 1) i) (twoRadius2AnyExp_view P R w (t + 1) i) =
        if twoRadius2AnyExp_odd (twoRadius2AnyExp_view P R w (t + 1) i) r.1 ws = true then
          (.joint (2 * m + 1 + 1) r.2 none, .move r.1)
        else (.joint (2 * m + 1 + 1) f none, .stay) := by
      rw [m1]
      simp only [twoRadius2AnyExp_tr, twoRadius2AnyExp_joint, hc1, hc3, ↓reduceIte, hpad1]
    refine ⟨Or.inr ⟨hE, p1⟩, ?_⟩
    by_cases hO : twoRadius2AnyExp_odd (twoRadius2AnyExp_view P R w (t + 1) i) r.1 ws = true
    · rw [ite_eq_left hO] at h1
      obtain ⟨m2, p2, e2, s2⟩ := twoRadius2AnyExp_move ha1 h1 (by rw [p1]; exact hq)
      rw [p1] at p2 e2
      refine ⟨Or.inl ⟨⟨hN, hE, hodd.1 hO⟩, p2⟩, Or.inl ⟨p2, ?_⟩⟩
      refine ⟨⟨by omega, s2⟩, ?_, r.2, none, ?_, fun v => ?_⟩
      · rw [hsucc]; exact p2.trans (by rw [hpos])
      · rw [hsucc]
        show r.2 ((twoRadius2AnyExp_st P R w (t + 1 + 1) i).entry.getD 0) = _
        rw [e2, hpos]; rfl
      · show twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w (t + 1 + 1) i) v = _
        rw [m2]; rfl
    · rw [ite_eq_right hO] at h1
      obtain ⟨m2, p2, e2, s2⟩ := twoRadius2AnyExp_stay ha1 h1
      refine ⟨Or.inr ⟨fun h => hO (hodd.2 h.2.2), p2⟩, Or.inr ⟨p2.trans p1, ?_⟩⟩
      refine ⟨⟨by omega, s2⟩, (p2.trans p1).trans hpos, f, none, ?_, fun v => ?_⟩
      · show f ((twoRadius2AnyExp_st P R w (t + 1 + 1) i).entry.getD 0) = _
        rw [e2, e1]; exact hf
      · show twoRadius2AnyExp_tr P R w.bound (twoRadius2AnyExp_mem P R w (t + 1 + 1) i) v = _
        rw [m2]; rfl

/-- **The synchronised phase**: begun in round `t0` by both agents on distinct nodes, it keeps
them apart for ever, each agent visits every node, and both have stopped `4 R(N) + 3` rounds
later. -/
theorem twoRadius2AnyExp_phase (hR : P.ExploresWithin R) (w : CFInstance)
    (hw : WellFormed axes_two_radius_2 w) (t0 : ℕ) (h0 : ∀ i, twoRadius2AnyExp_J P R w t0 t0 0 i 0)
    (hd0 : ∀ i j : Fin w.k, i ≠ j → (twoRadius2AnyExp_st P R w t0 i).pos ≠ (twoRadius2AnyExp_st P R w t0 j).pos) :
    (∀ t, t0 ≤ t → ∀ i j : Fin w.k, i ≠ j → (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos) ∧
    (∀ i u, ∃ t, (twoRadius2AnyExp_st P R w t i).pos = u) ∧
    ∀ i, (twoRadius2AnyExp_st P R w (t0 + 4 * R w.bound + 3) i).stopped = true := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hn3 : 3 ≤ w.g.n := hw.2.2.2.1.2
  have hN : w.g.n ≤ w.bound := hw.2.2.2.2.1 rfl
  have hport := fun a s =>
    twoRadius2AnyExp_walk_port hR w.g hw.1 hw.2.1 (by omega) w.bound hN a s
  have main : ∀ m, m ≤ 2 * R w.bound + 1 →
      (∀ t, t0 ≤ t → t ≤ t0 + 2 * m → ∀ i j : Fin w.k, i ≠ j →
        (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos) ∧
      ∀ i, ∃ s, twoRadius2AnyExp_J P R w t0 (t0 + 2 * m) m i s ∧
        (∀ s' ≤ s, ∃ t, (twoRadius2AnyExp_st P R w t i).pos =
          (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos s').1) ∧
        (m ≤ 2 * s ∨ (m ≤ 2 * s + 1 ∧ ∀ j, j ≠ i → (twoRadius2AnyExp_st P R w (t0 + 2 * m) j).pos =
          (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos (s + 1)).1)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun t h1 h2 => ?_, fun i => ⟨0, h0 i, fun s' hs' => ⟨t0, ?_⟩, Or.inl le_rfl⟩⟩
      · obtain rfl : t = t0 := by omega
        exact hd0
      · obtain rfl : s' = 0 := by omega
        rfl
    | succ m ih =>
      intro hm
      obtain ⟨hD, hI⟩ := ih (by omega)
      show (∀ t, t0 ≤ t → t ≤ t0 + 2 * m + 2 → _) ∧ ∀ i, ∃ s,
        twoRadius2AnyExp_J P R w t0 (t0 + 2 * m + 2) (m + 1) i s ∧ _ ∧
          (_ ∨ (_ ∧ ∀ j, j ≠ i → (twoRadius2AnyExp_st P R w (t0 + 2 * m + 2) j).pos = _))
      generalize htt : t0 + 2 * m = t at hD hI ⊢
      have hDt := hD t (by omega) le_rfl
      refine ⟨fun t' h1 h2 i j hij => ?_, fun i => ?_⟩
      · rcases (show t' ≤ t ∨ t' = t + 1 ∨ t' = t + 2 by omega) with h | h
        · exact hD t' h1 h i j hij
        · obtain ⟨si, hJi, -⟩ := hI i
          obtain ⟨sj, hJj, -⟩ := hI j
          have hqi := hport (twoRadius2AnyExp_st P R w t0 i).pos si
          have hqj := hport (twoRadius2AnyExp_st P R w t0 j).pos sj
          have hqi' := hqi.trans_eq (congrArg w.g.deg hJi.2.1.symm)
          have hqj' := hqj.trans_eq (congrArg w.g.deg hJj.2.1.symm)
          obtain ⟨a1, a2, -⟩ := twoRadius2AnyExp_two w hw.1 hk t0 t m (by omega) i j (Ne.symm hij) si _ hJi
            rfl hqi'
          obtain ⟨b1, b2, -⟩ := twoRadius2AnyExp_two w hw.1 hk t0 t m (by omega) j i hij sj _ hJj rfl hqj'
          have := block_safe w.g hw.1 _ _ (hDt i j hij) _ _ hqi' hqj' _ _ _ _ a1 b1 a2 b2
          rcases h with rfl | rfl
          · exact this.1
          · exact this.2
      · obtain ⟨j, hji⟩ := other_exists w hk i
        obtain ⟨si, hJi, hvis, hpr⟩ := hI i
        obtain ⟨sj, hJj, -⟩ := hI j
        have hqi := (hport (twoRadius2AnyExp_st P R w t0 i).pos si).trans_eq
          (congrArg w.g.deg hJi.2.1.symm)
        have hqj := (hport (twoRadius2AnyExp_st P R w t0 j).pos sj).trans_eq
          (congrArg w.g.deg hJj.2.1.symm)
        obtain ⟨a1, a2, a3⟩ := twoRadius2AnyExp_two w hw.1 hk t0 t m (by omega) i j hji si _ hJi rfl hqi
        obtain ⟨b1, b2, -⟩ := twoRadius2AnyExp_two w hw.1 hk t0 t m (by omega) j i (Ne.symm hji) sj _ hJj
          rfl hqj
        have hx : (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos (si + 1)).1 =
            w.g.nbr (twoRadius2AnyExp_st P R w t i).pos
              (twoRadius2AnyExp_pad P w.bound (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos si).2
                (twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos si).1 none)).1 := by
          rw [twoRadius2AnyExp_walk_succ, hJi.2.1]; rfl
        generalize (twoRadius2AnyExp_pad P w.bound (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos si).2
                (twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_walk P w.g w.bound (twoRadius2AnyExp_st P R w t0 i).pos si).1 none)).1 = q
          at hqi a1 a2 a3 hx
        rcases a3 with ⟨hp2, hJ2⟩ | ⟨hp2, hJ2⟩
        · refine ⟨si + 1, hJ2, fun s' hs' => ?_, Or.inl (by rcases hpr with h | h <;> omega)⟩
          rcases (show s' ≤ si ∨ s' = si + 1 by omega) with h | rfl
          · exact hvis s' h
          · exact ⟨t + 2, by rw [hp2, hx]⟩
        · -- blocked: the other entered the target in phase A
          have hne : w.g.nbr (twoRadius2AnyExp_st P R w t i).pos q ≠ (twoRadius2AnyExp_st P R w t i).pos := hw.1.2.1 _ q hqi
          have hnO : ¬ OddMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos
              (twoRadius2AnyExp_st P R w (t + 1) j).pos q := by
            rcases a2 with ⟨-, h⟩ | ⟨h, -⟩
            · exact absurd (h.symm.trans hp2) hne
            · exact h
          have hnE : ¬ EvenMove w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos q := by
            rcases a1 with ⟨hE, h⟩ | ⟨h, -⟩
            · rcases a2 with ⟨h', -⟩ | ⟨-, h'⟩
              · exact absurd hE h'.2.1
              · exact absurd (h.symm.trans (h'.symm.trans hp2)) hne
            · exact h
          have hNr : Near w.g (twoRadius2AnyExp_st P R w t i).pos (twoRadius2AnyExp_st P R w t j).pos :=
            by_contra fun h => hnE (Or.inl h)
          have hb1 : (twoRadius2AnyExp_st P R w (t + 1) j).pos ≠ (twoRadius2AnyExp_st P R w t j).pos :=
            fun h => hnO ⟨hNr, hnE, Or.inl h⟩
          have hb2 : w.g.nbr (twoRadius2AnyExp_st P R w t i).pos q = (twoRadius2AnyExp_st P R w (t + 1) j).pos :=
            by_contra fun h => hnO ⟨hNr, hnE, Or.inr h⟩
          have hb3 : (twoRadius2AnyExp_st P R w (t + 2) j).pos = (twoRadius2AnyExp_st P R w (t + 1) j).pos := by
            rcases b1 with ⟨hE, -⟩ | ⟨-, h⟩
            · rcases b2 with ⟨h', -⟩ | ⟨-, h'⟩
              · exact absurd hE h'.2.1
              · exact h'
            · exact absurd h hb1
          refine ⟨si, hJ2, hvis, Or.inr ⟨?_, fun j' hj' => ?_⟩⟩
          · rcases hpr with h | ⟨-, h⟩
            · omega
            · exact absurd ((h j hji).trans (hx.trans hb2)).symm hb1
          · rw [other_eq w hk hji hj', hb3, ← hb2, hx]
  obtain ⟨hD, hI⟩ := main (2 * R w.bound + 1) le_rfl
  have hstop : ∀ i, (twoRadius2AnyExp_st P R w (t0 + 2 * (2 * R w.bound + 1) + 1) i).pos =
      (twoRadius2AnyExp_st P R w (t0 + 2 * (2 * R w.bound + 1)) i).pos ∧
      (twoRadius2AnyExp_st P R w (t0 + 2 * (2 * R w.bound + 1) + 1) i).stopped = true := by
    intro i
    obtain ⟨s, ⟨ha, -, f, o, -, htr⟩, -⟩ := hI i
    have h := htr (twoRadius2AnyExp_view P R w (t0 + 2 * (2 * R w.bound + 1)) i)
    unfold twoRadius2AnyExp_joint at h
    rw [ite_eq_left le_rfl] at h
    exact twoRadius2AnyExp_stop ha h
  refine ⟨fun t ht i j hij => ?_, fun i u => ?_, fun i => ?_⟩
  · by_cases hle : t ≤ t0 + 2 * (2 * R w.bound + 1)
    · exact hD t ht hle i j hij
    · have h : ∀ i, (twoRadius2AnyExp_st P R w t i).pos =
          (twoRadius2AnyExp_st P R w (t0 + 2 * (2 * R w.bound + 1)) i).pos := by
        intro i
        have h1 := twoRadius2AnyExp_stopped_add w _ i (hstop i).2 (t - (t0 + 2 * (2 * R w.bound + 1) + 1))
        rw [show t0 + 2 * (2 * R w.bound + 1) + 1 +
          (t - (t0 + 2 * (2 * R w.bound + 1) + 1)) = t by omega] at h1
        rw [h1]; exact (hstop i).1
      rw [h i, h j]
      exact hD _ (by omega) le_rfl i j hij
  · obtain ⟨s, -, hvis, hpr⟩ := hI i
    obtain ⟨s', hs', hv⟩ := twoRadius2AnyExp_walk_covers hR w.g hw.1 hw.2.1 (by omega) w.bound hN
      (twoRadius2AnyExp_st P R w t0 i).pos u
    obtain ⟨t, ht⟩ := hvis s' (by rcases hpr with h | h <;> omega)
    exact ⟨t, ht.trans hv⟩
  · rw [show t0 + 4 * R w.bound + 3 = t0 + 2 * (2 * R w.bound + 1) + 1 by omega]
    exact (hstop i).2

/-! ## The theorem -/

/-- **From the first approach on**: the agents never meet, each visits every node, and both have
stopped `4 R(N) + 19` rounds after the later of the approach and the last wake-up. -/
theorem twoRadius2AnyExp_after (hR : P.ExploresWithin R) (w : CFInstance)
    (hw : WellFormed axes_two_radius_2 w) (T : ℕ) (hmin : ∀ t' < T, ¬ twoRadius2AnyExp_Seen P R w t')
    (hS : twoRadius2AnyExp_Seen P R w T) :
    (∀ t (i j : Fin w.k), i ≠ j → (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos) ∧
    (∀ i u, ∃ t, (twoRadius2AnyExp_st P R w t i).pos = u) ∧
    ∃ t ≤ lastWake w + 5 * R w.bound + 19, ∀ i, (twoRadius2AnyExp_st P R w t i).stopped = true := by
  classical
  obtain ⟨A, B, hBA, hact, hN⟩ := hS
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hAB : A ≠ B := Ne.symm hBA
  obtain ⟨hstB, hTl⟩ := twoRadius2AnyExp_approach hR w hw T hmin A B hBA hact hN
  have hera := fun t (ht : t ≤ T) => twoRadius2AnyExp_era hR w hw t (fun t' ht' => hmin t' (by omega))
  have hT : ∀ i, (twoRadius2AnyExp_st P R w T i).stopped = false ∧
      ((∃ f, twoRadius2AnyExp_mem P R w T i = .expl f) ∨ ∃ c, twoRadius2AnyExp_mem P R w T i = .wait c) := by
    intro i
    have hst : (twoRadius2AnyExp_st P R w T i).stopped = false := by
      by_cases hi : i = A
      · rw [hi]; exact hact.2
      · rw [other_eq w hk hBA hi]; exact hstB
    refine ⟨hst, ?_⟩
    rcases ((hera T le_rfl).1 i).2 with ⟨f, h, -⟩ | ⟨-, ⟨c, e, h, -⟩ | ⟨h, -⟩⟩
    · exact Or.inl ⟨f, h⟩
    · exact Or.inr ⟨c, h⟩
    · rw [hst] at h; cases h
  have hwf : WellFormed axes_two_radius_2 (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) := by
    refine ⟨hw.1, hw.2.1, fun a b hab => ?_, hw.2.2.2.1, hw.2.2.2.2.1, ?_, hw.2.2.2.2.2.2⟩
    · by_contra hne
      exact (hera T le_rfl).2 a b hne hab
    · intro h; simp [axes_two_radius_2] at h
  have hN' : ∀ i j : Fin w.k, j ≠ i →
      Near w.g (twoRadius2AnyExp_st P R w T i).pos (twoRadius2AnyExp_st P R w T j).pos := by
    intro i j hij
    by_cases hi : i = A
    · subst hi; rw [other_eq w hk hBA hij]; exact hN
    · obtain rfl : i = B := other_eq w hk hBA hi
      rw [other_eq w hk hAB hij]; exact near_symm w.g hw.1 hN
  have hlow : ∀ t' < T + 1, ∀ i, Low (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) t' i := by
    intro t' ht' i
    left
    rw [memAt_of_le_wake _ i t' (le_trans (by omega) (le_max_left T (w.wake i)))]
    decide
  have hwA : max T (w.wake A) = T := max_eq_left hact.1
  have hsT : ∀ i, st (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) T i = ⟨(twoRadius2AnyExp_st P R w T i).pos, [], false, none⟩ :=
    fun i => st_of_le_wake _ i T (le_max_left _ _)
  have hnlow : ¬ Low (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) (T + 1) A := by
    have ha : Active (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) T A := ⟨hwA.le, by rw [hsT]⟩
    have ho : (otherAt (viewOf (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) T A)).isSome = true := by
      refine (otherAt_viewOf_isSome_iff (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) T A B hk hBA).2 ?_
      rw [hsT, hsT]; exact hN
    unfold Low
    rw [memAt_succ_active (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) T A ha,
      memAt_of_le_wake (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) A T (le_max_left _ _)]
    simp only [tr, upd, Mem.init, ho]
    show ¬ (2 < 2 ∨ 6 ≤ 2)
    omega
  have hlw : lastWake (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) ≤ lastWake w + R w.bound := by
    refine Finset.sup_le fun i _ => ?_
    have h1 : w.wake i ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ i)
    show max T (w.wake i) ≤ _
    omega
  have hTlw : T ≤ lastWake (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) :=
    (le_max_left T (w.wake A)).trans
      (Finset.le_sup (f := fun j => max T (w.wake j)) (Finset.mem_univ A))
  obtain ⟨hJ, hwn⟩ := twoRadius2AnyExp_js _ hwf T hlow A hnlow hTlw
  obtain ⟨t1', ht1', hJ1'⟩ := hJ
  have hJE : ∃ t, JointStart (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) t := ⟨t1', hJ1'⟩
  have hJ1 := Nat.find_spec hJE
  have hle1 := Nat.find_min' hJE hJ1'
  have hmin1 := fun t (ht : t < Nat.find hJE) => Nat.find_min hJE ht
  generalize Nat.find hJE = t1 at hJ1 hle1 hmin1
  have hTt1 : T ≤ t1 := by
    by_contra hlt
    have h1 := (hJ1 A).2.1
    have h2 : t1 ≤ max T (w.wake A) := by omega
    rw [memAt_of_le_wake (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
      (fun j => max T (w.wake j))) A t1 h2] at h1
    cases h1
  have hsim := twoRadius2AnyExp_sim (P := P) (R := R) w hk (fun j => (twoRadius2AnyExp_st P R w T j).pos) T t1
    (fun _ => rfl) hT hJ1 (by
      intro i j hij
      rcases Nat.lt_or_ge T (w.wake i) with h | h
      · have h' := hwn i j hij (show T + 1 ≤ max T (w.wake i) by omega)
        exact h'
      · rw [max_eq_left h, hsT, hsT]; exact hN' i j hij)
  have hdist : ∀ t ≤ t1, ∀ i j : Fin w.k, i ≠ j →
      (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos := by
    intro t ht i j hij
    rcases Nat.le_total t T with h | h
    · exact (hera t h).2 i j hij
    · have hs := hsim (t - T) (by omega)
      rw [show T + (t - T) = t by omega] at hs
      rw [← (hs i).1, ← (hs j).1]
      exact r2_noCollision_preJoint _ hwf t (fun t' ht' => hmin1 t' (by omega)) i j hij
  have hbegin : ∀ i, twoRadius2AnyExp_J P R w t1 t1 0 i 0 := by
    intro i
    have hs := hsim (t1 - T) (by omega) i
    rw [show T + (t1 - T) = t1 by omega] at hs
    obtain ⟨-, ⟨hle, -⟩ | ⟨h, hm, hu, hwk, hst, -⟩⟩ := hs
    · have h1 := (hJ1 i).2.1
      rw [memAt_of_le_wake (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
        (fun j => max T (w.wake j))) i t1 hle] at h1
      cases h1
    · refine ⟨⟨hwk, hst.trans (hJ1 i).1.2⟩, rfl, fun _ => .inl (P.start w.bound), none, rfl,
        fun v => ?_⟩
      have h4 : (memAt (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
          (fun j => max T (w.wake j))) t1 i).mode = 4 ∧
          3 ≤ (memAt (twoRadius2AnyExp_snap w (fun j => (twoRadius2AnyExp_st P R w T j).pos)
          (fun j => max T (w.wake j))) t1 i).cnt := ⟨(hJ1 i).2.1, (hJ1 i).2.2.ge⟩
      rw [hm]
      show (if _ then _ else _) = _
      rw [ite_eq_left h4]
  obtain ⟨hD, hC, hE⟩ := twoRadius2AnyExp_phase hR w hw t1 hbegin (hdist t1 le_rfl)
  refine ⟨fun t i j hij => ?_, hC, t1 + 4 * R w.bound + 3, by omega, hE⟩
  rcases Nat.le_total t t1 with h | h
  · exact hdist t h i j hij
  · exact hD t h i j hij

/-- **Every instance**: no collision, every agent visits every node, both agents have stopped
`5 R(N) + 19` rounds after the later wake-up. -/
theorem twoRadius2AnyExp_main (hR : P.ExploresWithin R) (w : CFInstance)
    (hw : WellFormed axes_two_radius_2 w) :
    Solves axes_two_radius_2 (twoRadius2AnyExp_algo P R) w ∧
      StoppedBy axes_two_radius_2 (twoRadius2AnyExp_algo P R) w (5 * R w.bound + 19) := by
  classical
  have hn3 : 3 ≤ w.g.n := hw.2.2.2.1.2
  have key : (∀ t (i j : Fin w.k), i ≠ j → (twoRadius2AnyExp_st P R w t i).pos ≠ (twoRadius2AnyExp_st P R w t j).pos) ∧
      (∀ i u, ∃ t, (twoRadius2AnyExp_st P R w t i).pos = u) ∧
      ∃ t ≤ lastWake w + 5 * R w.bound + 19, ∀ i, (twoRadius2AnyExp_st P R w t i).stopped = true := by
    by_cases hS : ∃ T, twoRadius2AnyExp_Seen P R w T
    · exact twoRadius2AnyExp_after hR w hw (Nat.find hS) (fun t' ht' => Nat.find_min hS ht') (Nat.find_spec hS)
    · have hera := fun t => twoRadius2AnyExp_era hR w hw t (fun t' _ h => hS ⟨t', h⟩)
      refine ⟨fun t => (hera t).2, fun i u => ?_, lastWake w + 3 * R w.bound + 2, by omega,
        fun i => ?_⟩
      · obtain ⟨s, -, hs⟩ := (hR.ask w.g hw.1 hw.2.1 (by omega) w.bound (hw.2.2.2.2.1 rfl)
          (w.start i)).1 u
        refine ⟨w.wake i + s, ?_⟩
        rw [((hera _).1 i).1, show w.wake i + s - w.wake i = s by omega, hs]
      · have h1 : w.wake i ≤ lastWake w := Finset.le_sup (f := w.wake) (Finset.mem_univ i)
        rcases ((hera (lastWake w + 3 * R w.bound + 2)).1 i).2 with
          ⟨f, -, -, -, h⟩ | ⟨-, ⟨c, e, -, -, h2, h3, h4⟩ | ⟨h, -⟩⟩
        · omega
        · by_cases hx : lastWake w = w.wake i
          · omega
          · omega
        · exact h
  obtain ⟨hD, hC, t, ht, hst⟩ := key
  refine ⟨⟨hD, hC, fun i => ⟨t, hst i, fun h => ?_⟩⟩, fun i => ?_⟩
  · simp [axes_two_radius_2] at h
  · have h := twoRadius2AnyExp_stopped_add w t i (hst i) (lastWake w + (5 * R w.bound + 19) - t)
    rw [show t + (lastWake w + (5 * R w.bound + 19) - t) =
      lastWake w + (5 * R w.bound + 19) by omega] at h
    show (twoRadius2AnyExp_st P R w (lastWake w + (5 * R w.bound + 19)) i).stopped = true
    rw [h]; exact hst i

/-- **[Papin2026Deterministic] Theorem 9.1 for every exploration**: for every single-agent
exploration `P` and every bound `R` on its time, an algorithm of the variant solves every admitted
instance, and its time is at most `5 R(N) + 19`. -/
theorem twoRadius2AnyExp_time (hR : P.ExploresWithin R) :
    ∃ alg : model_two_radius_2.Algo, ∀ w, model_two_radius_2.Solves alg w ∧
      model_two_radius_2.timeBounded alg w ∧
      model_two_radius_2.time alg w ≤ 5 * R w.1.bound + 19 := by
  refine ⟨⟨twoRadius2AnyExp_algo P R, twoRadius2AnyExp_admissible P R⟩, fun w => ?_⟩
  obtain ⟨h1, h2⟩ := twoRadius2AnyExp_main hR w.1 w.2
  have h := settledBy_of_stoppedBy _ _ _ h2
  exact ⟨h1, ⟨_, h⟩, time_le_of_settledBy _ _ _ h⟩

/-- The claim of the variant with time `O(f)`, for every `f` that is at least `R(N)` on the
admitted instances. -/
theorem twoRadius2AnyExp_claim (hR : P.ExploresWithin R) (f : model_two_radius_2.World → ℕ)
    (hf : ∀ w, R w.1.bound ≤ f w) :
    ClaimT model_two_radius_2 .finite .finite .finite (.bigO f) := by
  obtain ⟨alg, h⟩ := twoRadius2AnyExp_time hR
  refine ⟨alg, 0,
    ⟨⟨TwoRadius2Protocol.p3Inst, TwoRadius2Protocol.p3Inst_wf⟩, trivial, trivial⟩, trivial,
    trivial, ⟨⟨19, fun w _ => ?_⟩, fun w _ => (h w).2.1⟩, fun w _ => (h w).1⟩
  have h1 := (h w).2.2
  have h2 := hf w
  show model_two_radius_2.time _ w ≤ 19 * f w + 19
  omega

/-- A procedure that reads the degree and the entry port, as one that reads the view: the state
waits for the entry port. -/
def twoRadius2AnyExp_toView (P : TwoRadius2TimeExp) : TwoRadius2ViewExp where
  State := ℕ → P.State
  init N := fun _ => P.init N
  step N f v := P.step N (f (v.entry.getD 0)) v.deg

/-- The two runs are the same. -/
theorem twoRadius2AnyExp_toView_run (P : TwoRadius2TimeExp) (g : CFGraph) (N : ℕ) (v : Fin g.n)
    (s : ℕ) : P.run g N v s = (((twoRadius2AnyExp_toView P).run g N v s).1,
      ((twoRadius2AnyExp_toView P).run g N v s).2.2
        (((twoRadius2AnyExp_toView P).run g N v s).2.1.getD 0)) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have h1 : P.run g N v (s + 1) = P.next g N (P.run g N v s) := Function.iterate_succ_apply' _ _ _
    rw [h1, twoRadius2AnyExp_run_succ, ih]
    generalize (twoRadius2AnyExp_toView P).run g N v s = x
    obtain ⟨u, e, f⟩ := x
    show (match P.step N (f (e.getD 0)) (g.deg u) with
      | some (p, f) => (g.nbr u p, f (g.back u p))
      | none => (u, f (e.getD 0))) = _
    unfold TwoRadius2ViewExp.next
    have h2 : (twoRadius2AnyExp_toView P).step N f (twoRadius2ViewExp_solo g u e) =
      P.step N (f (e.getD 0)) (g.deg u) := rfl
    dsimp only
    simp only [h2]
    cases P.step N (f (e.getD 0)) (g.deg u) <;> rfl

/-- **A procedure that reads the degree and the entry port is an instance**, with the same time. -/
theorem twoRadius2AnyExp_toView_explores {P : TwoRadius2TimeExp} {R : ℕ → ℕ}
    (hR : P.ExploresWithin R) : (twoRadius2AnyExp_toView P).ExploresWithin R := by
  intro g hg hc hn N hN v
  obtain ⟨h1, h2, h3⟩ := hR g hg hc hn N hN v
  simp only [twoRadius2AnyExp_toView_run] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- **The bound of [Papin2026Deterministic] for explorations that read the degree** (the row is
proved in `TwoRadius2ViewExp.lean`): for every such exploration and every bound `R` on its time, the claim holds with time `O(R(N))`,
`N` the known bound. -/
theorem twoRadius2AnyExp_papin : ∀ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R →
    ClaimT model_two_radius_2 .finite .finite .finite (.bigO fun w => R w.1.bound) :=
  fun _ _ hR => twoRadius2AnyExp_claim (twoRadius2AnyExp_toView_explores hR) _ fun _ => le_rfl

/-- **The bound of [Bhagat2025Deterministic] for explorations that read the degree**: the same with time
`O(R(N) log N)`, as `N ≥ n ≥ 3`. -/
theorem twoRadius2AnyExp_bhagat : ∀ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R →
    ClaimT model_two_radius_2 .finite .finite .finite
      (.bigO fun w => R w.1.bound * Nat.log 2 w.1.bound) := by
  intro P R hR
  refine twoRadius2AnyExp_claim (twoRadius2AnyExp_toView_explores hR) _ fun w => ?_
  have hn : 3 ≤ w.1.g.n := w.2.2.2.2.1.2
  have hN : w.1.g.n ≤ w.1.bound := w.2.2.2.2.2.1 rfl
  exact Nat.le_mul_of_pos_right _ (Nat.log_pos (by omega) (by omega))

/-- The hypothesis `ExploresWithin` is satisfiable: the route of `r2Algo` with its length. -/
theorem twoRadius2AnyExp_builtin : ∃ (P : TwoRadius2TimeExp) (R : ℕ → ℕ), P.ExploresWithin R :=
  ⟨twoRadius2TimeRoute, twoRadius2TimeR, twoRadius2Time_exp_explores⟩

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2AnyExp
