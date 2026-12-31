module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Algo

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the run of `r2Algo` (hub task 536)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 536, the no-collision lemma `r2_noCollision` of hub task 495). It names the states, memories
and views of the run of `TwoRadius2Algo.r2Algo`, the round at which both agents start the
synchronised phase (`JointStart`), and the lemmas that read a round of the run and the radius-2
view in terms of the graph.

| source | Lean name | status |
|---|---|---|
| the run of `r2Algo` (engine `Assemble/CollisionFree.lean`, `run`/`step`) | `st`, `memAt`, `viewOf`, `Active`, `JointStart` | DEFINED |
| one round of the run | `st_succ_idle`, `st_succ_active`, `memAt_succ_active`, `pos_succ_active`, `memAt_of_le_wake`, `pos_succ` | PROVED |
| the radius-2 ball (`Near`), symmetry, one round cannot close distance 3 | `near_iff`, `near_symm`, `ne_of_not_near` | PROVED |
| reading the view of the run | `otherAt_viewOf_isSome_iff`, `otherAt_viewOf_some`, `occAt_viewOf_iff`, `same_viewOf`, `link_viewOf`, `entAt_viewOf_one`, `degAt_viewOf_one`, `adjPort_viewOf_eq_some` | PROVED (hub task 540) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo

/-- The state of agent `i` at the start of round `t` in the run of `r2Algo`. -/
noncomputable def st (w : CFInstance) (t : ℕ) (i : Fin w.k) : AState w.g.n :=
  run axes_two_radius_2 r2Algo w t i

/-- The **memory** of agent `i` at the start of round `t`: the machine folded over its views. -/
noncomputable def memAt (w : CFInstance) (t : ℕ) (i : Fin w.k) : Mem :=
  (machine w.bound (st w t i).hist).1

/-- The **view** of agent `i` in round `t`. -/
noncomputable def viewOf (w : CFInstance) (t : ℕ) (i : Fin w.k) : View :=
  viewAt axes_two_radius_2 r2Algo w (fun j => (st w t j).pos) i (st w t i).entry

/-- Agent `i` acts in round `t`: it is awake and has not stopped. -/
def Active (w : CFInstance) (t : ℕ) (i : Fin w.k) : Prop :=
  w.wake i ≤ t ∧ (st w t i).stopped = false

/-- **Both agents start the synchronised phase** in round `t`: both act, and both are in the
settling (mode 4) with the counter `3`, so that `settleStep` calls `jointStep (startJoint _)`. -/
def JointStart (w : CFInstance) (t : ℕ) : Prop :=
  ∀ i : Fin w.k, Active w t i ∧ (memAt w t i).mode = 4 ∧ (memAt w t i).cnt = 3

/-- At round `0`, agent `i` is at its start node `w.start i`, with empty history `[]`, `stopped = false` and no entry port `none`. -/
theorem st_zero (w : CFInstance) (i : Fin w.k) : st w 0 i = ⟨w.start i, [], false, none⟩ := rfl

/-- An agent that does not act keeps its state. -/
theorem st_succ_idle (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : ¬ Active w t i) :
    st w (t + 1) i = st w t i := by
  have h' : t < w.wake i ∨ (st w t i).stopped = true := by
    unfold Active at h
    by_cases h1 : w.wake i ≤ t
    · right; simpa [h1] using h
    · left; omega
  simp only [st] at h' ⊢
  show step axes_two_radius_2 r2Algo w t (run axes_two_radius_2 r2Algo w t) i = _
  unfold step
  rw [ite_eq_left h']

/-- **One round of an acting agent**: its state after the round is the action of the machine on
its memory and view, and its memory is the machine's next memory. -/
theorem st_succ_active (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : Active w t i) :
    st w (t + 1) i = applyAct w.g (st w t i).pos (st w t i).entry
      ((st w t i).hist ++ [viewOf w t i]) (tr w.bound (memAt w t i) (viewOf w t i)).2 := by
  have h' : ¬ (t < w.wake i ∨ (st w t i).stopped = true) := by
    unfold Active at h; rintro (h1 | h1) <;> [omega; simp [h.2] at h1]
  simp only [st] at h' ⊢
  show step axes_two_radius_2 r2Algo w t (run axes_two_radius_2 r2Algo w t) i = _
  unfold step
  rw [ite_eq_right h']
  show applyAct _ _ _ _ (machine ((know axes_two_radius_2 w i).bound.getD 0) _).2 = _
  rw [machine_snoc]; rfl

/-- Applying an action `a` to the state at node `v` with entry port `e` and history `h` leaves the history unchanged: the result still has history `h`. -/
theorem applyAct_hist (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View) (a : CFAction) :
    (applyAct g v e h a).hist = h := by
  cases a <;> rfl

/-- Applying an action `a` moves the agent from node `v` to `g.after v a`, whatever the entry port `e` and history `h` are. -/
theorem applyAct_pos (g : CFGraph) (v : Fin g.n) (e : Option ℕ) (h : List View) (a : CFAction) :
    (applyAct g v e h a).pos = g.after v a := by
  cases a <;> rfl

/-- If agent `i` is active in round `t` (`Active w t i`), its memory at the start of round `t + 1` is the first component of the transition `tr w.bound (memAt w t i) (viewOf w t i)` on its current memory and view. -/
theorem memAt_succ_active (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : Active w t i) :
    memAt w (t + 1) i = (tr w.bound (memAt w t i) (viewOf w t i)).1 := by
  unfold memAt
  rw [st_succ_active w t i h, applyAct_hist, machine_snoc]

/-- If agent `i` is active in round `t` (`Active w t i`), its position at the start of round `t + 1` is `w.g.after (st w t i).pos` of the action given by the second component of `tr w.bound (memAt w t i) (viewOf w t i)`. -/
theorem pos_succ_active (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : Active w t i) :
    (st w (t + 1) i).pos = w.g.after (st w t i).pos (tr w.bound (memAt w t i) (viewOf w t i)).2 := by
  rw [st_succ_active w t i h, applyAct_pos]

/-- If agent `i` is not active in round `t` (`¬ Active w t i`), its memory at the start of round `t + 1` is the same as its memory at the start of round `t`. -/
theorem memAt_succ_idle (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : ¬ Active w t i) :
    memAt w (t + 1) i = memAt w t i := by
  unfold memAt; rw [st_succ_idle w t i h]

/-- Before its wake-up an agent is on its start node with no view: its memory is `Mem.init`. -/
theorem st_of_le_wake (w : CFInstance) (i : Fin w.k) :
    ∀ t, t ≤ w.wake i → st w t i = ⟨w.start i, [], false, none⟩
  | 0, _ => rfl
  | t + 1, ht => by
    rw [st_succ_idle w t i (fun h => by unfold Active at h; omega)]
    exact st_of_le_wake w i t (by omega)

/-- At a round `t` at or before agent `i`'s wake-up round `w.wake i` (`t ≤ w.wake i`), the agent has not yet processed a view, so its memory is the initial memory `Mem.init`. -/
theorem memAt_of_le_wake (w : CFInstance) (i : Fin w.k) (t : ℕ) (ht : t ≤ w.wake i) :
    memAt w t i = Mem.init := by
  unfold memAt; rw [st_of_le_wake w i t ht]; rfl

/-- A stopped agent stays stopped. -/
theorem stopped_succ (w : CFInstance) (t : ℕ) (i : Fin w.k) (h : (st w t i).stopped = true) :
    (st w (t + 1) i).stopped = true := by
  rw [st_succ_idle w t i (fun ha => by simp [Active, h] at ha)]; exact h

/-- **The entry port is a port of the agent's node** (proper port labelling). -/
theorem entry_lt (w : CFInstance) (hp : w.g.PortsOk) (i : Fin w.k) :
    ∀ t e, (st w t i).entry = some e → e < w.g.deg (st w t i).pos
  | 0, e, h => by simp [st_zero] at h
  | t + 1, e, h => by
    by_cases ha : Active w t i
    · rw [st_succ_active w t i ha] at h ⊢
      generalize (tr w.bound (memAt w t i) (viewOf w t i)).2 = a at h ⊢
      cases a with
      | stay => exact entry_lt w hp i t e h
      | stop => exact entry_lt w hp i t e h
      | move p =>
        simp only [applyAct, CFGraph.after] at h ⊢
        by_cases hpd : p < w.g.deg (st w t i).pos
        · simp only [hpd, ite_true, Option.some.injEq] at h ⊢
          subst h; exact (hp.1 _ _ hpd).1
        · simp only [hpd, ite_false] at h ⊢
          exact entry_lt w hp i t e h
    · rw [st_succ_idle w t i ha] at h ⊢
      exact entry_lt w hp i t e h

/-- In one round an agent stays or crosses one edge. -/
theorem pos_succ (w : CFInstance) (t : ℕ) (i : Fin w.k) :
    (st w (t + 1) i).pos = (st w t i).pos ∨
      ∃ p, p < w.g.deg (st w t i).pos ∧ (st w (t + 1) i).pos = w.g.nbr (st w t i).pos p := by
  by_cases ha : Active w t i
  · rw [pos_succ_active w t i ha]
    generalize (tr w.bound (memAt w t i) (viewOf w t i)).2 = a
    cases a with
    | stay => left; rfl
    | stop => left; rfl
    | move p =>
      simp only [CFGraph.after]
      by_cases hpd : p < w.g.deg (st w t i).pos
      · right; exact ⟨p, hpd, by simp [hpd]⟩
      · left; simp [hpd]
  · left; rw [st_succ_idle w t i ha]

/-- `b` is **within distance 2** of `a`: a port walk of length at most 2 leads from `a` to `b`
(the radius-2 ball of `viewCore`). -/
def Near (g : CFGraph) (a b : Fin g.n) : Prop :=
  ∃ ws : List ℕ, ws.length ≤ 2 ∧ g.endNode a ws = some b

/-- The empty walk from node `a` ends at `a` itself. -/
theorem endNode_nil (g : CFGraph) (a : Fin g.n) : g.endNode a [] = some a := rfl

/-- A walk of the single port `p`, valid since `p < g.deg a`, from node `a` ends at the neighbour `g.nbr a p`. -/
theorem endNode_one (g : CFGraph) (a : Fin g.n) (p : ℕ) (hp : p < g.deg a) :
    g.endNode a [p] = some (g.nbr a p) := by
  simp [CFGraph.endNode, CFGraph.walkEnd, hp]

/-- A walk of the ports `p` then `q`, valid since `p < g.deg a` and `q < g.deg (g.nbr a p)`, from node `a` ends at `g.nbr (g.nbr a p) q`. -/
theorem endNode_two (g : CFGraph) (a : Fin g.n) (p q : ℕ) (hp : p < g.deg a)
    (hq : q < g.deg (g.nbr a p)) : g.endNode a [p, q] = some (g.nbr (g.nbr a p) q) := by
  simp [CFGraph.endNode, CFGraph.walkEnd, hp, hq]

/-- The walks of length at most 2 and their ends. -/
theorem near_iff (g : CFGraph) (a b : Fin g.n) : Near g a b ↔
    a = b ∨ (∃ p, p < g.deg a ∧ g.nbr a p = b) ∨
      ∃ p q, p < g.deg a ∧ q < g.deg (g.nbr a p) ∧ g.nbr (g.nbr a p) q = b := by
  constructor
  · rintro ⟨ws, hl, h⟩
    match ws, hl, h with
    | [], _, h => left; simpa [CFGraph.endNode, CFGraph.walkEnd] using h
    | [p], _, h =>
      right; left
      by_cases hp : p < g.deg a
      · rw [endNode_one g a p hp] at h; exact ⟨p, hp, Option.some.inj h⟩
      · simp [CFGraph.endNode, CFGraph.walkEnd, hp] at h
    | [p, q], _, h =>
      right; right
      by_cases hp : p < g.deg a
      · by_cases hq : q < g.deg (g.nbr a p)
        · rw [endNode_two g a p q hp hq] at h; exact ⟨p, q, hp, hq, Option.some.inj h⟩
        · simp [CFGraph.endNode, CFGraph.walkEnd, hp, hq] at h
      · simp [CFGraph.endNode, CFGraph.walkEnd, hp] at h
    | _ :: _ :: _ :: _, hl, _ => simp at hl
  · rintro (rfl | ⟨p, hp, rfl⟩ | ⟨p, q, hp, hq, rfl⟩)
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[p], by simp, endNode_one g a p hp⟩
    · exact ⟨[p, q], by simp, endNode_two g a p q hp hq⟩

/-- **Being within distance 2 is symmetric** (proper ports: walks reverse). -/
theorem near_symm (g : CFGraph) (hp : g.PortsOk) {a b : Fin g.n} (h : Near g a b) : Near g b a := by
  rw [near_iff] at h ⊢
  rcases h with rfl | ⟨p, hpd, rfl⟩ | ⟨p, q, hpd, hq, rfl⟩
  · left; rfl
  · right; left
    exact ⟨g.back a p, (hp.1 a p hpd).1, (hp.1 a p hpd).2.1⟩
  · right; right
    refine ⟨g.back (g.nbr a p) q, g.back a p, (hp.1 _ q hq).1, ?_, ?_⟩
    · rw [(hp.1 _ q hq).2.1]; exact (hp.1 a p hpd).1
    · rw [(hp.1 _ q hq).2.1]; exact (hp.1 a p hpd).2.1

/-- **Two agents farther than 2 apart cannot meet in one round**: each stays or crosses one
edge. -/
theorem ne_of_not_near (g : CFGraph) (hp : g.PortsOk) {a b a' b' : Fin g.n} (h : ¬ Near g a b)
    (ha : a' = a ∨ ∃ p, p < g.deg a ∧ a' = g.nbr a p)
    (hb : b' = b ∨ ∃ q, q < g.deg b ∧ b' = g.nbr b q) : a' ≠ b' := by
  intro hab
  apply h
  rcases ha with rfl | ⟨p, hpd, rfl⟩ <;> rcases hb with rfl | ⟨q, hq, rfl⟩
  · exact (near_iff g _ _).2 (Or.inl hab)
  · exact near_symm g hp ((near_iff g _ _).2 (Or.inr (Or.inl ⟨q, hq, hab.symm⟩)))
  · exact (near_iff g _ _).2 (Or.inr (Or.inl ⟨p, hpd, hab⟩))
  · refine (near_iff g _ _).2 (Or.inr (Or.inr ⟨p, g.back b q, hpd, ?_, ?_⟩))
    · rw [hab]; exact (hp.1 b q hq).1
    · rw [hab]; exact (hp.1 b q hq).2.1

/-- **The other agent is in view** exactly when it is within distance 2 (two agents). -/
theorem otherAt_viewOf_isSome_iff (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2)
    (hij : j ≠ i) :
    (otherAt (viewOf w t i)).isSome = true ↔ Near w.g (st w t i).pos (st w t j).pos := by
  unfold viewOf
  rw [otherAt_isSome_iff]
  constructor
  · rintro ⟨j', hj', ws, hl, h⟩
    have : j' = j := by
      have := j'.2; have := j.2; have := i.2
      apply Fin.ext; have h1 := Fin.val_ne_of_ne hj'; have h2 := Fin.val_ne_of_ne hij; omega
    subst this
    exact ⟨ws, hl, h⟩
  · rintro ⟨ws, hl, h⟩
    exact ⟨j, hij, ws, hl, h⟩

/-- With two agents, the agent other than `i` is unique. -/
theorem other_eq (w : CFInstance) (hk : w.k = 2) {i j j' : Fin w.k} (hij : j ≠ i)
    (hj' : j' ≠ i) : j' = j := by
  have := j'.2; have := j.2; have := i.2
  apply Fin.ext; have h1 := Fin.val_ne_of_ne hj'; have h2 := Fin.val_ne_of_ne hij; omega

/-- `occAt_viewOf_iff`, proved first (the stub states it after `otherAt_viewOf_some`). -/
theorem occAt_viewOf_iff' (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2) (hij : j ≠ i)
    (ws : List ℕ) :
    occAt (viewOf w t i) ws = true ↔
      ws.length ≤ 2 ∧ w.g.endNode (st w t i).pos ws = some (st w t j).pos := by
  have h : occAt (viewOf w t i) ws = true ↔ ws.length ≤ 2 ∧ ∃ x,
      w.g.walkEnd (st w t i).pos 0 ws = some x ∧ ∃ j', j' ≠ i ∧ (st w t j').pos = x.1 :=
    occAt_view w (fun j => (st w t j).pos) i (st w t i).entry ws
  rw [h]
  constructor
  · rintro ⟨hl, x, hx, j', hj', hpx⟩
    have hjj := other_eq w hk hij hj'
    subst hjj
    refine ⟨hl, ?_⟩
    simp [CFGraph.endNode, hx, hpx]
  · rintro ⟨hl, hend⟩
    unfold CFGraph.endNode at hend
    obtain ⟨x, hx, hx1⟩ := Option.map_eq_some_iff.1 hend
    exact ⟨hl, x, hx, j, hij, hx1.symm⟩

/-- The walk the view reports for the other agent ends on the other agent's node. -/
theorem otherAt_viewOf_some (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2) (hij : j ≠ i)
    (ws : List ℕ) (h : otherAt (viewOf w t i) = some ws) :
    ws.length ≤ 2 ∧ w.g.endNode (st w t i).pos ws = some (st w t j).pos := by
  unfold otherAt at h
  exact (occAt_viewOf_iff' w t i j hk hij ws).1 (List.find?_some h)

/-- The other agent is seen on the end of a walk exactly when the walk has length at most 2 and
ends on its node. -/
theorem occAt_viewOf_iff (w : CFInstance) (t : ℕ) (i j : Fin w.k) (hk : w.k = 2) (hij : j ≠ i)
    (ws : List ℕ) :
    occAt (viewOf w t i) ws = true ↔
      ws.length ≤ 2 ∧ w.g.endNode (st w t i).pos ws = some (st w t j).pos :=
  occAt_viewOf_iff' w t i j hk hij ws

/-- Two walks of the view end on one node. -/
theorem same_viewOf (w : CFInstance) (t : ℕ) (i : Fin w.k) (ws ws' : List ℕ) :
    (viewOf w t i).same ws ws' = true ↔ ws.length ≤ 2 ∧ ws'.length ≤ 2 ∧
      ∃ x, w.g.endNode (st w t i).pos ws = some x ∧ w.g.endNode (st w t i).pos ws' = some x := by
  unfold viewOf viewAt viewCore
  dsimp only [axes_two_radius_2, CFVision.radius]
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h3
    exact ⟨h1, h2, x, hx, h4 ▸ hx⟩
  · rintro ⟨h1, h2, x, hx, hx'⟩
    exact ⟨h1, h2, by simp [hx], hx.trans hx'.symm⟩

/-- The port `p` of the end of `ws` leads to the end of `ws'`. -/
theorem link_viewOf (w : CFInstance) (t : ℕ) (i : Fin w.k) (ws : List ℕ) (p : ℕ)
    (ws' : List ℕ) :
    (viewOf w t i).link ws p ws' = true ↔ ws.length ≤ 2 ∧ ws'.length ≤ 2 ∧
      ∃ u, w.g.endNode (st w t i).pos ws = some u ∧ p < w.g.deg u ∧
        w.g.endNode (st w t i).pos ws' = some (w.g.nbr u p) := by
  unfold viewOf viewAt viewCore
  dsimp only [axes_two_radius_2, CFVision.radius]
  rw [decide_eq_true_iff]

/-- The entering port at the end of a port of the agent's node. -/
theorem entAt_viewOf_one (w : CFInstance) (t : ℕ) (i : Fin w.k) (p : ℕ)
    (hp : p < w.g.deg (st w t i).pos) :
    entAt (viewOf w t i) [p] = w.g.back (st w t i).pos p := by
  simp [entAt, viewOf, viewAt, viewCore, axes_two_radius_2, CFVision.radius, CFGraph.walkEnd, hp]

/-- The degree at the end of a port of the agent's node. -/
theorem degAt_viewOf_one (w : CFInstance) (t : ℕ) (i : Fin w.k) (p : ℕ)
    (hp : p < w.g.deg (st w t i).pos) :
    degAt (viewOf w t i) [p] = w.g.deg (w.g.nbr (st w t i).pos p) := by
  exact degAt_view w (fun j => (st w t j).pos) i (st w t i).entry p hp

/-- The port of the end of port `p` that leads to the end of `ws` (unique: proper ports). -/
theorem adjPort_viewOf_eq_some (w : CFInstance) (hp : w.g.PortsOk) (t : ℕ) (i : Fin w.k)
    (p : ℕ) (hpd : p < w.g.deg (st w t i).pos) (ws : List ℕ) (q : ℕ) :
    adjPort (viewOf w t i) [p] ws = some q ↔
      q < w.g.deg (w.g.nbr (st w t i).pos p) ∧ ws.length ≤ 2 ∧
        w.g.endNode (st w t i).pos ws = some (w.g.nbr (w.g.nbr (st w t i).pos p) q) := by
  have hlink : ∀ q', (viewOf w t i).link [p] q' ws = true ↔
      q' < w.g.deg (w.g.nbr (st w t i).pos p) ∧ ws.length ≤ 2 ∧
        w.g.endNode (st w t i).pos ws = some (w.g.nbr (w.g.nbr (st w t i).pos p) q') := by
    intro q'
    rw [link_viewOf, endNode_one _ _ p hpd]
    constructor
    · rintro ⟨-, hl, u, hu, hq, hw⟩
      obtain rfl := Option.some.inj hu
      exact ⟨hq, hl, hw⟩
    · rintro ⟨hq, hl, hw⟩
      exact ⟨by simp, hl, _, rfl, hq, hw⟩
  have hdeg : degAt (viewOf w t i) [p] = w.g.deg (w.g.nbr (st w t i).pos p) :=
    degAt_viewOf_one w t i p hpd
  unfold adjPort
  rw [hdeg]
  constructor
  · intro h
    have h1 := List.find?_some h
    exact (hlink q).1 h1
  · intro hR
    have hq := (hlink q).2 hR
    have hsome : (List.find? (fun q' => (viewOf w t i).link [p] q' ws)
        (List.range (w.g.deg (w.g.nbr (st w t i).pos p)))).isSome = true :=
      List.find?_isSome.2 ⟨q, List.mem_range.2 hR.1, hq⟩
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 hsome
    have h2 := List.find?_some hq'
    have h' := (hlink q').1 h2
    have : q' = q := hp.2.2 _ q' q h'.1 hR.1 (Option.some.inj (h'.2.2.symm.trans hR.2.2))
    rw [hq', this]

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
