module

public import MobilityMatters.Papers.BlackHoleTokensMapProto

@[expose] public section

/-!
# The token discipline of the constant-token protocol (hub task 452, piece 3)

[Flocchini2012PingPong] §4 Theorems 3-4.  Along every execution of `BlackHoleTokensMapProto.proto`
(any graph, any black hole, any schedule), an agent at a node has put down `used s ≤ 42` tokens,
and its action changes the count of its node by exactly the change of `used`: the body of
`BlackHoleTokensMapLogMoves.TokenDiscipline` with `τ = 42`.  Route (design (A)): the layout
invariant `board x = own h (state 0) x + own h (state 1) x` for every node, with
`(state i).cur = pos i` for an agent at a node and `G.nbr (pos i) q = (state i).cur` for one in
transit on `q` (`Inv`, `inv_step`, `inv_run`), from `own_plan_off`, `plan_go`, `plan_cur`,
`used_eq_sum`, `used_le`.  Dead and terminated agents keep their state, so their tokens stay in
the invariant.  No safety argument is needed.

| source | Lean | status |
|---|---|---|
| layout invariant (design (A)) | `Inv`, `inv_step`, `inv_run` | proved |
| one action changes the count by the change of `used` | `act_count` | proved |
| token discipline, `τ = 42` (design (A)) | `discipline` | proved |
-/

namespace MobilityMatters.Papers.BlackHoleTokensMapDiscipline

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Papers.BlackHoleTokensMapProto

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℕ}

/-- The layout invariant of design (A). -/
def Inv (G : PortGraph V D) (h : V) (c : Config V (St V) ℕ D 2) : Prop :=
  (∀ x, c.board x = own h (c.state 0) x + own h (c.state 1) x) ∧
  (∀ i, c.status i = .here → (c.state i).cur = c.pos i) ∧
  (∀ i (q : Fin D), c.status i = .transit q →
    q.val < G.degree (c.pos i) ∧ G.nbr (c.pos i) q = (c.state i).cur)

/-- The count written by an action changes by exactly the change of `used`. -/
lemma act_count (G : PortGraph V D) (h : V) (s : St V) (w : ℕ) (hw : own h s s.cur ≤ w) :
    (actF G h s w).2.1 + used s = w + used (actF G h s w).1 := by
  have key : ∀ t : St V, used t = own h t s.cur + ∑ x ∈ Finset.univ.erase s.cur, own h t x := by
    intro t
    rw [used_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ s.cur)]
  have hoff : ∑ x ∈ Finset.univ.erase s.cur, own h (plan G h s (w - own h s s.cur)).1 x =
      ∑ x ∈ Finset.univ.erase s.cur, own h s x :=
    Finset.sum_congr rfl (fun x hx => own_plan_off G h s _ (Finset.ne_of_mem_erase hx))
  simp only [actF]
  rw [key s, key (plan G h s (w - own h s s.cur)).1, hoff]
  omega

/-- If an agent at node `x` stays there after the action planned by `plan`, its new state's `cur`
is still `x`.  Used in the `here` case of `inv_step` to keep the second conjunct of `Inv`. -/
lemma after_here (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) (x : V) (hx : s.cur = x)
    (hh : afterAct (net G) x (plan G h s oc).2 = .here) : (plan G h s oc).1.cur = x := by
  rw [plan_cur G h s oc ?_, hx]
  intro p hp
  have := (plan_go G h s oc hp).1
  rw [hp] at hh
  subst hx
  simp [afterAct, net, this] at hh

/-- If the action planned by `plan` sends an agent from `x` into transit on port `q`, then `q` is a
port of `x` and `G.nbr x q` is the new state's `cur`.  Used in the `transit` case of `inv_step`
for the third conjunct of `Inv`. -/
lemma after_transit (G : PortGraph V D) (h : V) (s : St V) (oc : ℕ) (x : V) (hx : s.cur = x) (q : Fin D)
    (hq : afterAct (net G) x (plan G h s oc).2 = .transit q) :
    q.val < G.degree x ∧ G.nbr x q = (plan G h s oc).1.cur := by
  rcases ha : (plan G h s oc).2 with _ | p | out
  · rw [ha] at hq; simp [afterAct] at hq
  · rw [ha] at hq
    have hgo := plan_go G h s oc ha
    subst hx
    by_cases hp : (p : ℕ) < G.degree s.cur
    · have hpq : p = q := by simpa [afterAct, net, hp] using hq
      subst hpq
      exact hgo
    · simp [afterAct, net, hp] at hq
  · rw [ha] at hq; simp [afterAct] at hq

/-- Arithmetic of the board update: if the count `w` at node `x` equals the sum of the two agents'
own tokens there, replacing agent `i`'s own tokens by those of `s'` gives the count
`w - own h (st i) x + own h s' x`, which is the sum for the updated state function.  Used at the
acting agent's node in `inv_step`. -/
lemma board_upd {U : Type} [DecidableEq U] (h : U) (st : Fin 2 → St U) (i : Fin 2) (s' : St U) (x : U) (w : ℕ)
    (hw : w = own h (st 0) x + own h (st 1) x) :
    w - own h (st i) x + own h s' x =
      own h (Function.update st i s' 0) x + own h (Function.update st i s' 1) x := by
  fin_cases i <;> simp <;> omega

/-- If agent `i`'s new state `s'` has the same own count at node `x` as its old state, then updating
`st` at `i` leaves every agent's own count at `x` unchanged.  Used in `inv_step` for nodes other
than the acting agent's. -/
lemma own_upd_off {U : Type} [DecidableEq U] (h : U) (st : Fin 2 → St U) (i : Fin 2) (s' : St U) (x : U)
    (hx : own h s' x = own h (st i) x) (j : Fin 2) :
    own h (Function.update st i s' j) x = own h (st j) x := by
  by_cases hj : j = i
  · subst hj; simp [hx]
  · simp [Function.update_of_ne hj]

/-- One agent's own tokens at a node are at most the sum of both agents' own tokens there.  Used in
`discipline` to supply the hypothesis `own h s s.cur ≤ w` of `act_count`. -/
lemma own_le {U : Type} [DecidableEq U] (h : U) (st : Fin 2 → St U) (i : Fin 2) (x : U) :
    own h (st i) x ≤ own h (st 0) x + own h (st 1) x := by
  fin_cases i <;> simp

/-- The layout invariant `Inv` is preserved by every step of the execution (an action, an arrival,
or a step of a dead or terminated agent).  Used by `inv_run`. -/
lemma inv_step (G : PortGraph V D) (h : V) (b : V) (c : Config V (St V) ℕ D 2) (hc : Inv G h c) (e : Fin 2 × Bool) :
    Inv G h (step (net G) b (proto G h) c e) := by
  obtain ⟨hB, hH, hT⟩ := hc
  obtain ⟨i, bb⟩ := e
  cases bb
  · simp only [step, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hB, hH, hT⟩
  simp only [step, ↓reduceIte]
  rcases hs : c.status i with _ | p | _ | out
  · -- an action
    have hcur := hH i hs
    set s := c.state i with hsdef
    set oc := c.board (c.pos i) - own h s s.cur with hoc
    have hact : (proto G h).act (c.state i) (viewOf (net G) c i) = actF G h s (c.board (c.pos i)) :=
      rfl
    simp only [actStep, hact]
    refine ⟨fun x => ?_, fun j hj => ?_, fun j q hj => ?_⟩
    · by_cases hx : x = c.pos i
      · subst hx
        simp only [Function.update_self, actF]
        rw [hcur]
        exact board_upd h c.state i _ (c.pos i) _ (hB (c.pos i))
      · dsimp only
        conv_lhs => unfold Function.update
        simp only [hx, ↓reduceDIte]
        rw [hB x]
        have hoff : own h (actF G h s (c.board (c.pos i))).1 x = own h (c.state i) x :=
          own_plan_off G h s _ (by rw [hcur]; exact hx)
        rw [own_upd_off h c.state i _ x hoff 0, own_upd_off h c.state i _ x hoff 1]
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj ⊢
        exact after_here G h s _ _ hcur hj
      · simp only [Function.update_of_ne hji] at hj ⊢
        exact hH j hj
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj ⊢
        exact after_transit G h s _ _ hcur q hj
      · simp only [Function.update_of_ne hji] at hj ⊢
        exact hT j q hj
  · -- an arrival
    obtain ⟨hp, hn⟩ := hT i p hs
    simp only [arriveStep]
    split_ifs with hb
    · refine ⟨hB, fun j hj => ?_, fun j q hj => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hH j hj
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj; exact hT j q hj
    · refine ⟨hB, fun j hj => ?_, fun j q hj => ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa [net] using hn.symm
        · simp only [Function.update_of_ne hji] at hj ⊢; exact hH j hj
      · by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj ⊢; exact hT j q hj
  · exact ⟨hB, hH, hT⟩
  · exact ⟨hB, hH, hT⟩

/-- The layout invariant `Inv` holds at every time `t` of every execution, by induction on `t` from
the initial configuration with `inv_step`.  Used in `discipline`. -/
lemma inv_run (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) :
    ∀ t, Inv G h (run (net G) b h (proto G h) σ t)
  | 0 => by
    refine ⟨fun x => ?_, fun i _ => rfl, fun i q hq => ?_⟩
    · simp [run, init, proto, initSt, own, tokAt]
    · simp [run, init] at hq
  | t + 1 => inv_step G h b _ (inv_run G h b σ t) (σ t)

/-- **The token discipline** of the protocol, `τ = 42`, along every execution. -/
theorem discipline (G : PortGraph V D) (h b : V) (σ : ℕ → Fin 2 × Bool) :
    ∀ t i, (run (net G) b h (proto G h) σ t).status i = .here →
      used ((run (net G) b h (proto G h) σ t).state i) ≤ 42 ∧
      used ((proto G h).act ((run (net G) b h (proto G h) σ t).state i)
        (viewOf (net G) (run (net G) b h (proto G h) σ t) i)).1 ≤ 42 ∧
      ((proto G h).act ((run (net G) b h (proto G h) σ t).state i)
          (viewOf (net G) (run (net G) b h (proto G h) σ t) i)).2.1 +
          used ((run (net G) b h (proto G h) σ t).state i) =
        (run (net G) b h (proto G h) σ t).board ((run (net G) b h (proto G h) σ t).pos i) +
          used ((proto G h).act ((run (net G) b h (proto G h) σ t).state i)
            (viewOf (net G) (run (net G) b h (proto G h) σ t) i)).1 := by
  intro t i hi
  refine ⟨used_le _, used_le _, ?_⟩
  obtain ⟨hB, hH, -⟩ := inv_run G h b σ t
  set c := run (net G) b h (proto G h) σ t
  have hcur := hH i hi
  show (actF G h (c.state i) (c.board (c.pos i))).2.1 + _ = _ +
    used (actF G h (c.state i) (c.board (c.pos i))).1
  apply act_count
  rw [hcur, hB]
  exact own_le h c.state i _

end MobilityMatters.Papers.BlackHoleTokensMapDiscipline
