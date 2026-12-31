module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourPush
@[expose] public section
/-!
# One colour: a pushing rule that comes back from the boundary

Hub task #7549 (continues #7533, `OneColourPush.lean`). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity], arXiv
2611.12170v1; pages are PDF pages. The model is on pp. 3-4, the initial configuration and the problem are Definitions 1 and 2
(p. 4): the area is a convex polygon with at least three particles on each side, a particle sees two hops and the boundary, and
the particles have a common chirality only (p. 3); the scheduler is fair and asynchronous (p. 4).

`NoBd v`: the view `v` has no boundary node. `Same rl rl'`: the two rules agree on all views without boundary.
`OneColourPush.rule` is the table of #7533, eight pictures without boundary; its ends push, and only the boundary can defeat it
under schedules of pieces.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (1) of the task, first step: **the runs of two rules with the same entries away from the boundary are equal until a particle sees the boundary** | `oneColourReturns_same` | PROVED for the runs of the model, pending decisions included. Hypotheses: `Same rl rl'`; up to time `t` each living particle has all nodes within two hops in the area. Nothing is assumed about the instance, the schedule or the output rules |
| not in the source: the theorem of #7533 for **every** rule with this table away from the boundary | `oneColourReturns_reaches` | PROVED. Hypotheses: `Same rl OneColourPush.rule`; `w.Admitted`; a fair sequence of pieces `Mac`. Conclusion: rest with a survivor and all survivors within two hops of the black hole, or a particle has a node outside the area within two hops |
| not in the source: these rules are among those that #7533 leaves open | `oneColourReturns_class` | PROVED: `¬ Free`, `Left`, `Answers`. Hypothesis: `Same rl OneColourPush.rule` |
| not in the source, (1) of the task **on one area: false for the hexagon with 37 nodes** | `oneColourReturns_hexagon` | COUNTEREXAMPLE PROVED: one rule with `Same rule OneColourPush.rule` solves the proximity goal there. Hypotheses: `w.Admitted`; `w.area = area`. All starts, black holes and rotations, all admissible runs, delayed moves included |
| not in the source, (1) of the task: every rule with this table away from the boundary fails on **some** admitted instance | - | NOT FORMALISED; open. The instance cannot be on this hexagon |
| not in the source, (2) and (3) of the task: all rules whose ends push; rules whose middle particle moves | - | NOT FORMALISED; open |
| not in the source, (4) of the task: a rule that solves all admitted instances | - | NOT FORMALISED; open. The rule of this file is none: `oneColourReturns_rule_fails` |
| not in the source: the rule of this file fails on the triangle with 10 nodes | `oneColourReturns_rule_fails` | PROVED, for every output rule. No hypothesis |

**No survey row is proved here.** Corollary 2 says that each rule fails on *some* admitted instance, so a rule that solves one
area is no counterexample to it.

## What this says about (1)

The hexagon has seven nodes on its long diagonals, and its seven inner nodes see no boundary, so the entries of #7533 are used
there. The rule brings the group back from the sides, in such a way that no black hole is missed. So the boundary does not
defeat the pushing table by itself: a proof of (1) needs another area, or several areas that no table serves together.

## The proof

* `Li`, `nx`: a state of the model is the living particles and the decisions to expand that are not executed yet. `Li.step`: an
  event changes nothing, or it is the next event `nx` of a particle. `progress`: by fairness the next event of each particle
  takes place. `run_rank`: if the next events lead to smaller numbers, and the configurations without a next event are at the
  goal, then every fair run is solved. `goal_fin`: the goal, with the output rule of #7510. All this is for any rule and any area.
* `wf_side`: at a view with boundary the rule does not use the compass. `wf_turn`, `nx_turn`: decisions and events commute with
  the rotations of the hexagon and with names.
* The certificate: 255 states with three living particles (`lnum`, `ledg`) and 89 after a death (`dnum`, `dedg`), up to
  rotations and names. `lrnk` has a number for each state and each place of the black hole; an event leads to a smaller number,
  unless the particle contracts to the black hole (`l_rank`, `l_die`). The checks evaluate the definitions of the model by
  `decide +kernel`, about two minutes on one core.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane7/t7549`, about 20 CPU-minutes. A SAT solver proposes the entries for views with boundary, the entries of #7533
are fixed, and each failing run becomes a clause (`cg.cpp`; `fe.cpp` checks all orders of looks and moves). The entries for views
with boundary do not use the compass.

* **No area was found that defeats every table.** In the runs of this list a table is only tested on sampled schedules (one look,
  then its move, or two looks, then the two moves), and the goal is "within two hops of the black hole", which is weaker than
  Definition 2. "Survives" means no more than that.
* Random schedules and rotations: one table survives on all areas with at most 10 nodes together. One area at a time, tables
  survive on two parallelograms with 12 nodes, the triangle with 15 nodes and the hexagon with 19 nodes.
* 36 periodic schedules, equal rotations: one table survives on the areas with 6, 9 and 10 nodes, the triangle with 15 nodes
  and the hexagons with 19 and 37 nodes together; another one on the trapezoid with rows of 5, 4 and 3 nodes.
* One periodic schedule, equal rotations, one area at a time: tables survive on the triangles with 28 and 45 nodes and the
  hexagons with 37, 61 and 91 nodes.
* No answer at the time limit (20 to 60 seconds): the trapezoid with random schedules, the triangle with 28 nodes with 36
  schedules, the triangle with 78 nodes with one, and with 36 schedules the hexagons with 19, 37 and 61 nodes together, and the
  rhombus with 16 nodes together with the hexagon with 19 nodes. None of these is known to have no table.
* For the hexagon with 37 nodes alone, `fe.cpp` checks all orders of looks and moves and the goal of Definition 2. Tables were
  found with each of three seeds, in 6 to 24 seconds. The table of this file is the smallest of the three.
* `ex.py`, `dd.py`, a second program written from the definitions, found the states of the certificate again.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourReturns
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourPush
open OneColourSchedules (R R_add R_sub R_dir R_mul R_zero R_nil R_inj R_hex perms hex_dir hex_plus)
open OneColourReached (perm_comp perm_inj perm_surj start_shape)
open OneColourClash (fnum num num_frame fnd pn pend_move cfg_same occ_cell two_dirs one_dir near_iff shape_f hex_R)
open OneColourFixed (Hex)

/-! ## Two rules with the same entries for views without boundary -/

/-- No node of the view is a boundary node. -/
def NoBd (v : View 1) : Prop := (∀ d, v.near d ≠ .boundary) ∧ ∀ d e, v.far d e ≠ .boundary

instance (v : View 1) : Decidable (NoBd v) := by unfold NoBd; infer_instance

/-- The two rules agree on all views without boundary. -/
def Same (rl rl' : View 1 → Option (Fin 1) × Silbot.Action) : Prop := ∀ v, NoBd v → rl v = rl' v

theorem cell_noBd {A : Area} {s : Config 1} {u x : Node} {o : LocalOrientation} (h : A.Has x) :
    cell A s u o x ≠ .boundary := by
  unfold cell
  rw [ite_eq_right (not_not.2 h)]
  split_ifs
  · exact fun h => nomatch h
  · cases s.at x with
    | none => exact fun h => nomatch h
    | some j =>
      dsimp only
      cases (s.shape j).tail <;> exact fun h => nomatch h

theorem look_noBd {A : Area} {s : Config 1} {i : Fin 3} {o : LocalOrientation} (h : Clear A (s.shape i).head) :
    NoBd (look A s i o) :=
  ⟨fun d => cell_noBd (h _ (by have := hex_dir (o.toGlobal d); simp only [Hex] at *; omega)),
    fun d e => cell_noBd (by rw [add_assoc]; exact h _ (hex_plus (hex_dir _) (hex_dir _)))⟩

section Agree
variable {rl rl' : View 1 → Option (Fin 1) × Silbot.Action} {A : Area} {K : Fin 3 → ZMod 6}

theorem wf_same (h : Same rl rl') {f : Conf} {i : Fin 3} (hc : ∀ S, f i = some S → Clear A S.head) :
    wf rl A K f i = wf rl' A K f i := by
  unfold wf
  cases hS : f i with
  | none => rfl
  | some S =>
    have hv : NoBd (vf A K f i) := look_noBd (by rw [shape_f hS]; exact hc S hS)
    dsimp only
    rw [h _ hv]

theorem ap_same (h : Same rl rl') {b : Node} {f : Conf} (hc : ∀ i S, f i = some S → Clear A S.head) (m : Mac) :
    ap rl A K b f m = ap rl' A K b f m := by
  cases m with
  | nop => rfl
  | one i => simp only [ap]; rw [wf_same h (hc i)]
  | two i j _ => simp only [ap]; rw [wf_same h (hc i), wf_same h (hc j)]

theorem sq_same (h : Same rl rl') {b : Node} {f : Conf} {ms : ℕ → Mac} : ∀ t,
    (∀ u < t, ∀ i S, sq rl A K b ms f u i = some S → Clear A S.head) → sq rl A K b ms f t = sq rl' A K b ms f t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro hc
    show ap rl A K b (sq rl A K b ms f t) (ms t) = ap rl' A K b (sq rl' A K b ms f t) (ms t)
    rw [ap_same h (hc t (Nat.lt_succ_self t)), ih fun u hu => hc u (by omega)]

variable {o o' : View 1 → Finset (List (ZMod 6))} {w : World} {r : Silbot.Run (Fin 3)}

/-- A move does not depend on the rule. -/
theorem move_any (rl rl' : View 1 → Option (Fin 1) × Silbot.Action) (o o' : View 1 → Finset (List (ZMod 6))) (w : World)
    (s : State 1) (g : Fin 3 → LocalOrientation) (i : Fin 3) :
    (s.step (alg rl o) w g (.move i) : State 1) = s.step (alg rl' o') w g (.move i) := by
  by_cases h : s.cfg.alive i = true
  · cases hq : s.pending i with
    | none => exact (step_move_idle (alg rl o) w g (Or.inr hq)).trans (step_move_idle (alg rl' o') w g (Or.inr hq)).symm
    | some d => exact (step_move (alg rl o) w g h hq).trans (step_move (alg rl' o') w g h hq).symm
  · have h : s.cfg.alive i = false := by simpa using h
    exact (step_move_idle (alg rl o) w g (Or.inl h)).trans (step_move_idle (alg rl' o') w g (Or.inl h)).symm

theorem step_same (h : Same rl rl') {s : State 1} {g : Fin 3 → LocalOrientation}
    (hc : ∀ i, s.cfg.alive i = true → Clear w.area (s.cfg.shape i).head) (e : Silbot.Event (Fin 3)) :
    (s.step (alg rl o) w g e : State 1) = s.step (alg rl' o') w g e := by
  cases e with
  | idle => rfl
  | move i => exact move_any _ _ _ _ _ _ _ _
  | look i =>
    by_cases hi : s.cfg.alive i = true ∧ s.pending i = none
    · have e1 := step_look (alg rl o) w g hi.1 hi.2
      have e2 := step_look (alg rl' o') w g hi.1 hi.2
      refine e1.trans (Eq.trans ?_ e2.symm)
      have hd : decision (alg rl o) w.area s.cfg i (g i) = decision (alg rl' o') w.area s.cfg i (g i) := by
        have hv := h _ (look_noBd (o := g i) (hc i hi.1))
        unfold decision
        show (if _ then ((rl _).1, resolve _ _ _ (rl _).2) else _) = if _ then ((rl' _).1, resolve _ _ _ (rl' _).2) else _
        rw [hv]
      rw [hd]
    · exact (step_look_idle (alg rl o) w g hi).trans (step_look_idle (alg rl' o') w g hi).symm

theorem states_same (h : Same rl rl') : ∀ t, (∀ u < t, ∀ i, (states (alg rl o) w r u).cfg.alive i = true →
    Clear w.area ((states (alg rl o) w r u).cfg.shape i).head) →
    (states (alg rl o) w r t : State 1) = states (alg rl' o') w r t := by
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro hc
    have e := ih fun u hu => hc u (by omega)
    have := step_same (o := o) (o' := o') (g := r.orient) h (hc t (Nat.lt_succ_self t)) (r.ev t)
    refine this.trans ?_
    show State.step (alg rl' o') w r.orient (states (alg rl o) w r t) (r.ev t) = _
    rw [e]; rfl

end Agree

/-! ## Runs with delayed moves -/

/-- The living particles, and the nodes toward which they have decided to expand and have not done so yet. -/
@[ext] structure Dl where
  f : Conf
  q : Fin 3 → Option Node

/-- The target of a decision. -/
def tg : Silbot.Decision → Option Node
  | .stay => none
  | .toward x => some x

/-- The particle is alive and contracted. -/
def idl : Option Silbot.Shape → Bool
  | some ⟨_, none⟩ => true
  | _ => false

/-- **The next event of particle `i` that matters**: it executes its decision; or it decides `d`; or it contracts. -/
def nx (b : Node) (x : Dl) (i : Fin 3) (d : Silbot.Decision) : Dl :=
  match x.q i with
  | some y => ⟨push b x.f i (.toward y), Function.update x.q i none⟩
  | none => if idl (x.f i) = true then ⟨x.f, Function.update x.q i (tg d)⟩ else ⟨push b x.f i .stay, x.q⟩

/-- The pending decision of the model belongs to `q`. -/
def Pq (q : Option Node) (o : Option Silbot.Decision) : Prop :=
  match q with
  | some y => o = some (.toward y)
  | none => o = none ∨ o = some .stay

/-- The state of the run belongs to `x`. -/
structure Li (x : Dl) (s : State 1) : Prop where
  rel : Rel s x.f (pn s)
  pd : ∀ i, x.f i ≠ none → Pq (x.q i) (pn s i)

theorem Li.mk' {x : Dl} {s : State 1} {p : Fin 3 → Option Silbot.Decision} (h : Rel s x.f p)
    (hp : ∀ i, x.f i ≠ none → Pq (x.q i) (p i)) : Li x s :=
  ⟨⟨h.1, h.2.1, fun _ _ => rfl⟩, fun i hi => by
    have : pn s i = p i := h.2.2 i hi
    rw [this]; exact hp i hi⟩

theorem pq_tg (d : Silbot.Decision) : Pq (tg d) (some d) := by
  cases d with
  | stay => exact Or.inr rfl
  | toward x => rfl

theorem idl_true {S : Option Silbot.Shape} (h : idl S = true) : ∃ u, S = some ⟨u, none⟩ := by
  rcases S with _ | ⟨u, _ | y⟩
  · cases h
  · exact ⟨u, rfl⟩
  · cases h

theorem idl_false {S : Option Silbot.Shape} (h : idl S = false) (h0 : S ≠ none) : ∃ u y, S = some ⟨u, some y⟩ := by
  rcases S with _ | ⟨u, _ | y⟩
  · exact absurd rfl h0
  · cases h
  · exact ⟨u, y, rfl⟩

theorem push_ne {b : Node} {f : Conf} {i j : Fin 3} {d : Silbot.Decision} (h : push b f i d j ≠ none) : f j ≠ none := by
  by_cases hj : j = i
  · subst hj
    intro h0
    apply h
    unfold push; rw [h0]; exact h0
  · rwa [push_other hj] at h

section Engine
variable {rl : View 1 → Option (Fin 1) × Silbot.Action} {o : View 1 → Finset (List (ZMod 6))} {w : World}
  {K : Fin 3 → ZMod 6} {x : Dl} {s : State 1} {i : Fin 3}

/-- A contracted particle without a decision looks. -/
theorem Li.look (h : Li x s) (hq : x.q i = none) (hid : idl (x.f i) = true) (hp : pn s i = none) :
    Li (nx w.hole x i (wf rl w.area K x.f i)) (s.step (alg rl o) w (ori K) (.look i)) := by
  have hr := (st_look (rule := rl) (out := o) (w := w) (K := K) h.rel i fun _ => hp).2
  unfold nx
  rw [hq]
  dsimp only
  rw [ite_eq_left hid]
  refine Li.mk' hr fun j hj => ?_
  dsimp only
  by_cases e : j = i
  · subst e; rw [Function.update_self, Function.update_self]; exact pq_tg _
  · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h.pd j hj

/-- An expanded particle looks: nothing changes. -/
theorem Li.look_exp (h : Li x s) (hi : x.f i ≠ none) (hq : x.q i = none) (hid : idl (x.f i) = false) (hp : pn s i = none) :
    Li x (s.step (alg rl o) w (ori K) (.look i)) := by
  have hr := (st_look (rule := rl) (out := o) (w := w) (K := K) h.rel i fun _ => hp).2
  obtain ⟨u, y, hu⟩ := idl_false hid hi
  have hw : wf rl w.area K x.f i = .stay := by
    unfold wf; rw [hu]; exact ite_eq_right (Option.some_ne_none _)
  rw [hw] at hr
  refine Li.mk' hr fun j hj => ?_
  by_cases e : j = i
  · subst e; rw [Function.update_self, hq]; exact Or.inr rfl
  · rw [Function.update_of_ne e]; exact h.pd j hj

/-- A particle with a pending decision moves. -/
theorem Li.move (h : Li x s) (hp : pn s i ≠ none) (hc : ¬ (x.q i = none ∧ idl (x.f i) = true)) (hi : x.f i ≠ none)
    (d : Silbot.Decision) : Li (nx w.hole x i d) (s.step (alg rl o) w (ori K) (.move i)) := by
  have hpd := h.pd i hi
  unfold nx
  cases hq : x.q i with
  | some y =>
    rw [hq] at hpd
    have hr := (st_move (rule := rl) (out := o) (w := w) (K := K) h.rel i fun _ => hpd).2
    refine Li.mk' hr fun j hj => ?_
    dsimp only at hj ⊢
    by_cases e : j = i
    · subst e; rw [Function.update_self, Function.update_self]; exact Or.inl rfl
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h.pd j (push_ne hj)
  | none =>
    rw [hq] at hpd
    have hr := (st_move (rule := rl) (out := o) (w := w) (K := K) h.rel i fun _ => hpd.resolve_left hp).2
    dsimp only
    rw [ite_eq_right fun e => hc ⟨hq, e⟩]
    refine Li.mk' hr fun j hj => ?_
    dsimp only at hj ⊢
    by_cases e : j = i
    · subst e; rw [Function.update_self, hq]; exact Or.inl rfl
    · rw [Function.update_of_ne e]; exact h.pd j (push_ne hj)

/-- A contracted particle that has decided to stay moves: nothing changes. -/
theorem Li.move_stay (h : Li x s) (hp : pn s i ≠ none) (hq : x.q i = none) (hid : idl (x.f i) = true)
    (hb : ∀ S, x.f i = some S → S.head ≠ w.hole) : Li x (s.step (alg rl o) w (ori K) (.move i)) := by
  obtain ⟨u, hu⟩ := idl_true hid
  have hpd := h.pd i (by rw [hu]; exact Option.some_ne_none _)
  rw [hq] at hpd
  have hr := (st_move (rule := rl) (out := o) (w := w) (K := K) h.rel i fun _ => hpd.resolve_left hp).2
  have e : push w.hole x.f i .stay = x.f := by
    unfold push; rw [hu]
    show Function.update x.f i (if u = w.hole then none else some ⟨u, none⟩) = _
    rw [ite_eq_right (hb _ hu), ← hu, Function.update_eq_self]
  rw [e] at hr
  refine Li.mk' hr fun j hj => ?_
  by_cases e : j = i
  · subst e; rw [Function.update_self, hq]; exact Or.inl rfl
  · rw [Function.update_of_ne e]; exact h.pd j hj

/-- **One event**: nothing changes, or it is the next event of a particle. -/
theorem Li.step (h : Li x s) (hb : ∀ i S, x.f i = some S → S.head ≠ w.hole) (e : Silbot.Event (Fin 3)) :
    Li x (s.step (alg rl o) w (ori K) e) ∨
      ∃ i, x.f i ≠ none ∧ Li (nx w.hole x i (wf rl w.area K x.f i)) (s.step (alg rl o) w (ori K) e) := by
  cases e with
  | idle => exact Or.inl h
  | look i =>
    by_cases hi : x.f i = none
    · left
      rw [step_look_idle]
      · exact h
      · rintro ⟨h1, -⟩
        rw [h.rel.1 i, hi] at h1; cases h1
    by_cases hp : pn s i = none
    · have hq : x.q i = none := by
        have := h.pd i hi
        cases hq : x.q i with
        | none => rfl
        | some y => rw [hq, hp] at this; cases this
      cases hid : idl (x.f i) with
      | true => exact Or.inr ⟨i, hi, h.look hq hid hp⟩
      | false => exact Or.inl (h.look_exp hi hq hid hp)
    · left
      rw [step_look_idle]
      · exact h
      · rintro ⟨-, h1⟩; exact hp (by unfold pn; rw [h1]; rfl)
  | move i =>
    by_cases hi : x.f i = none
    · left
      rw [step_move_idle]
      · exact h
      · left; rw [h.rel.1 i, hi]; rfl
    by_cases hp : pn s i = none
    · left
      rw [step_move_idle]
      · exact h
      · right; exact Option.map_eq_none_iff.1 hp
    by_cases hc : x.q i = none ∧ idl (x.f i) = true
    · exact Or.inl (h.move_stay hp hc.1 hc.2 (hb i))
    · exact Or.inr ⟨i, hi, h.move hp hc hi _⟩

theorem pend_look (h : s.cfg.alive i = true) {g : Fin 3 → LocalOrientation} :
    (s.step (alg rl o) w g (.look i)).pending i ≠ none := by
  by_cases hp : s.pending i = none
  · rw [step_look (alg rl o) w g h hp]
    show Function.update s.pending i _ i ≠ none
    rw [Function.update_self]; exact Option.some_ne_none _
  · rw [step_look_idle (alg rl o) w g fun e => hp e.2]; exact hp

theorem pend_mv (h : s.cfg.alive i = true) {g : Fin 3 → LocalOrientation} :
    (s.step (alg rl o) w g (.move i)).pending i = none := by
  rw [move_any rl OneColourClash.rule o OneColourClash.out]; exact pend_move h

/-- The events of the others leave the pending decision. -/
theorem pend_other {g : Fin 3 → LocalOrientation} {e : Silbot.Event (Fin 3)} (h1 : e ≠ .look i) (h2 : e ≠ .move i) :
    (s.step (alg rl o) w g e).pending i = s.pending i := by
  cases e with
  | idle => rfl
  | look j =>
    have hj : i ≠ j := fun e => h1 (by rw [e])
    by_cases h : s.cfg.alive j = true ∧ s.pending j = none
    · rw [step_look (alg rl o) w g h.1 h.2]; exact Function.update_of_ne hj _ _
    · rw [step_look_idle (alg rl o) w g h]
  | move j =>
    have hj : i ≠ j := fun e => h2 (by rw [e])
    by_cases h : s.cfg.alive j = true
    · cases hq : s.pending j with
      | none => rw [step_move_idle (alg rl o) w g (Or.inr hq)]
      | some d => rw [step_move (alg rl o) w g h hq]; exact Function.update_of_ne hj _ _
    · rw [step_move_idle (alg rl o) w g (Or.inl (by simpa using h))]

variable {r : Silbot.Run (Fin 3)}

theorem states_step (hK : r.orient = ori K) (t : ℕ) : states (alg rl o) w r (t + 1) =
    (states (alg rl o) w r t).step (alg rl o) w (ori K) (r.ev t) := by rw [← hK]; rfl

/-- **Fairness**: if nothing changes any more, the next event of each living particle takes place. -/
theorem progress (hK : r.orient = ori K) (hfair : Silbot.Fair r) {t : ℕ}
    (H : ∀ u ≥ t, Li x (states (alg rl o) w r u)) (hi : x.f i ≠ none) :
    ∃ u, Li (nx w.hole x i (wf rl w.area K x.f i)) (states (alg rl o) w r (u + 1)) := by
  classical
  have al : ∀ v ≥ t, (states (alg rl o) w r v).cfg.alive i = true := fun v hv => by
    rw [(H v hv).rel.1 i]; exact Option.isSome_iff_ne_none.2 hi
  by_cases hc : x.q i = none ∧ idl (x.f i) = true
  · obtain ⟨t1, h1, e1⟩ := (hfair i t).2
    have ex := (hfair i (t1 + 1)).1
    obtain ⟨h2, e2⟩ : Nat.find ex ≥ t1 + 1 ∧ r.ev (Nat.find ex) = .look i := Nat.find_spec ex
    have stay : ∀ n ≥ t1 + 1, n ≤ Nat.find ex → (states (alg rl o) w r n).pending i = none := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => intro _; rw [states_step hK, e1]; exact pend_mv (al t1 h1)
      | succ n hn ih =>
        intro hle
        have ih := ih (by omega)
        rw [states_step hK]
        by_cases hm : r.ev n = .move i
        · rw [hm]; exact pend_mv (al n (by omega))
        · rw [pend_other (fun e => Nat.find_min ex (Nat.lt_of_succ_le hle) ⟨hn, e⟩) hm]; exact ih
    refine ⟨Nat.find ex, ?_⟩
    rw [states_step hK, e2]
    exact (H _ (by omega)).look hc.1 hc.2 (by unfold pn; rw [stay _ h2 le_rfl]; rfl)
  · obtain ⟨t1, h1, e1⟩ := (hfair i t).1
    have ex := (hfair i (t1 + 1)).2
    obtain ⟨h2, e2⟩ : Nat.find ex ≥ t1 + 1 ∧ r.ev (Nat.find ex) = .move i := Nat.find_spec ex
    have stay : ∀ n ≥ t1 + 1, n ≤ Nat.find ex → (states (alg rl o) w r n).pending i ≠ none := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base => intro _; rw [states_step hK, e1]; exact pend_look (al t1 h1)
      | succ n hn ih =>
        intro hle
        have ih := ih (by omega)
        rw [states_step hK]
        by_cases hm : r.ev n = .look i
        · rw [hm]; exact pend_look (al n (by omega))
        · rw [pend_other hm fun e => Nat.find_min ex (Nat.lt_of_succ_le hle) ⟨hn, e⟩]; exact ih
    refine ⟨Nat.find ex, ?_⟩
    rw [states_step hK, e2]
    exact (H _ (by omega)).move (fun e => stay _ h2 le_rfl (Option.map_eq_none_iff.1 e)) hc hi _

theorem cfg_keep {f : Conf} {p p' : Fin 3 → Option Silbot.Decision} {g : Fin 3 → LocalOrientation}
    {e : Silbot.Event (Fin 3)} (h : Rel s f p) (h' : Rel (s.step (alg rl o) w g e) f p') :
    (s.step (alg rl o) w g e).cfg = s.cfg := by
  cases e with
  | idle => rfl
  | look k =>
    by_cases hk : s.cfg.alive k = true ∧ s.pending k = none
    · rw [step_look (alg rl o) w g hk.1 hk.2]
    · rw [step_look_idle (alg rl o) w g hk]
  | move k =>
    rw [move_any rl OneColourClash.rule o OneColourClash.out] at h' ⊢
    exact cfg_same h h'

/-- The configuration `f` is at the goal: somebody is alive; each living particle is within two hops of the black hole, and
next to it or within two hops of a fellow that is next to it. -/
def Done (A : Area) (b : Node) (f : Conf) : Prop := (∃ i, f i ≠ none) ∧ ∀ i S, f i = some S → Hex 2 (b - S.head) ∧
  S.head ≠ b ∧ (Hex 1 (b - S.head) ∨ ∃ j T, f j = some T ∧ T.head ≠ S.head ∧ A.Has T.head ∧ T.head ≠ b ∧
    Hex 1 (b - T.head) ∧ Hex 2 (T.head - S.head))

/-- **At rest each survivor meets the goal**, with the output rule of #7510. -/
theorem goal_fin {f : Conf} {p : Fin 3 → Option Silbot.Decision} (h : Rel s f p) (hinj : Inj f)
    (hF : Done w.area w.hole f) (hi : s.cfg.alive i = true) (c0 : ZMod 6) :
    GoalAt (alg rl OneColourClash.out) w s.cfg i ⟨c0, false⟩ .proximity := by
  obtain ⟨h1, h2, -⟩ := h
  obtain ⟨S, hS⟩ : ∃ S, f i = some S := Option.isSome_iff_exists.1 (by rw [← h1 i]; exact hi)
  have hne : f i ≠ none := by rw [hS]; exact Option.some_ne_none _
  have hhead : (s.cfg.shape i).head = S.head := by rw [h2 i S hS]
  obtain ⟨g2, hub, g1⟩ := hF.2 i S hS
  generalize hu : S.head = u at *
  have hV : ∀ d e, OneColourClash.occ ((look w.area s.cfg i ⟨c0, false⟩).far d e) = true ↔
      w.area.Has (u + dirVec (c0 + d) + dirVec (c0 + e)) ∧ u + dirVec (c0 + d) + dirVec (c0 + e) ≠ u ∧
      ∃ j S, f j = some S ∧ S.head = u + dirVec (c0 + d) + dirVec (c0 + e) := fun d e => by
    rw [look_full' h1 h2 hne]
    show OneColourClash.occ (cell w.area (full f) ((full f).shape i).head ⟨c0, false⟩
      (((full f).shape i).head + dirVec (c0 + d) + dirVec (c0 + e))) = true ↔ _
    rw [shape_f hS, hu]
    exact occ_cell hinj
  have dne : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
  have dd : ∀ k c d : ZMod 6, dirVec (k + c) + dirVec (k + d) = R k (dirVec c + dirVec d) := fun k c d => by
    rw [R_add, R_dir, R_dir]
  have R0 : ∀ (k : ZMod 6) {z : Node}, z ≠ 0 → R k z ≠ 0 := fun k z hz e => hz ((R_inj k).1 (by rw [e, R_nil]))
  have back : ∀ c : ZMod 6, c0 + (-c0 + c) = c := fun c => by abel
  have walk1 : ∀ v : Node, ∀ c, walk ⟨c0, false⟩ v [c] = v + dirVec (c0 + c) := fun _ _ => rfl
  have walk2 : ∀ v : Node, ∀ c d, walk ⟨c0, false⟩ v [c, d] = v + dirVec (c0 + c) + dirVec (c0 + d) := fun _ _ _ => rfl
  show w.hole ∈ (OneColourClash.out (look w.area s.cfg i ⟨c0, false⟩)).image (walk ⟨c0, false⟩ (s.cfg.shape i).head) ∧
    ∀ x ∈ (OneColourClash.out (look w.area s.cfg i ⟨c0, false⟩)).image (walk ⟨c0, false⟩ (s.cfg.shape i).head),
      InN2 (s.cfg.shape i).head x ∧ ∃ j, s.cfg.alive j = true ∧ lattice.Adj (s.cfg.shape j).head x
  rw [hhead]
  have hz : w.hole - u ≠ 0 := sub_ne_zero.2 (Ne.symm hub)
  constructor
  · rw [Finset.mem_image]
    rcases g1 with g1 | ⟨j, T, hT, t1, t2, t3, t4, t5⟩
    · obtain ⟨c, hc⟩ := one_dir g1 hz
      refine ⟨[-c0 + c], Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
      rw [walk1, back, ← hc, add_sub_cancel]
    · obtain ⟨c, d, hcd⟩ := two_dirs g2 hz
      obtain ⟨c', d', hcd'⟩ := two_dirs t5 (sub_ne_zero.2 t1)
      obtain ⟨e, he⟩ := one_dir t4 (sub_ne_zero.2 (Ne.symm t3))
      have hx : u + dirVec (c0 + (-c0 + c')) + dirVec (c0 + (-c0 + d')) = T.head := by
        rw [back, back, add_assoc, ← hcd', add_sub_cancel]
      refine ⟨[-c0 + c, -c0 + d], ?_, ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(-c0 + c, -c0 + d), ?_, rfl⟩)
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, -c0 + c', -c0 + d', -c0 + e, ?_, ?_⟩
        · show dirVec (-c0 + c) + dirVec (-c0 + d) ≠ 0
          rw [dd, ← hcd]; exact R0 _ hz
        · rw [hV, hx]
          exact ⟨t2, t1, j, T, hT, rfl⟩
        · show dirVec (-c0 + c) + dirVec (-c0 + d) = _
          rw [dd, dd, ← R_dir, ← R_add, ← hcd, ← hcd', ← he]
          congr 1; abel
      · rw [walk2, back, back, add_assoc, ← hcd, add_sub_cancel]
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rcases Finset.mem_union.1 hl with hl | hl
    · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hl
      rw [walk1]
      exact ⟨⟨fun e => dne _ (add_eq_left.1 e), c0 + c, Or.inl rfl⟩, i, hi, c0 + c, by rw [hhead]⟩
    · obtain ⟨⟨c, d⟩, hp, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨-, h0, c', d', e, ho, he⟩ := Finset.mem_filter.1 hp
      change dirVec c + dirVec d ≠ 0 at h0
      change dirVec c + dirVec d = _ at he
      rw [walk2]
      refine ⟨⟨fun e => R0 c0 h0 (add_eq_left.1 (by rw [← dd, ← add_assoc]; exact e)), c0 + c, Or.inr ⟨c0 + d, rfl⟩⟩, ?_⟩
      obtain ⟨j, T, hj, hjx⟩ := ((hV _ _).1 ho).2.2
      refine ⟨j, by rw [h1 j, hj]; rfl, c0 + e, ?_⟩
      rw [h2 j T hj, hjx, add_assoc, dd, he, R_add, R_add, R_dir, R_dir, R_dir]
      simp only [add_assoc]

/-- **A certificate for all runs, delayed moves included.** `I n x`: `x` is in the certificate, with number `n`. The next
event of a particle changes nothing or leads to a smaller number; and some particle gets to a smaller number, or the
configuration is at the goal. Then every fair run through `x` is solved. -/
theorem run_rank {I : ℕ → Dl → Prop} (hK : r.orient = ori K) (hfair : Silbot.Fair r)
    (hI : ∀ n x, I n x → (∀ i S, x.f i = some S → S.head ≠ w.hole) ∧ Inj x.f ∧
      (∀ i, x.f i ≠ none → nx w.hole x i (wf rl w.area K x.f i) = x ∨
        ∃ n' < n, I n' (nx w.hole x i (wf rl w.area K x.f i))) ∧
      ((∃ i, x.f i ≠ none ∧ ∃ n' < n, I n' (nx w.hole x i (wf rl w.area K x.f i))) ∨ Done w.area w.hole x.f)) :
    ∀ n x, I n x → ∀ t, Li x (states (alg rl OneColourClash.out) w r t) →
      ∃ t', SolvedFrom .proximity (alg rl OneColourClash.out) w r t' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro x hx t hL
  obtain ⟨hb, hinj, next, prog⟩ := hI n x hx
  by_cases hc : ∃ u, ∃ n' < n, ∃ y, I n' y ∧ Li y (states (alg rl OneColourClash.out) w r u)
  · obtain ⟨u, n', hn', y, hy, h⟩ := hc
    exact IH n' hn' y hy u h
  have H : ∀ u ≥ t, Li x (states (alg rl OneColourClash.out) w r u) := fun u hu => by
    induction u, hu using Nat.le_induction with
    | base => exact hL
    | succ u hu ih =>
      rcases ih.step (rl := rl) (o := OneColourClash.out) (K := K) hb (r.ev u) with h | ⟨i, hi, h⟩
      · rw [states_step hK]; exact h
      · rw [← states_step hK] at h
        rcases next i hi with e | ⟨n', hn', h'⟩
        · rwa [e] at h
        · exact absurd ⟨_, n', hn', _, h', h⟩ hc
  rcases prog with ⟨i, hi, n', hn', h'⟩ | fin
  · obtain ⟨u, hu⟩ := progress (rl := rl) (o := OneColourClash.out) hK hfair H hi
    exact absurd ⟨_, n', hn', _, h', hu⟩ hc
  · obtain ⟨i, hi⟩ := fin.1
    refine ⟨t, ⟨i, by rw [hL.rel.1 i]; exact Option.isSome_iff_ne_none.2 hi⟩, fun u hu => ?_, fun i hi => ?_⟩
    · induction u, hu using Nat.le_induction with
      | base => rfl
      | succ u hu ih =>
        rw [← ih, states_step hK]
        refine cfg_keep (H u hu).rel (p' := pn (states (alg rl OneColourClash.out) w r (u + 1))) ?_
        rw [← states_step hK]; exact (H (u + 1) (by omega)).rel
    · rw [hK]; exact goal_fin hL.rel hinj fin hi _

end Engine

/-! ## The rule -/

/-- **The table for views with boundary**: a view as a number (`OneColourClash.num`) and the direction of the expansion. The
digits, one for each node within two hops: `0` empty, `1` contracted, `2` boundary, `3 + t` expanded in direction `t`, `9`
expanded toward a node out of sight. -/
def btab : List (ℕ × ℕ) := [
  (0x000000000122000120, 4), (0x000000000222110220, 1), (0x000000001022001020, 1), (0x000001000022000021, 4),
  (0x000001002200002006, 4), (0x000001002200002010, 0), (0x000001002220002206, 4), (0x000001022000020000, 4),
  (0x000001022000020010, 0), (0x000001022010020000, 3), (0x000001022200022006, 0), (0x000001022200022010, 0),
  (0x000001200002000012, 5), (0x000001220000200010, 0), (0x000001220002200012, 4), (0x000001222000220010, 3),
  (0x000001222001220000, 4), (0x000003000222000221, 5), (0x000005002205002000, 2), (0x000005022005020000, 3),
  (0x000005022205022000, 1), (0x000007002220002210, 5), (0x000007022200022010, 0), (0x000008002201002000, 0),
  (0x000011002200002000, 0), (0x000011220000200000, 3), (0x000016002220002200, 0), (0x000016022000020000, 0),
  (0x000031222000220000, 4), (0x000035002200002000, 3), (0x000041222000220000, 1), (0x000101000022000020, 5),
  (0x000101002220002200, 2), (0x000101200022000022, 5), (0x000122200122000222, 3), (0x000301000220000200, 0),
  (0x000301200002000002, 1), (0x000322200022008222, 0), (0x000522000222001222, 2), (0x001001002220002200, 3),
  (0x001005022000020000, 0), (0x001005022200022000, 4), (0x001022000222001222, 1), (0x001022000222010222, 1),
  (0x001022001222000222, 3), (0x001022200022010222, 1), (0x001122200022000222, 1), (0x001222001222002222, 1),
  (0x001225002220002220, 0), (0x002201002220022206, 0), (0x002201022200022210, 5), (0x002201022205022200, 5),
  (0x002205022200022201, 0), (0x002221002220022226, 0), (0x002241002220022200, 1), (0x008005002200002000, 4),
  (0x008022200022003222, 0), (0x010221002220002220, 5), (0x012221002220022220, 1), (0x070222000222012222, 2)]

/-- The first rotation in which the view is in the table, and the direction that belongs to it. -/
def hit (F : ZMod 6 → ℕ) : Option (ZMod 6) := dirs.findSome? fun r => (fnd (F r) btab).map fun d => r + (d : ZMod 6)

/-- **The rule**: at a view without boundary it is the rule of #7533; at a view with boundary it reads the table `btab`, in
all rotations, and stays if the view is not there. -/
def rule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  if NoBd v then OneColourPush.rule v else (none, match hit (num v) with
    | none => .stay
    | some a => .expand a)

theorem rule_same : Same rule OneColourPush.rule := fun _ h => ite_eq_left h

theorem hit_none {F : ZMod 6 → ℕ} (h : ∀ s, fnd (F s) btab = none) : hit F = none :=
  List.findSome?_eq_none_iff.2 fun r _ => by rw [h]; rfl

theorem hit_one {F : ZMod 6 → ℕ} {a : ZMod 6} (h1 : ∀ s d, fnd (F s) btab = some d → s + (d : ZMod 6) = a)
    (h2 : ∃ s, (fnd (F s) btab).isSome = true) : hit F = some a := by
  obtain ⟨s, h2⟩ := h2
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 h2
  cases h : hit F with
  | none =>
    have := List.findSome?_eq_none_iff.1 h s (OneColourSmallStep.all_dirs s)
    rw [hd] at this; cases this
  | some x =>
    obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some h
    cases hf : fnd (F r) btab with
    | none => rw [hf] at hr; cases hr
    | some d' =>
      rw [hf] at hr
      have hr : r + (d' : ZMod 6) = x := Option.some.inj hr
      rw [← hr, h1 r d' hf]

section Side
variable {A : Area} {K : Fin 3 → ZMod 6} {f : Conf} {i : Fin 3} {u : Node}

/-- The decision of a contracted particle that sees the boundary. -/
theorem wf_side (hf : f i = some ⟨u, none⟩) (hb : ∃ d e, ¬ A.Has (u + dirVec d + dirVec e)) :
    wf rule A K f i = match hit (fun r => fnum A.Has f u (K i + r)) with
      | none => .stay
      | some a => clip A.Has (.toward (u + dirVec (K i + a))) := by
  rw [wf_region (H := A.Has) hf fun _ _ => Iff.rfl]
  unfold rdec
  rw [ite_eq_left rfl]
  have hv : ¬ NoBd (rview A.Has f i ⟨K i, false⟩) := by
    rintro ⟨-, h⟩
    obtain ⟨d, e, hb⟩ := hb
    refine h (d - K i) (e - K i) ?_
    show rcell A.Has f _ _ (((full f).shape i).head + dirVec (K i + (d - K i)) + dirVec (K i + (e - K i))) = _
    rw [shape_f hf, add_sub_cancel, add_sub_cancel]
    exact ite_eq_left hb
  unfold rule
  rw [ite_eq_right hv]
  have e : num (rview A.Has f i ⟨K i, false⟩) = fun r => fnum A.Has f u (K i + r) := funext fun r => by
    rw [num_frame, shape_f hf]
  rw [e]
  cases hit (fun r => fnum A.Has f u (K i + r)) <;> rfl

theorem wf_side_stay (hf : f i = some ⟨u, none⟩) (hb : ∃ d e, ¬ A.Has (u + dirVec d + dirVec e))
    (h : ∀ s, fnd (fnum A.Has f u s) btab = none) : wf rule A K f i = .stay := by
  rw [wf_side hf hb, hit_none fun s => h _]

theorem wf_side_go (hf : f i = some ⟨u, none⟩) (hb : ∃ d e, ¬ A.Has (u + dirVec d + dirVec e)) {a : ZMod 6}
    (h1 : ∀ s d, fnd (fnum A.Has f u s) btab = some d → s + (d : ZMod 6) = a)
    (h2 : ∃ s, (fnd (fnum A.Has f u s) btab).isSome = true) (ha : A.Has (u + dirVec a)) :
    wf rule A K f i = .toward (u + dirVec a) := by
  rw [wf_side hf hb, hit_one (a := a - K i) (fun s d h => by rw [← h1 _ d h]; abel)
    (h2.imp' (fun s => s - K i) fun s h => by rw [add_sub_cancel]; exact h)]
  dsimp only
  rw [add_sub_cancel]
  exact ite_eq_left ha

end Side

/-! ## The hexagon, and rotations about its centre -/

/-- **The area**: the hexagon with four nodes on each side, 37 nodes. Its centre is the origin. -/
def area : Area := ⟨-3, 3, -3, 3, -3, 3⟩

theorem area_hex (p : Node) : area.Has p ↔ Hex 3 p := Iff.rfl

theorem mI_zero (g : ZMod 6) (p : Node) : mI g 0 p = R g p := by unfold mI; rw [zero_add]

theorem area_rot (g : ZMod 6) (p : Node) : area.Has (mI g 0 p) ↔ area.Has p := by
  rw [mI_zero]; exact hex_R

/-- The certificate state `x`, rotated by `g`, with the names `σ`. -/
def im (g : ZMod 6) (σ : Fin 3 → Fin 3) (x : Dl) : Dl := ⟨pl g 0 σ x.f, fun i => (x.q (σ i)).map (mI g 0)⟩

theorem im_im (g g' : ZMod 6) (σ σ' : Fin 3 → Fin 3) (x : Dl) :
    im g σ (im g' σ' x) = im (g + g') (fun i => σ' (σ i)) x := by
  have e : mI g 0 0 = 0 := by rw [mI_zero, R_nil]
  unfold im
  refine Dl.ext ?_ ?_
  · show pl g 0 σ (pl g' 0 σ' x.f) = _
    rw [pl_pl, e]
  · funext i
    show ((x.q (σ' (σ i))).map (mI g' 0)).map (mI g 0) = (x.q (σ' (σ i))).map (mI (g + g') 0)
    rw [Option.map_map]
    congr 1
    funext p
    show mI g 0 (mI g' 0 p) = _
    rw [mI_zero, mI_zero, mI_zero, R_mul]

section Turn
variable {rl : View 1 → Option (Fin 1) × Silbot.Action} {g : ZMod 6} {σ : Fin 3 → Fin 3} {t : Conf} {x : Dl}

/-- **Decisions and rotations of the hexagon.** -/
theorem wf_turn (hσ : σ ∈ perms) (ht : OneColourFixedOpp.Inj t) (K : Fin 3 → ZMod 6) (i : Fin 3) :
    wf rl area K (pl g 0 σ t) i = mD g 0 (wf rl area (fun _ => K i - g) t (σ i)) := by
  obtain ⟨κ, hκ⟩ : ∃ κ, K i = κ + g := ⟨K i - g, by abel⟩
  have hκ' : K i - g = κ := by rw [hκ]; abel
  unfold wf
  rw [hκ']
  cases h : t (σ i) with
  | none =>
    have : pl g 0 σ t i = none := by unfold pl; rw [h]; rfl
    rw [this]; rfl
  | some S =>
    have hi := pl_some (g := g) (v := 0) (σ := σ).2 h
    rw [hi]
    dsimp only
    obtain ⟨p, c⟩ := S
    cases c with
    | some y => rfl
    | none =>
      have e : ∀ (x : Node) (d : ZMod 6), mI g 0 x + dirVec (κ + g + d) = mI g 0 (x + dirVec (κ + d)) := fun x d => by
        rw [mI_dir]; congr 2; ring
      have hv : vf area K (pl g 0 σ t) i = vf area (fun _ => κ) t (σ i) := by
        have s1 : ((full (pl g 0 σ t)).shape i) = mS g 0 ⟨p, none⟩ := shape_f hi
        have s2 : ((full t).shape (σ i)) = ⟨p, none⟩ := shape_f h
        have c1 : ∀ x : Node, cell area (full (pl g 0 σ t)) (mI g 0 p) ⟨κ + g, false⟩ (mI g 0 x) =
            cell area (full t) p ⟨κ, false⟩ x := fun x => by
          show (if ¬ area.Has (mI g 0 x) then Cell.boundary else pcell (pl g 0 σ t) (mI g 0 p) ⟨κ + g, false⟩ (mI g 0 x)) =
            if ¬ area.Has x then Cell.boundary else pcell t p ⟨κ, false⟩ x
          by_cases hx : area.Has x
          · rw [ite_eq_right (not_not.2 ((area_rot g x).2 hx)), ite_eq_right (not_not.2 hx), pcell_pl hσ ht]
          · rw [ite_eq_left fun h' => hx ((area_rot g x).1 h'), ite_eq_left hx]
        unfold vf look
        rw [hκ]
        simp only [s1, s2, View.mk.injEq]
        refine ⟨funext fun d => ?_, funext fun d => funext fun e' => ?_, rfl⟩
        · show cell area _ (mI g 0 p) _ (mI g 0 p + dirVec (κ + g + d)) = _
          rw [e, c1]; rfl
        · show cell area _ (mI g 0 p) _ (mI g 0 p + dirVec (κ + g + d) + dirVec (κ + g + e')) = _
          rw [e, e, c1]; rfl
      rw [hv, hκ]
      show resolve area ⟨mI g 0 p, none⟩ ⟨κ + g, false⟩ _ = mD g 0 (resolve area ⟨p, none⟩ ⟨κ, false⟩ _)
      cases (rl (vf area (fun _ => κ) t (σ i))).2 with
      | stay => rfl
      | expand d =>
        show (if area.Has (mI g 0 p + dirVec (κ + g + d)) then Silbot.Decision.toward (mI g 0 p + dirVec (κ + g + d)) else .stay) =
          mD g 0 (if area.Has (p + dirVec (κ + d)) then .toward (p + dirVec (κ + d)) else .stay)
        rw [e]
        by_cases hx : area.Has (p + dirVec (κ + d))
        · rw [ite_eq_left ((area_rot g _).2 hx), ite_eq_left hx]; rfl
        · rw [ite_eq_right fun h' => hx ((area_rot g _).1 h'), ite_eq_right hx]; rfl

theorem idl_turn (i : Fin 3) : idl (pl g 0 σ t i) = idl (t (σ i)) := by
  unfold pl
  rcases t (σ i) with _ | ⟨u, _ | y⟩ <;> rfl

theorem upd_turn (hσ : σ ∈ perms) (q : Fin 3 → Option Node) (i : Fin 3) (y : Option Node) :
    Function.update (fun j => (q (σ j)).map (mI g 0)) i (y.map (mI g 0)) =
      fun j => (Function.update q (σ i) y (σ j)).map (mI g 0) := by
  funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne fun e => h (perm_inj σ hσ _ _ e)]

/-- **Events and rotations of the hexagon.** -/
theorem nx_turn (hσ : σ ∈ perms) (b : Node) (i : Fin 3) (d : Silbot.Decision) :
    nx (mI g 0 b) (im g σ x) i (mD g 0 d) = im g σ (nx b x (σ i) d) := by
  unfold nx
  show (match (x.q (σ i)).map (mI g 0) with
    | some y => _
    | none => _) = _
  cases hq : x.q (σ i) with
  | some y =>
    refine Dl.ext ?_ ?_
    · exact push_pl hσ b i (.toward y)
    · exact upd_turn hσ x.q i none
  | none =>
    show (if idl (pl g 0 σ x.f i) = true then _ else _) = im g σ (if idl (x.f (σ i)) = true then _ else _)
    rw [idl_turn]
    cases idl (x.f (σ i)) with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine Dl.ext rfl ?_
      have : tg (mD g 0 d) = (tg d).map (mI g 0) := by cases d <;> rfl
      show Function.update (fun j => (x.q (σ j)).map (mI g 0)) i (tg (mD g 0 d)) = _
      rw [this]
      exact upd_turn hσ x.q i (tg d)
    | false =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      refine Dl.ext ?_ rfl
      exact push_pl hσ b i .stay

end Turn

/-! ## The certificate -/

/-- A particle from its number: node, and `0` contracted, `1 + d` contracted with the decision to expand in direction `d`,
`7 + d` expanded in direction `d`; `1023` is a dead particle. -/
def pt (n : ℕ) : Option (Node × ℕ) :=
  if n = 1023 then none else some (((n % 8 : ℕ) - 3, (n / 8 % 8 : ℕ) - 3), n / 64)

def dr (n : ℕ) : ZMod 6 := dirs.getD n 0

def shOf (p : Option (Node × ℕ)) : Option Silbot.Shape :=
  p.map fun p => ⟨p.1, if 7 ≤ p.2 then some (p.1 + dirVec (dr (p.2 - 7))) else none⟩

def tgOf (p : Option (Node × ℕ)) : Option Node :=
  p.bind fun p => if 1 ≤ p.2 ∧ p.2 ≤ 6 then some (p.1 + dirVec (dr (p.2 - 1))) else none

/-- A state from its number. -/
def stOf (n : ℕ) : Dl :=
  ⟨![shOf (pt (n % 1024)), shOf (pt (n / 1024 % 1024)), shOf (pt (n / 1048576))],
    ![tgOf (pt (n % 1024)), tgOf (pt (n / 1024 % 1024)), tgOf (pt (n / 1048576))]⟩

/-- The nodes as numbers `< 49`. -/
def nod (c : ℕ) : Node := ((c / 7 : ℕ) - 3, (c % 7 : ℕ) - 3)
def cod (p : Node) : ℕ := (p.1 + 3).toNat * 7 + (p.2 + 3).toNat

def lnum : List ℕ := [
  17858584, 41975832, 34635800, 26255392, 10503192, 43032608, 18891800, 34628632, 18899992, 27288600,
  26231840, 18900000, 27288608, 44082216, 35693608, 18908185, 43025440, 27296800, 35685408, 34628648,
  27296808, 35685416, 43025433, 35685401, 19941401, 35678233, 19949593, 28338201, 27281441, 19949601,
  28338209, 36735009, 28346401, 19957786, 36727834, 29387802, 17858712, 41975896, 235962392, 160473120,
  211829784, 43360288, 287327256, 34890776, 19096600, 295724056, 26297376, 19162144, 295724064, 44082344,
  35693992, 287343641, 43287584, 27297184, 304120864, 34629032, 228623400, 304120872, 145770521, 35685785,
  288376857, 371222553, 19949721, 296773657, 446728225, 221276193, 296773665, 305170465, 28346529, 221284378,
  372272154, 297823258, 17859096, 41976280, 638615576, 563126304, 614482968, 43753504, 689980440, 35283992,
  19489816, 698377240, 26690592, 19555360, 698377248, 44082728, 35694376, 689996825, 43680800, 27297568,
  706774048, 34629416, 631276584, 706774056, 548423705, 35686169, 691030041, 773875737, 19950105, 699426841,
  849381409, 623929377, 699426849, 707823649, 28346913, 623937562, 774925338, 297823322, 700476442, 152076824,
  34644000, 614548504, 312188960, 689980504, 35284120, 18907160, 698770456, 698377312, 27281433, 379225120,
  27296793, 706905120, 437282600, 631276968, 707101736, 35670049, 691030361, 773875865, 699688985, 624125985,
  699427169, 708085793, 624199706, 774925722, 700476506, 700738586, 554730008, 34644384, 614941720, 714842144,
  689980888, 35284504, 287342616, 699163672, 698377696, 27346969, 781878304, 27362329, 707298336, 839935784,
  631277352, 707494952, 35735585, 691030745, 773876249, 700082201, 624519201, 699427553, 708479009, 624592922,
  557870554, 700476890, 700738650, 701131802, 26247704, 34644768, 19474456, 714842464, 43615272, 35284000,
  689995800, 698370072, 698385433, 27740185, 781878624, 27755545, 706782240, 27289384, 631605032, 706765864,
  36128801, 773875745, 700082393, 624519393, 708479329, 700673498, 700542426, 701131866, 701131994, 26378776,
  714842848, 446268456, 698385689, 781879008, 631998248, 19957793, 773875873, 700082777, 624519777, 708479713,
  701066714, 835153370, 26771992, 714842136, 848921640, 698386073, 781878296, 631269160, 19958113, 773876257,
  700082208, 624519208, 708479001, 775441434, 701131809, 26255896, 714113048, 36275240, 698385432, 781221912,
  631276569, 19958497, 20736025, 699425824, 623936552, 707822617, 28855322, 700475425, 36275304, 631276633,
  19957785, 20736153, 28855642, 36275688, 631277017, 19957849, 20736537, 29002202, 27936793, 631539161,
  19958233, 20736033, 28796961, 631932377, 20736097, 230123553, 631727136, 20736481, 632776737, 35087392,
  37455898, 36136993, 222776346, 625429530, 28789786]

def ledg : List (List (List ℕ)) := [
  [[290],[8184],[8184]], [[297],[8184],[8184]], [[8184],[8184],[307]], [[8184],[8184],[314]],
  [[8184],[8184],[323]], [[8184],[333],[8184]], [[8184],[8184],[340]], [[8184],[348],[8184]],
  [[8184],[355],[8184]], [[8184],[8184],[364]], [[8184],[369],[8184]], [[8184],[380],[8184]],
  [[8184],[8184],[388]], [[394],[8184],[8184]], [[406],[8184],[8184]], [[8184],[8184],[412]],
  [[8184],[420],[8184]], [[430],[8184],[8184]], [[8184],[8184],[436]], [[446],[8184],[8184]],
  [[8184],[8184],[451]], [[8184],[8184],[460]], [[369105],[8184],[8184]], [[478],[8184],[8184]],
  [[8184],[8184],[484]], [[8184],[8184],[493]], [[498],[8184],[8184]], [[8184],[8184],[508]],
  [[270849],[8184],[8184]], [[8184],[8184],[523]], [[8184],[8184],[532]], [[8184],[8184],[540]],
  [[546],[8184],[8184]], [[8184],[8184],[555]], [[8184],[8184],[565]], [[352825],[8184],[572]],
  [[576],[8184],[8184]], [[584],[8184],[8184]], [[8184],[8184],[592]], [[8184],[8184],[600]],
  [[8184],[8184],[608]], [[8184],[616],[8184]], [[8184],[8184],[624]], [[8184],[632],[8184]],
  [[8184],[640],[8184]], [[8184],[8184],[648]], [[8184],[656],[8184]], [[8184],[664],[8184]],
  [[8184],[8184],[672]], [[680],[8184],[8184]], [[688],[8184],[8184]], [[8184],[8184],[696]],
  [[8184],[704],[8184]], [[712],[8184],[8184]], [[8184],[8184],[720]], [[728],[8184],[8184]],
  [[8184],[8184],[736]], [[8184],[8184],[744]], [[8184],[8184],[752]], [[760],[8184],[8184]],
  [[8184],[8184],[768]], [[8184],[8184],[776]], [[784],[8184],[8184]], [[8184],[8184],[792]],
  [[8184],[8184],[800]], [[8184],[8184],[808]], [[8184],[8184],[816]], [[8184],[8184],[824]],
  [[832],[8184],[8184]], [[8184],[8184],[840]], [[8184],[8184],[848]], [[857],[8184],[864]],
  [[8184],[8184],[874]], [[262168],[8184],[8184]], [[8184],[8184],[8]], [[8184],[8184],[880]],
  [[8184],[889],[8184]], [[8184],[8184],[900]], [[905],[8184],[8184]], [[914],[8184],[8184]],
  [[8184],[920],[8184]], [[8184],[934],[8184]], [[8184],[65624],[8184]], [[8184],[131992],[8184]],
  [[937],[8184],[8184]], [[41016],[8184],[8184]], [[172976],[8184],[8184]], [[8184],[8184],[204904]],
  [[8184],[8184],[957]], [[960],[8184],[8184]], [[8184],[970],[8184]], [[8184],[8184],[982]],
  [[990],[8184],[8184]], [[8184],[997],[8184]], [[8184],[8184],[192]], [[132072],[8184],[8184]],
  [[1013],[8184],[8184]], [[1018],[8184],[8184]], [[232],[8184],[8184]], [[8184],[1028],[8184]],
  [[8184],[8184],[248]], [[8184],[1035],[8184]], [[1045],[8184],[8184]], [[8184],[1052],[8184]],
  [[41176],[8184],[8184]], [[8184],[1060],[8184]], [[1070],[8184],[8184]], [[353328],[8184],[1072]],
  [[8184],[1084],[8184]], [[8184],[8184],[1088]], [[1102],[8184],[8184]], [[8184],[1104],[8184]],
  [[8184],[8184],[1112]], [[1120],[8184],[8184]], [[1128],[8184],[8184]], [[8184],[8184],[1140]],
  [[8184],[1144],[8184]], [[1152],[8184],[8184]], [[8184],[1161],[8184]], [[8184],[8184],[1168]],
  [[8184],[1177],[8184]], [[8184],[1184],[8184]], [[8184],[8184],[1192]], [[1200],[8184],[8184]],
  [[8184],[1208],[8184]], [[8184],[1217],[8184]], [[1224],[8184],[8184]], [[1232],[8184],[8184]],
  [[8184],[1240],[8184]], [[8184],[1248],[8184]], [[1256],[8184],[8184]], [[8184],[1264],[8184]],
  [[8184],[1272],[8184]], [[361728],[8184],[8184]], [[1288],[1300],[8184]], [[8184],[1304],[8184]],
  [[8184],[8184],[1312]], [[1320],[8184],[8184]], [[8184],[66864],[8184]], [[1341],[8184],[8184]],
  [[271680],[8184],[8184]], [[1352],[8184],[8184]], [[8184],[8184],[1360]], [[8184],[1368],[8184]],
  [[132448],[8184],[8184]], [[8184],[1384],[8184]], [[1397],[8184],[8184]], [[8184],[1400],[8184]],
  [[8184],[1408],[8184]], [[8184],[8184],[1416]], [[8184],[1429],[8184]], [[8184],[1432],[8184]],
  [[8184],[1440],[8184]], [[8928],[8184],[8184]], [[1448],[8184],[8184]], [[1459],[8184],[8184]],
  [[1467],[8184],[8184]], [[792],[8184],[8184]], [[1477],[8184],[8184]], [[8184],[131880],[8184]],
  [[8184],[8184],[353120]], [[8184],[1483,353742],[8184]], [[353744],[1496],[8184]], [[1507],[8184],[8184]],
  [[8184],[1514],[8184]], [[131224],[8184],[8184]], [[8184],[48],[8184]], [[1520],[8184],[8184]],
  [[8184],[8184],[1534]], [[8184],[131088],[8184]], [[8184],[8184],[0]], [[8184],[8184],[65600]],
  [[1540],[8184],[8184]], [[8184],[65744],[8184]], [[1544],[8184],[8184]], [[8184],[65736],[8184]],
  [[8184],[8184],[65664]], [[132032],[8184],[8184]], [[8184],[1552],[8184]], [[8184],[8184],[152]],
  [[8184],[67096],[8184]], [[1570],[8184],[8184]], [[1576],[8184],[8184]], [[1584],[8184],[8184]],
  [[1592],[8184],[8184]], [[8184],[1600],[8184]], [[8184],[1288],[8184]], [[1304],[8184],[8184]],
  [[353864],[8184],[8184]], [[8184],[1616],[8184]], [[1624],[8184],[8184]], [[8184],[8184],[1632]],
  [[1640],[8184],[8184]], [[1648],[8184],[8184]], [[8184],[1656],[8184]], [[1669],[8184],[8184]],
  [[1672],[8184],[8184]], [[1680],[8184],[8184]], [[1688],[8184],[8184]], [[1696],[8184],[8184]],
  [[8184],[173736],[8184]], [[8184],[8184],[353968]], [[8184],[1720],[8184]], [[8184],[1728],[8184]],
  [[8184],[8184],[1736]], [[1744],[8184],[8184]], [[8184],[1752],[8184]], [[132832],[8184],[728]],
  [[1768],[8184],[8184]], [[108272],[8184],[8184]], [[8184],[1784],[8184]], [[8184],[1792],[8184]],
  [[8184],[1800],[8184]], [[8184],[848],[1808]], [[8184],[1816],[8184]], [[24],[8184],[8184]],
  [[8184],[8184],[8]], [[1825],[8184],[8184]], [[8184],[8184],[65592]], [[8184],[8184],[16]],
  [[1833],[8184],[8184]], [[1840],[8184],[8184]], [[1850],[8184],[8184]], [[8184],[8184],[96]],
  [[8184],[8184],[160]], [[8184],[8184],[184]], [[1861],[8184],[8184]], [[8184],[8184],[240]],
  [[1864],[8184],[8184]], [[1872],[8184],[8184]], [[1881],[8184],[8184]], [[1888],[8184],[8184]],
  [[141160],[8184],[8184]], [[42864],[8184],[8184]], [[8184],[1916],[8184]], [[1920],[8184],[8184]],
  [[1928],[8184],[8184]], [[8184],[133008],[8184]], [[8184],[139376],[8184]], [[8184],[1944],[8184]],
  [[264],[8184],[8184]], [[1953],[8184],[8184]], [[8184],[8184],[1963]], [[8184],[133040],[8184]],
  [[1976],[8184],[8184]], [[8184],[8184],[1984]], [[8184],[8184],[1992]], [[337872],[8184],[8184]],
  [[8184],[8184],[2008]], [[8184],[65672],[8184]], [[362465],[8184],[8184]], [[8184],[65792],[8184]],
  [[8184],[8184],[2024]], [[8184],[8184],[2032]], [[8184],[278800],[8184]]]

def ldie : List (List ℕ) := [
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [32769,0,0], [0,0,2], [0,0,3], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,8196,0], [0,0,0], [0,8197,0], [0,8198,0], [0,0,0], [37895,0,0], [37896,0,0], [0,0,9],
  [0,0,0], [32778,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,11], [32783,0,0],
  [0,0,0], [0,0,0], [42000,0,0], [0,0,0], [0,0,20], [0,0,0], [0,0,0], [0,0,0],
  [37909,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,22], [0,0,0], [0,8216,0], [0,0,0], [33817,0,0], [32795,0,0], [0,0,0], [0,8221,0],
  [32798,0,0], [0,0,0], [0,0,0], [0,0,0], [0,8224,0], [0,0,34], [0,0,0], [0,8228,0],
  [0,0,0], [33829,0,0], [32806,0,0], [0,0,0], [0,0,0], [32807,0,0], [0,0,0], [0,8232,0],
  [0,0,41], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,42], [0,0,0], [0,0,0], [0,8235,0], [0,0,0], [0,8236,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,8240,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [32819,0,0], [0,0,0],
  [0,0,0], [46134,0,0], [0,8249,0], [0,0,0], [0,0,0], [32828,0,0], [42047,0,0], [37957,0,0],
  [0,8267,0], [0,0,72], [0,8269,0], [0,0,0], [0,0,78], [32847,0,0], [0,0,0], [0,0,0],
  [0,0,0], [32848,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [42065,0,0], [0,8274,0], [0,0,0], [0,0,0],
  [42067,0,0], [0,0,0], [0,0,0], [0,8278,0], [0,0,0], [0,0,0], [0,0,0], [42071,0,0],
  [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,0], [0,0,89], [0,0,0]]

def lrnk : List ℕ := [
  0x398dc3c098000004f8d734089238004a91e32c7d208a24d125098290bc3b1298c08c1805034100005e020030050000000182020000000000000,
  0x380d63a892000004e0d1328832200049118314771f09c4b91f080230a43511186074120382e0e8005c81a01803138000017c000000000000000,
  0x38cd93b495000004ecd43348622c0049d1b3207a1fc9f4c52208c260b03811d8908015044310f4005d41d00006144000017f00c000000000000,
  0x374d339c8f000004d4ce31c802140048515308741e4994ad1c0742009832105830680f02c2b0dc005bc1700c0012c00001790000071c0000000,
  0x41cfd444b90000057cf83c4aa2bc0052d3f3b09e28cc35554611c4a0605c1adad1103903805000006644106c0b00000001a3089e10000000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0c83e1358f0981b05c3710c005ec0003c0c15c00001850000001c0000000,
  0x404f742cb300000564f23aca42a4005153939898274bd53d401044404856195a70f8330200016c0064c3b05405000000019d071db0000000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0c83e1358f0981b05c3710c005ec230000015c0000185024050000000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f0d441141920a41e06800118005f826048000180000188038030000000000,
  0x3c8e83f0a400000528e337095268004d92a35c89238ae501310c8350ec47159980bc2400005130006102c06000030000018e050090000000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320e04414d950b02107403124006042905400000000018b044000180000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f0d441141920a41e06800118005f8260480001800001880380000c0000000,
  0x3c8e83f0a400000528e337095268004d92a35c89238ae501310c8350ec47159980bc2400040130006102c01400180000018e048000200000000,
  0x4e930510ec000006492b490dd388005f8290b0d1358f6620260782f20c8f2780c0001a0d48825000020000e8412a00000003000461400000000,
  0x50d39534f50000066d344b4e63ac0061c320d4da37cff6442f09c382309829c1002400018912740073c0000c4a2c400001df0004f1640000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320e04414d950b0210740012400604290000000c000018b03c0b0180000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f0d441141920a41e0683a118005f8000000f16800001880300001c0000000,
  0x350ca37886000004b0c52f8771f0004610c2e46b1c0904891305017074290e17a04406000220b8005980e000031080000170720006f80000000,
  0x3c8e83f0a400000528e337095268004d92a35c89238ae501310c8350ec47159980bc0008040130006100500015180000018e048000340000000,
  0x35ccd38489000004bcc83047a1fc0046d0f2f06e1cc934951605c1a0802c0ed7d05009014250c4005a411000001140000173001b77040000000,
  0x38cd93b495000004ecd43348622c0049d1b3207a1fc9f4c52208c260b03811d8908015000310f4005d41d00007144000017f001bd7340000000,
  0x374d339c8f000004d4ce31c802140048515308741e4994ad1c0742009832105830680002c2b0dc005bc170000512c0000179001bd71c0000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0c83e1358f0981b00c3710c005ec000000015c0000185021c374c0000000,
  0x3ecf1414ad0000054cec3949e28c004fd333809225cb75253a0ec3e0185017da10e000030031540063435000001a40000197059d57940000000,
  0x2608e2884a000003c0892083b10000370d01f42f0d054398d732c290000a7413e4782606000700004a92508c000140000134631786080000000,
  0x338c43608000000498bf2e0711d800449062cc651a88a4710d0381105c230c97402c000001c0a00058008014000f0000016a709ae6e00000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320004414d950b0210003d124006042900c00174000018b029c97640000000,
  0x3ecf1414ad0000054cec3949e28c004fd333809225cb75253a0ec001105017da10e02d000491540063435038001a4000019706c070440000000,
  0x2e4af30c6b00000444aa28c5c184003f4f12781203c7541cf83b04a0600a7c55f4fc03000007840052d460004108800001556b59968c0000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f00041141920a41e0003a118005f82600010168000018801dc67580000000,
  0x3f8f4420b000000558ef3a0a1298005093638c95268ba5313d0f80011c53189a40ec300004c1600064038000051b0000019a0780a0500000000,
  0x410fa438b600000570f53b8a72b0005213c3a49b280c0549430004703c591a1aa104000540c178006583e000071c800001a007dde7b80000000,
  0x53142558fe000006913d4d8ef3d0006403b0f8e33a108668380c000254a12c01e0440011c9a2980002803000532e800000141b0581880000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320004414d950b0000003d124006042901413174000018b029c97640000000,
  0x2f0b23186e00000450ad2985f19000400f42845316078428fb0000001411081625084a0000a058005394911c440a800001586c19c6980000000,
  0x5755359dae000006d54e51d00690006854a000f43e5b86ad5129800299516adb83e4f40014a684006910051d4e6d400001ae59d535740000000,
  0x394db3bc97000004f4d633c88234004a51d3287c204a14cd24094280b83a1258b0881704c330fc005dc1f02c04000000018101c000000000000,
  0x37cd53a491000004dcd03248221c0048d17310761ec9b4b51e07c220a03410d85070110342d0e4005c41901402134000017b000000000000000,
  0x388d83b094000004e8d333085228004991a31c791f89e4c121088250ac371198807c14040300f0005d01c00005140000017e008000000000000,
  0x370d23988e000004d0cd3187f2100048114304731e0984a91b0701f09431101820640e0282a0d8005b816008001280000178000007180000000,
  0x418fc440b800000578f73c0a92b8005293e3ac9d288c2551451184905c5b1a9ac10c380340400000660400680a00000001a2085e00000000000,
  0x3a0de3c89a00000500d93488b240004b1203347f210a44d9270a02b0c43d1318e0941a05836108005e8000380b1580000184000000180000000,
  0x400f6428b200000560f13a8a32a0005113839497270bc5393f1004304455191a60f43201c00168006483a05004000000019c06dda0000000000,
  0x3a0de3c89a00000500d93488b240004b1203347f210a44d9270a02b0c43d1318e0941a05836108005e822000001580000184020040000000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0d04013d910a01d06400114005f425044000140000187034020000000000,
  0x3c4e73eca300000524e236c94264004d52935888234ad4fd300c4340e846155970b8230000412c0060c2b05c0002c000018d04c080000000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b8310dc43149940ac2007002120006002805000000000018a040000140000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0d04013d910a01d06400114005f425044000140000187034000080000000,
  0x3c4e73eca300000524e236c94264004d52935888234ad4fd300c4340e846155970b8230003f12c0060c2b0100017c000018d0440001c0000000,
  0x4e52f50ceb000006452a48cdc384005f4280acd0354f561c250742e2088e2740b000190d08724c0001c000e44029c00000020004513c0000000,
  0x50938530f400000669334b0e53a800618310d0d9378fe6402e0983722c972980f02000014902700073800008492c000001de0004e1600000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b8310dc43149940ac2007000120006002800000008000018a0380a0140000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0d04013d910a01d06439114005f4000000e164000018702c000180000000,
  0x34cc937485000004acc42f4761ec0045d0b2e06a1bc8f4851204c16070280dd7904005000210b4005940d00002104000016f71c006f40000000,
  0x3c4e73eca300000524e236c94264004d52935888234ad4fd300c4340e846155970b80007c3f12c0060c040001417c000018d044000300000000,
  0x358cc38088000004b8c7300791f8004690e2ec6d1c892491150581907c2b0e97c04c08010240c0005a010000001100000172001b67000000000,
  0x388d83b094000004e8d333085228004991a31c791f89e4c121088250ac371198807c14000300f0005d01c00006140000017e001bc7300000000,
  0x370d23988e000004d0cd3187f2100048114304731e0984a91b0701f0943110182064000282a0d8005b816000041280000178001bc7180000000,
  0x268902904c000003c88b2103d10800378d21fc310d8563a0d93342b00800749404802806800708004b1270940001c00001366397a6100000000,
  0x3e8f0410ac00000548eb3909d288004f93237c91258b6521390e83d0144f179a00dc0002c021500063034000001a00000196055d47900000000,
  0x25c8d28449000003bc882043a0fc0036ccf1f02e0cc53394d6328280000973d3d4742505c006fc004a52408800010000013362d776040000000,
  0x334c335c7f00000494be2dc701d400445052c8641a48946d0c03410058220c573028000001b09c0057c07010000ec0000169705ad6dc0000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b83100043149940ac200003c120006002800800170000018a025c87600000000,
  0x3e8f0410ac00000548eb3909d288004f93237c91258b6521390e80010c4f179a00dc2c000481500063034034001a00000196068060400000000,
  0x418fc440b800000578f73c0a92b8005293e3ac9d288c255145008490445b1a9ac0000005c0e1800066040000091d000001a2085e07c00000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0004013d910a01d00039114005f4250000f1640000187019c57540000000,
  0x3f4f341caf00000554ee39ca0294005053538894264b952d3c0f40011852185a30e82f0004b15c0063c37000041ac00001990740904c0000000,
  0x40cf9434b50000056cf43b4a62ac0051d3b3a09a27cbf54542000460385819da9100000500b174006543d000061c4000019f079dd7b40000000,
  0x52d41554fd0000068d3c4d4ee3cc0063c3a0f4e239d07664370bc00250a02bc1d04000118992940002402000522e400000131ac571840000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b83100043149940ac000003c120006002801012170000018a025c87600000000,
  0x2ecb13146d0000044cac2945e18c003fcf32805215c77424fa000000101007d6150449000090540053548118430a400001576bd9b6940000000,
  0x57152599ad000006d14d518ff68c0068149000f33e1b76a95029400295506a9b73e0f3001496800068cff5194d6d000001ad599525700000000,
  0x390da3b896000004f0d533887230004a11c3247b200a04c923090270b4391218a08416048320f8005d81e028030000000180018000000000000,
  0x378d43a090000004d8cf32081218004891630c751e89a4b11d0782109c331098406c100302c0e0005c01801001130000017a000000000000000,
  0x384d73ac93000004e4d232c842240049519318781f49d4bd20084240a836115870781303c2f0ec005cc1b0000413c000017d004000000000000,
  0x36cd13948d000004cccc3147e20c0047d13300721dc974a51a06c1e090300fd810600d024290d4005b415004001240000177000007140000000,
  0x414fb43cb700000574f63bca82b4005253d3a89c284c154d44114480585a1a5ab10837030030000065c3f0640900000001a1081df0000000000,
  0x39cdd3c499000004fcd83448a23c004ad1f3307e20ca34d52609c2a0c03c12d8d0901905435104005e4000340a1540000183000000140000000,
  0x3fcf5424b10000055cf03a4a229c0050d373909626cbb5353e0fc420405418da50f03101800164006443904c03000000019b069d90000000000,
  0x39cdd3c499000004fcd83448a23c004ad1f3307e20ca34d52609c2a0c03c12d8d0901905435104005e42100000154000018301c030000000000,
  0x3a8e03d09c00000508db3508d248004b92233c81218a64e1290a82d0cc3f1399009c1c06000110005f024040000100000186030010000000000,
  0x3c0e63e8a200000520e136893260004d12835487230ac4f92f0c0330e445151960b42200003128006082a05800028000018c048070000000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b4300d842145930a81f06c0111c005fc2704c00000000018903c000100000000,
  0x3a8e03d09c00000508db3508d248004b92233c81218a64e1290a82d0cc3f1399009c1c06000110005f024040000100000186030000040000000,
  0x3c0e63e8a200000520e136893260004d12835487230ac4f92f0c0330e445151960b4220003e128006082a00c00178000018c040000180000000,
  0x4e12e508ea0000064129488db380005f0270a8cf350f4618240702d2048d2700a000180cc8624800018000e03f2980000001000441380000000,
  0x5053752cf300000665324ace43a400614300ccd8374fd63c2d09436228962940e01c000108f26c0073400004482bc00001dd0004d15c0000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b4300d842145930a81f06c0011c005fc27000000040000189034090100000000,
  0x3a8e03d09c00000508db3508d248004b92233c81218a64e1290a82d0cc3f1399009c1c06038110005f0000000d1600000186028000140000000,
  0x348c837084000004a8c32f0751e8004590a2dc691b88e481110481506c270d97803c04000200b0005900c00001100000016e718006f00000000,
  0x3c0e63e8a200000520e136893260004d12835487230ac4f92f0c0330e445151960b4000783e128006080300013178000018c0400002c0000000,
  0x354cb37c87000004b4c62fc781f4004650d2e86c1c49148d14054180782a0e57b0480700c230bc0059c0f0000010c0000171001b56fc0000000,
  0x384d73ac93000004e4d232c842240049519318781f49d4bd20084240a83611587078130002f0ec005cc1b0000513c000017d001bb72c0000000,
  0x36cd13948d000004cccc3147e20c0047d13300721dc974a51a06c1e090300fd8106000024290d4005b415000031240000177001bb7140000000,
  0x2648f28c4b000003c48a20c3c10400374d11f8300d45539cd83302a004007453f47c2706400704004ad260900001800001356357960c0000000,
  0x3e4ef40cab00000544ea38c9c284004f53137890254b551d380e43c0104e1759f0d8000280114c0062c330000019c0000195051d378c0000000,
  0x2588c28048000003b887200390f800368ce1ec2d0c852390d532427000087393c47024058006f8004a1230840000c0000132629766000000000,
  0x330c23587e00000490bd2d86f1d000441042c4631a0884690b0300f054210c172024000001a098005780600c000e80000168701ac6d80000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b43000042145930a81f0003b11c005fc270040016c0000189021c775c0000000,
  0x3e4ef40cab00000544ea38c9c284004f53137890254b551d380e4001084e1759f0d82b0004714c0062c330300019c00001950640503c0000000,
  0x414fb43cb700000574f63bca82b4005253d3a89c284c154d44004480405a1a5ab000000580d17c0065c3f000081cc00001a1081df7bc0000000,
  0x3a8e03d09c00000508db3508d248004b92233c81218a64e1290a82d0003f1399009c1c00038110005f0240000e1600000186015c47500000000,
  0x3f0f2418ae00000550ed3989f290005013438493260b85293b0f00011451181a20e42e0004a1580063836000031a80000198070080480000000,
  0x408f8430b400000568f33b0a52a8005193a39c99278be541410004503457199a80fc0004c0a170006503c000051c0000019e075dc7b00000000,
  0x52940550fc000006893b4d0ed3c800638390f0e139906660360b80024c9f2b81c03c00114982900002001000512e000000121a8561800000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b43000042145930a8000003b11c005fc2700c1116c0000189021c775c0000000,
  0x2e8b03106c00000448ab2905d188003f8f227c5115876420f90000000c0f0796050048000080500053147114420a000001566b99a6900000000,
  0x56d51595ac000006cd4c514fe6880067d48000f23ddb66a54f290002914f6a5b63dcf20014867c00688fe5154c6cc00001ac5955156c0000000,
  0x414fb43cb700000574f63bca82b4005253d0009c284c154d44114001385a1a5ab108370005317c0065c3f0140c1cc00001a10941106c0000000,
  0x38cd93b495000004ecd43348622c0049d1b3207a1fc9f4c52208c260b03811d8908015044310f4005d41d02402000000017f014000000000000,
  0x368d03908c000004c8cb3107d20800479122fc711d8964a1190681d08c2f0f98005c0c020280d0005b014000001200000176000007100000000,
  0x410fa438b600000570f53b8a72b0005213c3a49b280c05494311047054591a1aa1043602c02000006583e0600800000001a007dde0000000000,
  0x398dc3c098000004f8d734089238004a91e32c7d208a24d125098290bc3b1298c08c1805034100005e000030091500000182000000100000000,
  0x3f8f4420b000000558ef3a0a1298005093638c95268ba5313d0f84103c53189a40ec3001400160006403804802000000019a065d80000000000,
  0x398dc3c098000004f8d734089238004a91e32c7d208a24d125098290bc3b1298c08c1805034100005e020000001500000182018020000000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0c83e1358f0981b05c0010c005ec2303c0000c000018502c000000000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320e04414d950b02100002124006042905400024000018b044060000000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320e04414d950b0210003d124006042900800174000018b03c000140000000,
  0x3c8e83f0a400000528e337095268004d92a35c89238ae501310c83500c47159980bc2400000130006102c01800000000018e035cc7700000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0c83e1358f0981b05c3710c005ec000000c15c0000185024000100000000,
  0x344c736c83000004a4c22ec741e400455092d8681b48d47d1004414068260d577038030001f0ac0058c0b000000fc000016d715b16ec0000000,
  0x3bce53e4a10000051ce03649225c004cd273508622cab4f52e0bc320e04414d950b0000743d124006040200012174000018b03c000280000000,
  0x350ca37886000004b0c52f8771f0004610c2e46b1c0904891305017074290e17a04406008220b8005980e000001080000170001b46f80000000,
  0x380d63a892000004e0d1328832200049118314771f09c4b91f080230a43511186074120002e0e8005c81a00004138000017c001ba7280000000,
  0x368d03908c000004c8cb3107d20800479122fc711d8964a1190681d08c2f0f98005c00020280d0005b014000021200000176001ba7100000000,
  0x3e0ee408aa00000540e93889b280004f1303748f250b4519370e03b00c4d1719e0d40002400148006283200000198000019404dd27880000000,
  0x2548b27c47000003b4861fc380f400364cd1e82c0c45138cd432026000077353b46c23054006f40049d22080000080000131625755fc0000000,
  0x32cc13547d0000048cbc2d46e1cc0043d032c06219c874650a02c0e050200bd7102000000190940057405008000e400001676fdab6d40000000,
  0x3e0ee408aa00000540e93889b280004f1303748f250b4519370e0001044d1719e0d42a00046148006283202c001980000194060040380000000,
  0x3a4df3cc9b00000504da34c8c244004b52133880214a54dd280a42c0003e1358f0981b0003710c005ec230000d15c0000185011c374c0000000,
  0x3ecf1414ad0000054cec3949e28c004fd333809225cb75253a0ec001105017da10e02d000491540063435000021a4000019706c070440000000,
  0x404f742cb300000564f23aca42a4005153939898274bd53d400004403056195a70f8000480916c0064c3b000041bc000019d071db7ac0000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f00041141920a4000003a118005f82600810168000018801dc67580000000,
  0x2e4af30c6b00000444aa28c5c184003f4f1278501547541cf8000000080e0755f4fc470000704c0052d461104109c00001556b59968c0000000,
  0x56950591ab000006c94b510fd6840067947000f13d9b56a14e28c0028d4e6a1b53d8f10014767800684fd5114b6c800001ab591505680000000,
  0x410fa438b600000570f53b8a72b0005213c0009b280c05494311000134591a1aa1043600052178006583e0100b1c800001a0090100680000000,
  0x388d83b094000004e8d333085228004991a31c791f89e4c121088250ac371198807c14040300f0005d01c02001000000017e010000000000000,
  0x364cf38c8b000004c4ca30c7c20400475112f8701d49549d180641c0882e0f57f0580b01c270cc005ac130000011c00001750000070c0000000,
  0x40cf9434b50000056cf43b4a62ac0051d3b3a09a27cbf5454210c460505819da91003502801000006543d05c07000000019f079dd0000000000,
  0x394db3bc97000004f4d633c88234004a51d3287c204a14cd24094280b83a1258b0881704c330fc005dc0002c0814c00001810000000c0000000,
  0x3f4f341caf00000554ee39ca0294005053538894264b952d3c0f44003852185a30e82f0100015c0063c37044010000000199061d70000000000,
  0x394db3bc97000004f4d633c88234004a51d3287c204a14cd24094280b83a1258b0881704c330fc005dc1f0000014c0000181014010000000000,
  0x3a0de3c89a00000500d93488b240004b1203347f210a44d9270a02b0c43d1318e0941a05800108005e822038000080000184028000000000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b8310dc43149940ac2000001120006002805000020000018a040050000000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b8310dc43149940ac200003c120006002800400170000018a038000100000000,
  0x3c4e73eca300000524e236c94264004d52935888234ad4fd300c43400846155970b8230000012c0060c2b01400000000018d031cb76c0000000,
  0x3a0de3c89a00000500d93488b240004b1203347f210a44d9270a02b0c43d1318e0941a05836108005e8000000b15800001840200000c0000000,
  0x340c636882000004a0c12e8731e000451082d4671b08c4790f04013064250d176034020001e0a8005880a000000f8000016c711b06e80000000,
  0x3b8e43e0a000000518df36091258004c92634c85228aa4f12d0b8310dc43149940ac000703c120006000100011170000018a038000240000000,
  0x34cc937485000004acc42f4761ec0045d0b2e06a1bc8f4851204c16070280dd7904005004210b4005940d00000104000016f001b36f40000000,
  0x37cd53a491000004dcd03248221c0048d17310761ec9b4b51e07c220a03410d85070110002d0e4005c41900003134000017b001b97240000000,
  0x364cf38c8b000004c4ca30c7c20400475112f8701d49549d180641c0882e0f57f0580001c270cc005ac130000111c0000175001b970c0000000,
  0x3dced404a90000053ce83849a27c004ed2f3708e24cb3515360dc3a0084c16d9d0d000020001440062431000001940000193049d17840000000,
  0x2508a27846000003b0851f8370f000360cc1e42b0c050388d331c25000067313a46822050006f0004992107c000040000130621745f80000000,
  0x328c03507c00000488bb2d06d1c800439022bc6119886461090280d04c1f0b97001c00000180900057004004000e000001666f9aa6d00000000,
  0x3dced404a90000053ce83849a27c004ed2f3708e24cb3515360dc001004c16d9d0d02900045144006243102800194000019305c030340000000,
  0x3a0de3c89a00000500d93488b240004b1203347f210a44d9270a02b0003d1318e0941a00036108005e8220000c158000018400dc27480000000,
  0x3e8f0410ac00000548eb3909d288004f93237c91258b6521390e80010c4f179a00dc2c000481500063034000011a00000196068060400000000,
  0x400f6428b200000560f13a8a32a0005113839497270bc5393f0004302c55191a60f40004408168006483a000031b8000019c06dda7a80000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0004013d910a00000039114005f4250040f1640000187019c57540000000,
  0x7012099a2000001d00d0184066000180540040010dac1a85b13c0011945550c22889d0013e528002b8a93c0f757800000b8440fc4180000000,
  0x55d4d585a8000006bd48504fa6780066d44000ee3cdb26954b280002814b695b23ccee0014466c00678fa505486bc00001a85854d55c0000000,
  0x5654f58daa000006c54a50cfc6800067546000f03d5b469d4d288002894d69db43d4f00014667400680fc50d4a6c400001aa58d4f5640000000,
  0x40cf9434b50000056cf43b4a62ac0051d3b0009a27cbf5454210c001305819da91003500051174006543d00c0a1c4000019f08c0f0640000000,
  0x384d73ac93000004e4d232c842240049519318781f49d4bd20084240a836115870781303c2f0ec005cc1b01c00000000017d00c000000000000,
  0x360ce3888a000004c0c93087b20000471102f46f1d094499170601b0842d0f17e0540a018260c8005a812000001180000174000007080000000,
  0x408f8430b400000568f33b0a52a8005193a39c99278be541411084504c57199a80fc3402400000006503c05806000000019e075dc0000000000,
  0x390da3b896000004f0d533887230004a11c3247b200a04c923090270b4391218a08416048320f8005d800028071480000180000000080000000,
  0x52940550fc000006893b4d0ed3c800638390f0e139906660360b83f24c9f2b81704003034982900075800000512e00000000000561800000000,
  0x390da3b896000004f0d533887230004a11c3247b200a04c923090270b4391218a08416048320f8005d81e000001480000180010000000000000,
  0x39cdd3c499000004fcd83448a23c004ad1f3307e20ca34d52609c2a0c03c12d8d0901905400104005e421034000040000183024000000000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b4300d842145930a81f0000011c005fc2704c0001c000018903c040000000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b4300d842145930a81f0003b11c005fc270000016c00001890340000c0000000,
  0x3c0e63e8a200000520e136893260004d12835487230ac4f92f0c03300445151960b42200000128006082a01000000000018c02dca7680000000,
  0x39cdd3c499000004fcd83448a23c004ad1f3307e20ca34d52609c2a0c03c12d8d0901905435104005e4000000a154000018301c000080000000,
  0x33cc5364810000049cc02e4721dc0044d072d0661ac8b4750e03c12060240cd75030010001d0a40058409000000f4000016b70daf6e40000000,
  0x3b4e33dc9f00000514de35c90254004c52534884224a94ed2c0b4300d842145930a80006c3b11c005fc000001016c0000189034000200000000,
  0x348c837084000004a8c32f0751e8004590a2dc691b88e481110481506c270d97803c04000200b0005900c00000100000016e001b26f00000000,
  0x378d43a090000004d8cf32081218004891630c751e89a4b11d0782109c331098406c100002c0e0005c01800002130000017a001b87200000000,
  0x360ce3888a000004c0c93087b20000471102f46f1d094499170601b0842d0f17e05400018260c8005a812000001180000174001b87080000000,
  0x3d8ec400a800000538e738099278004e92e36c8d248b2511350d8390044b1699c0cc0001c001400062030000001900000192045d07800000000,
  0x324bf34c7b00000484ba2cc6c1c400435012b8601948545d080240c0481e0b56f018000001708c0056c03000000dc00001656f5a96cc0000000,
  0x3d8ec400a800000538e738099278004e92e36c8d248b2511350d8000fc4b1699c0cc28000441400062030024001900000192058020300000000,
  0x39cdd3c499000004fcd83448a23c004ad1f3307e20ca34d52609c2a0003c12d8d0901900035104005e4210000b1540000183009c17440000000,
  0x3fcf5424b10000055cf03a4a229c0050d373909626cbb5353e000420285418da50f000040071640064439000021b4000019b069d97a40000000,
  0x5594c58108000006b947500f93f80066943000ed3c9126914a12c0027cab2e9b112002000a42c0006744502c5d31000001a71d8621b00000000,
  0x5614e589a9000006c149508fb67c0067145000ef3d1b36994c284002854c699b33d0ef001456700067cfb509496c000001a95894e5600000000,
  0x410fa438b600000570f53b8a72b0005213c0009b280c05494311000134591a1aa1043600052178006583e0100b1c800001a0090100680000000,
  0x408f8430b400000568f33b0a52a8005193a00099278be541411080012c57199a80fc3400050170006503c008091c0000019e0880e0600000000,
  0x380d63a892000004e0d1328832200049118314771f09c4b91f080230a43511186074120382e0e8005c81a01800000000017c008000000000000,
  0x38cd93b495000004ecd43348622c0049d1b3207a1fc9f4c52208c260b03811d8908015044310f4005d40002406144000017f000000040000000,
  0x5253f54cfb000006853a4ccec3c400634380ece03950565c350b43e2489e2b41603c020309728c0075400000502dc00000000005517c0000000,
  0x3b0e23d89e00000510dd3588f250004c12434483220a84e92b0b02f0d441141920a41e0003a118005f826000001680000188030000080000000,
  0x398dc3c098000004f8d734089238004a91e32c7d208a24d125098290bc3b1298c08c1805034100005e000000091500000182018000040000000,
  0x374d339c8f000004d4ce31c802140048515308741e4994ad1c0742009832105830680f0002b0dc005bc170000112c0000179001b771c0000000,
  0x3d4eb3fca700000534e637c98274004e52d3688c244b150d340d4380004a1659b0c8000180013c0061c2f0000018c0000191041cf77c0000000,
  0x320be3487a00000480b92c86b1c000431002b45f19084459070200b0441d0b16e01400000160880056802000000d800001646f1a86c80000000,
  0x3d4eb3fca700000534e637c98274004e52d3688c244b150d340d4000f84a1659b0c8270004313c0061c2f0200018c00001910540102c0000000,
  0x398dc3c098000004f8d734089238004a91e32c7d208a24d125098290003b1298c08c1800034100005e0200000a1500000182005c07400000000,
  0x3f8f4420b000000558ef3a0a1298005093638c95268ba5313d0004102453189a40ec0003c061600064038000011b0000019a065d87a00000000,
  0x5554b57d07000006b5464fcf83f40066542000ec3c51168d4912800278aa2e5b011c01000a32bc00670440285c30c00001a61d4611ac0000000,
  0x5c0d0859d000001bc080043b64c0016c4f000330f9a719456128001054053cbd2749800139514002a4a43acf256400000b342cf74040000000,
  0x37cd53a491000004dcd03248221c0048d17310761ec9b4b51e07c220a03410d85070110342d0e4005c41901400000000017b004000000000000,
  0x388d83b094000004e8d333085228004991a31c791f89e4c121088250ac371198807c14040300f0005d00002005140000017e000000000000000,
  0x5213e548fa00000681394c8eb3c000630370e8df39104658340b03d2449d2b0150380102c9628800750000004f2d80000000000541780000000,
  0x3ace13d49d0000050cdc3548e24c004bd233408221ca74e52a0ac2e0d04013d910a01d00039114005f42500000164000018702c000040000000,
  0x394db3bc97000004f4d633c88234004a51d3287c204a14cd24094280b83a1258b0881704c330fc005dc000000814c0000181014000000000000,
  0x370d23988e000004d0cd3187f2100048114304731e0984a91b0701f09431101820640e0002a0d8005b816000001280000178001b67180000000,
  0x3d0ea3f8a600000530e537897270004e12c3648b240b0509330d037000491619a0c40001400138006182e00000188000019003dce7780000000,
  0x31cbd344790000047cb82c46a1bc0042cff2b05e18c834550601c0a0401c0ad6d01000000150840056401000000d400001636eda76c40000000,
  0x3d0ea3f8a600000530e537897270004e12c3648b240b0509330d0000f4491619a0c42600042138006182e01c001880000190050000280000000,
  0x394db3bc97000004f4d633c88234004a51d3287c204a14cd24094280003a1258b08817000330fc005dc1f0000914c0000181001bf73c0000000,
  0x3f4f341caf00000554ee39ca0294005053538894264b952d3c0004002052185a30e8000380515c0063c37000001ac0000199061d779c0000000,
  0x418fc440b800000578f73c0a92b8005293e3ac9d288c255145000000005b1a9ac50449000091800066148118431d000001a26bd9b6940000000,
  0x400f6428b200000560f13a8a32a0005113800097270bc5393f1000012455191a60f4320004e168006483a000071b8000019c0800c0580000000,
  0x378d43a090000004d8cf32081218004891630c751e89a4b11d0782109c331098406c100302c0e0005c01801000000000017a000000000000000,
  0x384d73ac93000004e4d232c842240049519318781f49d4bd20084240a836115870781303c2f0ec005cc0001c0413c000017d000000000000000,
  0x51d3d544f90000067d384c4ea3bc0062c360e4de38d03654330ac3c2409c2ac1403400028952840074c000004e2d40000000000531740000000,
  0x3a8e03d09c00000508db3508d248004b92233c81218a64e1290a82d0cc3f1399009c1c00038110005f024000001600000186028000000000000,
  0x390da3b896000004f0d533887230004a11c3247b200a04c923090270b4391218a08416048320f8005d800000071480000180010000000000000,
  0x36cd13948d000004cccc3147e20c0047d13300721dc974a51a06c1e090300fd810600d000290d4005b415000001240000177000057140000000,
  0x3cce93f4a50000052ce43749626c004dd2b3608a23caf505320cc360004815d990c00001000134006142d00000184000018f039cd7740000000,
  0x1e06e2082a00000340691881b080002f0b01740f05034318b72ac09000006c11e3f80600000698004290500c006e800001145b1585880000000,
  0x3cce93f4a50000052ce43749626c004dd2b3608a23caf505320cc000f04815d990c02500041134006142d01800184000018f04c000240000000,
  0x390da3b896000004f0d533887230004a11c3247b200a04c92309027000391218a08416000320f8005d81e000081480000180001be7380000000,
  0x3f0f2418ae00000550ed3989f290005013438493260b85293b0003f01c51181a20e400034041580063836000001a8000019805dd67980000000,
  0x414fb43cb700000574f63bca82b4005253d3a89c284c154d44000000005a1a5ab108370000317c0065c3f0600a1cc00001a10941106c0000000,
  0x3fcf5424b10000055cf03a4a229c0050d370009626cbb5353e0fc001205418da50f0310004d1640064439000061b4000019b07c0b0540000000,
  0x5193c540f800000679374c0e93b800628350e0dd38902650320a83b23c9b2a813030000249428000748000004d2d00000000000521700000000,
  0x368d03908c000004c8cb3107d20800479122fc711d8964a1190681d08c2f0f98005c0c000280d0005b014000001200000176000047100000000,
  0x3c8e83f0a400000528e337095268004d92a35c89238ae501310c83500047159980bc0000c00130006102c00000180000018e035cc7700000000,
  0x1dc6d204290000033c681841a07c002ecaf1700e04c33314b62a808000006bd1d3f405000006940042504008006e400001135ad575840000000,
  0x410fa438b600000570f53b8a72b0005213c3a49b280c05494300000000591a1aa1043600002178006583e05c091c800001a0090100680000000,
  0x5153b53cf700000675364bce83b400624340dcdc3850164c310a43a2389a2a41202c000209327c00744000004c2cc00000000005116c0000000,
  0x364cf38c8b000004c4ca30c7c20400475112f8701d49549d180641c0882e0f57f0580b000270cc005ac130000011c00001750000370c0000000,
  0x3c4e73eca300000524e236c94264004d52935888234ad4fd300c43400046155970b8000080012c0060c2b0000017c000018d031cb76c0000000,
  0x1d86c20028000003386718019078002e8ae16c0d04832310b52a407000006b91c3f004000006900042103004006e000001125a9565800000000,
  0x5454756d03000006a5424ecf43e40065440000e83b50d67c3d0d400268a62d423058000009f2ac0003c08004582fc00000191c45d19c0000000,
  0x3d8ec400a800000538e738099278004e92e36c8d248b2511350d83901c4b1699c0cc28000001400062030028000000000192045d00000000000,
  0x360ce3888a000004c0c93087b20000471102f46f1d094499170601b0842d0f17e0540a000260c8005a812000001180000174000027080000000,
  0x3c0e63e8a200000520e136893260004d12835487230ac4f92f0c03300045151960b40000400128006082a00000178000018c02dca7680000000,
  0x1d46b1fc27000003346617c18074002e4ad1680c0443130cb42a006000006b51b3ec030000068c0041d02000006dc00001115a55557c0000000,
  0x5414656902000006a1414e8f33e0006503f000e73b10c6783c0d000264a52d022054000009e2a80003807000572f800000181c05c1980000000,
  0x35ccd38489000004bcc83047a1fc0046d0f2f06e1cc934951605c1a0802c0ed7d05009000250c4005a411000001140000173000017040000000,
  0x1d06a1f826000003306517817070002e0ac1640b04030308b329c05000006b11a3e802000006880041901000006d800001105a1545780000000,
  0x53d45565010000069d404e4f23dc0064c3e000e63ad0b6743b0cc00260a42cc21050000009d2a40003406000562f400000171bc5b1940000000,
  0x358cc38088000004b8c7300791f8004690e2ec6d1c892491150581907c2b0e97c04c08000240c0005a010000001100000172000007000000000,
  0x1cc691f4250000032c641741606c002dcab1600a03c2f304b229804000006ad193e401000006840041500000006d4000010f59d535740000000,
  0x5394456100000006993f4e0f13d8006483d000e53a90a6703a0c80025ca32c82004c000009c2a00003005000552f000000161b85a1900000000,
  0x354cb37c87000004b4c62fc781f4004650d2e86c1c49148d14054180782a0e57b04807000230bc0059c0f0000010c0000171000006fc0000000,
  0x300b63287200000460b12a8631a000410f8294571707c438ff000030241509166000000000e0680054800000000b8000015c6d1a06a80000000,
  0x5354355cff000006953e4dcf03d4006443c000e43a50966c390c400258a22c41f048000009b29c0002c04000542ec00000151b45918c0000000,
  0x8c190b5a9000001ec140340067c0019c5b02000001b31c462158020000056cc92a4a400000544002d4b03dcfe59400000bf45d034340000000,
  0x88180b1a8000001e81303000678001985a01c00001b21c0611540100000568c82a0a300000540002d0af3d8fd59000000be459024300000000,
  0x84170ada7000001e41202c00674001945901800001b11bc601500000000564c729ca20000053c002ccae3d4fc58c00000bd4550142c0000000]

def dnum : List ℕ := [
  1072734240, 1072726040, 1072734240, 1072711704, 1072718880, 1072711712, 1072727065, 1072719897, 1072727065, 1072719905,
  1072711705, 1072728090, 1072728865, 1072728481, 1072728097, 1072728090, 1072728090, 1072728865, 1072728481, 1072728097,
  1072720922, 1072726552, 1072710680, 1073293336, 1073316904, 1072727064, 1072727705, 1072718872, 1073375256, 1073375257,
  1072727072, 1073383456, 1072727065, 1072719656, 1072727080, 1073383464, 1073309729, 1073448986, 1073376282, 1073302554,
  1072721370, 1072726040, 1072719897, 1072719897, 1072728090, 1072728865, 1072728481, 1072728097, 1072734240, 1073390624,
  1073391336, 1072727072, 1073456160, 1073433369, 1073309729, 1072727848, 1073310504, 1072719897, 1073376281, 1073376922,
  1072719905, 1073302561, 1073252890, 1072728090, 1072728865, 1072728481, 1072728097, 1073384481, 1073449690, 1072720922,
  1073377306, 1073180122, 1072721370, 1072721370, 1073377754, 1072718880, 1072719384, 1073316904, 1073375265, 1073448986,
  1073448986, 1072721370, 1072729114, 1072719905, 1072727513, 1073310169, 1073448986, 1072729114, 1073171482]

def dhol : List Node := [
  (-2, 0), (-3, 2), (-2, 1), (-3, 1), (-1, -1), (-3, 0), (-3, 0), (-1, -1), (-2, -1), (-2, 0), (0, -1), (-1, -1),
  (-1, -1), (-1, -1), (-1, -1), (-1, 2), (0, 1), (0, 1), (0, 1), (0, 1), (-2, 0), (-2, 0), (-1, -1), (-1, -1),
  (-2, 2), (-3, 1), (-3, 1), (-1, -1), (-1, -1), (-2, 1), (-2, 2), (-2, 2), (-1, 0), (-1, 0), (-2, 0), (-2, 0),
  (-3, 2), (-2, 1), (-2, 0), (-2, 1), (1, 0), (-2, -1), (0, -1), (-1, 1), (0, -1), (0, -1), (0, -1), (0, -1),
  (-3, 0), (-3, 0), (-3, 0), (-3, 0), (-3, 0), (0, -3), (-2, 0), (-2, 0), (-2, 0), (-3, 1), (-3, 1), (-3, 1),
  (-3, 2), (-3, 2), (-1, 3), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (-2, 0), (0, -2), (-2, 1), (-2, 1), (2, -1),
  (1, -1), (-1, 1), (-1, 1), (-3, 2), (-3, 2), (-1, 1), (-3, 0), (-2, 2), (-1, 2), (-2, 1), (-1, 1), (-3, 1),
  (-3, 1), (-3, 1), (0, 1), (0, 0), (0, 0)]

def dedg : List (List (List ℕ)) := [
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[88],[8184],[]], [[96],[8184],[]], [[110],[8184],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[128],[8184],[]], [[136],[8184],[]], [[150],[8184],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[176],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[200],[8184],[]], [[8184],[8184],[]],
  [[8184],[216],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[240],[]],
  [[8184],[8184],[]], [[131328],[8184],[]], [[8184],[8184],[]], [[8184],[272],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[352],[8184],[]], [[360],[8184],[]], [[374],[8184],[]],
  [[8184],[8184],[]], [[8184],[384],[]], [[392],[8184],[]], [[8184],[8184],[]],
  [[8184],[408],[]], [[8184],[139680],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[432],[440],[]], [[8184],[8184],[]], [[8184],[456],[]], [[464],[8184],[]],
  [[8184],[8184],[]], [[8184],[480],[]], [[8184],[172520],[]], [[8184],[8184],[]],
  [[504],[8184],[]], [[512],[8184],[]], [[526],[8184],[]], [[8184],[528],[]],
  [[8728],[8184],[]], [[8184],[8184],[]], [[8184],[552],[]], [[8184],[156208],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[156224],[584],[]], [[8184],[8184],[]],
  [[600],[8184],[]], [[8184],[8184],[]], [[8184],[131120],[]], [[8184],[8184],[]],
  [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[131736],[8184],[]], [[8184],[672],[]], [[8184],[8184],[]], [[8184],[8184],[]],
  [[8184],[148152],[]]]

def stab : List ℕ := [
  0x0,
  0x0,
  0x0,
  0x80000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000,
  0x800300000000000000000000000100020000000000000000000000000000000000000000000000004003a00100000000000000000000a0020000000000000000,
  0xb40600000000000000000000b40400050000000000000000000000000000000000000000000000001406140400000000000000000000a0050000000000000000,
  0x9400000000000000000000000000000000000000000000000000000000000000000000000000000054000000000000000000,
  0x0,
  0x0,
  0xa00404050000000000000000000000000000000000000000000000000000000400000000000000000006a40500000000000000000000000000000000a00600000000,
  0xa008a00b800f0000000000000000600a040d040e000800000000000000070009000b200a000000000000000c400fa40da0070000000000000000a40ea009a00c00000000,
  0xa011a014b41800000000000000006013001600170011000000000000001000120014201300000000000000151418a016a0100000000000000000a017a012a01500000000,
  0xa00eb409b40c0000000000000000b408b40b940f000e000000000000740a000d140914080000000000001407140c140b340a0000000000000000540fa00db40700000000,
  0xb40200000000000000000000000000000000940314020000000000000000140100000000000000000000000000000000000000000000000000005403b401000000000000,
  0x0,
  0x40104020000000000000000000000000000000000000000000000000000a40100000000000000004403a40200000000000000000000000000000000840300000000,
  0x6413041604170000000000000000041004120411241300000000000004150414a416a4100000000000000018a417a412a4150000000000000000a411a414a01800000000,
  0xa01aa01d80210000000000000000601c041f0420001a0000000000000019001b001d201c000000000000001e4021a41fa0190000000000000000a420a01ba01e00000000,
  0xa020b41bb41e0000000000000000b41ab41d94210020000000000000741c001f141b141a0000000000001419141e141d341c00000000000000005421a01fb41900000000,
  0xb417b412b4150000000000000000b411b414b01814170000000000007413141614121411000000000000141014151414341300000000000000001018b416b41000000000,
  0xb40500000000000000000000000000000000b00614050000000000000000b004000000000000000000000000000000000000000000000000000010061004000000000000,
  0x4400000000000000000000000000000000000000840000000000,
  0x640a080d080e0000000000000000040704090408240a000000000000040c040ba80da407000000000000440fa80ea409a40c0000000000000000a408a40b840f00000000,
  0x641c081f082000000000000000000419041b041a241c000000000000041e041da81fa4190000000000004421a820a41ba41e0000000000000000a41aa41d842100000000,
  0x8220823b022000000000000000004220423ac22a82200000000000000220023a823a42200000000000014221022a423a02200000000000000000c22a023b42200000000,
  0x5021b41fb0190000000000000000b420b01bb01e9021000000000000b01ab01d141f1420000000000000701c1019101b101a0000000000000000101e101d301c00000000,
  0x500fb40db0070000000000000000b40eb009b00c900f000000000000b008b00b140d140e000000000000700a1007100910080000000000000000100c100b300a00000000,
  0x5000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x406040400000000000000000000a80500000000a40600000000000000000000a404080500000000,
  0x810081208110000000000000000081508142813a8100000000000000418a816a812a815000000000000a817a811a814a418000000000000000068130816081700000000,
  0x819081b081a0000000000000000081e081d281ca8190000000000004821ac1fa81ba81e000000000000ac20a81aa81d88210000000000000000681c0c1f0c2000000000,
  0xc1e0c1d2c1c00000000000000004c21b01fac19ac1e000000000000b020ac1bac1d8c21000000000000ac1a6c1c101f102000000000000000000c190c1b0c1a00000000,
  0xc18b016b0100000000000000000b017b012b015ac18000000000000b011b014101610170000000000007013101010121011000000000000000010151014301300000000,
  0x5003b00100000000000000000000b00200000000900300000000000000000000100110020000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x4803a80100000000000000000000a802000000008803000000000000000000000801080200000000,
  0x807080908080000000000000000080c080b280aa807000000000000480fac0da809a80c000000000000ac0ea808a80b880f0000000000000000680a0c0d0c0e00000000,
  0xc150c142c1300000000000000000818ac16ac10ac15000000000000ac17ac12ac14a818000000000000ac116c130c160c1700000000000000000c100c120c1100000000,
  0xc0c0c0b2c0a00000000000000004c0fb00dac07ac0c000000000000b00eac09ac0b8c0f000000000000ac086c0a100d100e00000000000000000c070c090c0800000000,
  0xc060c0400000000000000000000b00500000000ac0600000000000000000000ac0410050000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x48000000000000000000000000000000000000008800000000000000000000000000000000000000,
  0x806080400000000000000000000ac0500000000a80600000000000000000000a8040c05000000000000000000000000000000000000,
  0x4c03ac0100000000000000000000ac02000000008c03000000000000000000000c010c02000000000000000000000000000000000000,
  0x4c000000000000000000000000000000000000008c000000000000000000000000000000000000000000000000000000000000000000,
  0x0,
  0x0,
  0x0]

def rtab : List (List ℕ) := [
  [0, 0, 0, 3, 4, 5, 6, 0, 0, 9, 10, 11, 12, 13, 0, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
   32, 33, 0, 35, 36, 37, 38, 39, 0, 0, 42, 43, 44, 45, 0, 0, 0],
  [0, 0, 0, 6, 13, 20, 27, 0, 0, 5, 12, 19, 26, 33, 0, 4, 11, 18, 25, 32, 39, 3, 10, 17, 24, 31, 38, 45, 9, 16, 23, 30,
   37, 44, 0, 15, 22, 29, 36, 43, 0, 0, 21, 28, 35, 42, 0, 0, 0],
  [0, 0, 0, 27, 33, 39, 45, 0, 0, 20, 26, 32, 38, 44, 0, 13, 19, 25, 31, 37, 43, 6, 12, 18, 24, 30, 36, 42, 5, 11, 17,
   23, 29, 35, 0, 4, 10, 16, 22, 28, 0, 0, 3, 9, 15, 21, 0, 0, 0],
  [0, 0, 0, 45, 44, 43, 42, 0, 0, 39, 38, 37, 36, 35, 0, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18,
   17, 16, 15, 0, 13, 12, 11, 10, 9, 0, 0, 6, 5, 4, 3, 0, 0, 0],
  [0, 0, 0, 42, 35, 28, 21, 0, 0, 43, 36, 29, 22, 15, 0, 44, 37, 30, 23, 16, 9, 45, 38, 31, 24, 17, 10, 3, 39, 32, 25,
   18, 11, 4, 0, 33, 26, 19, 12, 5, 0, 0, 27, 20, 13, 6, 0, 0, 0],
  [0, 0, 0, 21, 15, 9, 3, 0, 0, 28, 22, 16, 10, 4, 0, 35, 29, 23, 17, 11, 5, 42, 36, 30, 24, 18, 12, 6, 43, 37, 31, 25,
   19, 13, 0, 44, 38, 32, 26, 20, 0, 0, 45, 39, 33, 27, 0, 0, 0]]

/-- The states with three living particles, up to a rotation and the names. -/
def lv (k : ℕ) : Dl := stOf (lnum.getD k 0)
/-- The states with a dead particle; the black hole is `dh m`. -/
def de (m : ℕ) : Dl := stOf (dnum.getD m 0)
def dh (m : ℕ) : Node := dhol.getD m 0
/-- The next events of particle `j`. -/
def le (k : ℕ) (j : Fin 3) : List ℕ := (ledg.getD k []).getD j.val []
def dd (m : ℕ) (j : Fin 3) : List ℕ := (dedg.getD m []).getD j.val []
/-- What an entry of these lists says: the decision, the number of the next state (`1023`: the same state), and its
rotation and names. -/
def eo (e : ℕ) : ℕ := e % 8
def ek (e : ℕ) : ℕ := e / 8 % 1024
def eg (e : ℕ) : ZMod 6 := dr (e / 8192 % 8)
def es (e : ℕ) : Fin 3 → Fin 3 := nm (e / 65536)
/-- The number of the state `k` for the black hole `c`; `0` if the pair does not occur. -/
def rk (k c : ℕ) : ℕ := lrnk.getD k 0 / 1024 ^ c % 1024
/-- The number of a node after the rotation by `-g`. -/
def rt (g : ZMod 6) (c : ℕ) : ℕ := (rtab.getD g.val []).getD c 0

/-- The node toward which particle `j` is expanded. -/
def tgt (x : Dl) (j : Fin 3) : Option Node := (x.f j).bind (·.tail)

/-- The decision number `n` of a particle. -/
def dc (S : Option Silbot.Shape) (n : ℕ) : Silbot.Decision :=
  match S with
  | none => .stay
  | some S => if n = 0 then .stay else .toward (S.head + dirVec (dr (n - 1)))

/-- The states are equal. -/
def Eqv (x y : Dl) : Prop := ∀ i, x.f i = y.f i ∧ x.q i = y.q i
instance (x y : Dl) : Decidable (Eqv x y) := by unfold Eqv; infer_instance
theorem Eqv.eq {x y : Dl} (h : Eqv x y) : x = y := Dl.ext (funext fun i => (h i).1) (funext fun i => (h i).2)

/-- **What particle `j` decides**, if it is contracted at `u`: one of the decisions `l`, for all rotations. -/
def Look (t : Conf) (j : Fin 3) (u : Node) (l : List ℕ) : Prop :=
  if Hex 1 u then ∀ κ, dz OneColourPush.rule κ t j ∈ l.map (dc (t j)) else
    (∃ d e, ¬ area.Has (u + dirVec d + dirVec e)) ∧
      ((l = [0] ∧ ∀ s, fnd (fnum area.Has t u s) btab = none) ∨
        (l = [l.headD 0] ∧ l.headD 0 ≠ 0 ∧ area.Has (u + dirVec (dr (l.headD 0 - 1))) ∧
          (∃ s, (fnd (fnum area.Has t u s) btab).isSome = true) ∧
          ∀ s, ∀ d ∈ fnd (fnum area.Has t u s) btab, s + (d : ZMod 6) = dr (l.headD 0 - 1)))

instance (t : Conf) (j : Fin 3) (u : Node) (l : List ℕ) : Decidable (Look t j u l) := by unfold Look; infer_instance

theorem look_sound {t : Conf} {j : Fin 3} {u : Node} {l : List ℕ} (h : Look t j u l) (hj : t j = some ⟨u, none⟩)
    (K : Fin 3 → ZMod 6) : wf rule area K t j ∈ l.map (dc (t j)) := by
  unfold Look at h
  by_cases h1 : Hex 1 u
  · rw [ite_eq_left h1] at h
    have hc : ∀ S, t j = some S → Clear area S.head := fun S hS y hy => by
      rw [hj] at hS; cases hS
      rw [area_hex]; simp only [Hex, Prod.fst_add, Prod.snd_add] at *; omega
    rw [wf_same rule_same hc, wf_clear hc]
    exact h _
  · rw [ite_eq_right h1] at h
    obtain ⟨hb, ⟨hl, h⟩ | ⟨hl, h0, ha, h2, h3⟩⟩ := h
    · rw [wf_side_stay hj hb h, hl, hj]
      exact List.mem_singleton_self _
    · rw [wf_side_go hj hb (fun s d h => h3 s d h) h2 ha, hl, hj]
      show _ ∈ [dc _ _]
      unfold dc
      dsimp only
      rw [ite_eq_right h0]
      exact List.mem_singleton_self _

/-- The checks of the decisions for particle `j` of the state `x`. -/
def LookAt (x : Dl) (j : Fin 3) (l : List ℕ) : Prop := l ≠ [] ∧
  ∀ S ∈ x.f j, S.tail = none → x.q j = none → Look x.f j S.head (l.map eo)
instance (x : Dl) (j : Fin 3) (l : List ℕ) : Decidable (LookAt x j l) := by unfold LookAt; infer_instance

/-- The decision does not matter if a decision is pending, or the particle is expanded. -/
theorem nx_ign {x : Dl} {j : Fin 3} (h : ¬ (x.q j = none ∧ idl (x.f j) = true)) (b : Node) (d d' : Silbot.Decision) :
    nx b x j d = nx b x j d' := by
  unfold nx
  cases hq : x.q j with
  | some y => rfl
  | none => dsimp only; rw [ite_eq_right fun e => h ⟨hq, e⟩, ite_eq_right fun e => h ⟨hq, e⟩]

/-- The next event of particle `j` is in the list. -/
theorem nx_mem {x : Dl} {j : Fin 3} {l : List ℕ} (h : LookAt x j l) (b : Node) (K : Fin 3 → ZMod 6) :
    ∃ e ∈ l, nx b x j (wf rule area K x.f j) = nx b x j (dc (x.f j) (eo e)) := by
  by_cases hc : x.q j = none ∧ idl (x.f j) = true
  · obtain ⟨u, hu⟩ := idl_true hc.2
    have := look_sound (h.2 _ hu rfl hc.1) hu K
    rw [List.map_map] at this
    obtain ⟨e, he, h'⟩ := List.mem_map.1 this
    exact ⟨e, he, by rw [← h']; rfl⟩
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil l h.1
    exact ⟨e, he, nx_ign hc b _ _⟩

theorem l_look : ∀ k < 255, ∀ j, LookAt (lv k) j (le k j) := by decide +kernel
theorem d_look : ∀ m < 89, ∀ j, (de m).f j ≠ none → LookAt (de m) j (dd m j) := by decide +kernel
/-- The events, for a black hole that is far away. -/
theorem l_next : ∀ k < 255, ∀ j, ∀ e ∈ le k j,
    (ek e = 1023 ∧ Eqv (nx OneColourPush.far (lv k) j (dc ((lv k).f j) (eo e))) (lv k)) ∨
    ek e < 255 ∧ Eqv (nx OneColourPush.far (lv k) j (dc ((lv k).f j) (eo e))) (im (eg e) (es e) (lv (ek e))) := by decide +kernel
/-- The number falls with the event `e` of particle `j`, for each place of the black hole, unless the particle contracts to it. -/
def Falls (k : ℕ) (j : Fin 3) (e : ℕ) : Prop := ∀ c < 49, rk k c = 0 ∨
  (rk (ek e) (rt (eg e) c) ≠ 0 ∧ rk (ek e) (rt (eg e) c) < rk k c) ∨ tgt (lv k) j = some (nod c)
instance (k : ℕ) (j : Fin 3) (e : ℕ) : Decidable (Falls k j e) := by unfold Falls; infer_instance
theorem l_rank : ∀ k < 255, ∀ j, ∀ e ∈ le k j, ek e = 1023 ∨ Falls k j e := by decide +kernel
theorem l_free : ∀ k < 255, ∀ c < 49, rk k c = 0 ∨ Hex 3 (nod c) ∧ ∀ i, ∀ S ∈ (lv k).f i, S.head ≠ nod c := by decide +kernel
theorem l_prog : ∀ k < 255, ∃ j, ∀ e ∈ le k j, ek e ≠ 1023 := by decide +kernel
/-- The death of a particle. -/
theorem l_die : ∀ k < 255, ∀ j, ∀ S ∈ (lv k).f j, ∀ y ∈ S.tail, rk k (cod y) = 0 ∨
    let e := ((ldie.getD k []).getD j.val 0 - 1) * 8
    ek e < 89 ∧ Eqv (nx y (lv k) j .stay) (im (eg e) (es e) (de (ek e))) ∧ mI (eg e) 0 (dh (ek e)) = y := by decide +kernel
theorem d_next : ∀ m < 89, ∀ j, (de m).f j ≠ none → ∀ e ∈ dd m j,
    (ek e = 1023 ∧ Eqv (nx (dh m) (de m) j (dc ((de m).f j) (eo e))) (de m)) ∨
    ek e < m ∧ Eqv (nx (dh m) (de m) j (dc ((de m).f j) (eo e))) (im (eg e) (es e) (de (ek e))) ∧
      mI (eg e) 0 (dh (ek e)) = dh m := by decide +kernel
theorem l_form : ∀ k < 255, injB (lv k).f = true ∧ ∀ i, ((lv k).f i).isSome = true ∧
    (∀ S ∈ (lv k).f i, S.head ≠ OneColourPush.far ∧ S.tail ≠ some OneColourPush.far ∧ ∀ y ∈ S.tail, (lv k).q i = none) := by decide +kernel
theorem d_form : ∀ m < 89, injB (de m).f = true ∧ ∀ i, ∀ S ∈ (de m).f i, S.head ≠ dh m := by decide +kernel
theorem es_mem (e : ℕ) : es e ∈ perms := nm_mem _

/-- The configuration is at the goal, in a form that can be computed. -/
def DoneAt (b : Node) (t : Conf) (i : Fin 3) : Prop := ∀ S ∈ t i, Hex 2 (b - S.head) ∧ S.head ≠ b ∧ (Hex 1 (b - S.head) ∨
  ∃ j, ((t j).any fun T => decide (T.head ≠ S.head ∧ area.Has T.head ∧ T.head ≠ b ∧ Hex 1 (b - T.head) ∧
    Hex 2 (T.head - S.head))) = true)
instance (b : Node) (t : Conf) (i : Fin 3) : Decidable (DoneAt b t i) := by unfold DoneAt; infer_instance

/-- After a death: somebody gets to a state with a smaller number, or the configuration is at the goal. -/
theorem d_prog : ∀ m < 89, (∃ j, (de m).f j ≠ none ∧ ∀ e ∈ dd m j, ek e ≠ 1023) ∨ (∃ i, (de m).f i ≠ none) ∧
    ∀ i, DoneAt (dh m) (de m).f i := by decide +kernel

theorem nod_rt : ∀ g : ZMod 6, ∀ c < 49, Hex 3 (nod c) → rt g c < 49 ∧ mI g 0 (nod (rt g c)) = nod c := by decide +kernel
theorem cod_nod : ∀ c < 49, cod (nod c) = c := by decide +kernel
theorem nod_all : ∀ x ∈ Finset.Icc (-3 : ℤ) 3, ∀ y ∈ Finset.Icc (-3 : ℤ) 3, cod (x, y) < 49 ∧ nod (cod (x, y)) = (x, y) := by
  decide +kernel
theorem nod_ex {p : Node} (h : Hex 3 p) : ∃ c < 49, nod c = p :=
  ⟨_, nod_all p.1 (Finset.mem_Icc.2 h.1) p.2 (Finset.mem_Icc.2 h.2.1)⟩

/-- The entry for the start with middle `v` and ends in directions `d1`, `d2`. -/
def se (v : ℕ) (d1 d2 : ZMod 6) : ℕ := stab.getD v 0 / 65536 ^ (d1.val * 6 + d2.val) % 65536 * 8

/-- This entry is right. -/
def StartAt (v : ℕ) (d1 d2 : ZMod 6) (e : ℕ) : Prop := ek e < 36 ∧ ∀ i,
  (im (eg e) (es e) (lv (ek e))).f i = some ⟨nod v + (![dirVec d1, 0, dirVec d2] : Fin 3 → Node) i, none⟩ ∧
    (im (eg e) (es e) (lv (ek e))).q i = none
instance (v : ℕ) (d1 d2 : ZMod 6) (e : ℕ) : Decidable (StartAt v d1 d2 e) := by unfold StartAt; infer_instance

theorem s_ok : ∀ v < 49, ∀ d1 d2 : ZMod 6, d2 ≠ d1 ∧ d2 ≠ d1 + 1 ∧ d1 ≠ d2 + 1 ∧ Hex 3 (nod v) ∧ Hex 3 (nod v + dirVec d1) ∧
    Hex 3 (nod v + dirVec d2) → StartAt v d1 d2 (se v d1 d2) := by decide +kernel
theorem s_rk : ∀ k < 36, ∀ c < 49, Hex 3 (nod c) → (∃ i, ∃ S ∈ (lv k).f i, S.head = nod c) ∨ rk k c ≠ 0 := by decide +kernel

/-! ## What the certificate says -/

/-- `x` is in the certificate for the black hole `b`, with number `n`. -/
def Cert (b : Node) (n : ℕ) (x : Dl) : Prop :=
  (∃ k c g σ, k < 255 ∧ c < 49 ∧ σ ∈ perms ∧ rk k c ≠ 0 ∧ b = mI g 0 (nod c) ∧ x = im g σ (lv k) ∧ n = 100 + rk k c) ∨
    ∃ m g σ, m < 89 ∧ σ ∈ perms ∧ b = mI g 0 (dh m) ∧ x = im g σ (de m) ∧ n = m

theorem mI_two (g g' : ZMod 6) (p : Node) : mI g 0 (mI g' 0 p) = mI (g + g') 0 p := by
  rw [mI_zero, mI_zero, mI_zero, R_mul]

theorem Cert.turn {b : Node} {n : ℕ} {x : Dl} (h : Cert b n x) (g : ZMod 6) {σ : Fin 3 → Fin 3} (hσ : σ ∈ perms) :
    Cert (mI g 0 b) n (im g σ x) := by
  rcases h with ⟨k, c, g', σ', h1, h2, h3, h4, rfl, rfl, h7⟩ | ⟨m, g', σ', h1, h2, rfl, rfl, h5⟩
  · exact Or.inl ⟨k, c, g + g', _, h1, h2, perm_comp σ hσ σ' h3, h4, mI_two _ _ _, im_im _ _ _ _ _, h7⟩
  · exact Or.inr ⟨m, g + g', _, h1, perm_comp σ hσ σ' h2, mI_two _ _ _, im_im _ _ _ _ _, h5⟩

theorem nx_free {x : Dl} {j : Fin 3} {b b' : Node} (d : Silbot.Decision)
    (h : ∀ S, x.f j = some S → (S.head ≠ b ∧ S.tail ≠ some b) ∧ S.head ≠ b' ∧ S.tail ≠ some b') :
    nx b x j d = nx b' x j d := by
  unfold nx
  rw [push_free (a := .stay) h]
  cases x.q j with
  | none => rfl
  | some y => dsimp only; rw [push_free h]

theorem live_next {k c : ℕ} (hk : k < 255) (hc : c < 49) (h0 : rk k c ≠ 0) (K : Fin 3 → ZMod 6) (j : Fin 3) :
    (nx (nod c) (lv k) j (wf rule area K (lv k).f j) = lv k ∧ ∃ e ∈ le k j, ek e = 1023) ∨
      ∃ n' < 100 + rk k c, Cert (nod c) n' (nx (nod c) (lv k) j (wf rule area K (lv k).f j)) := by
  obtain ⟨e, he, h⟩ := nx_mem (l_look k hk j) (nod c) K
  obtain ⟨hx, hfr⟩ := (l_free k hk c hc).resolve_left h0
  obtain ⟨hs, hfo⟩ := (l_form k hk).2 j
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨f1, f2, f3⟩ := hfo S hS
  by_cases ht : tgt (lv k) j = some (nod c)
  · have hS' : S.tail = some (nod c) := by unfold tgt at ht; rw [hS] at ht; exact ht
    have := (l_die k hk j S hS _ hS').resolve_left (by rw [cod_nod c hc]; exact h0)
    dsimp only at this
    generalize ((ldie.getD k []).getD j.val 0 - 1) * 8 = e' at this
    obtain ⟨d1, d2, d3⟩ := this
    have hi : ¬ ((lv k).q j = none ∧ idl ((lv k).f j) = true) := by
      rintro ⟨-, h⟩
      obtain ⟨u, hu⟩ := idl_true h
      rw [hS] at hu; cases hu; cases hS'
    refine Or.inr ⟨_, Nat.lt_of_lt_of_le d1 (by omega), Or.inr ⟨_, _, _, d1, es_mem e', d3.symm, ?_, rfl⟩⟩
    rw [nx_ign hi _ _ .stay]; exact d2.eq
  · rw [h]
    have sw : nx (nod c) (lv k) j (dc ((lv k).f j) (eo e)) = nx OneColourPush.far (lv k) j (dc ((lv k).f j) (eo e)) :=
      nx_free _ fun T hT => by
        rw [hS] at hT; cases hT
        exact ⟨⟨hfr j S hS, fun h => ht (by unfold tgt; rw [hS]; exact h)⟩, f1, f2⟩
    rw [sw]
    rcases l_next k hk j e he with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨e2.eq, e, he, e1⟩
    · have hr := (l_rank k hk j e he).resolve_left (by omega) c hc
      obtain ⟨r1, r2⟩ := (hr.resolve_left h0).resolve_right ht
      obtain ⟨n1, n2⟩ := nod_rt (eg e) c hc hx
      exact Or.inr ⟨_, Nat.add_lt_add_left r2 100, Or.inl ⟨_, _, _, _, e1, n1, es_mem _, r1, n2.symm, e2.eq, rfl⟩⟩

theorem dead_next {m : ℕ} (hm : m < 89) (K : Fin 3 → ZMod 6) {j : Fin 3} (hj : (de m).f j ≠ none) :
    (nx (dh m) (de m) j (wf rule area K (de m).f j) = de m ∧ ∃ e ∈ dd m j, ek e = 1023) ∨
      ∃ n' < m, Cert (dh m) n' (nx (dh m) (de m) j (wf rule area K (de m).f j)) := by
  obtain ⟨e, he, h⟩ := nx_mem (d_look m hm j hj) (dh m) K
  rw [h]
  rcases d_next m hm j hj e he with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
  · exact Or.inl ⟨e2.eq, e, he, e1⟩
  · exact Or.inr ⟨_, e1, Or.inr ⟨_, _, _, by omega, es_mem _, e3.symm, e2.eq, rfl⟩⟩

theorem done_turn {b : Node} {t : Conf} {g : ZMod 6} {σ : Fin 3 → Fin 3} (hσ : σ ∈ perms) (h : Done area b t) :
    Done area (mI g 0 b) (pl g 0 σ t) := by
  have df : ∀ p q : Node, mI g 0 p - mI g 0 q = R g (p - q) := fun p q => by rw [mI_zero, mI_zero, R_sub]
  obtain ⟨⟨i, hi⟩, h⟩ := h
  refine ⟨?_, fun j S hS => ?_⟩
  · obtain ⟨j, rfl⟩ := perm_surj σ hσ i
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
    exact ⟨j, by rw [pl_some.2 hS]; exact Option.some_ne_none _⟩
  · obtain ⟨T, hT, rfl⟩ := pl_inv hS
    obtain ⟨h1, h2, h3⟩ := h _ T hT
    refine ⟨?_, fun e => h2 (mI_inj.1 e), ?_⟩
    · show Hex 2 (mI g 0 b - mI g 0 T.head)
      rw [df]; exact R_hex h1 _
    · rcases h3 with h3 | ⟨l, U, hU, u1, u2, u3, u4, u5⟩
      · left
        show Hex 1 (mI g 0 b - mI g 0 T.head)
        rw [df]; exact R_hex h3 _
      · right
        obtain ⟨l, rfl⟩ := perm_surj σ hσ l
        refine ⟨l, _, pl_some.2 hU, fun e => u1 (mI_inj.1 e), (area_rot g _).2 u2, fun e => u3 (mI_inj.1 e), ?_, ?_⟩
        · show Hex 1 (mI g 0 b - mI g 0 U.head)
          rw [df]; exact R_hex u4 _
        · show Hex 2 (mI g 0 U.head - mI g 0 T.head)
          rw [df]; exact R_hex u5 _

/-- **The certificate satisfies the conditions of `run_rank`.** -/
theorem cert_ok {b : Node} (K : Fin 3 → ZMod 6) {n : ℕ} {x : Dl} (h : Cert b n x) :
    (∀ i S, x.f i = some S → S.head ≠ b) ∧ OneColourFixedOpp.Inj x.f ∧
      (∀ i, x.f i ≠ none → nx b x i (wf rule area K x.f i) = x ∨ ∃ n' < n, Cert b n' (nx b x i (wf rule area K x.f i))) ∧
      ((∃ i, x.f i ≠ none ∧ ∃ n' < n, Cert b n' (nx b x i (wf rule area K x.f i))) ∨ Done area b x.f) := by
  rcases h with ⟨k, c, g, σ, hk, hc, hσ, h0, rfl, rfl, rfl⟩ | ⟨m, g, σ, hm, hσ, rfl, rfl, rfl⟩
  · have hinj := injB_iff (l_form k hk).1
    have key : ∀ i, nx (mI g 0 (nod c)) (im g σ (lv k)) i (wf rule area K (im g σ (lv k)).f i) =
        im g σ (nx (nod c) (lv k) (σ i) (wf rule area (fun _ => K i - g) (lv k).f (σ i))) := fun i => by
      rw [← nx_turn hσ]; congr 1; exact wf_turn hσ hinj K i
    have nxt := fun i => live_next hk hc h0 (fun _ => K i - g) (σ i)
    refine ⟨fun i S hS => ?_, pl_heads hσ hinj, fun i _ => ?_, Or.inl ?_⟩
    · obtain ⟨T, hT, rfl⟩ := pl_inv hS
      exact fun e => ((l_free k hk c hc).resolve_left h0).2 _ T hT (mI_inj.1 e)
    · rw [key]
      rcases nxt i with ⟨h, -⟩ | ⟨n', hn', h⟩
      · left; rw [h]
      · exact Or.inr ⟨n', hn', h.turn g hσ⟩
    · obtain ⟨j, hj⟩ := l_prog k hk
      obtain ⟨i, rfl⟩ := perm_surj σ hσ j
      obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 ((l_form k hk).2 (σ i)).1
      refine ⟨i, by rw [show (im g σ (lv k)).f i = _ from pl_some.2 hS]; exact Option.some_ne_none _, ?_⟩
      rw [key]
      rcases nxt i with ⟨-, e, he, h⟩ | ⟨n', hn', h⟩
      · exact absurd h (hj e he)
      · exact ⟨n', hn', h.turn g hσ⟩
  · have hinj := injB_iff (d_form _ hm).1
    have key : ∀ i, nx (mI g 0 (dh n)) (im g σ (de n)) i (wf rule area K (im g σ (de n)).f i) =
        im g σ (nx (dh n) (de n) (σ i) (wf rule area (fun _ => K i - g) (de n).f (σ i))) := fun i => by
      rw [← nx_turn hσ]; congr 1; exact wf_turn hσ hinj K i
    refine ⟨fun i S hS => ?_, pl_heads hσ hinj, fun i hi => ?_, ?_⟩
    · obtain ⟨T, hT, rfl⟩ := pl_inv hS
      exact fun e => (d_form _ hm).2 _ T hT (mI_inj.1 e)
    · rw [key]
      obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
      obtain ⟨T, hT, -⟩ := pl_inv hS
      rcases dead_next hm (fun _ => K i - g) (j := σ i) (by rw [hT]; exact Option.some_ne_none _) with ⟨h, -⟩ | ⟨n', hn', h⟩
      · left; rw [h]
      · exact Or.inr ⟨n', hn', h.turn g hσ⟩
    · rcases d_prog _ hm with ⟨j, hj, hj'⟩ | ⟨h1, h2⟩
      · left
        obtain ⟨i, rfl⟩ := perm_surj σ hσ j
        obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hj
        refine ⟨i, by rw [show (im g σ (de n)).f i = _ from pl_some.2 hS]; exact Option.some_ne_none _, ?_⟩
        rw [key]
        rcases dead_next hm (fun _ => K i - g) hj with ⟨-, e, he, h⟩ | ⟨n', hn', h⟩
        · exact absurd h (hj' e he)
        · exact ⟨n', hn', h.turn g hσ⟩
      · right
        refine done_turn hσ ⟨h1, fun i S hS => ?_⟩
        obtain ⟨a1, a2, a3⟩ := h2 i S hS
        refine ⟨a1, a2, a3.imp id fun ⟨j, hj⟩ => ?_⟩
        obtain ⟨T, hT, h⟩ := Option.any_eq_true _ _ |>.1 hj
        exact ⟨j, T, hT, of_decide_eq_true h⟩

/-- Every start belongs to a state of the certificate. -/
theorem start_cert {w : World} (hw : w.Admitted) (hA : w.area = area) : ∃ n, Cert w.hole n ⟨strt w, fun _ => none⟩ := by
  obtain ⟨v, d1, d2, p, hp, n1, n2, n3, hs⟩ := start_shape (⟨hw.distinct, hw.connected, hw.not_delta⟩ : Start w.start)
  have mem : ∀ i, Hex 3 (w.start i) := fun i => (area_hex _).1 (hA ▸ hw.start_mem i)
  have m0 : Hex 3 (v + dirVec d1) := by
    obtain ⟨i, hi⟩ := perm_surj p hp 0
    have := mem i; rw [hs, hi] at this; exact this
  have m1 : Hex 3 v := by
    obtain ⟨i, hi⟩ := perm_surj p hp 1
    have := mem i; rw [hs, hi] at this
    rw [← add_zero v]; exact this
  have m2 : Hex 3 (v + dirVec d2) := by
    obtain ⟨i, hi⟩ := perm_surj p hp 2
    have := mem i; rw [hs, hi] at this; exact this
  obtain ⟨cv, hcv, rfl⟩ := nod_ex m1
  obtain ⟨hk, h⟩ := s_ok cv hcv d1 d2 ⟨n1, n2, n3, m1, m0, m2⟩
  generalize se cv d1 d2 = e at hk h
  have hx : (⟨strt w, fun _ => none⟩ : Dl) = im (eg e) (fun i => es e (p i)) (lv (ek e)) := by
    refine Dl.ext (funext fun i => ?_) (funext fun i => (h (p i)).2.symm)
    show some (⟨w.start i, none⟩ : Silbot.Shape) = _
    rw [hs i]; exact (h (p i)).1.symm
  have hσ := perm_comp p hp (es e) (es_mem _)
  have back : mI (eg e) 0 (R (-eg e) w.hole) = w.hole := by rw [mI_zero, R_mul, add_neg_cancel, R_zero]
  obtain ⟨c, hc, hcn⟩ := nod_ex (R_hex ((area_hex _).1 (hA ▸ hw.hole_mem)) (-eg e))
  refine ⟨_, Or.inl ⟨ek e, c, eg e, _, by omega, hc, hσ, ?_, by rw [hcn, back], hx, rfl⟩⟩
  refine (s_rk _ hk c hc (by rw [hcn]; exact R_hex ((area_hex _).1 (hA ▸ hw.hole_mem)) _)).resolve_left ?_
  rintro ⟨j, S, hS, hj⟩
  obtain ⟨i, rfl⟩ := perm_surj _ hσ j
  have e1 : strt w i = some (mS (eg e) 0 S) := by
    rw [show strt w = _ from congrArg Dl.f hx]; exact pl_some.2 hS
  have e2 : w.start i = mI (eg e) 0 S.head := OneColourCompass.hd_eq e1
  exact hw.start_safe i (by rw [e2, hj, hcn, back])

/-- The rule solves every admitted instance on the hexagon with 37 nodes. -/
theorem solves {w : World} (hw : w.Admitted) (hA : w.area = area) :
    Solves .proximity (alg rule OneColourClash.out) w := by
  rintro r ⟨ho, -, hfair⟩
  obtain ⟨n, hn⟩ := start_cert hw hA
  refine run_rank (I := Cert w.hole) (OneColourPhased.orient_eq ho) hfair (fun n x h => ?_) n _ hn 0 ?_
  · rw [hA]; exact cert_ok _ h
  · exact Li.mk' (p := fun _ => none) ⟨fun _ => rfl, fun _ _ h => Option.some.inj h, fun _ _ => rfl⟩ fun _ _ => Or.inl rfl

end OneColourReturns

/-! ## The theorems -/

open OneColourReturns OneColourPush OneColourCompass OneColourSchedules OneColourProximity OneColourFixedOpp OneColourSide Fresh

/-- **Two rules with the same entries for views without boundary have equal runs until a particle sees the boundary.** Any
admissible or other sequence of looks and moves, any rotations, any output rules. If up to time `t` all living particles
have all nodes within two hops in the area, then the states at time `t` are equal, with the pending decisions. -/
theorem oneColourReturns_same {rl rl' : View 1 → Option (Fin 1) × Silbot.Action} (h : Same rl rl')
    (o o' : View 1 → Finset (List (ZMod 6))) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ)
    (hc : ∀ u < t, ∀ i, (states (alg rl o) w r u).cfg.alive i = true →
      Clear w.area ((states (alg rl o) w r u).cfg.shape i).head) :
    (states (alg rl o) w r t : State 1) = states (alg rl' o') w r t := states_same h t hc

/-- **Every rule with the table of #7533 away from the boundary** gets to the black hole or to the boundary: on every admitted
instance, for all rotations and every fair schedule of pieces, the run comes to rest with a survivor and all survivors
within two hops of the black hole, or some particle has a node outside the area within two hops. -/
theorem oneColourReturns_reaches {rl : View 1 → Option (Fin 1) × Silbot.Action} (h : Same rl OneColourPush.rule) {w : World}
    (hw : w.Admitted) (K : Fin 3 → ZMod 6) (ms : ℕ → Mac) (hf : ∀ i t, ∃ u ≥ t, (ms u).Has i) :
    (∃ t, (∃ i, sq rl w.area K w.hole ms (strt w) t i ≠ none) ∧
      (∀ u ≥ t, sq rl w.area K w.hole ms (strt w) u = sq rl w.area K w.hole ms (strt w) t) ∧
      ∀ i S, sq rl w.area K w.hole ms (strt w) t i = some S → InN2 S.head w.hole) ∨
    ∃ t i S, sq rl w.area K w.hole ms (strt w) t i = some S ∧
      ∃ y, OneColourFixed.Hex 2 y ∧ ¬ w.area.Has (S.head + y) := by
  by_cases hn : ∃ t i S, sq rl w.area K w.hole ms (strt w) t i = some S ∧
      ∃ y, OneColourFixed.Hex 2 y ∧ ¬ w.area.Has (S.head + y)
  · exact Or.inr hn
  left
  have hc : ∀ t i S, sq rl w.area K w.hole ms (strt w) t i = some S → Clear w.area S.head := fun t i S hS y hy => by
    by_contra h'
    exact hn ⟨t, i, S, hS, y, hy, h'⟩
  have e : sq rl w.area K w.hole ms (strt w) = sq OneColourPush.rule w.area K w.hole ms (strt w) :=
    funext fun t => sq_same h t fun u _ => hc u
  rw [e] at hn ⊢
  exact (oneColourPush_boundary.2.2.2.2.2 w hw K ms hf).resolve_right hn

/-- The rule is one of the rules that #7533 leaves open: it uses the compass, and it satisfies `Left` and `Answers`. -/
theorem oneColourReturns_class {rl : View 1 → Option (Fin 1) × Silbot.Action} (h : Same rl OneColourPush.rule) :
    ¬ Free rl ∧ OneColourCompass.Left rl ∧ Answers rl := by
  have pc : ∀ (f : Conf) u o x, pcell f u o x ≠ .boundary := fun f u o x => by
    unfold pcell
    split_ifs
    · exact fun h => nomatch h
    · cases (full f).at x with
      | none => exact fun h => nomatch h
      | some j => dsimp only; cases ((full f).shape j).tail <;> exact fun h => nomatch h
  have pv : ∀ f i o, NoBd (pview f i o) := fun f i o => ⟨fun _ => pc _ _ _ _, fun _ _ => pc _ _ _ _⟩
  have ru : ∀ (f : Conf) u o x, rcell Un f u o x ≠ .boundary := fun f u o x => by
    unfold rcell; rw [ite_eq_right fun h => h trivial]; exact pc _ _ _ _
  have cl : ∀ a b x, cel a b x ≠ .boundary := fun a b x => by
    unfold cel; split_ifs <;> exact fun h => nomatch h
  have ea : OneColourCompass.act rl = OneColourCompass.act OneColourPush.rule := by
    funext κ a c
    unfold OneColourCompass.act
    rw [h _ ⟨fun _ => cl _ _ _, fun _ _ => cl _ _ _⟩]
  have eb : both rl = both OneColourPush.rule := by funext μ v; unfold both; rw [h _ (pv _ _ _)]
  have e1 : one rl = one OneColourPush.rule := by funext μ v; unfold one; rw [h _ (pv _ _ _)]
  have eo : other rl = other OneColourPush.rule := by funext μ v; unfold other; rw [h _ (pv _ _ _)]
  obtain ⟨-, h2, h3, -⟩ := oneColourPush_boundary
  refine ⟨fun hf => rule_compass ?_, ?_, ?_⟩
  · have rv : ∀ K : Fin 3 → ZMod 6, rdec rl K Un (psh true 0) 0 ⟨0, none⟩ = rdec OneColourPush.rule K Un (psh true 0) 0 ⟨0, none⟩ :=
      fun K => by
        have : NoBd (rview Un (psh true 0) 0 ⟨K 0, false⟩) := ⟨fun _ => ru _ _ _ _, fun _ _ => ru _ _ _ _⟩
        unfold rdec
        rw [h _ this]
    rw [← rv, ← rv]
    exact hf Un _ _ _ _ _
  · unfold OneColourCompass.Left Circles at h2 ⊢
    rw [ea]; exact h2
  · unfold Answers at h3 ⊢
    rw [ea, eb, e1, eo]; exact h3

/-- **The hexagon with 37 nodes does not defeat the table of #7533.** The rule `OneColourReturns.rule` has the entries of
#7533 at all views without boundary, and 60 entries at views with boundary. With the output rule of #7510 it solves the
proximity goal on this hexagon, from every admitted start, for every black hole, all rotations and every admissible run,
delayed moves included. So the group comes back from the sides, and no node of this area is missed. -/
theorem oneColourReturns_hexagon : Same OneColourReturns.rule OneColourPush.rule ∧
    (alg OneColourReturns.rule OneColourClash.out).colours = 1 ∧ OneColourReturns.area.Proper ∧
    OneColourReturns.area.nodes.card = 37 ∧
    ∀ w : World, w.Admitted → w.area = OneColourReturns.area →
      Solves .proximity (alg OneColourReturns.rule OneColourClash.out) w :=
  ⟨rule_same, rfl, by decide +kernel, by decide +kernel, fun _ hw hA => solves hw hA⟩

/-- **The rule is no solver**, for any output rule: on the triangle with four nodes on each side it stays in a straight start
along a side, with the black hole at the corner three hops from an end. -/
theorem oneColourReturns_rule_fails (o : View 1 → Finset (List (ZMod 6))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg OneColourReturns.rule o) w := by
  let w : World := ⟨⟨0, 3, 0, 3, 0, 3⟩, (0, 3), ![(0, 0), (0, 1), (0, 2)]⟩
  have st : Start w.start := OneColourPhased.start_mid (by decide) (by decide) (by decide) (by decide)
  have hw : w.Admitted := ⟨by decide +kernel, by decide, by decide, by decide, st.distinct, st.connected, st.not_delta⟩
  refine ⟨w, hw, fun hs => ?_⟩
  have key : ∀ i j, ap OneColourReturns.rule w.area (fun _ => 0) w.hole (strt w) (.one i) j = strt w j := by decide +kernel
  have g := (ends_start hs fun _ => 0).rest fun i => funext (key i)
  exact absurd (OneColourBent.hex_of_inN2 (g 0 _ rfl)) (by decide)

end MobilityMatters.Survey.BlackHoleSearchAmoebots
