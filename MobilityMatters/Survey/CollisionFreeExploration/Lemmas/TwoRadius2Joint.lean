module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2Run

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the synchronised phase is safe (hub task 536)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 536, the no-collision lemma of hub task 495). From a round in which both agents start the
synchronised phase (`TwoRadius2Run.JointStart`: both act, both in mode 4 with counter 3, so that
`settleStep` calls `jointStep (startJoint _)`) on distinct nodes, the two agents are never on one
node again ([Papin2026Deterministic] Alg. 2, procedure Progress, with the priority rule of Def. 4.1).

| source | Lean name | status |
|---|---|---|
| [Papin2026Deterministic] Alg. 2 / Def. 4.1, for `TwoRadius2Algo.jointStep` | `r2_noCollision_joint` | PROVED (hub task 541) |

## Proof (hub task 541)

* `block_safe` (pure graph lemma): one even round (phase A) and the following odd round (phase B)
  keep two agents apart, when each planned port is a port of its node and the agents decide as
  `EvenMove` / `OddMove` say. Two winners of one target would both have the smaller entering
  port there (`prio_lt`); two losers of one target would have equal entering ports, hence be on one
  node (`le_of_not_prio`, `eq_of_ports`).
* `even_agent`, `js_odd`: `jointStep` in an even / odd round, read through the radius-2 view
  (`TwoRadius2Run`: `occAt_viewOf_iff`, `adjPort_viewOf_eq_some`, `entAt_viewOf_one`).
* `JInvAt`: at every even round `t0 + 2m ≤ t0 + 2 · jointSteps` both agents act in the synchronised
  phase with counter `2m`, and the next route cross is a port of the node (`RouteOK`, kept by
  `nc_port_lt` and `nc_none_indep`), so the planned port is valid (`target_lt`). `agent_block`
  carries it over two rounds; at counter `2 · jointSteps` both agents stop in the same round
  (`freeze`).
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Joint

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run

/-! ## The decisions on the graph and the two-round safety -/

/-- Priority at the target `nbr a p` over an agent on `b` (Papin Def. 4.1): if `b` is a
neighbour of the target, the entering port of `a` there is the smaller. -/
abbrev PrioG (g : CFGraph) (a b : Fin g.n) (p : ℕ) : Prop :=
  ∀ q, q < g.deg (g.nbr a p) → g.nbr (g.nbr a p) q = b → g.back a p < q

/-- The decision of phase A of an agent on `a` (the other on `b`, planned port `p`). -/
abbrev EvenMove (g : CFGraph) (a b : Fin g.n) (p : ℕ) : Prop :=
  ¬ Near g a b ∨ (g.nbr a p ≠ b ∧ PrioG g a b p)

/-- The decision of phase B (the other was on `b`, now on `b1`). -/
abbrev OddMove (g : CFGraph) (a b b1 : Fin g.n) (p : ℕ) : Prop :=
  Near g a b ∧ ¬ EvenMove g a b p ∧ (b1 = b ∨ g.nbr a p ≠ b1)

/-- If `pb` is a port of `b` and `pa` and `pb` lead from `a` and `b` to the same neighbour, then priority `PrioG g a b pa` of `a` over `b` at that target gives `g.back a pa < g.back b pb`: `a` enters the common target by the smaller port. `g.PortsOk` identifies the entering port of `b` at the target. -/
theorem prio_lt (g : CFGraph) (hg : g.PortsOk) (a b : Fin g.n) (pa pb : ℕ) (hpb : pb < g.deg b)
    (hx : g.nbr a pa = g.nbr b pb) (hP : PrioG g a b pa) : g.back a pa < g.back b pb :=
  hP _ (by rw [hx]; exact (hg.1 b pb hpb).1) (by rw [hx]; exact (hg.1 b pb hpb).2.1)

/-- If `pb` is a port of `b` and `pa` and `pb` lead from `a` and `b` to the same neighbour, then failure of priority, `¬ PrioG g a b pa`, gives `g.back b pb ≤ g.back a pa`. By contradiction, a strict reverse inequality would make every port into `b` at the common target exceed `g.back a pa`, giving `PrioG`. -/
theorem le_of_not_prio (g : CFGraph) (hg : g.PortsOk) (a b : Fin g.n) (pa pb : ℕ)
    (hpb : pb < g.deg b) (hx : g.nbr a pa = g.nbr b pb) (hn : ¬ PrioG g a b pa) :
    g.back b pb ≤ g.back a pa := by
  by_contra hlt
  apply hn
  intro q hq hqb
  have hq' : g.back b pb < g.deg (g.nbr a pa) := by rw [hx]; exact (hg.1 b pb hpb).1
  have : q = g.back b pb := hg.2.2 _ q _ hq hq' (by rw [hqb, hx, (hg.1 b pb hpb).2.1])
  omega

/-- If `pa` and `pb` are ports of `a` and `b`, lead to the same neighbour, and their entering ports agree, `g.back a pa = g.back b pb`, then `a = b`: `g.PortsOk` gives predecessor uniqueness at the common neighbour. -/
theorem eq_of_ports (g : CFGraph) (hg : g.PortsOk) (a b : Fin g.n) (pa pb : ℕ)
    (hpa : pa < g.deg a) (hpb : pb < g.deg b) (hx : g.nbr a pa = g.nbr b pb)
    (he : g.back a pa = g.back b pb) : a = b := by
  have h1 := (hg.1 a pa hpa).2.1
  have h2 := (hg.1 b pb hpb).2.1
  rw [hx, he] at h1
  exact h1.symm.trans h2

/-- **Two rounds of the synchronised phase keep the agents apart.** -/
theorem block_safe (g : CFGraph) (hg : g.PortsOk) (a b : Fin g.n) (hab : a ≠ b)
    (pa pb : ℕ) (hpa : pa < g.deg a) (hpb : pb < g.deg b) (a1 b1 a2 b2 : Fin g.n)
    (ha1 : (EvenMove g a b pa ∧ a1 = g.nbr a pa) ∨ (¬ EvenMove g a b pa ∧ a1 = a))
    (hb1 : (EvenMove g b a pb ∧ b1 = g.nbr b pb) ∨ (¬ EvenMove g b a pb ∧ b1 = b))
    (ha2 : (OddMove g a b b1 pa ∧ a2 = g.nbr a pa) ∨ (¬ OddMove g a b b1 pa ∧ a2 = a1))
    (hb2 : (OddMove g b a a1 pb ∧ b2 = g.nbr b pb) ∨ (¬ OddMove g b a a1 pb ∧ b2 = b1)) :
    a1 ≠ b1 ∧ a2 ≠ b2 := by
  have hxa : g.nbr a pa ≠ a := hg.2.1 a pa hpa
  have hyb : g.nbr b pb ≠ b := hg.2.1 b pb hpb
  have h1 : a1 ≠ b1 := by
    rcases ha1 with ⟨hEa, ha⟩ | ⟨hEa, ha⟩ <;> rcases hb1 with ⟨hEb, hb⟩ | ⟨hEb, hb⟩ <;>
      subst a1 <;> subst b1
    · by_cases hn : Near g a b
      · rcases hEa with h | ⟨-, hPa⟩
        · exact absurd hn h
        rcases hEb with h | ⟨-, hPb⟩
        · exact absurd (near_symm g hg hn) h
        intro hxy
        have e1 := prio_lt g hg a b pa pb hpb hxy hPa
        have e2 := prio_lt g hg b a pb pa hpa hxy.symm hPb
        omega
      · exact ne_of_not_near g hg hn (Or.inr ⟨pa, hpa, rfl⟩) (Or.inr ⟨pb, hpb, rfl⟩)
    · have hn : Near g b a := by
        by_contra h
        exact hEb (Or.inl h)
      rcases hEa with h | ⟨hxb, -⟩
      · exact absurd (near_symm g hg hn) h
      · exact hxb
    · have hn : Near g a b := by
        by_contra h
        exact hEa (Or.inl h)
      rcases hEb with h | ⟨hya, -⟩
      · exact absurd (near_symm g hg hn) h
      · exact fun h => hya h.symm
    · exact hab
  refine ⟨h1, ?_⟩
  rcases ha2 with ⟨hOa, ha⟩ | ⟨hOa, ha⟩ <;> rcases hb2 with ⟨hOb, hb⟩ | ⟨hOb, hb⟩ <;>
    subst a2 <;> subst b2
  · intro hxy
    have hxb : g.nbr a pa ≠ b := by rw [hxy]; exact hyb
    have hya : g.nbr b pb ≠ a := by rw [← hxy]; exact hxa
    have hna : ¬ PrioG g a b pa := fun hP => hOa.2.1 (Or.inr ⟨hxb, hP⟩)
    have hnb : ¬ PrioG g b a pb := fun hP => hOb.2.1 (Or.inr ⟨hya, hP⟩)
    have e1 := le_of_not_prio g hg a b pa pb hpb hxy hna
    have e2 := le_of_not_prio g hg b a pb pa hpa hxy.symm hnb
    exact hab (eq_of_ports g hg a b pa pb hpa hpb hxy (by omega))
  · rcases hOa.2.2 with hb1b | hne
    · exfalso
      apply hOb
      refine ⟨near_symm g hg hOa.1, ?_, Or.inl ?_⟩
      · intro hE
        rcases hb1 with ⟨-, hb1'⟩ | ⟨hE', -⟩
        · exact hyb (hb1'.symm.trans hb1b)
        · exact hE' hE
      · rcases ha1 with ⟨hE, -⟩ | ⟨-, ha1'⟩
        · exact absurd hE hOa.2.1
        · exact ha1'
    · exact hne
  · rcases hOb.2.2 with ha1a | hne
    · exfalso
      apply hOa
      refine ⟨near_symm g hg hOb.1, ?_, Or.inl ?_⟩
      · intro hE
        rcases ha1 with ⟨-, ha1'⟩ | ⟨hE', -⟩
        · exact hxa (ha1'.symm.trans ha1a)
        · exact hE' hE
      · rcases hb1 with ⟨hE, -⟩ | ⟨-, hb1'⟩
        · exact absurd hE hOb.2.1
        · exact hb1'
    · exact fun h => hne h.symm
  · exact h1

/-! ## The route ports are ports of the node -/

/-- The next cross of the route is a port of a node of degree `d`. -/
def RouteOK (N d : ℕ) (m : Mem) : Prop :=
  ∀ (p : ℕ) (r : ℕ × ℕ), nextCross N d (fuel N) m.rm m.rk m.re = some (p, r) → p < d

/-- A memory whose route port is fixed at the next round start (`upd`), or already valid. -/
abbrev Good (N d : ℕ) (m : Mem) : Prop := m.moved = true ∨ RouteOK N d m

/-- For every fuel `f`, if `0 < d` and the current port `e` satisfies `e < d`, then any result `nextCross N d f m k e = some (p, r)` returns a port `p < d`. Induction on `f`: the straight step returns `e`, and the segment and turn cases recurse with a current port still below `d`. -/
theorem nc_port_lt (N d : ℕ) (hd : 0 < d) : ∀ (f m k e : ℕ), e < d → ∀ (p : ℕ) (r : ℕ × ℕ),
    nextCross N d f m k e = some (p, r) → p < d := by
  intro f
  induction f with
  | zero => intro m k e _ p r h; simp [nextCross] at h
  | succ f ih =>
    intro m k e he p r h
    by_cases hm : N < m
    · simp [nextCross, hm] at h
    · simp only [nextCross, hm, ↓reduceIte] at h
      obtain hw | ⟨c, hw⟩ := Option.eq_none_or_eq_some ((word m)[k]?)
      · simp only [hw] at h
        exact ih _ _ _ hd p r h
      · cases c with
        | none =>
          simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
          have := h.1
          omega
        | some a =>
          simp only [hw] at h
          exact ih _ _ _ (Nat.mod_lt _ hd) p r h

/-- Absence of a next cross does not depend on the degree or the current port: if `nextCross N d f m k e = none`, then `nextCross N d' f m k e' = none` for every `d'` and `e'`. Induction on `f`; `d` and `e` affect only the port returned, not whether the route continues. -/
theorem nc_none_indep (N d d' : ℕ) : ∀ (f m k e e' : ℕ),
    nextCross N d f m k e = none → nextCross N d' f m k e' = none := by
  intro f
  induction f with
  | zero => intro m k e e' _; simp [nextCross]
  | succ f ih =>
    intro m k e e' h
    by_cases hm : N < m
    · simp [nextCross, hm]
    · simp only [nextCross, hm, ↓reduceIte] at h ⊢
      obtain hw | ⟨c, hw⟩ := Option.eq_none_or_eq_some ((word m)[k]?)
      · simp only [hw] at h ⊢
        exact ih _ _ _ _ h
      · cases c with
        | none => simp [hw] at h
        | some a =>
          simp only [hw] at h ⊢
          exact ih _ _ _ _ h

/-- The target port `(jointTarget N m v).1` is below `d` when `0 < d`, `v.deg = d`, every entry port in `v.entry` is below `d`, and the route is valid, `RouteOK N d m`. If the route step succeeds, `RouteOK` bounds its port; if it returns `none`, the fallback is the entry port or `0`, bounded by the entry hypothesis and `hd`. -/
theorem target_lt (N d : ℕ) (m : Mem) (v : View) (hd : 0 < d) (hvd : v.deg = d)
    (hent : ∀ x, v.entry = some x → x < d) (hR : RouteOK N d m) :
    (jointTarget N m v).1 < d := by
  have h0 : v.entry.getD 0 < d := by
    cases he : v.entry with
    | none => exact hd
    | some x => exact hent x he
  unfold jointTarget routeStep
  rw [hvd]
  obtain h | ⟨⟨p, rm, rk⟩, h⟩ :=
    Option.eq_none_or_eq_some (nextCross N d (fuel N) m.rm m.rk m.re)
  · simp only [h]
    split
    · exact h0
    · exact hd
  · simp only [h]
    exact hR p (rm, rk) h

/-- The first component of `jointTarget` depends only on the route position and view data: if `m.rm`, `m.rk`, `m.re` and `m.pad` agree with those of `m'`, and `v.deg` and `v.entry` agree with those of `v'`, then `(jointTarget N m v).1 = (jointTarget N m' v').1`. -/
theorem jt_fst_congr (N : ℕ) (m m' : Mem) (v v' : View) (h1 : m.rm = m'.rm) (h2 : m.rk = m'.rk)
    (h3 : m.re = m'.re) (h4 : m.pad = m'.pad) (h5 : v.deg = v'.deg) (h6 : v.entry = v'.entry) :
    (jointTarget N m v).1 = (jointTarget N m' v').1 := by
  unfold jointTarget routeStep
  rw [h1, h2, h3, h5]
  obtain h | ⟨⟨p, rm, rk⟩, h⟩ :=
    Option.eq_none_or_eq_some (nextCross N v'.deg (fuel N) m'.rm m'.rk m'.re)
  · simp only [h, h4, h6]
  · simp only [h]

/-- `jointTarget` preserves the mode: the mode of the second component of `jointTarget N m v` is `m.mode`. A successful route step updates only the route fields and `moved`; the fallback updates only `pad`. -/
theorem jt_mode (N : ℕ) (m : Mem) (v : View) : (jointTarget N m v).2.mode = m.mode := by
  unfold jointTarget routeStep
  obtain h | ⟨⟨p, rm, rk⟩, h⟩ :=
    Option.eq_none_or_eq_some (nextCross N v.deg (fuel N) m.rm m.rk m.re) <;> simp only [h]

/-- Either the memory returned by `jointTarget` has `moved = true` (the route step found a next cross), or there is no next cross from its route position: for every degree `d`, `nextCross N d (fuel N)` on the returned `rm`, `rk` and `re` is `none`. The second case uses `nc_none_indep` to transfer absence from `v.deg` to any `d`. -/
theorem jt_cases (N : ℕ) (m : Mem) (v : View) :
    (jointTarget N m v).2.moved = true ∨
      ∀ d, nextCross N d (fuel N) (jointTarget N m v).2.rm (jointTarget N m v).2.rk
        (jointTarget N m v).2.re = none := by
  unfold jointTarget routeStep
  obtain h | ⟨⟨p, rm, rk⟩, h⟩ :=
    Option.eq_none_or_eq_some (nextCross N v.deg (fuel N) m.rm m.rk m.re)
  · right
    intro d
    simp only [h]
    exact nc_none_indep N v.deg d (fuel N) m.rm m.rk m.re m.re h
  · left
    simp only [h]

/-- If `M` agrees with the memory returned by `jointTarget N m v` on `moved`, `rm`, `rk` and `re`, then `M` is good, `Good N d M`: either that `moved` flag is `true`, or `jt_cases` says no next cross exists from those route fields, so `RouteOK N d M` holds vacuously. -/
theorem good_of_jt (N d : ℕ) (m : Mem) (v : View) (M : Mem)
    (h1 : M.moved = (jointTarget N m v).2.moved) (h2 : M.rm = (jointTarget N m v).2.rm)
    (h3 : M.rk = (jointTarget N m v).2.rk) (h4 : M.re = (jointTarget N m v).2.re) :
    Good N d M := by
  rcases jt_cases N m v with h | h
  · left; rw [h1, h]
  · right
    intro p r hp
    rw [h2, h3, h4, h d] at hp
    cases hp

/-- `upd` changes only the current port and the moved flag: the mode, counter, route position `rm` and `rk`, padding, approach and `movedA` flags and `p0` are unchanged, and the result has `moved = false`. If `m.moved` is false, `upd` returns `m`; if it is true, only `re` and `moved` change. -/
theorem upd_field (m : Mem) (v : View) :
    (upd m v).mode = m.mode ∧ (upd m v).cnt = m.cnt ∧ (upd m v).rm = m.rm ∧
      (upd m v).rk = m.rk ∧ (upd m v).pad = m.pad ∧ (upd m v).appr = m.appr ∧
      (upd m v).movedA = m.movedA ∧ (upd m v).p0 = m.p0 ∧ (upd m v).moved = false := by
  unfold upd
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rename_i h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simpa using h⟩

/-- When `m.moved = true`, `upd` sets the current port of the result to the view's entry port, `v.entry.getD 0` (the entry port, or `0` when the view has no entry). -/
theorem upd_re_moved (m : Mem) (v : View) (h : m.moved = true) :
    (upd m v).re = v.entry.getD 0 := by
  unfold upd; simp [h]

theorem good_upd (N d : ℕ) (m : Mem) (v : View) (hd : 0 < d)
    (hent : ∀ x, v.entry = some x → x < d) (hg : Good N d m) : RouteOK N d (upd m v) := by
  cases hm : m.moved
  · rw [upd_not_moved m v hm]
    rcases hg with h | h
    · rw [hm] at h; cases h
    · exact h
  · intro p r hp
    have he : (upd m v).re < d := by
      rw [upd_re_moved m v hm]
      cases he : v.entry with
      | none => exact hd
      | some x => exact hent x he
    exact nc_port_lt N d hd _ _ _ _ he p r hp

/-! ## One round of `tr` in the synchronised phase -/

theorem tr_five (N : ℕ) (m : Mem) (v : View) (h : m.mode = 5) :
    tr N m v = jointStep N (upd m v) v := by
  have h' : (upd m v).mode = 5 := by rw [(upd_field m v).1, h]
  unfold tr
  simp only [h']

theorem tr_four (N : ℕ) (m : Mem) (v : View) (h4 : m.mode = 4) (h3 : m.cnt = 3) :
    tr N m v = jointStep N (startJoint (upd m v)) v := by
  have h4' : (upd m v).mode = 4 := by rw [(upd_field m v).1, h4]
  have h3' : 3 ≤ (upd m v).cnt := by rw [(upd_field m v).2.1, h3]
  unfold tr
  simp only [h4', settleStep, h3', ↓reduceIte]

theorem js_stop (N : ℕ) (m : Mem) (v : View) (h : 2 * jointSteps N ≤ m.cnt) :
    (jointStep N m v).2 = .stop := by
  simp [jointStep, h]

/-- **Phase B** (odd counter): the agent moves to its target exactly when it approached, stayed
in phase A, and either the other did not move or the target is free. -/
theorem js_odd (N : ℕ) (m : Mem) (v : View) (hc : ¬ 2 * jointSteps N ≤ m.cnt)
    (ho : m.cnt % 2 = 1) :
    jointStep N m v =
      if (m.appr && !m.movedA && (occAt v (m.p0.getD []) ||
          !(occAt v [(jointTarget N m v).1]))) = true
      then ({ (jointTarget N m v).2 with cnt := m.cnt + 1 }, CFAction.move (jointTarget N m v).1)
      else ({ m with cnt := m.cnt + 1 }, CFAction.stay) := by
  cases ha : m.appr <;> cases hm : m.movedA <;> cases h1 : occAt v (m.p0.getD []) <;>
    cases h3 : occAt v [(jointTarget N m v).1] <;> simp [jointStep, hc, ho, ha, hm, h1, h3]

/-! ## Phase A read through the view -/

/-- **Phase A** (even counter) of agent `i`: it moves to its target exactly when `EvenMove`;
otherwise it stays, the other being in view. -/
theorem even_agent (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2) (t : ℕ) (i j : Fin w.k)
    (hij : j ≠ i) (E : Mem) (hc : ¬ 2 * jointSteps w.bound ≤ E.cnt) (he : E.cnt % 2 = 0)
    (hpv : (jointTarget w.bound E (viewOf w t i)).1 < w.g.deg (st w t i).pos) :
    (EvenMove w.g (st w t i).pos (st w t j).pos (jointTarget w.bound E (viewOf w t i)).1 ∧
      ∃ A C, jointStep w.bound E (viewOf w t i) =
        ({ (jointTarget w.bound E (viewOf w t i)).2 with
            cnt := E.cnt + 1, appr := A, movedA := true, p0 := C },
          CFAction.move (jointTarget w.bound E (viewOf w t i)).1)) ∨
    (¬ EvenMove w.g (st w t i).pos (st w t j).pos (jointTarget w.bound E (viewOf w t i)).1 ∧
      Near w.g (st w t i).pos (st w t j).pos ∧
      jointStep w.bound E (viewOf w t i) =
        ({ E with
            cnt := E.cnt + 1, appr := true, movedA := false, p0 := otherAt (viewOf w t i) },
          CFAction.stay)) := by
  have hiff := otherAt_viewOf_isSome_iff w t i j hk hij
  have hent := entAt_viewOf_one w t i _ hpv
  have hocc := occAt_viewOf_iff w t i j hk hij [(jointTarget w.bound E (viewOf w t i)).1]
  rw [endNode_one _ _ _ hpv] at hocc
  obtain ho | ⟨o, ho⟩ := Option.eq_none_or_eq_some (otherAt (viewOf w t i))
  · have hn : ¬ Near w.g (st w t i).pos (st w t j).pos := fun h => by
      simpa [ho] using hiff.2 h
    left
    exact ⟨Or.inl hn, false, (jointTarget w.bound E (viewOf w t i)).2.p0,
      by simp [jointStep, hc, he, ho]⟩
  · have hN : Near w.g (st w t i).pos (st w t j).pos := hiff.1 (by simp [ho])
    obtain ⟨hlen, hend⟩ := otherAt_viewOf_some w t i j hk hij o ho
    by_cases hxb : w.g.nbr (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1 =
        (st w t j).pos
    · have hoc : occAt (viewOf w t i) [(jointTarget w.bound E (viewOf w t i)).1] = true :=
        hocc.2 ⟨by simp, by rw [hxb]⟩
      right
      refine ⟨fun h => ?_, hN, by simp [jointStep, hc, he, ho, hoc]⟩
      rcases h with h | ⟨h, -⟩
      · exact h hN
      · exact h hxb
    · have hoc : occAt (viewOf w t i) [(jointTarget w.bound E (viewOf w t i)).1] = false := by
        cases h : occAt (viewOf w t i) [(jointTarget w.bound E (viewOf w t i)).1] with
        | false => rfl
        | true => exact absurd (Option.some.inj (hocc.1 h).2) hxb
      obtain hadj | ⟨q, hadj⟩ := Option.eq_none_or_eq_some
        (adjPort (viewOf w t i) [(jointTarget w.bound E (viewOf w t i)).1] o)
      · have hP : PrioG w.g (st w t i).pos (st w t j).pos
            (jointTarget w.bound E (viewOf w t i)).1 := by
          intro q hq hqb
          have h := (adjPort_viewOf_eq_some w hp t i _ hpv o q).2 ⟨hq, hlen, by rw [hend, hqb]⟩
          rw [hadj] at h
          cases h
        left
        exact ⟨Or.inr ⟨hxb, hP⟩, true, some o, by simp [jointStep, hc, he, ho, hoc, hadj]⟩
      · obtain ⟨hq, -, hq2⟩ := (adjPort_viewOf_eq_some w hp t i _ hpv o q).1 hadj
        have hxq : w.g.nbr (w.g.nbr (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1) q =
            (st w t j).pos := Option.some.inj (hq2.symm.trans hend)
        by_cases hlt : w.g.back (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1 < q
        · have hP : PrioG w.g (st w t i).pos (st w t j).pos
              (jointTarget w.bound E (viewOf w t i)).1 := by
            intro q' hq' hq'b
            have : q' = q := hp.2.2 _ q' q hq' hq (hq'b.trans hxq.symm)
            rw [this]; exact hlt
          left
          exact ⟨Or.inr ⟨hxb, hP⟩, true, some o,
            by simp [jointStep, hc, he, ho, hoc, hadj, hent, hlt]⟩
        · right
          refine ⟨fun h => ?_, hN, by simp [jointStep, hc, he, ho, hoc, hadj, hent, hlt]⟩
          rcases h with h | ⟨-, hP⟩
          · exact h hN
          · exact hlt (hP q hq hxq)

/-! ## The invariant of the synchronised phase -/

/-- Agent `i` acts in round `t` of the synchronised phase started in round `t0`: its transition
is `jointStep` on a memory with counter `t - t0` whose route port is valid. -/
abbrev JInvAt (w : CFInstance) (t0 t : ℕ) (i : Fin w.k) : Prop :=
  Active w t i ∧ ∃ E : Mem, tr w.bound (memAt w t i) (viewOf w t i) =
      jointStep w.bound E (viewOf w t i) ∧ E.cnt = t - t0 ∧ E.moved = false ∧
    RouteOK w.bound (w.g.deg (st w t i).pos) E ∧ E.mode = 5

/-- The two agents are on distinct nodes at the start of round `t`. -/
abbrev Dist (w : CFInstance) (t : ℕ) : Prop :=
  ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos

theorem jinv_of_mem (w : CFInstance) (hp : w.g.PortsOk) (hdeg : ∀ x, 0 < w.g.deg x)
    (t0 t : ℕ) (i : Fin w.k) (hact : Active w t i) (h5 : (memAt w t i).mode = 5)
    (hc : (memAt w t i).cnt = t - t0)
    (hG : Good w.bound (w.g.deg (st w t i).pos) (memAt w t i)) : JInvAt w t0 t i := by
  obtain ⟨u1, u2, -, -, -, -, -, -, u9⟩ := upd_field (memAt w t i) (viewOf w t i)
  exact ⟨hact, upd (memAt w t i) (viewOf w t i), tr_five _ _ _ h5, by rw [u2, hc], u9,
    good_upd _ _ _ _ (hdeg _) (fun x h => entry_lt w hp i t x h) hG, by rw [u1, h5]⟩

theorem jinv_start (w : CFInstance) (hdeg : ∀ x, 0 < w.g.deg x) (t0 : ℕ)
    (h0 : JointStart w t0) : ∀ i, JInvAt w t0 t0 i := by
  intro i
  obtain ⟨hact, h4, h3⟩ := h0 i
  refine ⟨hact, startJoint (upd (memAt w t0 i) (viewOf w t0 i)), tr_four _ _ _ h4 h3,
    by simp [startJoint], rfl, ?_, rfl⟩
  intro p r h
  exact nc_port_lt w.bound (w.g.deg (st w t0 i).pos) (hdeg _) _ _ _ _ (hdeg _) p r h

theorem cnt_two (a b : ℕ) (h : a ≤ b) : b - a + 1 + 1 = b + 2 - a := by omega

/-- **Two rounds of agent `i`** from an even round of the synchronised phase. -/
theorem agent_block (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2)
    (hdeg : ∀ x, 0 < w.g.deg x) (t0 t : ℕ) (ht0 : t0 ≤ t) (hev : (t - t0) % 2 = 0)
    (hlt : t - t0 < 2 * jointSteps w.bound) (i j : Fin w.k) (hij : j ≠ i)
    (hI : JInvAt w t0 t i) :
    ∃ p, p < w.g.deg (st w t i).pos ∧
      ((EvenMove w.g (st w t i).pos (st w t j).pos p ∧
          (st w (t + 1) i).pos = w.g.nbr (st w t i).pos p) ∨
        (¬ EvenMove w.g (st w t i).pos (st w t j).pos p ∧
          (st w (t + 1) i).pos = (st w t i).pos)) ∧
      ((OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos p ∧
          (st w (t + 2) i).pos = w.g.nbr (st w t i).pos p) ∨
        (¬ OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos p ∧
          (st w (t + 2) i).pos = (st w (t + 1) i).pos)) ∧
      JInvAt w t0 (t + 2) i := by
  obtain ⟨hact, E, hE, hcnt, hmov, hR, hmode⟩ := hI
  have hwake : w.wake i ≤ t := by unfold Active at hact; exact hact.1
  have hc : ¬ 2 * jointSteps w.bound ≤ E.cnt := by omega
  have he : E.cnt % 2 = 0 := by omega
  have hc1 : ¬ 2 * jointSteps w.bound ≤ E.cnt + 1 := by omega
  have ho1 : (E.cnt + 1) % 2 = 1 := by omega
  have hpv : (jointTarget w.bound E (viewOf w t i)).1 < w.g.deg (st w t i).pos :=
    target_lt w.bound _ E (viewOf w t i) (hdeg _) rfl (fun x h => entry_lt w hp i t x h) hR
  refine ⟨_, hpv, ?_⟩
  have hst1 := st_succ_active w t i hact
  have hmem1 := memAt_succ_active w t i hact
  rw [hE] at hst1 hmem1
  rcases even_agent w hp hk t i j hij E hc he hpv with ⟨hEv, A, C, hjs⟩ | ⟨hEv, hN, hjs⟩
  · -- phase A: the agent moved; in phase B it stays
    rw [hjs] at hst1 hmem1
    have hM : memAt w (t + 1) i = { (jointTarget w.bound E (viewOf w t i)).2 with
        cnt := E.cnt + 1, appr := A, movedA := true, p0 := C } := hmem1
    have hpos1 : (st w (t + 1) i).pos =
        w.g.nbr (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1 := by
      simp [hst1, applyAct, CFGraph.after, hpv]
    have hact1 : Active w (t + 1) i := And.intro (le_trans hwake (Nat.le_succ t)) (by simp [hst1, applyAct])
    have hM5 : (memAt w (t + 1) i).mode = 5 := by simp [hM, jt_mode, hmode]
    have hMc : (memAt w (t + 1) i).cnt = E.cnt + 1 := by simp [hM]
    have hMa : (memAt w (t + 1) i).movedA = true := by simp [hM]
    obtain ⟨u1, u2, -, -, -, -, u7, -, -⟩ :=
      upd_field (memAt w (t + 1) i) (viewOf w (t + 1) i)
    have hjs2 : jointStep w.bound (upd (memAt w (t + 1) i) (viewOf w (t + 1) i))
        (viewOf w (t + 1) i) =
        ({ upd (memAt w (t + 1) i) (viewOf w (t + 1) i) with
            cnt := (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)).cnt + 1 }, CFAction.stay) := by
      rw [js_odd w.bound (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)) (viewOf w (t + 1) i)
        (by rw [u2, hMc]; exact hc1) (by rw [u2, hMc]; exact ho1)]
      split
      · rename_i h
        exfalso
        simp [u7, hMa] at h
      · rfl
    have htr1 := tr_five w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) hM5
    have hst2 : st w (t + 2) i = _ := st_succ_active w (t + 1) i hact1
    have hmem2 : memAt w (t + 2) i = _ := memAt_succ_active w (t + 1) i hact1
    rw [htr1, hjs2] at hst2 hmem2
    have hpos2 : (st w (t + 2) i).pos = (st w (t + 1) i).pos := by simp [hst2, applyAct]
    have hRu : RouteOK w.bound (w.g.deg (st w (t + 1) i).pos)
        (upd (memAt w (t + 1) i) (viewOf w (t + 1) i)) :=
      good_upd _ _ _ _ (hdeg _) (fun x h => entry_lt w hp i (t + 1) x h)
        (by rw [hM]; exact good_of_jt _ _ E (viewOf w t i) _ rfl rfl rfl rfl)
    refine ⟨Or.inl ⟨hEv, hpos1⟩, Or.inr ⟨fun h => h.2.1 hEv, hpos2⟩, ?_⟩
    apply jinv_of_mem w hp hdeg t0 (t + 2) i
    · exact And.intro (by omega) (by simp [hst2, applyAct])
    · simp [hmem2, u1, hM5]
    · simp [hmem2, u2, hMc]; omega
    · rw [hmem2, hpos2]; exact Or.inr hRu
  · -- phase A: the agent stayed, the other in view
    rw [hjs] at hst1 hmem1
    have hM : memAt w (t + 1) i = { E with
        cnt := E.cnt + 1, appr := true, movedA := false, p0 := otherAt (viewOf w t i) } := hmem1
    have hpos1 : (st w (t + 1) i).pos = (st w t i).pos := by simp [hst1, applyAct]
    have hentry1 : (st w (t + 1) i).entry = (st w t i).entry := by simp [hst1, applyAct]
    have hact1 : Active w (t + 1) i := And.intro (le_trans hwake (Nat.le_succ t)) (by simp [hst1, applyAct])
    have hM5 : (memAt w (t + 1) i).mode = 5 := by simp [hM, hmode]
    have hMc : (memAt w (t + 1) i).cnt = E.cnt + 1 := by simp [hM]
    have hMmov : (memAt w (t + 1) i).moved = false := by simp [hM, hmov]
    have hMa : (memAt w (t + 1) i).appr = true := by simp [hM]
    have hMm : (memAt w (t + 1) i).movedA = false := by simp [hM]
    obtain ⟨o, ho⟩ : ∃ o, otherAt (viewOf w t i) = some o :=
      Option.isSome_iff_exists.1 ((otherAt_viewOf_isSome_iff w t i j hk hij).2 hN)
    have hMp : (memAt w (t + 1) i).p0 = some o := by simp [hM, ho]
    obtain ⟨hlen, hend⟩ := otherAt_viewOf_some w t i j hk hij o ho
    have htr1 : tr w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
        jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) := by
      rw [tr_five _ _ _ hM5, upd_not_moved _ _ hMmov]
    have hpp : (jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).1 =
        (jointTarget w.bound E (viewOf w t i)).1 := by
      rw [hM]
      exact jt_fst_congr _ _ _ _ _ rfl rfl rfl rfl
        (show w.g.deg (st w (t + 1) i).pos = w.g.deg (st w t i).pos by rw [hpos1]) hentry1
    have hocc0 : occAt (viewOf w (t + 1) i) o = true ↔ (st w (t + 1) j).pos = (st w t j).pos := by
      rw [occAt_viewOf_iff w (t + 1) i j hk hij o, hpos1, hend]
      constructor
      · rintro ⟨-, h⟩; exact (Option.some.inj h).symm
      · intro h; exact ⟨hlen, by rw [h]⟩
    have hocc1 : occAt (viewOf w (t + 1) i) [(jointTarget w.bound E (viewOf w t i)).1] = true ↔
        w.g.nbr (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1 =
          (st w (t + 1) j).pos := by
      rw [occAt_viewOf_iff w (t + 1) i j hk hij _, hpos1, endNode_one _ _ _ hpv]
      constructor
      · rintro ⟨-, h⟩; exact Option.some.inj h
      · intro h; exact ⟨by simp, by rw [h]⟩
    have hOdd : OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos
          (jointTarget w.bound E (viewOf w t i)).1 ↔
        (occAt (viewOf w (t + 1) i) o = true ∨
          occAt (viewOf w (t + 1) i) [(jointTarget w.bound E (viewOf w t i)).1] = false) := by
      constructor
      · rintro ⟨-, -, h | h⟩
        · exact Or.inl (hocc0.2 h)
        · right
          cases hx : occAt (viewOf w (t + 1) i) [(jointTarget w.bound E (viewOf w t i)).1] with
          | false => rfl
          | true => exact absurd (hocc1.1 hx) h
      · rintro (h | h)
        · exact ⟨hN, hEv, Or.inl (hocc0.1 h)⟩
        · refine ⟨hN, hEv, Or.inr (fun hx => ?_)⟩
          rw [hocc1.2 hx] at h
          cases h
    have hc_iff : ((memAt w (t + 1) i).appr && !(memAt w (t + 1) i).movedA &&
          (occAt (viewOf w (t + 1) i) ((memAt w (t + 1) i).p0.getD []) ||
            !(occAt (viewOf w (t + 1) i)
              [(jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).1]))) = true ↔
        OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos
          (jointTarget w.bound E (viewOf w t i)).1 := by
      rw [hMa, hMm, hMp, Option.getD_some, hpp, hOdd]
      cases occAt (viewOf w (t + 1) i) o <;>
        cases occAt (viewOf w (t + 1) i) [(jointTarget w.bound E (viewOf w t i)).1] <;> simp
    have hjs2 := js_odd w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)
      (by rw [hMc]; exact hc1) (by rw [hMc]; exact ho1)
    have hst2 : st w (t + 2) i = _ := st_succ_active w (t + 1) i hact1
    have hmem2 : memAt w (t + 2) i = _ := memAt_succ_active w (t + 1) i hact1
    rw [htr1] at hst2 hmem2
    refine ⟨Or.inr ⟨hEv, hpos1⟩, ?_⟩
    by_cases hOM : OddMove w.g (st w t i).pos (st w t j).pos (st w (t + 1) j).pos
        (jointTarget w.bound E (viewOf w t i)).1
    · have hjs3 : jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
          ({ (jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).2 with
              cnt := (memAt w (t + 1) i).cnt + 1 },
            CFAction.move (jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).1) := by
        rw [hjs2]
        split
        · rfl
        · rename_i h
          exact absurd (hc_iff.2 hOM) h
      rw [hjs3] at hst2 hmem2
      have hpos2 : (st w (t + 2) i).pos =
          w.g.nbr (st w t i).pos (jointTarget w.bound E (viewOf w t i)).1 := by
        rw [hst2]
        show w.g.after (st w (t + 1) i).pos
          (CFAction.move (jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).1) = _
        rw [hpp, hpos1]
        simp [CFGraph.after, hpv]
      refine ⟨Or.inl ⟨hOM, hpos2⟩, ?_⟩
      apply jinv_of_mem w hp hdeg t0 (t + 2) i
      · exact And.intro (le_trans hwake (Nat.le_add_right t 2)) (by rw [hst2]; rfl)
      · rw [hmem2]
        show (jointTarget w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i)).2.mode = 5
        rw [jt_mode, hM5]
      · rw [hmem2]
        show (memAt w (t + 1) i).cnt + 1 = t + 2 - t0
        rw [hMc, hcnt]; exact cnt_two t0 t ht0
      · rw [hmem2]
        exact good_of_jt _ _ (memAt w (t + 1) i) (viewOf w (t + 1) i) _ rfl rfl rfl rfl
    · have hjs3 : jointStep w.bound (memAt w (t + 1) i) (viewOf w (t + 1) i) =
          ({ memAt w (t + 1) i with cnt := (memAt w (t + 1) i).cnt + 1 }, CFAction.stay) := by
        rw [hjs2]
        split
        · rename_i h
          exact absurd (hc_iff.1 h) hOM
        · rfl
      rw [hjs3] at hst2 hmem2
      have hpos2 : (st w (t + 2) i).pos = (st w (t + 1) i).pos := by rw [hst2]; rfl
      refine ⟨Or.inr ⟨hOM, hpos2⟩, ?_⟩
      apply jinv_of_mem w hp hdeg t0 (t + 2) i
      · exact And.intro (le_trans hwake (Nat.le_add_right t 2)) (by rw [hst2]; rfl)
      · rw [hmem2]
        show (memAt w (t + 1) i).mode = 5
        exact hM5
      · rw [hmem2]
        show (memAt w (t + 1) i).cnt + 1 = t + 2 - t0
        rw [hMc, hcnt]; exact cnt_two t0 t ht0
      · rw [hmem2, hpos2, hpos1, hM]
        exact Or.inr hR

theorem other_exists (w : CFInstance) (hk : w.k = 2) (i : Fin w.k) : ∃ j : Fin w.k, j ≠ i := by
  by_cases h : i.val = 0
  · refine ⟨⟨1, by omega⟩, fun h' => ?_⟩
    rw [← h'] at h
    simp at h
  · refine ⟨⟨0, by omega⟩, fun h' => ?_⟩
    rw [← h'] at h
    simp at h

/-- **Two rounds of both agents**: apart after each, and the invariant two rounds later. -/
theorem block (w : CFInstance) (hp : w.g.PortsOk) (hk : w.k = 2) (hdeg : ∀ x, 0 < w.g.deg x)
    (t0 t : ℕ) (ht0 : t0 ≤ t) (hev : (t - t0) % 2 = 0) (hlt : t - t0 < 2 * jointSteps w.bound)
    (hI : ∀ i, JInvAt w t0 t i) (hD : Dist w t) :
    Dist w (t + 1) ∧ Dist w (t + 2) ∧ ∀ i, JInvAt w t0 (t + 2) i := by
  have key : ∀ i j : Fin w.k, i ≠ j → (st w (t + 1) i).pos ≠ (st w (t + 1) j).pos ∧
      (st w (t + 2) i).pos ≠ (st w (t + 2) j).pos := by
    intro i j hij
    obtain ⟨pa, hpa, ha1, ha2, -⟩ :=
      agent_block w hp hk hdeg t0 t ht0 hev hlt i j (Ne.symm hij) (hI i)
    obtain ⟨pb, hpb, hb1, hb2, -⟩ := agent_block w hp hk hdeg t0 t ht0 hev hlt j i hij (hI j)
    exact block_safe w.g hp _ _ (hD i j hij) pa pb hpa hpb _ _ _ _ ha1 hb1 ha2 hb2
  refine ⟨fun i j h => (key i j h).1, fun i j h => (key i j h).2, fun i => ?_⟩
  obtain ⟨j, hj⟩ := other_exists w hk i
  obtain ⟨-, -, -, -, h⟩ := agent_block w hp hk hdeg t0 t ht0 hev hlt i j hj (hI i)
  exact h

/-- After the common stop the agents do not move. -/
theorem freeze (w : CFInstance) (t0 T : ℕ) (hT : ∀ i, JInvAt w t0 T i)
    (hc : T - t0 = 2 * jointSteps w.bound) :
    ∀ s i, (st w (T + s) i).pos = (st w T i).pos := by
  have h1 : ∀ i, (st w (T + 1) i).pos = (st w T i).pos ∧ (st w (T + 1) i).stopped = true := by
    intro i
    obtain ⟨hact, E, hE, hcnt, -, -, -⟩ := hT i
    have hst := st_succ_active w T i hact
    rw [hE, js_stop w.bound E (viewOf w T i) (by omega)] at hst
    simp [hst, applyAct]
  have h2 : ∀ s i, st w (T + 1 + s) i = st w (T + 1) i := by
    intro s
    induction s with
    | zero => intro i; rfl
    | succ s ih =>
      intro i
      have hna : ¬ Active w (T + 1 + s) i := by
        intro ha
        unfold Active at ha
        rw [ih i, (h1 i).2] at ha
        simp at ha
      rw [← ih i]
      exact st_succ_idle w (T + 1 + s) i hna
  intro s i
  cases s with
  | zero => rfl
  | succ s =>
    have e : T + (s + 1) = T + 1 + s := by omega
    rw [e, h2 s i, (h1 i).1]

theorem deg_pos' (g : CFGraph) (hc : g.Connected) (hn : 2 ≤ g.n) (x : Fin g.n) :
    0 < g.deg x := by
  have hlt : (if x.val = 0 then 1 else 0) < g.n := by split <;> omega
  have hy : (⟨if x.val = 0 then 1 else 0, hlt⟩ : Fin g.n) ≠ x := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    split at this <;> omega
  obtain ⟨w, hw⟩ := hc x ⟨if x.val = 0 then 1 else 0, hlt⟩
  cases w with
  | nil => exact absurd (Option.some.inj (show some x = some _ from hw)).symm hy
  | cons p ps =>
    by_contra h0
    have hp : ¬ p < g.deg x := by omega
    simp [CFGraph.endNode, CFGraph.walkEnd, hp] at hw

/-- **The synchronised phase never collides**: if both agents start it in round `t0` on distinct
nodes, they are on distinct nodes at the start of every later round. -/
theorem r2_noCollision_joint (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (t0 : ℕ)
    (h0 : JointStart w t0) (hd : ∀ i j : Fin w.k, i ≠ j → (st w t0 i).pos ≠ (st w t0 j).pos) :
    ∀ t, t0 ≤ t → ∀ i j : Fin w.k, i ≠ j → (st w t i).pos ≠ (st w t j).pos := by
  obtain ⟨hp, hcon, -, hteam, -⟩ := hw
  obtain ⟨hk, h3n⟩ : w.k = 2 ∧ 3 ≤ w.g.n := hteam
  have hdeg : ∀ x, 0 < w.g.deg x := deg_pos' w.g hcon (by omega)
  have hI0 : ∀ i, JInvAt w t0 t0 i := jinv_start w hdeg t0 h0
  have hmain : ∀ m, m ≤ jointSteps w.bound →
      (∀ i, JInvAt w t0 (t0 + 2 * m) i) ∧ Dist w (t0 + 2 * m) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.mul_zero, Nat.add_zero]
      exact ⟨hI0, hd⟩
    | succ m ih =>
      intro hm
      obtain ⟨hI, hD⟩ := ih (by omega)
      obtain ⟨-, hD2, hI2⟩ :=
        block w hp hk hdeg t0 (t0 + 2 * m) (by omega) (by omega) (by omega) hI hD
      rw [show t0 + 2 * (m + 1) = t0 + 2 * m + 2 by ring]
      exact ⟨hI2, hD2⟩
  have hodd : ∀ m, m < jointSteps w.bound → Dist w (t0 + 2 * m + 1) := by
    intro m hm
    obtain ⟨hI, hD⟩ := hmain m hm.le
    exact (block w hp hk hdeg t0 (t0 + 2 * m) (by omega) (by omega) (by omega) hI hD).1
  have hT := hmain (jointSteps w.bound) le_rfl
  have hfin := freeze w t0 (t0 + 2 * jointSteps w.bound) hT.1 (by omega)
  intro t ht i j hij
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' (t - t0)
  · by_cases hmJ : m ≤ jointSteps w.bound
    · have e : t = t0 + 2 * m := by omega
      rw [e]; exact (hmain m hmJ).2 i j hij
    · obtain ⟨s, hs⟩ : ∃ s, t = t0 + 2 * jointSteps w.bound + s :=
        ⟨t - (t0 + 2 * jointSteps w.bound), by omega⟩
      rw [hs, hfin s i, hfin s j]; exact hT.2 i j hij
  · by_cases hmJ : m < jointSteps w.bound
    · have e : t = t0 + 2 * m + 1 := by omega
      rw [e]; exact hodd m hmJ i j hij
    · obtain ⟨s, hs⟩ : ∃ s, t = t0 + 2 * jointSteps w.bound + s :=
        ⟨t - (t0 + 2 * jointSteps w.bound), by omega⟩
      rw [hs, hfin s i, hfin s j]; exact hT.2 i j hij

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Joint
