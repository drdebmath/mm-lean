module

public import MobilityMatters.Papers.IgnoranceRInvariants
public import MobilityMatters.Assemble.BlackHole

@[expose] public section

/-!
# Ignorance-R: at most `8 n²` moves (`proof/bhs-ignorance-repair.md`, §4.6)

The moves are **prepaid**.  The budget of a configuration (`budget`) is

* for every entry of the directory, `(2 − req)` times the length of its two paths (the walk to
  the node and the walk home of each agent that took a request);
* twice the number of ports, at the visited nodes, that are no longer unexplored (the two
  halves of each cautious step);
* `2 (n − 2)` for every visited node other than the home base (the walk of its registrar to the
  home base and back);

and each agent still owes the moves of its current walks (`pendCost`).  Every event keeps
`moves + Σ pendCost ≤ budget` (`cost_step`), and `budget ≤ 8 n²` on every configuration that
satisfies the invariant (`budget_le`).  So at most `8 n²` moves are made, at every instant
(`moves_le`), whatever the team.
-/

namespace MobilityMatters.Papers.IgnoranceR

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel
open MobilityMatters.Assemble.BlackHole
open Classical

/-! ## The budget and the debts -/

section Defs

variable {V : Type*} {D k : ℕ} (G : PortGraph V D) (h : V) (n : ℕ)

/-- The moves an agent still owes for its current walks. -/
def pendCost (s : RState D) : ℕ :=
  match s.mode with
  | .W => 0
  | .GO => s.todo.length + s.bwd.length
  | .RET => s.todo.length + s.bwd.length
  | .X => s.bwd.length
  | .OUT => 1 + s.bwd.length
  | .BACK => s.bwd.length
  | .BACKNEW => s.fwd.length + 2 * s.bwd.length
  | .REG => s.todo.length + s.fwd.length + s.bwd.length
  | .HOME => s.todo.length

/-- The cost of an entry: its two paths, once for every request taken. -/
def entryCost (e : Entry D) : ℕ := (2 - e.req) * (e.fwd.length + e.bwd.length)

/-- The budget of the directory. -/
def dirCost (d : List (Entry D)) : ℕ := (d.map entryCost).sum

/-- The number of ports of `x` that are no longer unexplored. -/
noncomputable def touched (x : V) (β : RBoard D) : ℕ :=
  (Finset.univ.filter (fun p : Fin D => p.val < G.degree x ∧ β.port p ≠ .unexplored)).card

/-- The budget of one whiteboard. -/
noncomputable def nodeCost (x : V) (β : RBoard D) : ℕ :=
  2 * touched G x β + (if x ≠ h ∧ β.visited = true then 2 * (n - 2) else 0)

/-- The budget of a configuration. -/
noncomputable def budget [Fintype V] (B : V → RBoard D) : ℕ :=
  dirCost (B h).dir + ∑ x, nodeCost G h n x (B x)

/-- The total debt of the agents. -/
def pendTotal (S : Fin k → RState D) : ℕ := ∑ j, pendCost (S j)

end Defs

/-! ## Sums with one term changed -/

section Sums

lemma sum_update_add {ι α : Type*} [Fintype ι] [DecidableEq ι] (f : ι → α) (g : ι → α → ℕ)
    (i : ι) (a : α) :
    ∑ j, g j (Function.update f i a j) + g i (f i) = ∑ j, g j (f j) + g i a := by
  have h1 : ∑ j, g j (Function.update f i a j) = g i a + ∑ j ∈ Finset.univ.erase i, g j (f j) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ j, g j (f j) = g i (f i) + ∑ j ∈ Finset.univ.erase i, g j (f j) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  omega

lemma sum_map_set {α : Type*} (f : α → ℕ) (l : List α) (j : ℕ) (hj : j < l.length) (x : α) :
    ((l.set j x).map f).sum + f l[j] = (l.map f).sum + f x := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simp; omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih j (by simpa using hj)
      omega

end Sums

/-! ## Moves -/

section Moves

variable {V : Type*} {D k : ℕ} {S W : Type*}

lemma movesBefore_succ (N : Net V D) (b h : V) (P : Protocol S W D) (σ : ℕ → Fin k × Bool)
    (t : ℕ) :
    movesBefore N b h P σ (t + 1) = movesBefore N b h P σ t +
      (if IsMove (run N b h P σ t) (run N b h P σ (t + 1)) (σ t).1 then 1 else 0) := by
  unfold movesBefore
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hm
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

end Moves

/-! ## The budget of one whiteboard -/

section NodeCost

variable {V : Type*} {D : ℕ} {G : PortGraph V D} {h : V} {n : ℕ}

lemma nodeCost_mono {x : V} {β β' : RBoard D} (hv : β'.visited = β.visited)
    (hp : ∀ r, β.port r ≠ .unexplored → β'.port r ≠ .unexplored) :
    nodeCost G h n x β ≤ nodeCost G h n x β' := by
  unfold nodeCost touched
  rw [hv]
  have : (Finset.univ.filter (fun p : Fin D => p.val < G.degree x ∧ β.port p ≠ .unexplored)).card
      ≤ (Finset.univ.filter (fun p : Fin D => p.val < G.degree x ∧ β'.port p ≠ .unexplored)).card := by
    apply Finset.card_le_card
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, hp r hr.2⟩
  omega

lemma touched_setPort_new {x : V} {β : RBoard D} {p : Fin D} {st : PState}
    (hpd : p.val < G.degree x) (hpu : β.port p = .unexplored) (hst : st ≠ .unexplored) :
    touched G x (setPort β p st) = touched G x β + 1 := by
  unfold touched
  have : (Finset.univ.filter (fun r : Fin D => r.val < G.degree x ∧
      (setPort β p st).port r ≠ .unexplored)) =
      insert p (Finset.univ.filter (fun r : Fin D => r.val < G.degree x ∧ β.port r ≠ .unexplored)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, setPort_port]
    by_cases hr : r = p
    · subst hr; simp [hpd, hst]
    · simp [hr]
  rw [this, Finset.card_insert_of_notMem (by simp [hpu])]

lemma nodeCost_setPort_new {x : V} {β : RBoard D} {p : Fin D} {st : PState}
    (hpd : p.val < G.degree x) (hpu : β.port p = .unexplored) (hst : st ≠ .unexplored) :
    nodeCost G h n x (setPort β p st) = nodeCost G h n x β + 2 := by
  unfold nodeCost
  rw [touched_setPort_new hpd hpu hst]
  change 2 * (touched G x β + 1) + (if x ≠ h ∧ β.visited = true then 2 * (n - 2) else 0) = _
  ring

lemma nodeCost_setPort_le {x : V} {β : RBoard D} {p : Fin D} {st : PState}
    (hst : st ≠ .unexplored) : nodeCost G h n x β ≤ nodeCost G h n x (setPort β p st) := by
  refine nodeCost_mono rfl (fun r hr => ?_)
  rw [setPort_port]
  split_ifs
  · exact hst
  · exact hr

lemma nodeCost_blank (x : V) : nodeCost G h n x (blank D) = 0 := by
  simp [nodeCost, touched, blank]

lemma nodeCost_newBoard {v : V} {q : Fin D} (hq : q.val < G.degree v) (hvh : v ≠ h) :
    nodeCost G h n v (newBoard q) = 2 + 2 * (n - 2) := by
  unfold nodeCost touched
  have : (Finset.univ.filter (fun r : Fin D => r.val < G.degree v ∧
      (newBoard q).port r ≠ .unexplored)) = {q} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, newBoard,
      Function.update_apply]
    by_cases hr : r = q
    · subst hr; simp [hq]
    · simp [hr]
  rw [this]
  simp [newBoard, hvh]

lemma nodeCost_dir {x : V} {β : RBoard D} (d : List (Entry D)) :
    nodeCost G h n x { β with dir := d } = nodeCost G h n x β := rfl

lemma nodeCost_homeInit : nodeCost G h n h (homeInit D) = 0 := by
  simp [nodeCost, touched, homeInit]

end NodeCost

/-! ## The budget of the directory -/

section DirCost

variable {D : ℕ}

lemma dirCost_append_new (d : List (Entry D)) (f b : List (Fin D)) :
    dirCost (d ++ [⟨f, b, 2⟩]) = dirCost d := by
  simp [dirCost, entryCost]

lemma dirCost_take {d : List (Entry D)} {j : ℕ} (hj : j < d.length) {e : Entry D}
    (hje : d[j] = e) (h1 : 0 < e.req) (h2 : e.req ≤ 2) :
    dirCost (d.set j { e with req := e.req - 1 }) = dirCost d + (e.fwd.length + e.bwd.length) := by
  have := sum_map_set entryCost d j hj { e with req := e.req - 1 }
  unfold dirCost
  rw [hje] at this
  have h3 : entryCost { e with req := e.req - 1 } = entryCost e + (e.fwd.length + e.bwd.length) := by
    simp only [entryCost]
    have : 2 - (e.req - 1) = (2 - e.req) + 1 := by omega
    rw [this, Nat.add_mul, one_mul]
  omega

end DirCost

/-! ## The step lemma for the budget -/

section CostStep

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

/-- The prepaid inequality for one event of the agent `i`. -/
def CostOK (G : PortGraph V D) (h : V) (n : ℕ) (c c' : Config V (RState D) (RBoard D) D k)
    (i : Fin k) : Prop :=
  (if IsMove c c' i then 1 else 0) + pendTotal c'.state + budget G h n c.board ≤
    pendTotal c.state + budget G h n c'.board

lemma cost_actStep_of {s' : RState D} {nb : RBoard D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', nb, a))
    (hs : c.status i = .here)
    (hc : (if ∃ p, afterAct (net G) (c.pos i) a = .transit p then 1 else 0) + pendCost s' +
        dirCost (c.board h).dir + nodeCost G h n (c.pos i) (c.board (c.pos i)) ≤
      pendCost (c.state i) + dirCost (Function.update c.board (c.pos i) nb h).dir +
        nodeCost G h n (c.pos i) nb) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  unfold CostOK actStep
  rw [hr]
  dsimp only
  simp only [IsMove, hs, Function.update_self, true_and]
  have h1 := sum_update_add c.state (fun _ s => pendCost s) i s'
  have h2 := sum_update_add c.board (fun y β => nodeCost G h n y β) (c.pos i) nb
  unfold pendTotal budget
  omega

lemma cost_actStep_silent {s' : RState D} {a : Action D}
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) = (s', c.board (c.pos i), a))
    (hs : c.status i = .here)
    (hc : (if ∃ p, afterAct (net G) (c.pos i) a = .transit p then 1 else 0) + pendCost s' ≤
      pendCost (c.state i)) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  refine cost_actStep_of hr hs ?_
  rw [Function.update_eq_self]
  omega

lemma mv_go {x : V} {t : Fin D} (ht : t.val < G.degree x) :
    (if ∃ p, afterAct (net G) x (.go t) = .transit p then 1 else 0) = 1 := by
  rw [afterAct_go ht]; simp

lemma mv_wait {x : V} :
    (if ∃ p, afterAct (net G) x (.wait : Action D) = .transit p then 1 else 0) = 0 := by
  simp

lemma mv_stop {x : V} {out : List (Fin D)} :
    (if ∃ p, afterAct (net G) x (.stop out) = .transit p then 1 else 0) = 0 := by
  simp

end CostStep

/-! ## Every event keeps the prepaid inequality -/

section CostRows

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}
variable {c : Config V (RState D) (RBoard D) D k} {i : Fin k}

lemma cost_act_W_vis (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .W)
    (hv : (c.board (c.pos i)).visited = true) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  have hpos : c.pos i = h := hA.1
  rw [hpos] at hv
  have hp0 : pendCost (c.state i) = 0 := by simp [pendCost, hm]
  by_cases hlen : (c.board h).dir.length = n - 1
  · refine cost_actStep_silent (s' := c.state i) (a := .stop (walkOf (c.board h).dir)) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen]
    · rw [mv_stop]; omega
  · cases ht : takeReq (c.board h).dir with
    | none =>
      refine cost_actStep_silent (s' := c.state i) (a := .wait) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen, ht]
      · rw [mv_wait]; omega
    | some r =>
      obtain ⟨e, d'⟩ := r
      obtain ⟨j₀, hj₀, hje, hreq, hd'⟩ := takeReq_some ht
      have heh : e ∈ (c.board h).dir := hje ▸ List.getElem_mem hj₀
      obtain ⟨-, -, -, -, -, -, hreq2⟩ := hI.g.entries e heh
      set s' : RState D := { c.state i with mode := .GO, fwd := e.fwd, bwd := e.bwd, todo := e.fwd }
      refine cost_actStep_of (s' := s') (nb := { c.board h with dir := d' }) (a := .wait) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hpos, hv, hlen, ht, s']
      · have h1 : dirCost (Function.update c.board (c.pos i) { c.board h with dir := d' } h).dir =
            dirCost (c.board h).dir + (e.fwd.length + e.bwd.length) := by
          rw [hpos, Function.update_self, hd']; exact dirCost_take hj₀ hje hreq hreq2
        have h2 : nodeCost G h n (c.pos i) { c.board h with dir := d' } =
            nodeCost G h n (c.pos i) (c.board (c.pos i)) := by
          rw [hpos]; rfl
        have h3 : pendCost s' = e.fwd.length + e.bwd.length := by simp [s', pendCost]
        rw [mv_wait, h1, h2, h3, hp0]
        omega

lemma cost_act_W (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (hs : c.status i = .here) (hm : (c.state i).mode = .W) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hpos : c.pos i = h := by
    have hA := hI.ag i
    simp only [AgOK, hm] at hA
    exact hA.1
  by_cases hv : (c.board h).visited = true
  · exact cost_act_W_vis hI hs hm (hpos ▸ hv)
  · have hv' : (c.board h).visited = false := by simpa using hv
    set c₁ : Config V (RState D) (RBoard D) D k :=
      { c with board := Function.update c.board h (homeInit D) } with hc₁
    have heq : actStep (net G) (ignoranceR n D) c i = actStep (net G) (ignoranceR n D) c₁ i := by
      have hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
          (ignoranceR n D).act (c₁.state i) (viewOf (net G) c₁ i) := by
        simp only [ignoranceR, viewOf, c₁, hpos, Function.update_self]
        exact actR_W_unvisited hm hv' _ _
      unfold actStep
      rw [← hr]
      simp [c₁, hpos]
    have hb : budget G h n c₁.board = budget G h n c.board := by
      have hblank := hI.g.blank h hv'
      have h2 := sum_update_add c.board (fun y β => nodeCost G h n y β) h (homeInit D)
      simp only [budget, c₁, Function.update_self]
      rw [hblank, nodeCost_blank, nodeCost_homeInit] at h2
      rw [hblank]
      have h3 : dirCost (homeInit D).dir = 0 := by simp [homeInit, dirCost, entryCost]
      have h4 : dirCost (blank D).dir = 0 := by simp [blank, dirCost]
      omega
    have h1 := cost_act_W_vis (n := n) (inv_homeInit hhb hI hv') hs hm
      (by simp [c₁, hpos, homeInit])
    rw [heq]
    unfold CostOK at h1 ⊢
    have hmv : IsMove c (actStep (net G) (ignoranceR n D) c₁ i) i ↔
        IsMove c₁ (actStep (net G) (ignoranceR n D) c₁ i) i := Iff.rfl
    rw [hb] at h1
    exact h1

lemma cost_act_walk (hs : c.status i = .here) {t : Fin D} {ts : List (Fin D)}
    (ht : (c.state i).todo = t :: ts) (htd : t.val < G.degree (c.pos i))
    (hr : (ignoranceR n D).act (c.state i) (viewOf (net G) c i) =
      ({ c.state i with todo := ts }, c.board (c.pos i), .go t))
    (hmode : (c.state i).mode = .GO ∨ (c.state i).mode = .RET ∨ (c.state i).mode = .REG ∨
      (c.state i).mode = .HOME) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  refine cost_actStep_silent hr hs ?_
  rw [mv_go htd]
  rcases hmode with hm | hm | hm | hm <;> simp [pendCost, hm, ht] <;> omega

lemma cost_act_GO (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .GO) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, -⟩ := walkOK_next hsf hw
    exact cost_act_walk hs ht htd (by simp [ignoranceR, viewOf, actR, hm, ht]) (Or.inl hm)
  | nil =>
    refine cost_actStep_silent (s' := { c.state i with mode := .X }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [mv_wait]; simp [pendCost, hm, ht]

lemma cost_act_RET (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .RET) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, hw⟩ := hA
  obtain ⟨u, hsf, -, -⟩ := hI.g.entry_of hin
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, -⟩ := walkOK_next hsf hw
    exact cost_act_walk hs ht htd (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inl hm))
  | nil =>
    refine cost_actStep_silent (s' := { c.state i with mode := .X }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [mv_wait]; simp [pendCost, hm, ht]

lemma cost_act_X (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .X) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hp0 : pendCost (c.state i) = (c.state i).bwd.length := by simp [pendCost, hm]
  cases hp : firstUnexp (G.degree (c.pos i)) (c.board (c.pos i)).port with
  | none =>
    refine cost_actStep_silent (s' := { c.state i with mode := .HOME, todo := (c.state i).bwd })
      (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hp]
    · rw [mv_wait, hp0]; simp [pendCost]
  | some p =>
    obtain ⟨hpd, hpu⟩ := firstUnexp_some hp
    refine cost_actStep_of (s' := { c.state i with mode := .OUT, p := some p })
      (nb := setPort (c.board (c.pos i)) p .dangerous) (a := .go p) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, hp]
    · rw [mv_go hpd, update_dir_of (by simp), nodeCost_setPort_new hpd hpu (by simp), hp0]
      simp only [pendCost]
      omega

lemma cost_act_OUT (hn : n = Fintype.card V) (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .OUT) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hst⟩ := hA
  rcases hst with ⟨h1, -⟩ | ⟨-, hpos, hen⟩ | ⟨h3, -⟩
  · cases h1
  · have hp0 : pendCost (c.state i) = 1 + (c.state i).bwd.length := by simp [pendCost, hm]
    have hq : (G.rev u p).val < G.degree (c.pos i) := hpos ▸ G.rev_valid u p hpu
    by_cases hvv : (c.board (c.pos i)).visited = true
    · refine cost_actStep_of (s' := { c.state i with mode := .BACK })
        (nb := setPort (c.board (c.pos i)) (G.rev u p) .explored) (a := .go (G.rev u p)) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hen, hvv]
      · rw [mv_go hq, update_dir_of (by simp), hp0]
        have := nodeCost_setPort_le (G := G) (h := h) (n := n) (x := c.pos i)
          (β := c.board (c.pos i)) (p := G.rev u p) (st := .explored) (by simp)
        simp only [pendCost]
        omega
    · have hvv' : (c.board (c.pos i)).visited = false := by simpa using hvv
      obtain ⟨u', hsf, -, -, hlf, hlb⟩ := hg.entry_of hin
      obtain ⟨e₀, he₀, -⟩ := id hin
      have hhv : (c.board h).visited = true := hg.home_visited he₀
      have hvh : c.pos i ≠ h := by rintro hvh; rw [hvh, hhv] at hvv'; cases hvv'
      have hm1 := hg.dir_length_le
      rw [← hn] at hm1
      refine cost_actStep_of (s' := { c.state i with mode := .BACKNEW, q := some (G.rev u p) })
        (nb := newBoard (G.rev u p)) (a := .go (G.rev u p)) ?_ hs ?_
      · simp [ignoranceR, viewOf, actR, hm, hen, hvv']
      · rw [mv_go hq, update_dir_of (by simp [newBoard, hg.blank _ hvv', blank]), hp0,
          hg.blank _ hvv', nodeCost_blank, nodeCost_newBoard hq hvh]
        simp only [pendCost]
        omega
  · cases h3

lemma cost_act_BACK (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .BACK) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨-, p, u, hp, -, -, -, -, -⟩ := hA
  refine cost_actStep_of (s' := { c.state i with mode := .X })
    (nb := setPort (c.board (c.pos i)) p .explored) (a := .wait) ?_ hs ?_
  · simp [ignoranceR, viewOf, actR, hm, hp, markExplored]
  · rw [mv_wait, update_dir_of (by simp)]
    have := nodeCost_setPort_le (G := G) (h := h) (n := n) (x := c.pos i)
      (β := c.board (c.pos i)) (p := p) (st := .explored) (by simp)
    simp only [pendCost, hm]
    omega

lemma cost_act_BACKNEW (hI : Inv G b h c) (hs : c.status i = .here)
    (hm : (c.state i).mode = .BACKNEW) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨-, p, u, hp, -, -, -, -, -, -⟩ := hA
  refine cost_actStep_of (s' := { c.state i with mode := .REG, todo := (c.state i).bwd })
    (nb := setPort (c.board (c.pos i)) p .explored) (a := .wait) ?_ hs ?_
  · simp [ignoranceR, viewOf, actR, hm, hp, markExplored]
  · rw [mv_wait, update_dir_of (by simp)]
    have := nodeCost_setPort_le (G := G) (h := h) (n := n) (x := c.pos i)
      (β := c.board (c.pos i)) (p := p) (st := .explored) (by simp)
    simp only [pendCost, hm]
    omega

lemma cost_act_REG (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .REG) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, p, u, hp, hf, hpu, hnb, hvis, hq, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, -⟩ := walkOK_next hsb hw
    exact cost_act_walk hs ht htd (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inr (Or.inl hm)))
  | nil =>
    rw [ht] at hw
    have hposh : c.pos i = h := (safeP_unique hsb (walkOK_done hw)).symm
    refine cost_actStep_of (s' := { c.state i with mode := .RET, todo := (c.state i).fwd })
      (nb := { c.board (c.pos i) with dir := (c.board (c.pos i)).dir ++ [newEntry (c.state i)] })
      (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [mv_wait, hposh, Function.update_self, nodeCost_dir]
      simp only [newEntry]
      rw [dirCost_append_new]
      simp [pendCost, hm, ht]
      exact le_rfl

lemma cost_act_HOME (hI : Inv G b h c) (hs : c.status i = .here) (hm : (c.state i).mode = .HOME) :
    CostOK G h n c (actStep (net G) (ignoranceR n D) c i) i := by
  have hg := hI.g
  have hA := hI.ag i
  simp only [AgOK, hm, hs] at hA
  obtain ⟨hin, u, hf, -, hw⟩ := hA
  obtain ⟨u', hsf, hsb, -⟩ := hg.entry_of hin
  have hu : u' = u := safeP_unique hsf hf
  subst hu
  cases ht : (c.state i).todo with
  | cons t ts =>
    rw [ht] at hw
    obtain ⟨htd, -⟩ := walkOK_next hsb hw
    exact cost_act_walk hs ht htd (by simp [ignoranceR, viewOf, actR, hm, ht])
      (Or.inr (Or.inr (Or.inr hm)))
  | nil =>
    refine cost_actStep_silent (s' := { c.state i with mode := .W }) (a := .wait) ?_ hs ?_
    · simp [ignoranceR, viewOf, actR, hm, ht]
    · rw [mv_wait]; simp [pendCost]

/-- **Every event keeps the prepaid inequality.** -/
theorem cost_step (hn : n = Fintype.card V) (hhb : h ≠ b) (hI : Inv G b h c)
    (e : Fin k × Bool) : CostOK G h n c (step (net G) b (ignoranceR n D) c e) e.1 := by
  obtain ⟨i, x⟩ := e
  have hsame : CostOK G h n c c i := by
    unfold CostOK
    have : ¬ IsMove c c i := by
      rintro ⟨h1, p, h2⟩; rw [h1] at h2; cases h2
    simp only [this, ↓reduceIte]; omega
  cases x with
  | false => simpa using hsame
  | true =>
    cases hs : c.status i with
    | here =>
      rw [step_here _ _ _ c i hs]
      cases hm : (c.state i).mode
      · exact cost_act_W hn hhb hI hs hm
      · exact cost_act_GO hI hs hm
      · exact cost_act_X hI hs hm
      · exact cost_act_OUT hn hI hs hm
      · exact cost_act_BACK hI hs hm
      · exact cost_act_BACKNEW hI hs hm
      · exact cost_act_REG hI hs hm
      · exact cost_act_RET hI hs hm
      · exact cost_act_HOME hI hs hm
    | transit p =>
      rw [step_transit _ _ _ c i p hs]
      unfold CostOK
      have hnm : ¬ IsMove c (arriveStep (net G) b c i p) i := by
        rintro ⟨h1, -⟩; rw [hs] at h1; cases h1
      simp only [hnm, ↓reduceIte]
      unfold arriveStep
      split_ifs <;> simp [pendTotal, budget]
    | dead => rw [step_dead _ _ _ c i hs]; exact hsame
    | done o => rw [step_done _ _ _ c i o hs]; exact hsame

end CostRows

/-! ## The bound -/

section Bound

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] {D k : ℕ} {G : PortGraph V D} {b h : V} {n : ℕ}

/-- **A node of a simple graph has at most `n − 1` ports.** -/
lemma card_ports_le (hG : NoLoops G) (x : V) :
    (Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).card ≤ Fintype.card V - 1 := by
  have h1 : ((Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).image (G.nbr x)) ⊆
      (Finset.univ : Finset V).erase x := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_erase.mpr ⟨hG x p hp, Finset.mem_univ _⟩
  have h2 : ((Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).image (G.nbr x)).card =
      (Finset.univ.filter (fun p : Fin D => p.val < G.degree x)).card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    by_contra hne
    exact G.nbr_inj x p q hp hq hne hpq
  have h3 := Finset.card_le_card h1
  rw [h2, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at h3
  exact h3

lemma touched_le (hG : NoLoops G) (x : V) (β : RBoard D) :
    touched G x β ≤ Fintype.card V - 1 := by
  refine le_trans (Finset.card_le_card ?_) (card_ports_le hG x)
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hp.1

lemma nodeCost_le (hG : NoLoops G) (hn : n = Fintype.card V) (x : V) (β : RBoard D) :
    nodeCost G h n x β ≤ 4 * n := by
  have := touched_le hG x β
  unfold nodeCost
  split_ifs <;> omega

lemma dirCost_le (hn : n = Fintype.card V) {c : Config V (RState D) (RBoard D) D k}
    (hI : Inv G b h c) : dirCost (c.board h).dir ≤ 4 * n * n := by
  have hm := hI.g.dir_length_le
  rw [← hn] at hm
  have hle : ∀ x ∈ (c.board h).dir.map entryCost, x ≤ 4 * n := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨-, -, -, -, h4, h5, -⟩ := hI.g.entries e he
    unfold entryCost
    have : 2 - e.req ≤ 2 := Nat.sub_le _ _
    calc (2 - e.req) * (e.fwd.length + e.bwd.length) ≤ 2 * (e.fwd.length + e.bwd.length) :=
          Nat.mul_le_mul_right _ this
      _ ≤ 4 * n := by omega
  have := List.sum_le_length_nsmul _ _ hle
  rw [List.length_map, smul_eq_mul] at this
  unfold dirCost
  calc ((c.board h).dir.map entryCost).sum ≤ (c.board h).dir.length * (4 * n) := this
    _ ≤ n * (4 * n) := Nat.mul_le_mul_right _ (by omega)
    _ = 4 * n * n := by ring

/-- **The budget is at most `8 n²`.** -/
theorem budget_le (hG : NoLoops G) (hn : n = Fintype.card V)
    {c : Config V (RState D) (RBoard D) D k} (hI : Inv G b h c) :
    budget G h n c.board ≤ 8 * n ^ 2 := by
  have h1 := dirCost_le hn hI
  have h2 : ∑ x, nodeCost G h n x (c.board x) ≤ n * (4 * n) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset V) (fun x => nodeCost G h n x (c.board x))
      (4 * n) (fun x _ => nodeCost_le hG hn x (c.board x))
    rw [Finset.card_univ, ← hn, smul_eq_mul] at this
    exact this
  unfold budget
  nlinarith

/-- **The prepaid inequality along a run.** -/
theorem moves_pend_le (hn : n = Fintype.card V) (hhb : h ≠ b) (σ : ℕ → Fin k × Bool) (t : ℕ) :
    movesBefore (net G) b h (ignoranceR n D) σ t +
        pendTotal (run (net G) b h (ignoranceR n D) σ t).state ≤
      budget G h n (run (net G) b h (ignoranceR n D) σ t).board := by
  induction t with
  | zero =>
    have : movesBefore (net G) b h (ignoranceR n D) σ 0 = 0 := by simp [movesBefore]
    rw [this]
    simp [pendTotal, run, BlackHoleModel.init, ignoranceR, initState, pendCost]
  | succ t ih =>
    have hc := cost_step hn hhb (inv_run (G := G) (D := D) hn hhb σ t) (σ t)
    unfold CostOK at hc
    rw [movesBefore_succ]
    change _ + (if IsMove (run (net G) b h (ignoranceR n D) σ t)
        (step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ t) (σ t)) (σ t).1
        then 1 else 0) +
      pendTotal (step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ t) (σ t)).state ≤
      budget G h n (step (net G) b (ignoranceR n D) (run (net G) b h (ignoranceR n D) σ t) (σ t)).board
    omega

/-- **At most `8 n²` moves**, at every instant, whatever the team and the schedule. -/
theorem moves_le (hG : NoLoops G) (hn : n = Fintype.card V) (hhb : h ≠ b)
    (σ : ℕ → Fin k × Bool) (t : ℕ) :
    movesBefore (net G) b h (ignoranceR n D) σ t ≤ 8 * n ^ 2 := by
  have h1 := moves_pend_le (G := G) hn hhb σ t
  have h2 := budget_le hG hn (inv_run (G := G) hn hhb σ t)
  omega

end Bound

end MobilityMatters.Papers.IgnoranceR
