module

public import MobilityMatters.Formalization.Bound.BlackHoleSearch.DynamicRing
public import MobilityMatters.Survey.BlackHoleSearch.Models.DynamicRing
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Black hole search, `dynamic-ring`: two co-located agents fail (hub task 6383)

The row `obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_0`, proved at the variant's generated
model `model_dynamic_ring` (engine `Assemble/BlackHoleDynamic.lean`).

| source | Lean name | status |
|---|---|---|
| [DiLuna2025DynamicBHS] Lemma 1 pp. 5-6 and Theorem 2 p. 6: on every dynamic ring of `n > 3` nodes two co-located agents cannot locate the black hole (distinct identifiers, oriented ring, `n` known, pebbles or whiteboards) | `two_agents_fail` | PROVED |
| survey lower bound [DiLuna2025DynamicBHS] on `agents`: at least 3 | `lb_agents_dynamic_ring : Claims.black_hole_search.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_0_at_model` | PROVED |
| `QuestionOn` witness: the class is inhabited | `class_inhabited` | PROVED |
| `QuestionOn` witness: the goal is met by two agents on an admitted instance, the ring of three nodes | `class_met` (protocol `ring3Act`) | PROVED |

**Proof** (the paper's argument, as a comparison of runs).  Let `h` be the home base.  While all
agents are at `h` the adversary removes an edge away from `h`; the run is then the same for
every place of the black hole, so nobody can terminate, and somebody must leave.  Let `a` be
the first agent to leave (in case of a tie, one of them), to the neighbour `u` of `h`; let
`v`, `w` be the next two nodes in that direction.  From the next round on the edge `{h, u}` is
missing.  If the other agent also entered `u`, the black hole at `u` destroys both.  Otherwise
the black hole is at `v`: as long as `a` is alive it stays at `u` and sees what it would see with
the black hole at `w`; as long as the other agent is alive it stays off `u` and `v` and sees what
it would see with the black hole at `u`, where `a` is destroyed.  So neither can terminate
correctly.

**Readings and declared deviations.**
- `n > 3` is the paper's hypothesis (Theorem 2, p. 6: "In a dynamic ring of size n > 3, two
  colocated agents cannot solve the Bhs").  The row is the uniform statement (no algorithm of at
  most two agents solves every ring); `two_agents_fail` is the stronger per-instance statement for
  every `n ≥ 4`, every home base, every per-agent pebble budget, both markings and both sensing
  modes.  On the ring of three nodes two agents suffice (`class_met`), so `n > 3` is needed.
- The paper's proof lets the adversary remove the edge when the first agent has reached the three
  candidate nodes; here these are the three nodes next to `h` on the side of the first move, chosen
  after that move (the protocol is deterministic, so a schedule fixed in advance is the adaptive
  adversary, D2).
- D6 (operations on pebbles and boards at a node in identifier order): not relied on.  The proof
  only uses that a node's operations depend on that node and the agents there; from the split on no
  two agents meet, and before it the runs compared are equal.
- E8 (terminated mates are invisible): not relied on.  Before the split nobody has terminated, and
  after it the two agents are never at the same node in the runs compared.
- E2: agent states and boards are unbounded, which makes the impossibility stronger.

[DiLuna2025DynamicBHS]: https://arxiv.org/abs/2005.07453
-/

namespace MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.BlackHoleDynamic
open MobilityMatters.Papers.BlackHoleModel (Net net follow Action zmod_natCast_ne_zero)
open MobilityMatters.Papers.BlackHoleSyncModel (SStatus SConfig mateIds writers)
open MobilityMatters.Survey.BlackHoleSearch.Models

variable {V S : Type*} {D k : ℕ}

/-! ## One round is local -/

/-- The agent `i` is in the same situation in both configurations. -/
structure Same (i : Fin k) (c c' : DConfig V S D k) : Prop where
  pos : c.base.pos i = c'.base.pos i
  status : c.base.status i = c'.base.status i
  entry : c.base.entry i = c'.base.entry i
  state : c.base.state i = c'.base.state i
  failed : c.failed i = c'.failed i
  held : c.held i = c'.held i

/-- The two configurations agree on the nodes of `R`: the same boards, and the same active
agents in the same situations. -/
structure AgreeOn (R : V → Prop) (c c' : DConfig V S D k) : Prop where
  board : ∀ x, R x → c.base.board x = c'.base.board x
  agents : ∀ j, (c.base.status j = .here ∧ R (c.base.pos j)) ∨
    (c'.base.status j = .here ∧ R (c'.base.pos j)) → Same j c c'

/-- The active agents of a node of `R` are the same. -/
theorem AgreeOn.active {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c') {x : V}
    (hx : R x) (j : Fin k) :
    (c.base.status j = .here ∧ c.base.pos j = x) ↔
      (c'.base.status j = .here ∧ c'.base.pos j = x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hs := h.agents j (Or.inl ⟨h1, h2 ▸ hx⟩)
    exact ⟨hs.status ▸ h1, hs.pos ▸ h2⟩
  · rintro ⟨h1, h2⟩
    have hs := h.agents j (Or.inr ⟨h1, h2 ▸ hx⟩)
    exact ⟨hs.status.trans h1, hs.pos.trans h2⟩

variable [DecidableEq V]

/-- The writers of a node of `R` are the same. -/
theorem AgreeOn.writers_eq {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c') {x : V}
    (hx : R x) : writers c.base x = writers c'.base x := by
  unfold writers
  refine List.filter_congr fun j _ => ?_
  exact decide_eq_decide.mpr (h.active hx j)

/-- A writer of a node of `R` is in the same situation. -/
theorem AgreeOn.same_of_writer {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c')
    {x : V} (hx : R x) {j : Fin k} (hj : j ∈ writers c.base x) : Same j c c' := by
  have h1 := of_decide_eq_true (List.mem_filter.mp hj).2
  exact h.agents j (Or.inl ⟨h1.1, h1.2 ▸ hx⟩)

/-- An agent of `R` in the same situation computes the same result. -/
theorem AgreeOn.dres_eq {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c')
    (G : PortGraph V D) (m : V → Fin D → Bool) (sn : Sensing) (A : DProtocol S D) {i : Fin k}
    (hi : Same i c c') (hR : R (c.base.pos i)) : dres G m sn A c i = dres G m sn A c' i := by
  have hm : mateIds c.base i = mateIds c'.base i := by
    unfold mateIds
    refine List.filter_congr fun j _ => ?_
    refine decide_eq_decide.mpr (and_congr_right fun _ => ?_)
    rw [← hi.pos]
    exact h.active hR j
  have hs : (mateIds c.base i).map c.base.state = (mateIds c'.base i).map c'.base.state := by
    rw [← hm]
    refine List.map_congr_left fun j hj => ?_
    have h1 := of_decide_eq_true (List.mem_filter.mp hj).2
    exact (h.agents j (Or.inl ⟨h1.2.1, h1.2.2 ▸ hR⟩)).state
  unfold dres dview
  rw [hs, hi.state, hi.entry, hi.failed, hi.held, h.board _ hR, hi.pos]

/-- Folding pebble operations that agree on the listed agents gives the same count. -/
theorem pebFold_congr {ops ops' : Fin k → PebOp} {hd hd' : Fin k → ℕ} (js : List (Fin k))
    (h : ∀ j ∈ js, ops j = ops' j ∧ hd j = hd' j) (cnt : ℕ) :
    pebFold ops hd cnt js = pebFold ops' hd' cnt js := by
  unfold pebFold
  induction js generalizing cnt with
  | nil => rfl
  | cons j js ih =>
    have hj := h j (by simp)
    simp only [List.foldl_cons, hj.1, hj.2]
    exact ih (fun i hi => h i (by simp [hi])) _

/-- **One round is local**: the boards of `R` stay the same. -/
theorem AgreeOn.board_round {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c')
    (G : PortGraph V D) (b b' : V) (m : V → Fin D → Bool) (mk : Marking) (sn : Sensing)
    (A : DProtocol S D) {x : V} (hx : R x) :
    (dround G b m mk sn A c).base.board x = (dround G b' m mk sn A c').base.board x := by
  have hw := h.writers_eq hx
  have hr : ∀ j ∈ writers c.base x, dres G m sn A c j = dres G m sn A c' j := fun j hj => by
    have h1 := of_decide_eq_true (List.mem_filter.mp hj).2
    exact h.dres_eq G m sn A (h.same_of_writer hx hj) (h1.2 ▸ hx)
  change newBoard mk c _ _ x = newBoard mk c' _ _ x
  cases mk with
  | whiteboards =>
    unfold newBoard
    simp only [← hw]
    cases hl : (writers c.base x).getLast? with
    | none => exact h.board x hx
    | some j => simp only [hr j (List.mem_of_getLast? hl)]
  | tokens =>
    unfold newBoard
    simp only [← hw, ← h.board x hx]
    exact pebFold_congr _
      (fun j hj => ⟨by rw [hr j hj], (h.same_of_writer hx hj).held⟩) _

/-- Where the black hole is does not matter for the node, the entry port and the failure flag
after a move, and matters for the status only on entering it. -/
theorem dafter_hole (G : PortGraph V D) (b b' x : V) (e : Option (Fin D)) (bl : Fin D → Bool)
    (a : Action D) :
    (dafter G b x e bl a).1 = (dafter G b' x e bl a).1 ∧
    (dafter G b x e bl a).2.1 = (dafter G b' x e bl a).2.1 ∧
    (dafter G b x e bl a).2.2.2 = (dafter G b' x e bl a).2.2.2 ∧
    ((dafter G b x e bl a).1 ≠ b → (dafter G b x e bl a).1 ≠ b' →
      (dafter G b x e bl a).2.2.1 = (dafter G b' x e bl a).2.2.1) := by
  cases a with
  | wait => simp [dafter]
  | stop out => simp [dafter]
  | go p =>
    by_cases h1 : p.val < G.degree x
    · by_cases h2 : bl p = true
      · simp [dafter, h1, h2]
      · simp only [dafter, h1, h2, ite_true]
        refine ⟨rfl, rfl, rfl, fun h3 h4 => ?_⟩
        simp only [Bool.false_eq_true, ite_false] at h3 h4 ⊢
        rw [ite_eq_right h3, ite_eq_right h4]
    · simp [dafter, h1]

/-- **One round is local**: an agent of `R` stays in the same situation, unless it enters one of
the two black holes. -/
theorem AgreeOn.same_round {R : V → Prop} {c c' : DConfig V S D k} (h : AgreeOn R c c')
    (G : PortGraph V D) (b b' : V) (m : V → Fin D → Bool) (mk : Marking) (sn : Sensing)
    (A : DProtocol S D) {i : Fin k} (hi : Same i c c') (hR : R (c.base.pos i))
    (hb : (dround G b m mk sn A c).base.pos i ≠ b)
    (hb' : (dround G b m mk sn A c).base.pos i ≠ b') :
    Same i (dround G b m mk sn A c) (dround G b' m mk sn A c') := by
  have hr := h.dres_eq G m sn A hi hR
  have hst := hi.status
  by_cases hh : c.base.status i = .here
  · have hh' : c'.base.status i = .here := hst ▸ hh
    have e1 : dmoveOf G b m sn A c i = dafter G b (c.base.pos i) (c.base.entry i)
        (m (c.base.pos i)) (dres G m sn A c i).2.2.2 := ite_eq_left hh
    have e2 : dmoveOf G b' m sn A c' i = dafter G b' (c.base.pos i) (c.base.entry i)
        (m (c.base.pos i)) (dres G m sn A c i).2.2.2 := by
      rw [hr, hi.pos, hi.entry]; exact ite_eq_left hh'
    obtain ⟨d1, d2, d3, d4⟩ := dafter_hole G b b' (c.base.pos i) (c.base.entry i)
      (m (c.base.pos i)) (dres G m sn A c i).2.2.2
    rw [← e1, ← e2] at d1 d2 d3 d4
    refine ⟨d1, d4 hb hb', d2, ?_, d3, ?_⟩
    · change (if _ then _ else _) = (if _ then _ else _)
      rw [ite_eq_left hh, ite_eq_left hh', hr]
    · change newHeld mk c _ i = newHeld mk c' _ i
      cases mk with
      | whiteboards => exact hi.held
      | tokens =>
        unfold newHeld
        simp only [ite_eq_left hh, ite_eq_left hh', ← hi.pos, ← hi.held, ← hr, ← h.board _ hR,
          ← h.writers_eq hR]
        rw [pebFold_congr (ops' := fun j => (dres G m sn A c' j).2.2.1) (hd' := c'.held)]
        intro j hj
        have hj' := List.mem_of_mem_filter hj
        have h1 := of_decide_eq_true (List.mem_filter.mp hj').2
        have hs := h.same_of_writer hR hj'
        exact ⟨by rw [h.dres_eq G m sn A hs (h1.2 ▸ hR)], hs.held⟩
  · have hh' : ¬ c'.base.status i = .here := hst ▸ hh
    have e1 : dmoveOf G b m sn A c i =
        (c.base.pos i, c.base.entry i, c.base.status i, c.failed i) := ite_eq_right hh
    have e2 : dmoveOf G b' m sn A c' i =
        (c'.base.pos i, c'.base.entry i, c'.base.status i, c'.failed i) := ite_eq_right hh'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · change (dmoveOf G b m sn A c i).1 = (dmoveOf G b' m sn A c' i).1
      rw [e1, e2]; exact hi.pos
    · change (dmoveOf G b m sn A c i).2.2.1 = (dmoveOf G b' m sn A c' i).2.2.1
      rw [e1, e2]; exact hi.status
    · change (dmoveOf G b m sn A c i).2.1 = (dmoveOf G b' m sn A c' i).2.1
      rw [e1, e2]; exact hi.entry
    · change (if _ then _ else _) = (if _ then _ else _)
      rw [ite_eq_right hh, ite_eq_right hh']; exact hi.state
    · change (dmoveOf G b m sn A c i).2.2.2 = (dmoveOf G b' m sn A c' i).2.2.2
      rw [e1, e2]; exact hi.failed
    · change newHeld mk c _ i = newHeld mk c' _ i
      cases mk with
      | whiteboards => exact hi.held
      | tokens =>
        unfold newHeld
        simp only [ite_eq_right hh, ite_eq_right hh']; exact hi.held

/-- An agent stays, or it was active and crosses a present edge; it dies if that leads to the
black hole. -/
theorem move_cases (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (mk : Marking)
    (sn : Sensing) (A : DProtocol S D) (c : DConfig V S D k) (i : Fin k) :
    (dround G b m mk sn A c).base.pos i = c.base.pos i ∨
    ∃ p, m (c.base.pos i) p = false ∧
      (dround G b m mk sn A c).base.pos i = G.nbr (c.base.pos i) p ∧
      (dround G b m mk sn A c).base.status i =
        if G.nbr (c.base.pos i) p = b then .dead else .here := by
  change (dmoveOf G b m sn A c i).1 = _ ∨ ∃ p, _ ∧ (dmoveOf G b m sn A c i).1 = _ ∧
    (dmoveOf G b m sn A c i).2.2.1 = _
  unfold dmoveOf
  by_cases hh : c.base.status i = .here
  · rw [ite_eq_left hh]
    cases (dres G m sn A c i).2.2.2 with
    | wait => exact Or.inl rfl
    | stop out => exact Or.inl rfl
    | go p =>
      by_cases h1 : p.val < G.degree (c.base.pos i)
      · by_cases h2 : m (c.base.pos i) p = true
        · left; simp [dafter, h1, h2]
        · right
          exact ⟨p, by simpa using h2, by simp [dafter, h1, h2], by simp [dafter, h1, h2]⟩
      · left; simp [dafter, h1]
  · rw [ite_eq_right hh]; exact Or.inl rfl

/-- A destroyed agent stays destroyed. -/
theorem dead_round (G : PortGraph V D) (b : V) (m : V → Fin D → Bool) (mk : Marking)
    (sn : Sensing) (A : DProtocol S D) (c : DConfig V S D k) (i : Fin k)
    (h : c.base.status i = .dead) : (dround G b m mk sn A c).base.status i = .dead := by
  change (dmoveOf G b m sn A c i).2.2.1 = _
  unfold dmoveOf
  rw [ite_eq_right (by rw [h]; simp)]
  exact h

/-! ## After the split: three runs side by side -/

/-- What the proof uses of the missing edge `{h, u}`: the agent at `u` can only go on to `v`,
nobody enters `u` except from `v`, and `v` is entered only from `u` and `w`. -/
structure Cut (G : PortGraph V D) (m : V → Fin D → Bool) (u v w : V) : Prop where
  huv : u ≠ v
  huw : u ≠ w
  hvw : v ≠ w
  out : ∀ p, m u p = false → G.nbr u p = v
  into : ∀ x p, x ≠ u → x ≠ v → m x p = false → G.nbr x p ≠ u
  mid : ∀ x p, x ≠ u → x ≠ v → x ≠ w → G.nbr x p ≠ v

/-- The three runs after the split, with the black hole at `u` (`cu`), at `v` (`cv`) and at `w`
(`cw`); `a` is the agent that entered `u`. -/
structure Split (u v w : V) (a : Fin k) (cu cv cw : DConfig V S D k) : Prop where
  /-- with the black hole at `v`, `a` is destroyed or as with the black hole at `w` -/
  first : cv.base.status a = .dead ∨
    (Same a cv cw ∧ cv.base.pos a = u ∧ cv.base.board u = cw.base.board u)
  /-- with the black hole at `v`, another agent is destroyed or as with the black hole at `u` -/
  other : ∀ j, j ≠ a → cv.base.status j = .dead ∨
    (Same j cv cu ∧ cv.base.pos j ≠ u ∧ cv.base.pos j ≠ v ∧
      ∀ x, x ≠ u → x ≠ v → cv.base.board x = cu.base.board x)
  /-- with the black hole at `w`, another agent never reaches `u` or `v` -/
  away : ∀ j, j ≠ a → cw.base.status j = .dead ∨
    (cw.base.pos j ≠ u ∧ cw.base.pos j ≠ v ∧ cw.base.pos j ≠ w)
  /-- with the black hole at `u`, `a` is destroyed -/
  lost : cu.base.status a = .dead

/-- **The three runs stay as described** while the edge `{h, u}` is missing. -/
theorem Split.round {G : PortGraph V D} {m : V → Fin D → Bool} {u v w : V} (hc : Cut G m u v w)
    {a : Fin k} (hk : ∀ i j : Fin k, i ≠ a → j ≠ a → i = j) {cu cv cw : DConfig V S D k}
    (h : Split u v w a cu cv cw) (mk : Marking) (sn : Sensing) (A : DProtocol S D) :
    Split u v w a (dround G u m mk sn A cu) (dround G v m mk sn A cv)
      (dround G w m mk sn A cw) where
  first := by
    rcases h.first with hd | ⟨hs, hp, hbd⟩
    · exact Or.inl (dead_round _ _ _ _ _ _ _ _ hd)
    have hag : AgreeOn (fun x => x = u) cv cw := by
      refine ⟨fun x hx => hx ▸ hbd, fun j hj => ?_⟩
      by_cases hja : j = a
      · exact hja ▸ hs
      exfalso
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases h.other j hja with h3 | h3
        · rw [h3] at h1; cases h1
        · exact h3.2.1 h2
      · rcases h.away j hja with h3 | h3
        · rw [h3] at h1; cases h1
        · exact h3.1 h2
    have key : (dround G v m mk sn A cv).base.pos a = u →
        Same a (dround G v m mk sn A cv) (dround G w m mk sn A cw) ∧
        (dround G v m mk sn A cv).base.pos a = u ∧
        (dround G v m mk sn A cv).base.board u = (dround G w m mk sn A cw).base.board u :=
      fun hq => ⟨hag.same_round G v w m mk sn A hs hp (hq ▸ hc.huv) (hq ▸ hc.huw), hq,
        hag.board_round G v w m mk sn A rfl⟩
    rcases move_cases G v m mk sn A cv a with hq | ⟨p, hm, -, hst⟩
    · exact Or.inr (key (hq.trans hp))
    · rw [hp] at hm hst
      rw [ite_eq_left (hc.out p hm)] at hst
      exact Or.inl hst
  other := by
    intro j hja
    rcases h.other j hja with hd | ⟨hs, hpu, hpv, hbd⟩
    · exact Or.inl (dead_round _ _ _ _ _ _ _ _ hd)
    have hag : AgreeOn (fun x => x ≠ u ∧ x ≠ v) cv cu := by
      refine ⟨fun x hx => hbd x hx.1 hx.2, fun i hi => ?_⟩
      by_cases hia : i = a
      · exfalso
        subst hia
        rcases hi with ⟨h1, h2⟩ | ⟨h1, -⟩
        · rcases h.first with h3 | h3
          · rw [h3] at h1; cases h1
          · exact h2.1 h3.2.1
        · rw [h.lost] at h1; cases h1
      · exact hk j i hja hia ▸ hs
    have key : (dround G v m mk sn A cv).base.pos j ≠ u →
        (dround G v m mk sn A cv).base.pos j ≠ v →
        Same j (dround G v m mk sn A cv) (dround G u m mk sn A cu) ∧
        (dround G v m mk sn A cv).base.pos j ≠ u ∧ (dround G v m mk sn A cv).base.pos j ≠ v ∧
        ∀ x, x ≠ u → x ≠ v →
          (dround G v m mk sn A cv).base.board x = (dround G u m mk sn A cu).base.board x :=
      fun q1 q2 => ⟨hag.same_round G v u m mk sn A hs ⟨hpu, hpv⟩ q2 q1, q1, q2,
        fun x h1 h2 => hag.board_round G v u m mk sn A ⟨h1, h2⟩⟩
    rcases move_cases G v m mk sn A cv j with hq | ⟨p, hm, hq, hst⟩
    · exact Or.inr (key (hq ▸ hpu) (hq ▸ hpv))
    · by_cases hv : G.nbr (cv.base.pos j) p = v
      · rw [ite_eq_left hv] at hst; exact Or.inl hst
      · exact Or.inr (key (hq ▸ hc.into _ p hpu hpv hm) (hq ▸ hv))
  away := by
    intro j hja
    rcases h.away j hja with hd | ⟨hpu, hpv, hpw⟩
    · exact Or.inl (dead_round _ _ _ _ _ _ _ _ hd)
    rcases move_cases G w m mk sn A cw j with hq | ⟨p, hm, hq, hst⟩
    · exact Or.inr ⟨hq ▸ hpu, hq ▸ hpv, hq ▸ hpw⟩
    · by_cases hv : G.nbr (cw.base.pos j) p = w
      · rw [ite_eq_left hv] at hst; exact Or.inl hst
      · exact Or.inr ⟨hq ▸ hc.into _ p hpu hpv hm, hq ▸ hc.mid _ p hpu hpv hpw, hq ▸ hv⟩
  lost := dead_round _ _ _ _ _ _ _ _ h.lost

/-! ## Before the split -/

/-- The runs before the split are the same wherever the black hole is and whatever is removed
later: as long as everybody stays at `h`, up to round `r`. -/
theorem run_eq_of_home {G : PortGraph V D} {b b' h : V} (hb : b ≠ h) (hb' : b' ≠ h)
    {miss miss' : ℕ → V → Fin D → Bool} {mk : Marking} {bud : ℕ} {sn : Sensing}
    {A : DProtocol S D} {r : ℕ} (hm : ∀ t, t < r → miss t = miss' t)
    (hp : ∀ t, t ≤ r → ∀ i, (drun (k := k) G b h miss mk bud sn A t).base.pos i = h) :
    ∀ t, t ≤ r → drun (k := k) G b h miss mk bud sn A t = drun G b' h miss' mk bud sn A t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have e := ih (by omega)
    have hpos := hp (t + 1) ht
    simp only [drun] at hpos ⊢
    rw [← e, ← hm t (by omega)]
    generalize drun (k := k) G b h miss mk bud sn A t = c at hpos
    have hag : AgreeOn (fun _ => True) c c :=
      ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hs : ∀ i, Same i (dround G b (miss t) mk sn A c) (dround G b' (miss t) mk sn A c) :=
      fun i => hag.same_round G b b' (miss t) mk sn A ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial
        (by rw [hpos i]; exact hb.symm) (by rw [hpos i]; exact hb'.symm)
    have hbd : ∀ x, (dround G b (miss t) mk sn A c).base.board x =
        (dround G b' (miss t) mk sn A c).base.board x :=
      fun x => hag.board_round G b b' (miss t) mk sn A trivial
    have ext : ∀ d d' : DConfig V S D k, (∀ i, Same i d d') →
        (∀ x, d.base.board x = d'.base.board x) → d = d' := by
      rintro ⟨⟨p, s, e, q, w⟩, f, g⟩ ⟨⟨p', s', e', q', w'⟩, f', g'⟩ h1 h2
      obtain rfl : p = p' := funext fun i => (h1 i).pos
      obtain rfl : s = s' := funext fun i => (h1 i).status
      obtain rfl : e = e' := funext fun i => (h1 i).entry
      obtain rfl : q = q' := funext fun i => (h1 i).state
      obtain rfl : f = f' := funext fun i => (h1 i).failed
      obtain rfl : g = g' := funext fun i => (h1 i).held
      obtain rfl : w = w' := funext h2
      rfl
    exact ext _ _ hs hbd

/-! ## The oriented ring -/

/-- The neighbour of a node of the oriented ring behind port `p`. -/
theorem oring_nbr (n : ℕ) (hn : 3 ≤ n) (x : ZMod n) (p : Fin 2) :
    (oring n hn).nbr x p = if p = 0 then x + 1 else x - 1 := rfl

/-- Removing the edge between `h` and its neighbour behind port `p0` is a `Cut` for the next
three nodes in that direction. -/
theorem ring_cut (n : ℕ) (hn : 4 ≤ n) (h : ZMod n) (p0 : Fin 2) :
    ∃ e v w : ZMod n, v ≠ h ∧ w ≠ h ∧ (oring n (by omega)).nbr h p0 ≠ h ∧
      Cut (oring n (by omega)) (ringCut e) ((oring n (by omega)).nbr h p0) v w := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (a := 1) (by norm_num) (by omega)
  have h2 : (2 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (a := 2) (by norm_num) (by omega)
  have h3 : (3 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (a := 3) (by norm_num) (by omega)
  have fc : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
  rcases fc p0 with rfl | rfl
  · refine ⟨h, h + 2, h + 3, fun q => h2 (by linear_combination q),
      fun q => h3 (by linear_combination q), ?_, ?_⟩
    · rw [oring_nbr, ite_eq_left rfl]; exact fun q => h1 (by linear_combination q)
    rw [oring_nbr, ite_eq_left rfl]
    refine ⟨fun q => h1 (by linear_combination -q), fun q => h2 (by linear_combination -q),
      fun q => h1 (by linear_combination -q), ?_, ?_, ?_⟩
    · intro p hp
      rcases fc p with rfl | rfl
      · rw [oring_nbr, ite_eq_left rfl]; ring
      · simp [ringCut] at hp
    · intro x p hx hx' hp q
      rcases fc p with rfl | rfl
      · rw [oring_nbr, ite_eq_left rfl] at q
        have : x = h := by linear_combination q
        simp [ringCut, this] at hp
      · rw [oring_nbr, ite_eq_right (by decide)] at q
        exact hx' (by linear_combination q)
    · intro x p hx _ hx' q
      rcases fc p with rfl | rfl
      · rw [oring_nbr, ite_eq_left rfl] at q; exact hx (by linear_combination q)
      · rw [oring_nbr, ite_eq_right (by decide)] at q; exact hx' (by linear_combination q)
  · refine ⟨h - 1, h - 2, h - 3, fun q => h2 (by linear_combination -q),
      fun q => h3 (by linear_combination -q), ?_, ?_⟩
    · rw [oring_nbr, ite_eq_right (by decide)]; exact fun q => h1 (by linear_combination -q)
    rw [oring_nbr, ite_eq_right (by decide)]
    refine ⟨fun q => h1 (by linear_combination q), fun q => h2 (by linear_combination q),
      fun q => h1 (by linear_combination q), ?_, ?_, ?_⟩
    · intro p hp
      rcases fc p with rfl | rfl
      · simp [ringCut] at hp
      · rw [oring_nbr, ite_eq_right (by decide)]; ring
    · intro x p hx hx' hp q
      rcases fc p with rfl | rfl
      · rw [oring_nbr, ite_eq_left rfl] at q
        exact hx' (by linear_combination q)
      · rw [oring_nbr, ite_eq_right (by decide)] at q
        have : x = h := by linear_combination q
        simp [ringCut, this] at hp
    · intro x p hx _ hx' q
      rcases fc p with rfl | rfl
      · rw [oring_nbr, ite_eq_left rfl] at q; exact hx' (by linear_combination q)
      · rw [oring_nbr, ite_eq_right (by decide)] at q; exact hx (by linear_combination q)

/-- **[DiLuna2025DynamicBHS], Theorem 2 (p. 6), with Lemma 1 (pp. 5-6)**: on the dynamic ring of
`n > 3` nodes, at most two co-located agents do not solve black hole search, whatever they know
of `n`, with pebbles or whiteboards, seeing the missing edges or not. -/
theorem two_agents_fail (n : ℕ) (hn : 4 ≤ n) (h : ZMod n) (mk : Marking) (bud : ℕ)
    (sn : Sensing) (A : DProtocol S 2) (k : ℕ) (hk : k ≤ 2) :
    ¬ DSolves 1 (oring n (by omega)) h mk bud sn A k := by
  intro hsol
  have h3 : 3 ≤ n := by omega
  have hS : ∀ b, b ≠ h → ∀ e : ℕ → ZMod n,
      ∃ T, SolvedBy (oring n h3) b h (ringMiss e) mk bud sn A k T :=
    fun b hb e => hsol b hb _ (ring_single_admissible n h3 e 1 le_rfl)
  -- two different places of the black hole are never named by the same output
  have hdiff : ∀ b b' : ZMod n, b ≠ b' → ∀ (x : ZMod n) (out : List (Fin 2)),
      follow (net (oring n h3)) x out = some b → follow (net (oring n h3)) x out = some b' →
      False := fun b b' hne x out h1 h2 => hne (Option.some.inj (h1.symm.trans h2))
  obtain ⟨_, v0, w0, hv0, hw0, -, hcut0⟩ := ring_cut n hn h 0
  -- the run with the edge `{h + 1, h + 2}` missing
  by_cases hstay : ∀ t, ∀ i,
      (drun (k := k) (oring n h3) v0 h (ringMiss fun _ => h + 1) mk bud sn A t).base.pos i = h
  · -- nobody ever leaves
    obtain ⟨T, ⟨i, out, hd, hf⟩, -⟩ := hS v0 hv0 fun _ => h + 1
    obtain ⟨_, -, hs'⟩ := hS w0 hw0 fun _ => h + 1
    have e := run_eq_of_home (k := k) (G := oring n h3) (mk := mk) (bud := bud) (sn := sn)
      (A := A) hv0 hw0 (r := T) (fun _ _ => rfl) (fun t _ => hstay t) T le_rfl
    have hf' := hs' T i out (e ▸ hd)
    rw [← e] at hf'
    exact hdiff _ _ hcut0.hvw _ _ hf hf'
  · push Not at hstay
    classical
    have hr0 : Nat.find hstay ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := Nat.find_spec hstay
      rw [h0] at hi
      exact hi rfl
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    obtain ⟨a, ha⟩ := Nat.find_spec hstay
    have hhome : ∀ t, t ≤ r → ∀ i, (drun (k := k) (oring n h3) v0 h (ringMiss fun _ => h + 1)
        mk bud sn A t).base.pos i = h := by
      intro t ht i
      by_contra hne
      exact Nat.find_min hstay (m := t) (by omega) ⟨i, hne⟩
    rw [hr] at ha
    change (dround _ _ _ _ _ _ _).base.pos a ≠ h at ha
    set c := drun (k := k) (oring n h3) v0 h (ringMiss fun _ => h + 1) mk bud sn A r with hcdef
    have hch : ∀ i, c.base.pos i = h := hhome r le_rfl
    -- the first agent to leave goes to `u`
    obtain ⟨p0, hp0⟩ : ∃ p0, (dround (oring n h3) v0 (ringCut (h + 1)) mk sn A c).base.pos a =
        (oring n h3).nbr h p0 := by
      rcases move_cases (oring n h3) v0 (ringCut (h + 1)) mk sn A c a with hq | ⟨p, -, hq, -⟩
      · exact absurd (hq.trans (hch a)) ha
      · exact ⟨p, by rw [hq, hch a]⟩
    obtain ⟨e, v, w, hvh, hwh, huh, hcut⟩ := ring_cut n hn h p0
    set u := (oring n h3).nbr h p0 with hu
    -- the schedule
    let E : ℕ → ZMod n := fun t => if t ≤ r then h + 1 else e
    have hEq : ∀ b, b ≠ h → ∀ t, t ≤ r →
        drun (k := k) (oring n h3) v0 h (ringMiss fun _ => h + 1) mk bud sn A t =
        drun (oring n h3) b h (ringMiss E) mk bud sn A t := fun b hb =>
      run_eq_of_home hv0 hb (fun t ht => by simp [ringMiss, E, ht.le]) hhome
    -- nobody terminates before the split
    have early : ∀ b, b ≠ h → ∀ T, T ≤ r →
        ¬ WSolved (oring n h3) b (drun (k := k) (oring n h3) b h (ringMiss E) mk bud sn A T) := by
      rintro b hb T hT ⟨i, out, hd, hf⟩
      obtain ⟨b', hb', hne⟩ : ∃ b', b' ≠ h ∧ b ≠ b' := by
        by_cases hbv : b = v
        · exact ⟨w, hwh, hbv ▸ hcut.hvw⟩
        · exact ⟨v, hvh, hbv⟩
      obtain ⟨_, -, hs'⟩ := hS b' hb' E
      have e' := (hEq b hb T hT).symm.trans (hEq b' hb' T hT)
      have hf' := hs' T i out (e' ▸ hd)
      rw [← e'] at hf'
      exact hdiff _ _ hne _ _ hf hf'
    -- the round of the split
    have hstep : ∀ b, b ≠ h → drun (k := k) (oring n h3) b h (ringMiss E) mk bud sn A (r + 1) =
        dround (oring n h3) b (ringCut (h + 1)) mk sn A c := by
      intro b hb
      change dround _ _ (ringMiss E r) _ _ _ (drun _ _ _ _ _ _ _ _ r) = _
      rw [← hEq b hb r le_rfl]
      simp [ringMiss, E, hcdef]
    have hlate : ∀ b t, drun (k := k) (oring n h3) b h (ringMiss E) mk bud sn A (r + 1 + t + 1) =
        dround (oring n h3) b (ringCut e) mk sn A
          (drun (oring n h3) b h (ringMiss E) mk bud sn A (r + 1 + t)) := by
      intro b t
      change dround _ _ (ringMiss E (r + 1 + t)) _ _ _ _ = _
      have : ¬ r + 1 + t ≤ r := by omega
      simp [ringMiss, E, this]
    have hag : AgreeOn (fun _ => True) c c :=
      ⟨fun _ _ => rfl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    -- the node after the split does not depend on the black hole
    have hposb : ∀ b b' i, (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos i =
        (dround (oring n h3) b' (ringCut (h + 1)) mk sn A c).base.pos i := by
      intro b b' i
      change (dmoveOf _ _ _ _ _ _ _).1 = (dmoveOf _ _ _ _ _ _ _).1
      unfold dmoveOf
      split_ifs
      · exact (dafter_hole _ _ _ _ _ _ _).1
      · rfl
    have hsame : ∀ b b' i, (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos i ≠ b →
        (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos i ≠ b' →
        Same i (dround (oring n h3) b (ringCut (h + 1)) mk sn A c)
          (dround (oring n h3) b' (ringCut (h + 1)) mk sn A c) := fun b b' i q q' =>
      hag.same_round _ b b' _ mk sn A ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial q q'
    -- an agent that ends the round in the black hole is destroyed
    have hdead : ∀ b, b ≠ h → ∀ i,
        (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos i = b →
        (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.status i = .dead := by
      intro b hb i hi
      rcases move_cases (oring n h3) b (ringCut (h + 1)) mk sn A c i with hq | ⟨p, -, hq, hst⟩
      · exact absurd (hi.symm.trans (hq.trans (hch i))) hb
      · rw [hst, ite_eq_left (hq.symm.trans hi)]
    have hau : ∀ b, (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos a = u :=
      fun b => (hposb b v0 a).trans hp0
    have hk2 : ∀ i j : Fin k, i ≠ a → j ≠ a → i = j := by
      intro i j hi hj
      rw [Ne, Fin.ext_iff] at hi hj
      apply Fin.ext
      omega
    by_cases hboth : ∃ j, j ≠ a ∧
        (dround (oring n h3) u (ringCut (h + 1)) mk sn A c).base.pos j = u
    · -- both enter `u`: the black hole at `u` destroys the team
      obtain ⟨j, hja, hju⟩ := hboth
      have hall : ∀ t i, (drun (k := k) (oring n h3) u h (ringMiss E) mk bud sn A
          (r + 1 + t)).base.status i = .dead := by
        intro t
        induction t with
        | zero =>
          intro i
          rw [Nat.add_zero, hstep u huh]
          refine hdead u huh i ?_
          by_cases hi : i = a
          · rw [hi]; exact hau u
          · rw [hk2 i j hi hja]; exact hju
        | succ t ih => intro i; rw [← Nat.add_assoc, hlate]; exact dead_round _ _ _ _ _ _ _ _ (ih i)
      obtain ⟨T, hW, -⟩ := hS u huh E
      by_cases hT : T ≤ r
      · exact early u huh T hT hW
      · obtain ⟨i, out, hd, -⟩ := hW
        have := hall (T - (r + 1)) i
        rw [show r + 1 + (T - (r + 1)) = T by omega, hd] at this
        cases this
    · push Not at hboth
      have hsplit : ∀ t, Split u v w a
          (drun (k := k) (oring n h3) u h (ringMiss E) mk bud sn A (r + 1 + t))
          (drun (k := k) (oring n h3) v h (ringMiss E) mk bud sn A (r + 1 + t))
          (drun (k := k) (oring n h3) w h (ringMiss E) mk bud sn A (r + 1 + t)) := by
        intro t
        induction t with
        | zero =>
          rw [Nat.add_zero, hstep u huh, hstep v hvh, hstep w hwh]
          have hju : ∀ b j, j ≠ a →
              (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos j ≠ u :=
            fun b j hj => hposb u b j ▸ hboth j hj
          have hjv : ∀ b j, (dround (oring n h3) b (ringCut (h + 1)) mk sn A c).base.pos j ≠ v := by
            intro b j
            rcases move_cases (oring n h3) b (ringCut (h + 1)) mk sn A c j with
              hq | ⟨p, -, hq, -⟩
            · rw [hq, hch j]; exact hvh.symm
            · rw [hq, hch j]; exact hcut.mid h p huh.symm hvh.symm hwh.symm
          refine ⟨Or.inr ⟨hsame v w a ?_ ?_, hau v, hag.board_round _ _ _ _ _ _ _ trivial⟩,
            fun j hj => Or.inr ⟨hsame v u j (hjv v j) (hju v j hj), hju v j hj, hjv v j,
              fun x _ _ => hag.board_round _ _ _ _ _ _ _ trivial⟩,
            fun j hj => ?_, hdead u huh a (hau u)⟩
          · rw [hau v]; exact hcut.huv
          · rw [hau v]; exact hcut.huw
          · by_cases hw : (dround (oring n h3) w (ringCut (h + 1)) mk sn A c).base.pos j = w
            · exact Or.inl (hdead w hwh j hw)
            · exact Or.inr ⟨hju w j hj, hjv w j, hw⟩
        | succ t ih =>
          rw [← Nat.add_assoc, hlate, hlate, hlate]
          exact ih.round hcut hk2 mk sn A
      obtain ⟨T, hW, -⟩ := hS v hvh E
      by_cases hT : T ≤ r
      · exact early v hvh T hT hW
      obtain ⟨i, out, hd, hf⟩ := hW
      have hsp := hsplit (T - (r + 1))
      rw [show r + 1 + (T - (r + 1)) = T by omega] at hsp
      -- a terminated agent terminates in another run as well, with a wrong output
      have wrong : ∀ b, b ≠ h → v ≠ b →
          Same i (drun (k := k) (oring n h3) v h (ringMiss E) mk bud sn A T)
            (drun (k := k) (oring n h3) b h (ringMiss E) mk bud sn A T) → False := by
        intro b hb hne hs
        obtain ⟨_, -, hs'⟩ := hS b hb E
        have hf' := hs' T i out (hs.status ▸ hd)
        rw [← hs.pos] at hf'
        exact hdiff _ _ hne _ _ hf hf'
      by_cases hia : i = a
      · subst hia
        rcases hsp.first with h1 | h1
        · rw [h1] at hd; cases hd
        · exact wrong w hwh hcut.hvw h1.1
      · rcases hsp.other i hia with h1 | h1
        · rw [h1] at hd; cases hd
        · exact wrong u huh hcut.huv.symm h1.1

/-! ## The row -/

/-- **The row**: no algorithm of at most two agents solves black hole search on every dynamic
ring ([DiLuna2025DynamicBHS] Theorem 2, p. 6); it fails on the ring of four nodes, and by
`two_agents_fail` on every larger one. -/
theorem lb_agents_dynamic_ring :
    Claims.black_hole_search.obligation_lb_DiLuna2025DynamicBHS_dynamic_ring_0_at_model := by
  rintro ⟨alg, ha, -, -, -, -, hall⟩
  let w : DRingInst := ⟨4, by norm_num, 0⟩
  have hk : (alg : SizeAlgo).k ≤ 2 := ha w
  exact two_agents_fail 4 le_rfl 0 .tokens 1 .seeing ((alg : SizeAlgo).P 4 2)
    (alg : SizeAlgo).k hk (hall w (ring_footprint_connected 4 (by norm_num)) trivial)

/-! ## The witnesses of `QuestionOn` -/

/-- The rule of two agents on the ring of three nodes.  Agent `1` explores the node behind a
present port `q` of the home base while agent `0` watches.  If the edge is present in the next
round, a surviving agent `1` returns, and agent `0` learns whether it survived; if the edge is
missing, agent `1` terminates and agent `0` visits the other node, which is safe if agent `1`
was destroyed. -/
def ring3Act (s : ℕ) (view : DView ℕ 2) : ℕ × ℕ × PebOp × Action 2 :=
  let q : Fin 2 := if view.avail 0 then 0 else 1
  match s with
  | 0 => (2 + q.val, 0, .keep, .wait)
  | 1 => (4 + q.val, 0, .keep, .go q)
  | 2 => if view.avail 0 then (6, 0, .keep, .wait) else (8, 0, .keep, .go 1)
  | 3 => if view.avail 1 then (7, 0, .keep, .wait) else (8, 0, .keep, .go 0)
  | 4 => if view.avail 1 then (8, 0, .keep, .go 1) else (0, 0, .keep, .stop [0])
  | 5 => if view.avail 0 then (8, 0, .keep, .go 0) else (0, 0, .keep, .stop [1])
  | 6 => (0, 0, .keep, .stop (if view.mates = [] then [0] else [1]))
  | 7 => (0, 0, .keep, .stop (if view.mates = [] then [1] else [0]))
  | _ => (0, 0, .keep, .stop (if view.entry = some 1 then [0] else [1]))

/-- The protocol of `ring3Act`: agent `0` starts in state `0`, agent `1` in state `1`. -/
def ring3Proto : DProtocol ℕ 2 := ⟨fun i => i, 0, ring3Act⟩

/-- The missing ports of a round: none, or one edge of the ring of three nodes. -/
def cutO : Option (ZMod 3) → ZMod 3 → Fin 2 → Bool
  | none => fun _ _ => false
  | some e => ringCut e

/-- An admissible schedule on the ring of three nodes removes no edge or one edge in a round. -/
theorem admissible_ring3 {miss : ℕ → ZMod 3 → Fin 2 → Bool}
    (h : Admissible 1 (oring 3 le_rfl) miss) (t : ℕ) : ∃ o, miss t = cutO o := by
  have hs : ∀ x, miss t (x + 1) 1 = miss t x 0 := fun x => h.symm t x 0 (show (0 : ℕ) < 2 by norm_num)
  have fc : ∀ p : Fin 2, p = 0 ∨ p = 1 := by decide
  have h1 : ∀ z, miss t z 1 = miss t (z - 1) 0 := fun z => by
    rw [← hs (z - 1), sub_add_cancel]
  by_cases hx : ∃ x, miss t x 0 = true
  · obtain ⟨x, hx⟩ := hx
    have huniq : ∀ y, miss t y 0 = true → y = x := by
      intro y hy
      by_contra hne
      have hsub : ((({(x, 0), (x + 1, 1), (y, 0)} : Finset (ZMod 3 × Fin 2))) :
          Set (ZMod 3 × Fin 2)) ⊆ missingEnds (oring 3 le_rfl) (miss t) := by
        intro q hq
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨(by decide : (0 : Fin 2).val < 2), hx⟩
        · exact ⟨(by decide : (1 : Fin 2).val < 2), (hs x).trans hx⟩
        · exact ⟨(by decide : (0 : Fin 2).val < 2), hy⟩
      have h3 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (h.count t)
      rw [Set.ncard_coe_finset] at h3
      have : ∀ x y : ZMod 3, y ≠ x →
          ({(x, 0), (x + 1, 1), (y, 0)} : Finset (ZMod 3 × Fin 2)).card = 3 := by decide
      rw [this x y hne] at h3
      omega
    refine ⟨some x, ?_⟩
    funext z p
    rw [Bool.eq_iff_iff]
    simp only [cutO, ringCut, decide_eq_true_eq]
    rcases fc p with rfl | rfl
    · constructor
      · exact fun q => Or.inl ⟨huniq z q, rfl⟩
      · rintro (⟨rfl, -⟩ | ⟨-, q⟩)
        · exact hx
        · exact absurd q (by decide)
    · rw [h1 z]
      constructor
      · exact fun q => Or.inr ⟨by rw [← huniq _ q, sub_add_cancel], rfl⟩
      · rintro (⟨-, q⟩ | ⟨rfl, -⟩)
        · exact absurd q (by decide)
        · rw [add_sub_cancel_right]; exact hx
  · push Not at hx
    refine ⟨none, ?_⟩
    funext z p
    rcases fc p with rfl | rfl
    · simpa [cutO] using hx z
    · rw [h1 z]; simpa [cutO] using hx (z - 1)

/-- The outputs of the terminated agents of a configuration lead to the black hole. -/
def outputsOk (b : ZMod 3) (c : DConfig (ZMod 3) ℕ 2 2) (i : Fin 2) : Bool :=
  match c.base.status i with
  | .done out => decide (follow (net (oring 3 le_rfl)) (c.base.pos i) out = some b)
  | _ => true

/-- The agent has terminated. -/
def isDone (c : DConfig (ZMod 3) ℕ 2 2) (i : Fin 2) : Bool :=
  match c.base.status i with
  | .done _ => true
  | _ => false

/-- One round of `ring3Proto` on the ring of three nodes. -/
def round3 (b : ZMod 3) (o : Option (ZMod 3)) (c : DConfig (ZMod 3) ℕ 2 2) :
    DConfig (ZMod 3) ℕ 2 2 :=
  dround (oring 3 le_rfl) b (cutO o) .tokens .seeing ring3Proto c

/-- The first three rounds, for every black hole and every choice of the adversary: outputs are
correct, after three rounds nobody is active and somebody has terminated. -/
theorem ring3_check : ∀ b : ZMod 3, b ≠ 0 → ∀ o0 o1 o2 : Option (ZMod 3),
    let c1 := round3 b o0 (dinit ring3Proto 0 .tokens 1)
    let c2 := round3 b o1 c1
    let c3 := round3 b o2 c2
    (∀ i, outputsOk b c1 i = true ∧ outputsOk b c2 i = true ∧ outputsOk b c3 i = true ∧
      c3.base.status i ≠ .here) ∧ ∃ i, isDone c3 i = true := by
  decide +kernel

/-- **Two agents solve the ring of three nodes** within three rounds. -/
theorem ring3_solves : DSolves 1 (oring 3 le_rfl) 0 .tokens 1 .seeing ring3Proto 2 := by
  intro b hb miss hm
  obtain ⟨o0, h0⟩ := admissible_ring3 hm 0
  obtain ⟨o1, h1⟩ := admissible_ring3 hm 1
  obtain ⟨o2, h2⟩ := admissible_ring3 hm 2
  have hc := ring3_check b hb o0 o1 o2
  set R := drun (k := 2) (oring 3 le_rfl) b 0 miss .tokens 1 .seeing ring3Proto with hR
  have e1 : R 1 = round3 b o0 (dinit ring3Proto 0 .tokens 1) := by
    change dround _ _ (miss 0) _ _ _ _ = _
    rw [h0]; rfl
  have e2 : R 2 = round3 b o1 (R 1) := by
    change dround _ _ (miss 1) _ _ _ _ = _
    rw [h1]; rfl
  have e3 : R 3 = round3 b o2 (R 2) := by
    change dround _ _ (miss 2) _ _ _ _ = _
    rw [h2]; rfl
  simp only [← e1, ← e2, ← e3] at hc
  obtain ⟨hall, i0, hi0⟩ := hc
  have ok : ∀ (c : DConfig (ZMod 3) ℕ 2 2) i out, outputsOk b c i = true →
      c.base.status i = .done out → follow (net (oring 3 le_rfl)) (c.base.pos i) out = some b := by
    intro c i out h hd
    unfold outputsOk at h
    rw [hd] at h
    exact of_decide_eq_true h
  have frozen : ∀ t i, (R (3 + t)).base.status i = (R 3).base.status i ∧
      (R (3 + t)).base.pos i = (R 3).base.pos i := by
    intro t
    induction t with
    | zero => exact fun i => ⟨rfl, rfl⟩
    | succ t ih =>
      intro i
      have hne : ¬ (R (3 + t)).base.status i = .here := (ih i).1 ▸ (hall i).2.2.2
      have hmv : dmoveOf (oring 3 le_rfl) b (miss (3 + t)) .seeing ring3Proto (R (3 + t)) i =
        ((R (3 + t)).base.pos i, (R (3 + t)).base.entry i, (R (3 + t)).base.status i,
          (R (3 + t)).failed i) := ite_eq_right hne
      constructor
      · change (dmoveOf (oring 3 le_rfl) b (miss (3 + t)) .seeing ring3Proto
          (R (3 + t)) i).2.2.1 = _
        rw [hmv]; exact (ih i).1
      · change (dmoveOf (oring 3 le_rfl) b (miss (3 + t)) .seeing ring3Proto
          (R (3 + t)) i).1 = _
        rw [hmv]; exact (ih i).2
  refine ⟨3, ?_, ?_⟩
  · unfold isDone at hi0
    cases hst : (R 3).base.status i0 with
    | done out => exact ⟨i0, out, hst, ok _ _ _ (hall i0).2.2.1 hst⟩
    | here => rw [hst] at hi0; cases hi0
    | dead => rw [hst] at hi0; cases hi0
  · intro t i out hd
    change (R t).base.status i = _ at hd
    change follow _ ((R t).base.pos i) out = _
    match t, hd with
    | 0, hd => cases hd
    | 1, hd => exact ok _ _ _ (hall i).1 hd
    | 2, hd => exact ok _ _ _ (hall i).2.1 hd
    | t + 3, hd =>
      rw [Nat.add_comm t 3] at hd ⊢
      rw [(frozen t i).2]
      exact ok _ _ _ (hall i).2.2.1 ((frozen t i).1 ▸ hd)

/-- The two-agent algorithm of the witness (idle for a port bound other than `2`). -/
def ring3Algo : SizeAlgo where
  P := fun _ D => match D with
    | 2 => ring3Proto
    | _ => ⟨fun _ => 0, 0, fun s _ => (s, 0, .keep, .wait)⟩
  k := 2

/-- **The class of the row is met** (`QuestionOn.Met`): two agents solve the ring of three nodes,
an admitted instance of the model.  So the model is not degenerate and the uniform reading of the
row (every ring, not each ring) is needed. -/
theorem class_met : QuestionOn.Met model_dynamic_ring (fun _ => True) :=
  ⟨ring3Algo, (⟨3, le_rfl, 0⟩ : DRingInst), ring_footprint_connected 3 le_rfl, trivial,
    ring3_solves⟩

/-- **The class of the row is inhabited** (`QuestionOn.Inhabited`). -/
theorem class_inhabited : QuestionOn.Inhabited model_dynamic_ring (fun _ => True) :=
  class_met.inhabited

end MobilityMatters.Survey.BlackHoleSearch.Rows.DynamicRingAgentsLower
