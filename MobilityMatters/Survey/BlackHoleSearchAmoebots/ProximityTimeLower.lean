module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourMotions
public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Bound.BlackHoleSearchAmoebots.Proximity

@[expose] public section

/-!
# Proximity black hole search needs `Ω(N)` rounds ([DiLuna2026Proximity], Theorem 5)

Hub task #7397.  Model: `ParticleModel.lean`, unchanged, with its declared restrictions (three particles, no Δ
start).  Source: arXiv 2611.12170v1; pages are PDF pages.  The source proves the lower half of Theorem 5 in one
sentence (p. 22): "to be sure that the BH is discovered, the particles must visit each of the vertices at least
once.  Again, the epochs necessary to do so are at least Ω(n)".

**Result.**  For every algorithm, every admitted area with `N` nodes and every admitted start on it, some place of the
black hole makes the fair round-robin run last more than `b` rounds, for every `b` with `3 b + 21 < N`.  The
constants depend on nothing: not on the algorithm, its number of colours, the area or the start.

**Proof.**  In the round-robin run `k` rounds end by event `6 k` (`rounds_le`), and in `6 b` events the three
particles occupy at most `3 + 3 b` nodes (`card_vis`).  Compare each black hole with one reference run whose black
hole lies outside the area.  As long as no particle has entered the black hole, the two runs are in the same state
(`states_agree`).  So if every black hole is found within `b` rounds, then each node of the area has been occupied, or it is
a candidate in the one final configuration of the reference run, and then it is one of the 18 nodes in `N₂` of particle `0`.
A node need not be visited, as the source says; at most 18 nodes are not.

| Source | Lean name | Status |
|---|---|---|
| Theorem 5 (p. 21-22), lower half: an admissible run with more than `b` rounds if `3 b + 21 < N`; every admitted area and start | `late_hole` | PROVED |
| the same on the time of the model: `N ≤ 3 · time + 21`, or no uniform bound exists | `time_lower` | PROVED |
| the same with one constant for all algorithms, areas and starts | `EveryArea`, `every_area` | PROVED |
| row `obligation_lb_DiLuna2026Proximity_proximity_2_at_model`, in the library's form `NeedsOmegaTimeT` | `row_lb_proximity_2` (the same as `ProposedOmega`, `proposed_omega`) | PROVED |

Hypotheses: `late_hole` and `time_lower` ask only that the world is admitted; they do not ask that the algorithm solves
anything.  `NeedsOmegaTimeT` speaks, by its definition, of the algorithms that solve every admitted instance;
there is one (`ProximityLinear.row_proximity_0`, `18 N` rounds, not imported here), so the row is not vacuous and the
time is `Θ(N)`.
The black hole is chosen by the adversary: the statement is not made for each place of the black hole.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-! ## The particles stay in the area -/

/-- Nodes, targets and pending targets lie in the area. -/
structure Inside (A : Area) {c : ℕ} (s : State c) : Prop where
  head : ∀ i, A.Has (s.cfg.shape i).head
  tail : ∀ i x, (s.cfg.shape i).tail = some x → A.Has x
  pend : ∀ i k x, s.pending i = some (k, .toward x) → A.Has x

theorem moveShape_inside {ι : Type} [DecidableEq ι] (c : ι → Silbot.Shape) (i : ι) (a : Silbot.Decision)
    {Q : Node → Prop} (h : Q (c i).head) (ht : ∀ x, (c i).tail = some x → Q x)
    (ha : ∀ x, a = .toward x → Q x) :
    Q (Silbot.moveShape c i a).head ∧ ∀ x, (Silbot.moveShape c i a).tail = some x → Q x := by
  cases hc : (c i).tail with
  | some y =>
    by_cases hy : Silbot.occupiedAt c y
    · rw [Silbot.contract_blocked c i y a hc hy]; exact ⟨h, ht⟩
    · rw [Silbot.contract_forced c i y a hc hy]
      exact ⟨ht y hc, fun x hx => by cases hx⟩
  | none =>
    cases a with
    | stay =>
      have e : Silbot.moveShape c i .stay = c i := by simp [Silbot.moveShape, hc]
      rw [e]; exact ⟨h, ht⟩
    | toward w =>
      by_cases he : lattice.Adj (c i).head w ∧ ¬ Silbot.edgeOccupied c (c i).head w
      · rw [Silbot.expand_on_free_edge c i w hc he.1 he.2]
        exact ⟨h, fun x hx => by cases hx; exact ha _ rfl⟩
      · have e : Silbot.moveShape c i (.toward w) = c i := by simp [Silbot.moveShape, hc, he]
        rw [e]; exact ⟨h, ht⟩

theorem resolve_inside {A : Area} {s : Silbot.Shape} {o : LocalOrientation} {a : Silbot.Action} {x : Node}
    (h : resolve A s o a = .toward x) : A.Has x := by
  cases a with
  | stay => simp [resolve] at h
  | expand d =>
    by_cases h3 : A.Has (s.head + dirVec (o.toGlobal d))
    · have h4 : resolve A s o (.expand d) = .toward (s.head + dirVec (o.toGlobal d)) := ite_eq_left h3
      rw [h4] at h
      injection h with h
      rw [← h]; exact h3
    · have h4 : resolve A s o (.expand d) = .stay := ite_eq_right h3
      rw [h4] at h
      cases h

theorem decision_inside {P : Algo} {A : Area} {s : Config (P.extra + 1)} {i : Fin 3} {o : LocalOrientation}
    {k : Option (Fin (P.extra + 1))} {x : Node} (h : decision P A s i o = (k, .toward x)) : A.Has x := by
  have h2 := congrArg Prod.snd h
  by_cases h1 : (s.shape i).tail = none
  · have h3 : decision P A s i o =
        ((P.rule (look A s i o)).1, resolve A (s.shape i) o (P.rule (look A s i o)).2) := ite_eq_left h1
    rw [h3] at h2
    exact resolve_inside h2
  · have h3 : decision P A s i o = (none, .stay) := ite_eq_right h1
    rw [h3] at h2
    cases h2

section Step
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {s : State (P.extra + 1)}

/-- A look changes no configuration. -/
theorem look_cfg (i : Fin 3) : (s.step P w o (.look i)).cfg = s.cfg := by
  by_cases h : s.cfg.alive i = true ∧ s.pending i = none
  · rw [step_look P w o h.1 h.2]
  · rw [step_look_idle P w o h]

/-- A move changes only the shape of the particle that moves. -/
theorem move_shape {i j : Fin 3} (hj : j ≠ i) :
    (s.step P w o (.move i)).cfg.shape j = s.cfg.shape j := by
  by_cases ha : s.cfg.alive i = true
  · cases hp : s.pending i with
    | none => rw [step_move_idle P w o (Or.inr hp)]
    | some a =>
      rw [step_move P w o ha hp]
      exact Function.update_of_ne hj _ _
  · rw [step_move_idle P w o (Or.inl (by simpa using ha))]

theorem inside_step (h : Inside w.area s) (e : Silbot.Event (Fin 3)) :
    Inside w.area (s.step P w o e) := by
  cases e with
  | idle => exact h
  | look i =>
    by_cases hc : s.cfg.alive i = true ∧ s.pending i = none
    · rw [step_look P w o hc.1 hc.2]
      refine ⟨h.head, h.tail, fun j k x hx => ?_⟩
      have hx' : Function.update s.pending i (some (decision P w.area s.cfg i (o i))) j =
        some (k, .toward x) := hx
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at hx'
        exact decision_inside (Option.some.inj hx')
      · rw [Function.update_of_ne hj] at hx'
        exact h.pend j k x hx'
    · rw [step_look_idle P w o hc]; exact h
  | move i =>
    by_cases ha : s.cfg.alive i = true
    · cases hp : s.pending i with
      | none => rw [step_move_idle P w o (Or.inr hp)]; exact h
      | some a =>
        rw [step_move P w o ha hp]
        obtain ⟨m1, m2⟩ := moveShape_inside s.cfg.living ⟨i, ha⟩ a.2 (Q := w.area.Has) (h.head i)
          (h.tail i) (fun x hx => h.pend i a.1 x (by rw [hp, ← hx]))
        have hs : ∀ j, (s.cfg.act w.hole i ha a).shape j =
            Function.update s.cfg.shape i (Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2) j := fun _ => rfl
        refine ⟨fun j => ?_, fun j x hx => ?_, fun j k x hx => ?_⟩
        · show w.area.Has ((s.cfg.act w.hole i ha a).shape j).head
          rw [hs]
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; exact m1
          · rw [Function.update_of_ne hj]; exact h.head j
        · have hx' : ((s.cfg.act w.hole i ha a).shape j).tail = some x := hx
          rw [hs] at hx'
          by_cases hj : j = i
          · subst hj; rw [Function.update_self] at hx'; exact m2 x hx'
          · rw [Function.update_of_ne hj] at hx'; exact h.tail j x hx'
        · have hx' : Function.update s.pending i none j = some (k, .toward x) := hx
          by_cases hj : j = i
          · subst hj; rw [Function.update_self] at hx'; cases hx'
          · rw [Function.update_of_ne hj] at hx'; exact h.pend j k x hx'
    · rw [step_move_idle P w o (Or.inl (by simpa using ha))]; exact h

/-- A particle dies only on the black hole. -/
theorem alive_step (hs : ∀ i, s.cfg.alive i = true) (e : Silbot.Event (Fin 3))
    (hh : ∀ i, ((s.step P w o e).cfg.shape i).head ≠ w.hole) :
    ∀ i, (s.step P w o e).cfg.alive i = true := by
  cases e with
  | idle => exact hs
  | look i => rw [look_cfg]; exact hs
  | move i =>
    cases hp : s.pending i with
    | none => rw [step_move_idle P w o (Or.inr hp)]; exact hs
    | some a =>
      have h1 := hh i
      rw [step_move P w o (hs i) hp] at h1 ⊢
      change ((Function.update s.cfg.shape i
        (Silbot.moveShape s.cfg.living ⟨i, hs i⟩ a.2)) i).head ≠ w.hole at h1
      rw [Function.update_self] at h1
      intro j
      show Function.update s.cfg.alive i
        (decide ((Silbot.moveShape s.cfg.living ⟨i, hs i⟩ a.2).head ≠ w.hole)) j = true
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact decide_eq_true h1
      · rw [Function.update_of_ne hj]; exact hs j

end Step

/-- The place of the black hole matters only when a particle enters it. -/
theorem step_hole {P : Algo} {A : Area} {p : Fin 3 → Node} {g h : Node} {o : Fin 3 → LocalOrientation}
    {s : State (P.extra + 1)} (e : Silbot.Event (Fin 3))
    (h1 : ∀ i, ((s.step P ⟨A, g, p⟩ o e).cfg.shape i).head ≠ g)
    (h2 : ∀ i, ((s.step P ⟨A, g, p⟩ o e).cfg.shape i).head ≠ h) :
    s.step P ⟨A, h, p⟩ o e = s.step P ⟨A, g, p⟩ o e := by
  cases e with
  | idle => rfl
  | look i => rfl
  | move i =>
    by_cases ha : s.cfg.alive i = true
    · cases hp : s.pending i with
      | none => rw [step_move_idle P _ o (Or.inr hp), step_move_idle P _ o (Or.inr hp)]
      | some a =>
        have k1 := h1 i
        have k2 := h2 i
        rw [step_move P _ o ha hp] at k1 k2
        rw [step_move P _ o ha hp, step_move P _ o ha hp]
        change ((Function.update s.cfg.shape i
          (Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2)) i).head ≠ g at k1
        change ((Function.update s.cfg.shape i
          (Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2)) i).head ≠ h at k2
        rw [Function.update_self] at k1 k2
        have e1 : decide ((Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2).head ≠ h) =
            decide ((Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2).head ≠ g) := by
          rw [decide_eq_true k1, decide_eq_true k2]
        have e2 : s.cfg.act h i ha a = s.cfg.act g i ha a := by
          show Config.mk _ _ (Function.update s.cfg.alive i
              (decide ((Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2).head ≠ h))) =
            Config.mk _ _ (Function.update s.cfg.alive i
              (decide ((Silbot.moveShape s.cfg.living ⟨i, ha⟩ a.2).head ≠ g)))
          rw [e1]
        show State.mk (s.cfg.act h i ha a) _ = State.mk (s.cfg.act g i ha a) _
        rw [e2]
    · have hf : s.cfg.alive i = false := by simpa using ha
      rw [step_move_idle P _ o (Or.inl hf), step_move_idle P _ o (Or.inl hf)]

/-! ## The reference run -/

section Ref
variable {P : Algo} {A : Area} {p : Fin 3 → Node} {g h : Node} {r : Silbot.Run (Fin 3)}

theorem states_inside (hp : ∀ i, A.Has (p i)) : ∀ t, Inside A (states P ⟨A, g, p⟩ r t)
  | 0 => ⟨hp, fun i x hx => by simp [states, initial] at hx, fun i k x hx => by
      simp [states, initial] at hx⟩
  | t + 1 => inside_step (w := ⟨A, g, p⟩) (states_inside hp t) (r.ev t)

theorem head_ne (hp : ∀ i, A.Has (p i)) (hg : ¬ A.Has g) (t : ℕ) (i : Fin 3) :
    ((states P ⟨A, g, p⟩ r t).cfg.shape i).head ≠ g := fun e =>
  hg (e ▸ (states_inside hp t).head i)

theorem states_alive (hp : ∀ i, A.Has (p i)) (hg : ¬ A.Has g) :
    ∀ t i, (states P ⟨A, g, p⟩ r t).cfg.alive i = true
  | 0, _ => rfl
  | t + 1, i => alive_step (w := ⟨A, g, p⟩) (states_alive hp hg t) (r.ev t) (head_ne hp hg (t + 1)) i

/-- **Until a particle enters the black hole, its place has no effect.** -/
theorem states_agree (hp : ∀ i, A.Has (p i)) (hg : ¬ A.Has g) {T : ℕ}
    (hT : ∀ t ≤ T, ∀ i, ((states P ⟨A, g, p⟩ r t).cfg.shape i).head ≠ h) :
    ∀ t ≤ T, states P ⟨A, h, p⟩ r t = states P ⟨A, g, p⟩ r t
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := states_agree hp hg hT t (by omega)
    show (states P ⟨A, h, p⟩ r t).step P ⟨A, h, p⟩ r.orient (r.ev t) = _
    rw [ih]
    exact step_hole (r.ev t) (head_ne hp hg (t + 1)) (hT (t + 1) ht)

end Ref

/-! ## Counting in the round-robin run -/

theorem ev_look (k : ℕ) (i : Fin 3) : roundRobin.ev (6 * k + 2 * i) = .look i := by
  have hi := i.isLt
  have h : turn (6 * k + 2 * i) = i := Fin.ext (by simp only [turn]; omega)
  simp only [roundRobin, h]
  rw [ite_eq_left (by omega)]

theorem ev_move (k : ℕ) (i : Fin 3) : roundRobin.ev (6 * k + 2 * i + 1) = .move i := by
  have hi := i.isLt
  have h : turn (6 * k + 2 * i + 1) = i := Fin.ext (by simp only [turn]; omega)
  simp only [roundRobin, h]
  rw [ite_eq_right (by omega)]

/-- **`k` rounds end by event `6 k`.** -/
theorem rounds_le {c : ℕ} {s : ℕ → State c} {k u : ℕ} (h : Silbot.Rounds (Epoch roundRobin s) k u) :
    u ≤ 6 * k := by
  induction h with
  | zero => exact Nat.zero_le _
  | @next k a b _ _ h3 ih =>
    by_contra hlt
    refine h3 (6 * (k + 1)) (by omega) ⟨by omega, fun i => Or.inr ?_⟩
    have hi := i.isLt
    exact ⟨6 * k + 2 * i, by omega, 6 * k + 2 * i + 1, by omega, by omega, ev_look k i, ev_move k i⟩

section Count
variable (P : Algo) (w : World)

/-- The nodes occupied by time `T` in the round-robin run. -/
noncomputable def vis (T : ℕ) : Finset Node := (Finset.range (T + 1)).biUnion fun t =>
  Finset.univ.image fun i => ((states P w roundRobin t).cfg.shape i).head

variable {P w}

theorem mem_vis {T : ℕ} {x : Node} :
    x ∈ vis P w T ↔ ∃ t ≤ T, ∃ i, ((states P w roundRobin t).cfg.shape i).head = x := by
  simp only [vis, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and,
    Nat.lt_succ_iff]

/-- **At most one new node for each move.** -/
theorem card_vis : ∀ m, (vis P w (2 * m)).card ≤ 3 + m
  | 0 => by
    have h : vis P w (2 * 0) ⊆ Finset.univ.image fun i => ((states P w roundRobin 0).cfg.shape i).head := by
      intro x hx
      obtain ⟨t, ht, i, hi⟩ := mem_vis.1 hx
      have ht0 : t = 0 := by omega
      subst ht0
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
    exact (Finset.card_le_card h).trans (Finset.card_image_le.trans (by simp))
  | m + 1 => by
    have ih := card_vis m
    have e1 : roundRobin.ev (2 * m) = .look (turn (2 * m)) := by simp [roundRobin]
    have e2 : roundRobin.ev (2 * m + 1) = .move (turn (2 * m + 1)) := by
      simp only [roundRobin]; rw [ite_eq_right (by omega)]
    have s1 : (states P w roundRobin (2 * m + 1)).cfg = (states P w roundRobin (2 * m)).cfg := by
      show (State.step P w _ _ (roundRobin.ev (2 * m))).cfg = _
      rw [e1]; exact look_cfg _
    have s2 : ∀ j, j ≠ turn (2 * m + 1) → (states P w roundRobin (2 * m + 1 + 1)).cfg.shape j =
        (states P w roundRobin (2 * m)).cfg.shape j := by
      intro j hj
      rw [← s1]
      show (State.step P w _ _ (roundRobin.ev (2 * m + 1))).cfg.shape j = _
      rw [e2]; exact move_shape hj
    have h : vis P w (2 * (m + 1)) ⊆
        insert ((states P w roundRobin (2 * m + 1 + 1)).cfg.shape (turn (2 * m + 1))).head
          (vis P w (2 * m)) := by
      intro x hx
      obtain ⟨t, ht, i, hi⟩ := mem_vis.1 hx
      rw [Finset.mem_insert]
      rcases (by omega : t ≤ 2 * m ∨ t = 2 * m + 1 ∨ t = 2 * m + 1 + 1) with h1 | h1 | h1
      · exact Or.inr (mem_vis.2 ⟨t, h1, i, hi⟩)
      · subst h1
        rw [s1] at hi
        exact Or.inr (mem_vis.2 ⟨2 * m, le_rfl, i, hi⟩)
      · subst h1
        by_cases hj : i = turn (2 * m + 1)
        · subst hj; exact Or.inl hi.symm
        · rw [s2 i hj] at hi
          exact Or.inr (mem_vis.2 ⟨2 * m, le_rfl, i, hi⟩)
    have h2 := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
    omega

end Count

/-- The 18 displacements of `N₂` (p. 3). -/
def disp : Finset Node :=
  (Finset.univ.image dirVec ∪
    Finset.univ.image fun q : ZMod 6 × ZMod 6 => dirVec q.1 + dirVec q.2).erase 0

theorem card_disp : disp.card = 18 := by decide +kernel

theorem mem_disp {u x : Node} (h : InN2 u x) : x ∈ disp.image fun v => u + v := by
  obtain ⟨hne, d, hd⟩ := h
  refine Finset.mem_image.2 ⟨x - u, Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, ?_⟩, by abel⟩
  rcases hd with hd | ⟨e, hd⟩
  · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨d, Finset.mem_univ _, ?_⟩)
    rw [hd]; abel
  · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(d, e), Finset.mem_univ _, ?_⟩)
    rw [hd]; abel

/-! ## The bound -/

/-- The run is solved after at most `b` rounds (the clause of `UniformBound` for one run). -/
def Within (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (b : ℕ) : Prop :=
  ∃ t, SolvedFrom .proximity P w r t ∧
    (t = 0 ∨ ∃ k ≤ b, ∃ u ≥ t, Silbot.Rounds (Epoch r (states P w r)) k u)

theorem Within.mono {P : Algo} {w : World} {r : Silbot.Run (Fin 3)} {b b' : ℕ} (hb : b ≤ b')
    (h : Within P w r b) : Within P w r b' := by
  obtain ⟨t, h1, h2⟩ := h
  exact ⟨t, h1, h2.imp_right fun ⟨k, hk, hu⟩ => ⟨k, hk.trans hb, hu⟩⟩

/-- **The count**: if the round-robin run finds every black hole within `b` rounds, the area is small. -/
theorem area_le {P : Algo} {A : Area} {p : Fin 3 → Node} (hp : ∀ i, A.Has (p i)) {b : ℕ}
    (H : ∀ h, A.Has h → (∀ i, p i ≠ h) → Within P ⟨A, h, p⟩ roundRobin b) :
    A.nodes.card ≤ 3 * b + 21 := by
  classical
  let g : Node := (A.x1 + 1, 0)
  have hg : ¬ A.Has g := by
    rintro ⟨⟨-, h1⟩, -⟩
    have h1' : A.x1 + 1 ≤ A.x1 := h1
    omega
  let S : ℕ → State (P.extra + 1) := states P ⟨A, g, p⟩ roundRobin
  let u : Node := ((S (6 * b)).cfg.shape 0).head
  have hsub : A.nodes ⊆ vis P ⟨A, g, p⟩ (2 * (3 * b)) ∪ disp.image fun v => u + v := by
    intro x hx
    have hxA := Area.mem_nodes.1 hx
    rw [Finset.mem_union]
    by_cases hv : x ∈ vis P ⟨A, g, p⟩ (2 * (3 * b))
    · exact Or.inl hv
    · right
      have hT : ∀ t ≤ 6 * b, ∀ i, ((states P ⟨A, g, p⟩ roundRobin t).cfg.shape i).head ≠ x :=
        fun t ht i e => hv (mem_vis.2 ⟨t, by omega, i, e⟩)
      have hagree := states_agree (h := x) hp hg hT
      obtain ⟨t, ⟨-, h2, h3⟩, h4⟩ := H x hxA fun i => hT 0 (Nat.zero_le _) i
      have ht : t ≤ 6 * b := by
        rcases h4 with h4 | ⟨k, hk, u', hu, hR⟩
        · omega
        · have := rounds_le hR
          omega
      have hcfg : (states P ⟨A, x, p⟩ roundRobin t).cfg = (S (6 * b)).cfg := by
        rw [← h2 (6 * b) ht, hagree (6 * b) le_rfl]
      have hal : (states P ⟨A, x, p⟩ roundRobin t).cfg.alive 0 = true := by
        rw [hcfg]; exact states_alive hp hg _ _
      obtain ⟨h5, h6⟩ := h3 0 hal
      have h7 := (h6 _ h5).1
      rw [hcfg] at h7
      exact mem_disp h7
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (vis P ⟨A, g, p⟩ (2 * (3 * b))).card ≤ 3 + 3 * b := card_vis (3 * b)
  have h3 : (disp.image fun v => u + v).card ≤ 18 := Finset.card_image_le.trans card_disp.le
  omega

/-- **Theorem 5, lower half, on every admitted area and start**: if `3 b + 21 < N`, some place of the black hole
gives an admitted world in which the round-robin run, which is admissible, is not solved within `b` rounds. -/
theorem late_hole (P : Algo) {w : World} (hw : w.Admitted) {b : ℕ}
    (hN : 3 * b + 21 < w.area.nodes.card) :
    ∃ h, World.Admitted ⟨w.area, h, w.start⟩ ∧ Admissible P ⟨w.area, h, w.start⟩ roundRobin ∧
      ¬ Within P ⟨w.area, h, w.start⟩ roundRobin b := by
  by_contra hcon
  push Not at hcon
  refine absurd (area_le (P := P) hw.start_mem (b := b) fun h hh hs => ?_) (not_le.2 hN)
  exact hcon h ⟨hw.proper, hh, hw.start_mem, hs, hw.distinct, hw.connected, hw.not_delta⟩
    (exists_admissible _ _)

/-- **On the time of the model**: for some place of the black hole, `N ≤ 3 · time + 21`, or no number of
rounds is enough for all admissible runs. -/
theorem time_lower (P : Algo) {w : World} (hw : w.Admitted) :
    ∃ h, World.Admitted ⟨w.area, h, w.start⟩ ∧
      (¬ model_proximity.timeBounded P ⟨w.area, h, w.start⟩ ∨
        w.area.nodes.card ≤ 3 * model_proximity.time P ⟨w.area, h, w.start⟩ + 21) := by
  classical
  by_cases hN : 22 ≤ w.area.nodes.card
  · obtain ⟨h, h1, h2, h3⟩ := late_hole P hw (b := (w.area.nodes.card - 22) / 3) (by omega)
    refine ⟨h, h1, ?_⟩
    by_cases hb : model_proximity.timeBounded P ⟨w.area, h, w.start⟩
    · right
      have hb' : ∃ b, UniformBound .proximity P ⟨w.area, h, w.start⟩ b := hb
      have ht : UniformBound .proximity P ⟨w.area, h, w.start⟩
          (model_proximity.time P ⟨w.area, h, w.start⟩) := by
        show UniformBound .proximity P ⟨w.area, h, w.start⟩
          (if h' : ∃ b, UniformBound .proximity P ⟨w.area, h, w.start⟩ b then Nat.find h' else 0)
        rw [dite_eq_left hb']
        exact Nat.find_spec hb'
      by_contra hlt
      exact h3 (Within.mono (by omega) (ht _ h2))
    · exact Or.inl hb
  · exact ⟨w.hole, hw, Or.inr (by omega)⟩

/-! ## The statements for the library -/

/-- One constant for all algorithms, and every admitted area and start. -/
def EveryArea : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ (P : Algo) (w : World), w.Admitted →
    ∃ w' : World, w'.Admitted ∧ w'.area = w.area ∧ w'.start = w.start ∧
      (¬ model_proximity.timeBounded P w' ∨
        model_proximity.size w' ≤ c * model_proximity.time P w' + c)

theorem every_area : EveryArea := by
  refine ⟨21, by norm_num, fun P w hw => ?_⟩
  obtain ⟨h, h1, h2⟩ := time_lower P hw
  refine ⟨_, h1, rfl, rfl, h2.imp_right fun h3 => ?_⟩
  show w.area.nodes.card ≤ _
  omega

/-- **Proposal for the lower-bound row**: the time is `Ω(N)`, in the form of the library's `Ω` rows. -/
def ProposedOmega : Prop := NeedsOmegaTimeT model_proximity (fun w => model_proximity.size w)

open OneColourMotions in
/-- The rhombus with `(n + 3)²` nodes has more than `n` of them. -/
theorem card_rhomb (n : ℕ) : n ≤ (rhomb (n + 2) (n + 2)).nodes.card := by
  have h := Finset.card_le_card_of_injOn (s := Finset.range n) (t := (rhomb (n + 2) (n + 2)).nodes)
    (fun i => ((i : ℤ), (0 : ℤ)))
    (fun i hi => by
      have hi' : i < n := by simpa using hi
      refine Finset.mem_coe.2 (Area.mem_nodes.2 (has_rhomb.2 ?_))
      dsimp only
      omega)
    (fun i _ i' _ he => by
      have h1 : (i : ℤ) = i' := congrArg Prod.fst he
      exact_mod_cast h1)
  rwa [Finset.card_range] at h

open OneColourMotions in
/-- **The proposed row**, with a constant that does not depend on the algorithm. -/
theorem proposed_omega : ProposedOmega := by
  intro P _
  refine ⟨21, by norm_num, fun N => ?_⟩
  have hw : (cornerWorld (N + 2) (N + 2) (0, 1)).Admitted :=
    corner_admitted (by omega) (by omega) (has_rhomb.2 (by dsimp only; omega)) (by decide)
  obtain ⟨h, h1, h2⟩ := time_lower P hw
  refine ⟨_, h1, trivial, card_rhomb N, h2.imp_right fun h3 => ?_⟩
  show (rhomb (N + 2) (N + 2)).nodes.card ≤ _
  have h4 : (rhomb (N + 2) (N + 2)).nodes.card ≤ _ := h3
  omega

/-- **The row** `obligation_lb_DiLuna2026Proximity_proximity_2` at the model of the variant: the time is `Ω(N)`. -/
theorem row_lb_proximity_2 :
    Claims.black_hole_search_amoebots.obligation_lb_DiLuna2026Proximity_proximity_2_at_model :=
  proposed_omega

end MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower

#print axioms MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower.late_hole
#print axioms MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower.every_area
#print axioms MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower.proposed_omega
#print axioms MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityTimeLower.row_lb_proximity_2
