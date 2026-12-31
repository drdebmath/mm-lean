module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.LineStart

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): three colours suffice

Hub task #1862.  **[DiLuna2017Mutual] Theorem 5.1 p. 44** in the survey model: `Program.containProg`,
a three-colour program after Algorithm 2 with the change recorded in `Program.lean` (a segment
breaker terminates when it turns `Ext`), solves mutual visibility in ASYNC with rigid moves and no
agreement on the axes, in finite time.  The proof goes over the abstract runs of `Run.lean`: starts
on a line (`LineStart.lean`), then depletion (`Depletion.lean`), then the vertex phase
(`VertexRun.lean`).

| source | Lean name | status |
|---|---|---|
| two robots | `two_solves` | PROVED |
| three robots on a line, the outer two halted: the last break | `last_break` | PROVED |
| the end of the line phase gives a quiet configuration, or the last break | `line_finish` | PROVED |
| [DiLuna2017Mutual] Theorem 5.1 p. 44 on abstract runs | `solves` | PROVED |
| [DiLuna2017Mutual] Theorem 5.1 p. 44, the survey row (3 colours, finite time) | `obligation_DiLuna2017Mutual_lights_async_time_0_at_model_proof` | PROVED |

The row says that some program with at most three colours solves the problem.  It says nothing on
Algorithm 2 as printed, on moves that are not rigid, or on the number of rounds.
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start : Config k} {g : ℕ → GS k}

/-- From time `T` on no two robots meet, and in the end nobody moves and all see each other. -/
def Concl (g : ℕ → GS k) (T : ℕ) : Prop :=
  (∀ t ≥ T, Function.Injective (g t).pos) ∧ ∃ T', ∀ t ≥ T', (g t).pos = (g T').pos ∧
    ∀ i j, i ≠ j → SeesOpaque (g T').pos i j

/-! ## One robot that leaves and halts -/

/-- A robot has decided to go from `x` to `y`, or goes there, or is there with light `Adj`, or has
halted there. -/
def Aw (x y p : P) (l : Fin 3) (φ : Ph) : Prop :=
  (p = x ∧ φ = .decided (cA, y) false) ∨ ∃ a, Lf a ∧ EndSt x y a p l φ

/-- What an event other than a *Look* does to its robot. -/
def Mvs (p : P) (l : Fin 3) (φ : Ph) (p' : P) (l' : Fin 3) (φ' : Ph) : Prop :=
  (∃ o f, φ = .decided o f ∧ p' = p ∧ l' = o.1 ∧ φ' = if f then .done else .moving o.2) ∨
    (∃ z, φ = .moving z ∧ l' = l ∧ ((φ' = .moving z ∧ p' ∈ segment ℝ p z) ∨ (φ' = .idle ∧ p' = z)))

theorem events {a b : GS k} (hG : GStep a b) :
    (a = b) ∨ ∃ i, (∀ j, j ≠ i → b.pos j = a.pos j ∧ b.lt j = a.lt j ∧ b.ph j = a.ph j) ∧
      ((a.ph i = .idle ∧ ∃ out fin, Allowed (a.pos i) (a.lt i) (view a.pos a.lt i) out ∧
          (fin = true ↔ Halts (a.pos i) (a.lt i) (view a.pos a.lt i)) ∧ b.pos i = a.pos i ∧
          b.lt i = a.lt i ∧ b.ph i = .decided out fin) ∨
        Mvs (a.pos i) (a.lt i) (a.ph i) (b.pos i) (b.lt i) (b.ph i)) := by
  have u : ∀ {β : Type} (f : Fin k → β) (i : Fin k) (v : β), Function.update f i v i = v :=
    fun f i v => Function.update_self ..
  have u' : ∀ {β : Type} (f : Fin k → β) (i : Fin k) (v : β) (j : Fin k), j ≠ i →
      Function.update f i v j = f j := fun f i v j hj => Function.update_of_ne hj _ _
  cases hG with
  | stay => exact Or.inl rfl
  | look i out fin hi ha hf =>
    exact Or.inr ⟨i, fun j hj => ⟨rfl, rfl, u' _ _ _ j hj⟩, Or.inl ⟨hi, out, fin, ha, hf, rfl, rfl, u _ _ _⟩⟩
  | compute i out hi =>
    exact Or.inr ⟨i, fun j hj => ⟨rfl, u' _ _ _ j hj, u' _ _ _ j hj⟩,
      Or.inr (Or.inl ⟨out, false, hi, rfl, u _ _ _, u _ _ _⟩)⟩
  | finish i out hi =>
    exact Or.inr ⟨i, fun j hj => ⟨rfl, u' _ _ _ j hj, u' _ _ _ j hj⟩,
      Or.inr (Or.inl ⟨out, true, hi, rfl, u _ _ _, u _ _ _⟩)⟩
  | progress i z q hi hq =>
    refine Or.inr ⟨i, fun j hj => ⟨u' _ _ _ j hj, rfl, rfl⟩,
      Or.inr (Or.inr ⟨z, hi, rfl, Or.inl ⟨hi, ?_⟩⟩)⟩
    show Function.update a.pos i q i ∈ _
    rw [u]; exact hq
  | arrive i z hi =>
    exact Or.inr ⟨i, fun j hj => ⟨u' _ _ _ j hj, rfl, u' _ _ _ j hj⟩,
      Or.inr (Or.inr ⟨z, hi, rfl, Or.inr ⟨u _ _ _, u _ _ _⟩⟩)⟩

theorem Aw.move {x y p p' : P} {l l' : Fin 3} {φ φ' : Ph} (h : Aw x y p l φ)
    (hm : Mvs p l φ p' l' φ') : Aw x y p' l' φ' ∧ p' ∈ segment ℝ p y := by
  have mk : ∀ a, Lf a → EndSt x y a p' l' φ' → Aw x y p' l' φ' := fun a h1 h2 => Or.inr ⟨a, h1, h2⟩
  rcases h with ⟨h1, h2⟩ | ⟨a, ha, h⟩
  · rcases hm with ⟨o, f, h3, h4, h5, h6⟩ | ⟨z, h3, -⟩
    · rw [h2] at h3
      obtain ⟨rfl, rfl⟩ := Ph.dec_inj h3
      refine ⟨mk 2 (Or.inl rfl) (Or.inr (Or.inr (Or.inl ⟨rfl, ?_, h5, h6⟩))), ?_⟩
      · rw [h4, h1]; exact left_mem_segment ℝ _ _
      · rw [h4]; exact left_mem_segment ℝ _ _
    · rw [h2] at h3; cases h3
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, a2, a3, a1⟩ | ⟨rfl, a2, a3, a1⟩ | ⟨rfl, a2, a1⟩ |
      ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact absurd ha (by unfold Lf; decide)
    · exact absurd ha (by unfold Lf; decide)
    · rcases hm with ⟨o, f, h3, -⟩ | ⟨z, h3, h4, h5⟩
      · rw [a1] at h3; cases h3
      · rw [a1] at h3
        obtain rfl : y = z := by injection h3
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact ⟨mk 2 ha (Or.inr (Or.inr (Or.inl ⟨rfl, (convex_segment _ _).segment_subset a2
            (right_mem_segment ℝ _ _) h6, h4.trans a3, h5⟩))), h6⟩
        · exact ⟨mk 3 (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, h6, h4.trans a3, Or.inl h5⟩)))), by rw [h6]; exact right_mem_segment ℝ _ _⟩
    · rcases hm with ⟨o, f, h3, h4, h5, h6⟩ | ⟨z, h3, h4, h5⟩
      · rcases a1 with a1 | a1 | a1
        · rw [a1] at h3; cases h3
        · rw [a1] at h3
          obtain ⟨rfl, rfl⟩ := Ph.dec_inj h3
          exact ⟨mk 3 ha (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, h4.trans a2, h5, Or.inr (Or.inr h6)⟩)))), by rw [h4]; exact left_mem_segment ℝ _ _⟩
        · rw [a1] at h3; cases h3
      · rcases a1 with a1 | a1 | a1
        · rw [a1] at h3; cases h3
        · rw [a1] at h3; cases h3
        · rw [a1] at h3
          obtain rfl : y = z := by injection h3
          have h7 : p' = y := by
            rcases h5 with ⟨-, h5⟩ | ⟨-, h5⟩
            · rw [a2, segment_same] at h5; exact h5
            · exact h5
          refine ⟨mk 3 ha (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, h7, h4.trans a3, ?_⟩)))), by rw [h7]; exact right_mem_segment ℝ _ _⟩
          rcases h5 with ⟨h5, -⟩ | ⟨h5, -⟩
          · exact Or.inr (Or.inr h5)
          · exact Or.inl h5
    · rcases hm with ⟨o, f, h3, h4, h5, h6⟩ | ⟨z, h3, h4, h5⟩
      · rcases a1 with ⟨-, a1⟩ | ⟨-, a1⟩
        · rw [a1] at h3
          obtain ⟨rfl, rfl⟩ := Ph.dec_inj h3
          exact ⟨mk 4 ha (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨rfl, h4.trans a2, Or.inr ⟨h5, h6⟩⟩))))), by rw [h4]; exact left_mem_segment ℝ _ _⟩
        · rw [a1] at h3; cases h3
      · rcases a1 with ⟨-, a1⟩ | ⟨-, a1⟩ <;> rw [a1] at h3 <;> cases h3
    · exact absurd ha (by unfold Lf; decide)
    · exact absurd ha (by unfold Lf; decide)

theorem Aw.idle {x y p : P} {l : Fin 3} (h : Aw x y p l .idle) : l = cA ∧ p = y := by
  rcases h with ⟨-, h⟩ | ⟨a, ha, h⟩
  · cases h
  · rcases h with ⟨rfl, -⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨-, h1, h2, -⟩ | ⟨-, -, ⟨-, h⟩ | ⟨-, h⟩⟩ |
      ⟨-, -, -, h⟩ | ⟨rfl, -⟩
    · exact absurd ha (by unfold Lf; decide)
    · cases h
    · cases h
    · exact ⟨h2, h1⟩
    · cases h
    · cases h
    · cases h
    · exact absurd ha (by unfold Lf; decide)

theorem Aw.done {x y p : P} {l : Fin 3} (h : Aw x y p l .done) : p = y := by
  rcases h with ⟨-, h⟩ | ⟨a, ha, h⟩
  · cases h
  · obtain ⟨rfl, -⟩ := h.done rfl
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    all_goals first
      | exact h
      | exact absurd h (by decide)

theorem Aw.seg {x y p : P} {l : Fin 3} {φ : Ph} (h : Aw x y p l φ) : p ∈ segment ℝ x y := by
  rcases h with ⟨h, -⟩ | ⟨a, ha, h⟩
  · rw [h]; exact left_mem_segment ℝ _ _
  · rcases h with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h]; exact left_mem_segment ℝ _ _
    · rw [h]; exact left_mem_segment ℝ _ _
    · exact h
    · rw [h]; exact right_mem_segment ℝ _ _
    · rw [h]; exact right_mem_segment ℝ _ _
    · rw [h]; exact left_mem_segment ℝ _ _
    · rw [h]; exact left_mem_segment ℝ _ _

/-- A robot that has left and may turn `Ext` halts at its next *Look*. -/
theorem Aw.look {x y p : P} {l : Fin 3} {O : Finset (P × Fin 3)} {out : Fin 3 × P} {fin : Bool}
    (h : Aw x y p l .idle) (hT : l = cA → TurnsExt p l O) (ha : Allowed p l O out)
    (hf : fin = true ↔ Halts p l O) : Aw x y p l (.decided out fin) := by
  obtain ⟨hl, hp⟩ := h.idle
  have hT := hT hl
  have hfin : fin = true := hf.2 (Or.inr ⟨hl, hT⟩)
  have ho : out = (cE, p) := by
    rcases ha with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    all_goals exact absurd hT h
  exact Or.inr ⟨4, Or.inr (Or.inr rfl), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨rfl, hp, Or.inl ⟨hl, by rw [hfin, ho, hp]⟩⟩))))⟩

/-- **A robot halts** if it is not halted, leaves at a *Look* before it has left, and halts at a
*Look* after it. -/
theorem halts_of (hR : IsRun start g) {i : Fin k} {T : ℕ}
    (hZ : ∀ t ≥ T, (g t).lt i = cA → ∃ x y, Aw x y ((g t).pos i) ((g t).lt i) ((g t).ph i))
    (h1 : ∀ t ≥ T, ∀ out, (g t).ph i = .idle → (g t).lt i ≠ cA →
      Allowed ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) out → out.1 = cA)
    (h2 : ∀ t ≥ T, (g t).ph i = .idle → (g t).lt i = cA →
      TurnsExt ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i)) :
    ∃ t ≥ T, (g t).ph i = .done := by
  by_contra hno
  have hnd : ∀ t, (g t).ph i ≠ .done := fun t h =>
    hno ⟨max t T, le_max_right _ _, done_from hR h _ (le_max_left _ _)⟩
  have key : ∀ T' ≥ T, ∃ t ≥ T', (g t).ph i = .idle ∧ (g t).lt i ≠ cA ∧
      ∃ t' > t, (g (t' + 1)).lt i = cA := by
    intro T' hT'
    obtain ⟨t, ht, hi, out, -, ha, hh, t', ht', hl, -⟩ := exists_look hR hnd T'
    have hne : (g t).lt i ≠ cA := fun h => hh (Or.inr ⟨h, h2 t (by omega) hi h⟩)
    exact ⟨t, ht, hi, hne, t', ht', by rw [hl]; exact h1 t (by omega) out hi hne ha⟩
  obtain ⟨t, ht, -, -, t', ht', hl⟩ := key T le_rfl
  have hst : ∀ m, (g (t' + 1 + m)).lt i = cA := by
    intro m
    induction m with
    | zero => exact hl
    | succ m ih =>
      set t₂ := t' + 1 + m with ht₂
      show (g (t₂ + 1)).lt i = cA
      rcases events (hR.step t₂) with h | ⟨j, h3, h4⟩
      · rw [← h]; exact ih
      by_cases hij : i = j
      · subst hij
        rcases h4 with ⟨-, out, fin, -, -, -, h5, -⟩ | h4
        · rw [h5]; exact ih
        · rcases h4 with ⟨o, f, h5, -, h6, h7⟩ | ⟨z, -, h6, -⟩
          · rw [h6]
            obtain ⟨x, y, h8⟩ := hZ t₂ (by omega) ih
            rw [h5] at h8
            rcases h8 with ⟨-, h8⟩ | ⟨a, ha, h8⟩
            · rw [(Ph.dec_inj h8).1]
            · rcases h8 with ⟨-, -, -, h9⟩ | ⟨-, -, -, h9⟩ | ⟨-, -, -, h9⟩ | ⟨-, -, -, h9 | h9 | h9⟩ |
                ⟨-, -, ⟨-, h9⟩ | ⟨-, h9⟩⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
              · cases h9
              · rw [(Ph.dec_inj h9).1]
              · cases h9
              · cases h9
              · rw [(Ph.dec_inj h9).1]
              · cases h9
              · exfalso
                obtain ⟨-, rfl⟩ := Ph.dec_inj h9
                exact hnd _ h7
              · cases h9
              · exact absurd ha (by unfold Lf; decide)
              · exact absurd ha (by unfold Lf; decide)
          · rw [h6]; exact ih
      · rw [(h3 i hij).2.1]; exact ih
  obtain ⟨t₃, ht₃, -, hne, -⟩ := key (t' + 1) (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, t₃ = t' + 1 + m := ⟨t₃ - (t' + 1), by omega⟩
  exact hne (hst m)

/-- When all robots have halted nobody moves. -/
theorem all_done (hR : IsRun start g) {T : ℕ} (h : ∀ i, (g T).ph i = .done) :
    ∀ t ≥ T, (g t).pos = (g T).pos := by
  intro t ht
  obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← ih (Nat.le_add_right _ _)]
    funext i
    exact (done_step hR (done_from hR (h i) (T + m) (Nat.le_add_right _ _))).2.1

/-! ## Two robots -/

/-- `z` is seen by a robot at `x`; the turn about `x` is orthogonal to it. -/
theorem turn_orth {p q d : P} (h : Turn p q d) (hq : q ≠ p) :
    inner ℝ (d - p) (q - p) = 0 ∧ d ≠ p := by
  refine ⟨h.1, fun h1 => hq ?_⟩
  have := h.2
  rw [h1, dist_self] at this
  exact dist_eq_zero.1 this.symm

/-- The invariant of two robots `a`, `b`, when `a` leaves first. -/
def Two (start : Config k) (a b : Fin k) (g : GS k) : Prop :=
  ((g.pos a = start a ∧ g.lt a = cO ∧ g.ph a = .idle) ∧
    (g.pos b = start b ∧ g.lt b = cO ∧ g.ph b = .idle)) ∨
  (∃ y, Aw (start a) y (g.pos a) (g.lt a) (g.ph a) ∧
    (g.pos b = start b ∧ g.lt b = cO ∧ g.ph b = .idle) ∧
      inner ℝ (y - start a) (start b - start a) = 0) ∨
  (∃ (y z : P) (α α' : ℝ), Aw (start a) y (g.pos a) (g.lt a) (g.ph a) ∧
    Aw (start b) z (g.pos b) (g.lt b) (g.ph b) ∧ inner ℝ (y - start a) (start b - start a) = 0 ∧
      0 ≤ α' ∧ α' ≤ α ∧ α ≤ 1 ∧ g.pos a = start a + α • (y - start a) ∧
        inner ℝ (z - start b) (start a + α' • (y - start a) - start b) = 0)

theorem Two.ne {a b : Fin k} {g : GS k} (hab : start a ≠ start b) (h : Two start a b g) :
    g.pos a ≠ g.pos b := by
  rcases h with ⟨⟨h1, -⟩, h2, -⟩ | ⟨y, h1, ⟨h2, -⟩, h3⟩ | ⟨y, z, α, α', h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rw [h1, h2]; exact hab
  · have h1 := h1.seg
    rw [segment_eq_image'] at h1
    obtain ⟨α, ⟨a0, -⟩, h1⟩ := h1
    have h1 : start a + α • (y - start a) = g.pos a := h1
    have := no_meet_async (u := y - start a) (v := 0) (α' := 0) (β := 0) hab le_rfl a0 le_rfl h3.le
      (by simp)
    rw [smul_zero, add_zero] at this
    rw [← h1, h2]; exact this
  · have h2 := h2.seg
    rw [segment_eq_image'] at h2
    obtain ⟨β, ⟨b0, -⟩, h2⟩ := h2
    have h2 : start b + β • (z - start b) = g.pos b := h2
    rw [h7, ← h2]
    exact no_meet_async hab h4 h5 b0 h3.le h8.le

theorem two_others {c : Config k} (hc : Function.Injective c) {a b : Fin k} (hab : a ≠ b)
    (hall : ∀ i, i = a ∨ i = b) (l : Fin k → Fin 3) : others (c a) (view c l a) = {c b} := by
  ext y
  rw [mem_others hc, Finset.mem_singleton]
  constructor
  · rintro ⟨j, hj, -, rfl⟩
    rw [(hall j).resolve_left hj]
  · rintro rfl
    refine ⟨b, hab.symm, fun l h1 h2 => ?_, rfl⟩
    rcases hall l with h | h
    · exact absurd h h1
    · exact absurd h h2

theorem two_look {c : Config k} (hc : Function.Injective c) {a b : Fin k} (hab : a ≠ b)
    (hall : ∀ i, i = a ∨ i = b) (l : Fin k → Fin 3) :
    (l a = cA → TurnsExt (c a) (l a) (view c l a)) ∧
      ∀ out fin, l a = cO → Allowed (c a) (l a) (view c l a) out →
        (fin = true ↔ Halts (c a) (l a) (view c l a)) →
          out.1 = cA ∧ fin = false ∧ Turn (c a) (c b) out.2 := by
  have ho := two_others hc hab hall l
  have h1 : (others (c a) (view c l a)).card = 1 := by rw [ho]; exact Finset.card_singleton _
  refine ⟨fun h => Or.inr (Or.inl ⟨h1, h⟩), fun out fin hl ha hf => ?_⟩
  have hnT : ¬ TurnsExt (c a) (l a) (view c l a) := by
    rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
    · omega
    · rw [hl] at h; exact absurd h (by decide)
    · exact h (lined_of_card_one h1)
  have hB : Breaks (c a) (l a) (view c l a) := Or.inl ⟨h1, hl⟩
  have hfin : fin = false := by
    rw [Bool.eq_false_iff]; intro h
    rcases hf.1 h with h | h
    · omega
    · exact hnT h.2
  rcases ha with ⟨h, -⟩ | ⟨-, -, h, q, hq, h3⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact absurd h hnT
  · rw [ho, Finset.mem_singleton] at hq
    rw [hq] at h3
    exact ⟨h, hfin, h3⟩
  all_goals exact absurd hB h

theorem idle_mvs {p p' : P} {l l' : Fin 3} {φ' : Ph} (h : Mvs p l .idle p' l' φ') : False := by
  rcases h with ⟨o, f, h, -⟩ | ⟨z, h, -⟩ <;> cases h

theorem Two.step {a b : Fin k} {g g' : GS k} (hs : start a ≠ start b) (hab : a ≠ b)
    (hall : ∀ i, i = a ∨ i = b) (h : Two start a b g) (hG : GStep g g') :
    Two start a b g' ∨ Two start b a g' := by
  have hinj : Function.Injective g.pos := by
    intro i j hij
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · rfl
    · exact absurd hij (h.ne hs)
    · exact absurd hij.symm (h.ne hs)
    · rfl
  have hall' : ∀ i, i = b ∨ i = a := fun i => (hall i).symm
  have La := two_look hinj hab hall g.lt
  have Lb := two_look hinj hab.symm hall' g.lt
  rcases events hG with rfl | ⟨i, hoth, hi⟩
  · exact Or.inl h
  rcases hall i with rfl | rfl
  · -- an event of `a`
    obtain ⟨b1, b2, b3⟩ := hoth b hab.symm
    rcases h with ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ | ⟨y, h1, ⟨h4, h5, h6⟩, h3⟩ |
      ⟨y, z, α, α', h1, h2, h3, h4, h5, h6, h7, h8⟩
    · rcases hi with ⟨-, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · obtain ⟨d1, d2, d3⟩ := La.2 out fin h2 ha hf
        refine Or.inl (Or.inr (Or.inl ⟨out.2, Or.inl ⟨c1.trans h1, ?_⟩,
          ⟨b1.trans h4, b2.trans h5, b3.trans h6⟩, ?_⟩))
        · rw [c3, d2, ← d1]
        · rw [h1, h4] at d3; exact d3.1
      · rw [h3] at hi; exact (idle_mvs hi).elim
    · refine Or.inl (Or.inr (Or.inl ⟨y, ?_, ⟨b1.trans h4, b2.trans h5, b3.trans h6⟩, h3⟩))
      rcases hi with ⟨c0, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · rw [c1, c2, c3]; rw [c0] at h1; exact h1.look La.1 ha hf
      · exact (h1.move hi).1
    · rcases hi with ⟨c0, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · refine Or.inl (Or.inr (Or.inr ⟨y, z, α, α', ?_, by rw [b1, b2, b3]; exact h2, h3, h4, h5, h6,
          c1.trans h7, h8⟩))
        rw [c1, c2, c3]; rw [c0] at h1; exact h1.look La.1 ha hf
      · obtain ⟨m1, m2⟩ := h1.move hi
        rw [segment_eq_image', h7] at m2
        obtain ⟨γ, ⟨g0, g1⟩, m2⟩ := m2
        have m2 : start i + α • (y - start i) + γ • (y - (start i + α • (y - start i))) = g'.pos i := m2
        refine Or.inl (Or.inr (Or.inr ⟨y, z, α + γ * (1 - α), α', m1, by rw [b1, b2, b3]; exact h2, h3,
          h4, ?_, ?_, ?_, h8⟩))
        · have := mul_nonneg g0 (sub_nonneg.2 h6); linarith
        · have := mul_le_of_le_one_left (sub_nonneg.2 h6) g1; linarith
        · rw [← m2]; module
  · -- an event of `b`
    obtain ⟨b1, b2, b3⟩ := hoth a hab
    rcases h with ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ | ⟨y, h1, ⟨h4, h5, h6⟩, h3⟩ |
      ⟨y, z, α, α', h1, h2, h3, h4, h5, h6, h7, h8⟩
    · rcases hi with ⟨-, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · obtain ⟨d1, d2, d3⟩ := Lb.2 out fin h5 ha hf
        refine Or.inr (Or.inr (Or.inl ⟨out.2, Or.inl ⟨c1.trans h4, ?_⟩,
          ⟨b1.trans h1, b2.trans h2, b3.trans h3⟩, ?_⟩))
        · rw [c3, d2, ← d1]
        · rw [h1, h4] at d3; exact d3.1
      · rw [h6] at hi; exact (idle_mvs hi).elim
    · rcases hi with ⟨-, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · obtain ⟨d1, d2, d3⟩ := Lb.2 out fin h5 ha hf
        have hs1 := h1.seg
        rw [segment_eq_image'] at hs1
        obtain ⟨α, ⟨a0, a1⟩, hs1⟩ := hs1
        have hs1 : start a + α • (y - start a) = g.pos a := hs1
        refine Or.inl (Or.inr (Or.inr ⟨y, out.2, α, α, by rw [b1, b2, b3]; exact h1,
          Or.inl ⟨c1.trans h4, by rw [c3, d2, ← d1]⟩, h3, a0, le_rfl, a1, by rw [b1, hs1], ?_⟩))
        rw [hs1, ← h4]; exact d3.1
      · rw [h6] at hi; exact (idle_mvs hi).elim
    · refine Or.inl (Or.inr (Or.inr ⟨y, z, α, α', by rw [b1, b2, b3]; exact h1, ?_, h3, h4, h5, h6,
        b1.trans h7, h8⟩))
      rcases hi with ⟨c0, out, fin, ha, hf, c1, c2, c3⟩ | hi
      · rw [c1, c2, c3]; rw [c0] at h2; exact h2.look Lb.1 ha hf
      · exact (h2.move hi).1

/-- **Two robots.** -/
theorem two_solves (hR : IsRun start g) (hinj : Function.Injective start) {a b : Fin k}
    (hab : a ≠ b) (hall : ∀ i, i = a ∨ i = b) : Concl g 0 := by
  have hs : start a ≠ start b := fun h => hab (hinj h)
  have hall' : ∀ i, i = b ∨ i = a := fun i => (hall i).symm
  have hZ : ∀ t, Two start a b (g t) ∨ Two start b a (g t) := by
    intro t
    induction t with
    | zero =>
      left; left; rw [hR.init]; exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    | succ t ih =>
      rcases ih with h | h
      · exact h.step hs hab hall (hR.step t)
      · exact (h.step hs.symm hab.symm hall' (hR.step t)).symm
  have hI : ∀ t, Function.Injective (g t).pos := by
    intro t i j hij
    have hne : (g t).pos a ≠ (g t).pos b := by
      rcases hZ t with h | h
      · exact h.ne hs
      · exact (h.ne hs.symm).symm
    rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have hst : ∀ t, ∀ i, (i = a ∨ i = b) → ((g t).lt i = cO) ∨
      ∃ x y, Aw x y ((g t).pos i) ((g t).lt i) ((g t).ph i) := by
    rintro t i (rfl | rfl)
    · rcases hZ t with (⟨h, -⟩ | ⟨y, h, -⟩ | ⟨y, z, α, α', h, -⟩) | (⟨-, h⟩ | ⟨y, -, h, -⟩ | ⟨y, z, α, α', -, h, -⟩)
      · exact Or.inl h.2.1
      · exact Or.inr ⟨_, _, h⟩
      · exact Or.inr ⟨_, _, h⟩
      · exact Or.inl h.2.1
      · exact Or.inl h.2.1
      · exact Or.inr ⟨_, _, h⟩
    · rcases hZ t with (⟨-, h⟩ | ⟨y, -, h, -⟩ | ⟨y, z, α, α', -, h, -⟩) | (⟨h, -⟩ | ⟨y, h, -⟩ | ⟨y, z, α, α', h, -⟩)
      · exact Or.inl h.2.1
      · exact Or.inl h.2.1
      · exact Or.inr ⟨_, _, h⟩
      · exact Or.inl h.2.1
      · exact Or.inr ⟨_, _, h⟩
      · exact Or.inr ⟨_, _, h⟩
  have hdone : ∀ i, ∃ t ≥ 0, (g t).ph i = .done := by
    intro i
    have L : ∀ t, ((g t).lt i = cA → TurnsExt ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i)) ∧
        ∀ out, (g t).lt i = cO → Allowed ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) out →
          out.1 = cA := by
      intro t
      have key : ∀ a b : Fin k, a ≠ b → (∀ i, i = a ∨ i = b) → _ := fun a b h1 h2 =>
        two_look (hI t) h1 h2 (g t).lt
      have hfin : ∀ i, ∃ fin : Bool, fin = true ↔
          Halts ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) := fun i => by
        classical
        exact ⟨decide (Halts ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i)), by simp⟩
      obtain ⟨fin, hf⟩ := hfin i
      rcases hall i with rfl | rfl
      · exact ⟨(key _ b hab hall).1, fun out h1 h2 => ((key _ b hab hall).2 out fin h1 h2 hf).1⟩
      · exact ⟨(key _ a hab.symm hall').1,
          fun out h1 h2 => ((key _ a hab.symm hall').2 out fin h1 h2 hf).1⟩
    refine halts_of hR (T := 0) (fun t _ hl => ?_) (fun t _ out hi hl ha => ?_)
      (fun t _ _ hl => (L t).1 hl)
    · rcases hst t i (hall i) with h | h
      · rw [hl] at h; exact absurd h (by decide)
      · exact h
    · rcases hst t i (hall i) with h | ⟨x, y, h⟩
      · exact (L t).2 out h ha
      · rw [hi] at h; exact absurd h.idle.1 hl
  obtain ⟨t₁, -, h1⟩ := hdone a
  obtain ⟨t₂, -, h2⟩ := hdone b
  have hd : ∀ i, (g (max t₁ t₂)).ph i = .done := by
    intro i
    rcases hall i with rfl | rfl
    · exact done_from hR h1 _ (le_max_left _ _)
    · exact done_from hR h2 _ (le_max_right _ _)
  refine ⟨fun t _ => hI t, max t₁ t₂, fun t ht => ⟨all_done hR hd t ht, fun i j hij l h3 h4 => ?_⟩⟩
  rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl <;> rcases hall l with rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl h3
    | exact absurd rfl h4

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start y : Config k} {g : ℕ → GS k} {r s : Fin k} {e : P} {X : Fin k → ℝ}

/-! ## Three robots on a line, the outer two halted -/

/-- A robot that has left the point `x` between `a` and `b` at a right angle is on no line with
them. -/
theorem tri_perp {x y p a b : P} {μ θ : ℝ} (hμ : μ < 0) (hb : b - x = μ • (a - x)) (ha : a ≠ x)
    (hy : y ≠ x) (h1 : inner ℝ (y - x) (a - x) = 0) (hp : p = x + θ • (y - x)) (hθ : θ ≠ 0) :
    tri a b p ≠ 0 := by
  have a2 := (ne_zero_iff (a - x)).1 (sub_ne_zero.2 ha)
  have y2 := (ne_zero_iff (y - x)).1 (sub_ne_zero.2 hy)
  have e0 := congrArg (fun v : P => v 0) hb
  have e1 := congrArg (fun v : P => v 1) hb
  have p0 := congrArg (fun v : P => v 0) hp
  have p1 := congrArg (fun v : P => v 1) hp
  simp only [inn, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at e0 e1 p0 p1 h1 a2 y2
  set u := a 0 - x 0 with hu
  set v := a 1 - x 1 with hv
  set w := y 0 - x 0 with hw
  set z := y 1 - x 1 with hz
  have e : tri a b p = (μ - 1) * θ * (u * z - v * w) := by
    unfold tri
    have b0 : b 0 - a 0 = (μ - 1) * u := by linarith
    have b1 : b 1 - a 1 = (μ - 1) * v := by linarith
    have c0 : p 0 - a 0 = θ * w - u := by linarith
    have c1 : p 1 - a 1 = θ * z - v := by linarith
    rw [b0, b1, c0, c1]; ring
  rw [e]
  refine mul_ne_zero (mul_ne_zero (by linarith) hθ) fun h => ?_
  have : (u * u + v * v) * (w * w + z * z) = (u * z - v * w) * (u * z - v * w) +
      (w * u + z * v) * (w * u + z * v) := by ring
  rw [h, h1] at this
  have := mul_pos a2 y2
  linarith

/-- **The last break**: three robots on a line, the outer two halted.  The middle robot leaves the
line at a right angle and halts. -/
theorem last_break (hR : IsRun start g) {T : ℕ} {q : Fin k} {x : P} (hrs : r ≠ s) (hqr : q ≠ r)
    (hqs : q ≠ s) (hall : ∀ i, i = r ∨ i = s ∨ i = q) (hr : (g T).ph r = .done)
    (hs : (g T).ph s = .done) (hrE : (g T).lt r = cE) (hsE : (g T).lt s = cE)
    (hq : Rest x False ((g T).pos q) ((g T).lt q) ((g T).ph q)) (hrs' : (g T).pos r ≠ (g T).pos s)
    (hseg : x ∈ openSegment ℝ ((g T).pos r) ((g T).pos s)) : Concl g T := by
  set a := (g T).pos r with ha
  set b := (g T).pos s with hb
  -- the outer robots stay
  have hst : ∀ t ≥ T, ((g t).pos r = a ∧ (g t).lt r = cE) ∧ ((g t).pos s = b ∧ (g t).lt s = cE) := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
    induction m with
    | zero => exact ⟨⟨rfl, hrE⟩, rfl, hsE⟩
    | succ m ih =>
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ih (Nat.le_add_right _ _)
      obtain ⟨-, b1, b2⟩ := done_step hR (done_from hR hr (T + m) (Nat.le_add_right _ _))
      obtain ⟨-, b3, b4⟩ := done_step hR (done_from hR hs (T + m) (Nat.le_add_right _ _))
      exact ⟨⟨b1.trans a1, b2.trans a2⟩, b3.trans a3, b4.trans a4⟩
  -- the middle robot is between them
  obtain ⟨μ, hμ, hbx, hax, hbx'⟩ : ∃ μ : ℝ, μ < 0 ∧ b - x = μ • (a - x) ∧ a ≠ x ∧ b ≠ x := by
    obtain ⟨β, c1, c2, c3⟩ :=
      MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common hseg
    have c4 : x = a + β • (b - a) := by rw [← c3]; abel
    have hba : b - a ≠ 0 := sub_ne_zero.2 hrs'.symm
    have h1 : a - x = (-β) • (b - a) := by rw [c4]; module
    have h2 : b - x = (1 - β) • (b - a) := by rw [c4]; module
    refine ⟨-((1 - β) / β), neg_lt_zero.2 (div_pos (by linarith) c1), ?_, ?_, ?_⟩
    · rw [h1, h2, smul_smul]; congr 1; field_simp
    · intro h
      exact (smul_ne_zero (neg_ne_zero.2 c1.ne') hba) (h1.symm.trans (sub_eq_zero.2 h))
    · intro h
      have h3 : (1 - β) ≠ 0 := by linarith
      exact (smul_ne_zero h3 hba) (h2.symm.trans (sub_eq_zero.2 h))
  let NY : P → Prop := fun y => y ≠ x ∧ inner ℝ (y - x) (a - x) = 0
  have hNYb : ∀ y, NY y → inner ℝ (y - x) (b - x) = 0 := fun y h => by
    rw [hbx, real_inner_smul_right, h.2, mul_zero]
  let Z : ℕ → Prop := fun t => Rest x False ((g t).pos q) ((g t).lt q) ((g t).ph q) ∨
    ∃ y, NY y ∧ Aw x y ((g t).pos q) ((g t).lt q) ((g t).ph q)
  have hform : ∀ t, Z t → ∃ (y : P) (θ : ℝ), (NY y ∧ (g t).pos q = x + θ • (y - x)) ∨
      (g t).pos q = x := by
    rintro t (h | ⟨y, hy, h⟩)
    · exact ⟨x, 0, Or.inr h.1⟩
    · have := h.seg
      rw [segment_eq_image'] at this
      obtain ⟨θ, -, h⟩ := this
      exact ⟨y, θ, Or.inl ⟨hy, h.symm⟩⟩
  have hinj : ∀ t ≥ T, Z t → Function.Injective (g t).pos := by
    intro t ht hz
    obtain ⟨⟨a1, -⟩, a2, -⟩ := hst t ht
    have key : (g t).pos q ≠ a ∧ (g t).pos q ≠ b := by
      obtain ⟨y, θ, ⟨hy, h⟩ | h⟩ := hform t hz
      · rw [h]
        constructor
        · intro h1
          have h2 : θ • (y - x) = a - x := by rw [← h1]; abel
          have h3 := hy.2
          have : inner ℝ (a - x) (a - x) = (0 : ℝ) := by
            nth_rw 1 [← h2]; rw [real_inner_smul_left, h3, mul_zero]
          exact hax (sub_eq_zero.1 (inner_self_eq_zero.1 this))
        · intro h1
          have h2 : θ • (y - x) = b - x := by rw [← h1]; abel
          have h3 := hNYb y hy
          have : inner ℝ (b - x) (b - x) = (0 : ℝ) := by
            nth_rw 1 [← h2]; rw [real_inner_smul_left, h3, mul_zero]
          exact hbx' (sub_eq_zero.1 (inner_self_eq_zero.1 this))
      · rw [h]; exact ⟨hax.symm, hbx'.symm⟩
    intro i j hij
    rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl
    · rfl
    · rw [a1, a2] at hij; exact absurd hij hrs'
    · rw [a1] at hij; exact absurd hij.symm key.1
    · rw [a1, a2] at hij; exact absurd hij.symm hrs'
    · rfl
    · rw [a2] at hij; exact absurd hij.symm key.2
    · rw [a1] at hij; exact absurd hij key.1
    · rw [a2] at hij; exact absurd hij key.2
    · rfl
  -- at the start of its move the robot sees the two others on a line
  have look0 : ∀ t ≥ T, Z t → (g t).pos q = x → ∀ out,
      (g t).lt q ≠ cA →
      Allowed ((g t).pos q) ((g t).lt q) (view (g t).pos (g t).lt q) out → out.1 = cA ∧ NY out.2 := by
    intro t ht hz hp out hl hal
    have hi := hinj t ht hz
    obtain ⟨⟨a1, a1'⟩, a2, a2'⟩ := hst t ht
    have hsr : SeesOpaque (g t).pos q r := by
      intro l h1 h2 h3
      rcases hall l with rfl | rfl | rfl
      · exact h2 rfl
      · obtain ⟨β, c1, c2, c3⟩ :=
          MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h3
        rw [hp, a1, a2, hbx] at c3
        have h4 : (μ - β) • (a - x) = 0 := by rw [sub_smul, c3, sub_self]
        rcases smul_eq_zero.1 h4 with h5 | h5
        · linarith
        · exact hax (sub_eq_zero.1 h5)
      · exact h1 rfl
    have hss : SeesOpaque (g t).pos q s := by
      intro l h1 h2 h3
      rcases hall l with rfl | rfl | rfl
      · obtain ⟨β, c1, c2, c3⟩ :=
          MobilityMatters.Survey.MutualVisibility.Shared.openSegment_sub_common h3
        rw [hp, a1, a2, hbx, smul_smul] at c3
        have h4 : (1 - β * μ) • (a - x) = 0 := by rw [sub_smul, one_smul, ← c3, sub_self]
        rcases smul_eq_zero.1 h4 with h5 | h5
        · have := mul_neg_of_pos_of_neg c1 hμ; linarith
        · exact hax (sub_eq_zero.1 h5)
      · exact h2 rfl
      · exact h1 rfl
    have ho : others ((g t).pos q) (view (g t).pos (g t).lt q) = {a, b} := by
      ext z
      rw [mem_others hi, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, -, rfl⟩
        rcases hall j with rfl | rfl | rfl
        · exact Or.inl a1
        · exact Or.inr a2
        · exact absurd rfl hj
      · rintro (rfl | rfl)
        · exact ⟨r, hqr.symm, hsr, a1.symm⟩
        · exact ⟨s, hqs.symm, hss, a2.symm⟩
    have hc : (others ((g t).pos q) (view (g t).pos (g t).lt q)).card = 2 := by
      rw [ho]; exact Finset.card_pair hrs'
    have hln : Lined ((g t).pos q) (seen (view (g t).pos (g t).lt q)) := by
      rw [lined_view hi]
      refine ⟨perp (a - x), ?_, fun j => ?_⟩
      · have := (ne_zero_iff (a - x)).1 (sub_ne_zero.2 hax)
        rw [ne_zero_iff]; simp only [perp0, perp1]; linarith
      · have h0 : inner ℝ (a - x) (perp (a - x)) = (0 : ℝ) := by
          rw [inn, perp0, perp1]; ring
        rw [hp]
        rcases hall j with rfl | rfl | rfl
        · rw [a1]; exact h0
        · rw [a2, hbx, real_inner_smul_left, h0, mul_zero]
        · rw [hp, sub_self, inner_zero_left]
    have hnT : ¬ TurnsExt ((g t).pos q) ((g t).lt q) (view (g t).pos (g t).lt q) := by
      rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
      · omega
      · omega
      · exact h hln
    have hB : Breaks ((g t).pos q) ((g t).lt q) (view (g t).pos (g t).lt q) := by
      refine Or.inr ⟨hc, hln, hl, fun z hz hzp => ?_⟩
      obtain ⟨j, -, rfl⟩ := mem_view.1 hz
      rcases hall j with rfl | rfl | rfl
      · exact a1'
      · exact a2'
      · exact absurd rfl hzp
    rcases hal with ⟨h, -⟩ | ⟨-, -, h, z, hz, h3⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hnT
    · rw [ho, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hp] at h3
      refine ⟨h, ?_⟩
      rcases hz with rfl | rfl
      · obtain ⟨h4, h5⟩ := turn_orth h3 hax
        exact ⟨h5, h4⟩
      · obtain ⟨h4, h5⟩ := turn_orth h3 hbx'
        rw [hbx, real_inner_smul_right] at h4
        exact ⟨h5, (mul_eq_zero.1 h4).resolve_left hμ.ne⟩
    all_goals exact absurd hB h
  -- at its target it is a corner
  have htri : ∀ t ≥ T, ∀ y, NY y → (g t).pos q = y →
      tri ((g t).pos r) ((g t).pos s) ((g t).pos q) ≠ 0 := by
    intro t ht y hy hp
    obtain ⟨⟨a1, -⟩, a2, -⟩ := hst t ht
    rw [a1, a2]
    exact tri_perp hμ hbx hax hy.1 hy.2 (θ := 1) (by rw [hp]; module) one_ne_zero
  have look1 : ∀ t ≥ T, Z t → ∀ y, NY y → (g t).pos q = y → (g t).lt q = cA →
      TurnsExt ((g t).pos q) ((g t).lt q) (view (g t).pos (g t).lt q) := by
    intro t ht hz y hy hp hl
    have hi := hinj t ht hz
    obtain ⟨⟨a1, a1'⟩, a2, a2'⟩ := hst t ht
    have h3 := htri t ht y hy hp
    have hsr : SeesOpaque (g t).pos q r := by
      intro l h1 h2 h4
      rcases hall l with rfl | rfl | rfl
      · exact h2 rfl
      · apply h3
        have := tri_seg h4
        rw [← this]; unfold tri; ring
      · exact h1 rfl
    refine Or.inr (Or.inr ⟨?_, (onBdry_view hi hqr.symm).2 ?_, Or.inl ⟨hl, Or.inr
      ⟨((g t).pos r, (g t).lt r), mem_view.2 ⟨r, Or.inr hsr, rfl⟩, a1'⟩⟩⟩)
    · rw [lined_view hi]
      exact NL.not_lined ⟨r, s, q, h3⟩ _
    · refine ⟨y - x, sub_ne_zero.2 hy.1, fun j => ?_⟩
      have h0 : 0 ≤ inner ℝ (y - x) (y - x) := real_inner_self_nonneg
      rw [hp]
      have hd : ∀ z : P, inner ℝ (z - y) (y - x) = inner ℝ (y - x) (z - x) - inner ℝ (y - x) (y - x) := by
        intro z
        have : z - y = (z - x) - (y - x) := by abel
        rw [this, inner_sub_left, real_inner_comm]
      rcases hall j with rfl | rfl | rfl
      · rw [a1, hd, hy.2]; linarith
      · rw [a2, hd, hNYb y hy]; linarith
      · rw [hp, sub_self, inner_zero_left]
  have hZ : ∀ t ≥ T, Z t := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
    induction m with
    | zero => exact Or.inl hq
    | succ m ih =>
      have hz := ih (Nat.le_add_right _ _)
      have ht : T + m ≥ T := Nat.le_add_right _ _
      show Z (T + m + 1)
      rcases events (hR.step (T + m)) with h | ⟨i, hoth, hi⟩
      · show Rest _ _ ((g (T + m + 1)).pos q) _ _ ∨ _
        rw [← h]; exact hz
      by_cases hiq : i = q
      · subst hiq
        rcases hi with ⟨c0, out, fin, hal, hf, c1, c2, c3⟩ | hi
        · rcases hz with h | ⟨y, hy, h⟩
          · have hlA : (g (T + m)).lt i ≠ cA := by
              rcases h.2.1 with h | h <;> rw [h] <;> decide
            obtain ⟨d1, d2⟩ := look0 _ ht (Or.inl h) h.1 out hlA hal
            have hfin : fin = false := by
              rw [Bool.eq_false_iff]; intro h1
              rcases hf.1 h1 with h2 | h2
              · exact (Finset.card_pos.2 (others_nonempty (hinj _ ht (Or.inl h)) hqr.symm)).ne' h2
              · exact hlA h2.1
            exact Or.inr ⟨out.2, d2, Or.inl ⟨c1.trans h.1, by rw [c3, hfin, ← d1]⟩⟩
          · right
            refine ⟨y, hy, ?_⟩
            rw [c1, c2, c3]
            have h' := h
            rw [c0] at h'
            exact h'.look (look1 _ ht (Or.inr ⟨y, hy, h⟩) y hy h'.idle.2) hal hf
        · rcases hz with h | ⟨y, hy, h⟩
          · left
            rcases hi with ⟨o, f, h1, h2, h3, h4⟩ | ⟨z, h1, h2, h3⟩
            · rw [h1] at h
              obtain ⟨rfl, -, h5⟩ := h.decided
              rw [h2, h3, h4]; exact h5
            · rw [h1] at h
              obtain ⟨h4, h5, h6⟩ := h.moving
              rcases h3 with ⟨h3, h7⟩ | ⟨h3, h7⟩
              · rw [h5, h4, segment_same] at h7
                have h7 : (g (T + m + 1)).pos i = (g (T + m)).pos i := h7.trans h5.symm
                rw [h7, h2, h3]; exact h
              · rw [h7, h2, h3, h4, ← h5]; rw [← h5] at h6; exact h6
          · exact Or.inr ⟨y, hy, (h.move hi).1⟩
      · obtain ⟨b1, b2, b3⟩ := hoth q (Ne.symm hiq)
        show Rest _ _ ((g (T + m + 1)).pos q) _ _ ∨ ∃ y, NY y ∧ Aw x y ((g (T + m + 1)).pos q) _ _
        rw [b1, b2, b3]; exact hz
  obtain ⟨t₁, ht₁, hd⟩ := halts_of hR (i := q) (T := T)
    (fun t ht hl => by
      rcases hZ t ht with h | ⟨y, -, h⟩
      · rcases h.2.1 with h | h <;> rw [hl] at h <;> exact absurd h (by decide)
      · exact ⟨x, y, h⟩)
    (fun t ht out hi hl hal => by
      rcases hZ t ht with h | ⟨y, -, h⟩
      · exact (look0 t ht (Or.inl h) h.1 out hl hal).1
      · rw [hi] at h; exact absurd h.idle.1 hl)
    (fun t ht hi hl => by
      rcases hZ t ht with h | ⟨y, hy, h⟩
      · rcases h.2.1 with h | h <;> rw [hl] at h <;> exact absurd h (by decide)
      · have h' := h
        rw [hi] at h'
        exact look1 t ht (Or.inr ⟨y, hy, h⟩) y hy h'.idle.2 hl)
  have hdone : ∀ i, (g t₁).ph i = .done := by
    intro i
    rcases hall i with rfl | rfl | rfl
    · exact done_from hR hr _ ht₁
    · exact done_from hR hs _ ht₁
    · exact hd
  have h3 : tri ((g t₁).pos r) ((g t₁).pos s) ((g t₁).pos q) ≠ 0 := by
    rcases hZ t₁ ht₁ with ⟨-, -, h | ⟨o, h, -⟩ | h | ⟨-, -, h⟩⟩ | ⟨y, hy, h⟩
    · rw [hd] at h; cases h
    · rw [hd] at h; cases h
    · rw [hd] at h; cases h
    · exact h.elim
    · rw [hd] at h; exact htri t₁ ht₁ y hy h.done
  refine ⟨fun t ht => hinj t ht (hZ t ht), t₁, fun t ht => ⟨all_done hR hdone t ht, ?_⟩⟩
  intro i j hij l h1 h2 h4
  have h5 := tri_seg h4
  apply h3
  rcases hall i with rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl <;>
    rcases hall l with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl h1
    | exact absurd rfl h2
    | exact h5
    | (unfold tri at h5 ⊢; linear_combination h5)
    | (unfold tri at h5 ⊢; linear_combination -h5)

/-! ## From the end of the line phase to the later phases -/

/-- The two ends on different sides, with two or more robots between: there are robots on both sides
of the line through the ends. -/
theorem Geo.opp_sides {c : Config k} {Y : Fin k → ℝ} (G : Geo c r s e X Y) (hr : AtT X Y r)
    (hs : AtT X Y s) (hO : ¬ One r s) (hY : ¬ 0 < Y r * Y s) {n : P} (hn : n ≠ 0)
    (h0 : inner ℝ (c s - c r) n = 0) : ∃ m, 0 < inner ℝ (c m - c r) n := by
  have hr0 := atT_ne G.inj hr
  have hs0 := atT_ne G.inj hs
  obtain ⟨m, hm, hr⟩ := hr
  obtain ⟨m', hm', hs⟩ := hs
  have h1 := G.near_s hm
  have h2 : m' ≠ r := G.sym.near_s (near_neg hm')
  have hmm : X m < X m' := by
    unfold One at hO
    push Not at hO
    obtain ⟨i, j, i1, i2, j1, j2, hij⟩ := hO
    have a1 := G.near_le hm i1
    have a2 := G.near_le hm j1
    have a3 := G.sym.near_le (near_neg hm') i2
    have a4 := G.sym.near_le (near_neg hm') j2
    rcases lt_or_gt_of_ne (fun h => hij (G.inj h) : X i ≠ X j) with h | h <;> linarith
  have b1 := G.lt hm.1
  have b2 := G.ltS hm'.1
  rw [abs_of_pos (sub_pos.2 b1)] at hr
  rw [abs_of_neg (sub_neg.2 b2)] at hs
  have he : ‖e‖ = 1 := by
    have := G.e1
    rw [← inn, real_inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg e) two_ne_zero).1 this
  obtain ⟨u, v, huv⟩ : ∃ u v : ℝ, n = u • e + v • perp e :=
    ⟨_, _, DepletionProgress.decomp (v := n) he⟩
  subst huv
  rw [G.inner_dir] at h0
  set A := X m - X r with hA
  set B := X s - X m' with hB
  set L := X s - X r with hL
  have hAp : 0 < A := by linarith
  have hBp : 0 < B := by linarith
  have hD : 0 < L - A - B := by linarith
  have hLp : 0 < L := by linarith
  have hv : v ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero] at h0
    rw [(mul_eq_zero.1 h0).resolve_left hLp.ne'] at hn
    simp at hn
  have f1 : inner ℝ (c m - c r) (u • e + v • perp e) = A * u - Y r * v := by
    rw [G.inner_dir, G.zero m hm.1 h1]; ring
  have f2 : inner ℝ (c m' - c r) (u • e + v • perp e) = (L - B) * u - Y r * v := by
    rw [G.inner_dir, G.zero m' h2 hm'.1, hL, hB]; ring
  -- the two values, times `L`
  obtain ⟨σ, hσ, hσr, hσs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ Y r = σ * A ∧ Y s = -(σ * B) := by
    rcases abs_cases (Y r) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases abs_cases (Y s) with ⟨c3, c4⟩ | ⟨c3, c4⟩
    · exact absurd (mul_pos (lt_of_le_of_ne c2 hr0.symm) (lt_of_le_of_ne c4 hs0.symm)) hY
    · exact ⟨1, one_ne_zero, by linarith, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith, by linarith⟩
    · exact absurd (mul_pos_of_neg_of_neg c2 c4) hY
  have g1 : (A * u - Y r * v) * L = -(A * (L - A - B)) * (σ * v) := by
    rw [hσs, hσr] at h0; rw [hσr]; linear_combination A * h0
  have g2 : ((L - B) * u - Y r * v) * L = (B * (L - A - B)) * (σ * v) := by
    rw [hσs, hσr] at h0; rw [hσr]; linear_combination (L - B) * h0
  rcases lt_or_gt_of_ne (mul_ne_zero hσ hv) with h | h
  · refine ⟨m, ?_⟩
    rw [f1]
    have : 0 < (A * u - Y r * v) * L := by
      rw [g1]; exact mul_pos_of_neg_of_neg (neg_lt_zero.2 (mul_pos hAp hD)) h
    exact (mul_pos_iff_of_pos_right hLp).1 this
  · refine ⟨m', ?_⟩
    rw [f2]
    have : 0 < ((L - B) * u - Y r * v) * L := by
      rw [g2]; exact mul_pos (mul_pos hBp hD) h
    exact (mul_pos_iff_of_pos_right hLp).1 this

theorem lf_sy {a : Fin 7} : Lf a → Sy a → False := by unfold Lf Sy; revert a; decide

/-- A settled end rests. -/
theorem EndSt.rest {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (hd : φ = .done ∨ Sy a) : Rest p (φ = .done) p l φ := by
  rcases hd with hd | hd
  · exact ⟨rfl, Or.inr (h.done hd).2, Or.inr (Or.inr (Or.inr ⟨hd, (h.done hd).2, hd⟩))⟩
  · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h1, h2, h3⟩ | ⟨-, h1, h2, h3⟩
    · exact absurd hd (by unfold Sy; decide)
    · exact absurd hd (by unfold Sy; decide)
    · exact absurd hd (by unfold Sy; decide)
    · exact absurd hd (by unfold Sy; decide)
    · exact absurd hd (by unfold Sy; decide)
    · subst h1
      exact ⟨rfl, Or.inl h2, Or.inr (Or.inl ⟨_, h3, rfl, Or.inr rfl, fun _ => rfl⟩)⟩
    · subst h1
      refine ⟨rfl, Or.inr h2, ?_⟩
      rcases h3 with h3 | h3 | h3
      · exact Or.inl h3
      · exact Or.inr (Or.inl ⟨_, h3, rfl, Or.inr rfl, fun _ => rfl⟩)
      · exact Or.inr (Or.inr (Or.inl h3))

theorem lf_done {a : Fin 7} {φ : Ph} {x y p : P} {l : Fin 3} (h : EndSt x y a p l φ) (ha : Lf a)
    (hd : φ = .done ∨ Sy a) : a = 4 ∧ φ = .done := by
  rcases hd with hd | hd
  · exact ⟨(h.done hd).1, hd⟩
  · exact (lf_sy ha hd).elim

theorem sy_pos {x y : P} {a : Fin 7} {p : P} {l : Fin 3} {φ : Ph} (h : EndSt x y a p l φ)
    (ha : Sy a) : p = x := by
  by_contra hp
  exact lf_sy (h.lf hp) ha

/-- **From the end of the line phase all robots come to see each other.** -/
theorem line_finish (hR : IsRun start g) (hk : 3 ≤ k) (hL : Lin start r s e X) {T : ℕ}
    {st : Fin k → Fin 7} (h : L start r s e X (g T) st y) (hE : End r s (g T) st) : Concl g T := by
  obtain ⟨Y, G, y1, y2, y3, y4⟩ := h.geo hL
  obtain ⟨hEr, hEs⟩ := hE
  have inD : ∀ i, i ≠ r → i ≠ s → (g T).ph i ≠ .done := by
    intro i i1 i2 hd
    rcases (h.inn i i1 i2).2.2 with h3 | ⟨o, h3, -⟩ | h3 | ⟨-, -, h3⟩
    · rw [hd] at h3; cases h3
    · rw [hd] at h3; cases h3
    · rw [hd] at h3; cases h3
    · exact h3
  have hne : Y r ≠ 0 ∨ Y s ≠ 0 := by
    by_cases h1 : Sy (st r)
    · exact Or.inr fun h2 => (h.c1r h1).2 (y2.1 h2)
    · exact Or.inl (atT_ne G.inj (y3 (Or.inr (h.er.done (hEr.resolve_right h1)).1)))
  by_cases hlast : One r s ∧ st r = 4 ∧ st s = 4 ∧ ¬ 0 < Y r * Y s
  · -- three robots on a line
    obtain ⟨hO, h1, h2, h3⟩ := hlast
    obtain ⟨q, q1, q2⟩ := G.ex
    have hs := (G.one_hid (y3 (Or.inr h1)) (y4 (Or.inr h2)) hO h3).1 q q1 q2
    have dr := (lf_done h.er (Or.inr (Or.inr h1)) hEr).2
    have ds := (lf_done h.es (Or.inr (Or.inr h2)) hEs).2
    refine last_break hR G.hrs q1 q2 (fun i => ?_) dr ds (h.er.done dr).2 (h.es.done ds).2
      (h.inn q q1 q2) (fun h => G.hrs (G.cinj h)) (by rw [← (h.inn q q1 q2).1]; exact hs)
    by_cases i1 : i = r
    · exact Or.inl i1
    by_cases i2 : i = s
    · exact Or.inr (Or.inl i2)
    · exact Or.inr (Or.inr (hO i q i1 i2 q1 q2))
  -- otherwise the configuration is quiet
  have supR : Supp (g T).pos r := G.supp_r
  have supS : Supp (g T).pos s := G.sym.supp_r
  have tokS : ∀ i, i ≠ r → i ≠ s → Tok (g T) i → Supp (g T).pos i := by
    intro i i1 i2 ht
    obtain ⟨a1, a2, -, -, a5⟩ := h.tok i i1 i2 ht
    rcases a5 with a5 | a5
    · obtain ⟨m, hm, hm'⟩ := y3 (Or.inr (lf_done h.er a1 hEr).1)
      rw [G.near_uniq a5 hm]; exact G.supp_near hm hm'
    · obtain ⟨m, hm, hm'⟩ := y4 (Or.inr (lf_done h.es a2 hEs).1)
      have := G.sym.supp_near (near_neg hm) (by rw [abs_neg, ← neg_sub', abs_neg]; exact hm')
      rwa [G.sym.near_uniq (near_neg a5) (near_neg hm)]
  have hNL : NL (g T).pos ∧ ((∀ i j, i ≠ j → (g T).ph i = .done → (g T).ph j = .done → ∀ n : P,
        n ≠ 0 → inner ℝ ((g T).pos j - (g T).pos i) n = 0 →
          ∃ m, 0 < inner ℝ ((g T).pos m - (g T).pos i) n) ∨
      ((∀ i, Supp (g T).pos i) ∧ ∀ i j l, i ≠ j → (g T).ph i = .done → (g T).ph j = .done →
        (g T).pos l ∉ openSegment ℝ ((g T).pos i) ((g T).pos j))) := by
    have only : ∀ i, (g T).ph i = .done → i = r ∨ i = s := by
      intro i hd
      by_contra hno
      push Not at hno
      exact inD i hno.1 hno.2 hd
    by_cases hA : st r = 4 ∧ st s = 4 ∧ ¬ 0 < Y r * Y s
    · obtain ⟨h1, h2, h3⟩ := hA
      have hO : ¬ One r s := fun hO => hlast ⟨hO, h1, h2, h3⟩
      refine ⟨G.nl_of (Or.inr (Or.inr ⟨hO, hne⟩)), Or.inl ?_⟩
      intro i j hij hi hj n hn h0
      have key : ∀ n : P, n ≠ 0 → inner ℝ ((g T).pos s - (g T).pos r) n = 0 →
          ∃ m, 0 < inner ℝ ((g T).pos m - (g T).pos r) n := fun n hn h0 =>
        G.opp_sides (y3 (Or.inr h1)) (y4 (Or.inr h2)) hO h3 hn h0
      rcases only i hi with rfl | rfl <;> rcases only j hj with rfl | rfl
      · exact absurd rfl hij
      · exact key n hn h0
      · have h4 : inner ℝ ((g T).pos i - (g T).pos j) n = 0 := by
          rw [← neg_sub, inner_neg_left, h0, neg_zero]
        obtain ⟨m, hm⟩ := key n hn h4
        refine ⟨m, ?_⟩
        rw [Depletion.inner_tri _ ((g T).pos j), h0, add_zero]; exact hm
      · exact absurd rfl hij
    · -- no two ends off the line on different sides
      have hcase : 0 < Y r * Y s ∨ (Y r = 0 ∧ Y s ≠ 0) ∨ (Y r ≠ 0 ∧ Y s = 0) := by
        by_cases h1 : Sy (st r)
        · exact Or.inr (Or.inl ⟨y1.2 (sy_pos h.er h1), fun h2 => (h.c1r h1).2 (y2.1 h2)⟩)
        by_cases h2 : Sy (st s)
        · exact Or.inr (Or.inr ⟨fun h1 => (h.c1s h2).2 (y1.1 h1), y2.2 (sy_pos h.es h2)⟩)
        · left
          by_contra h3
          exact hA ⟨(h.er.done (hEr.resolve_right h1)).1, (h.es.done (hEs.resolve_right h2)).1, h3⟩
      refine ⟨?_, Or.inr ⟨fun i => ?_, ?_⟩⟩
      · rcases hcase with h1 | h1 | h1
        · exact G.nl_same h1
        · exact G.nl_of (Or.inl h1)
        · exact G.nl_of (Or.inr (Or.inl h1))
      · by_cases i1 : i = r
        · rw [i1]; exact supR
        by_cases i2 : i = s
        · rw [i2]; exact supS
        have hp : 0 ≤ Y r * Y s := by
          rcases hcase with h1 | h1 | h1
          · exact h1.le
          · rw [h1.1, zero_mul]
          · rw [h1.2, mul_zero]
        have hsum : Y r + Y s ≠ 0 := by
          intro h0
          have e1 : Y s = -Y r := by linarith
          rw [e1] at hp
          have h4 : Y r * Y r ≤ 0 := by linarith
          have h5 : Y r = 0 := mul_self_eq_zero.1 (le_antisymm h4 (mul_self_nonneg _))
          rcases hne with h6 | h6
          · exact h6 h5
          · exact h6 (by rw [e1, h5, neg_zero])
        refine ⟨(0 : ℝ) • e + (-(Y r + Y s)) • perp e, dir_ne G.e1 (Or.inr (neg_ne_zero.2 hsum)),
          fun j => ?_⟩
        rw [G.inner_dir, G.zero i i1 i2]
        by_cases j1 : j = r
        · rw [j1]; have := mul_self_nonneg (Y r); linarith
        by_cases j2 : j = s
        · rw [j2]; have := mul_self_nonneg (Y s); linarith
        · rw [G.zero j j1 j2]; linarith
      · have key : (g T).ph r = .done → (g T).ph s = .done → ∀ l,
            (g T).pos l ∉ openSegment ℝ ((g T).pos r) ((g T).pos s) := by
          intro dr ds l hl
          have h1 := (h.er.done dr).1
          have h2 := (h.es.done ds).1
          have h3 : 0 < Y r * Y s := by
            by_contra h3; exact hA ⟨h1, h2, h3⟩
          obtain ⟨β, b0, b1, bX, bY⟩ := G.btw hl
          have hX := sub_pos.2 G.rs
          by_cases l1 : l = r
          · rw [l1, sub_self] at bX
            exact (mul_pos b0 hX).ne bX
          by_cases l2 : l = s
          · rw [l2] at bX
            have := mul_pos (sub_pos.2 b1) hX; linarith
          rw [G.zero l l1 l2] at bY
          have h4 : (1 - β) * Y r + β * Y s = 0 := by linarith
          have h5 : (1 - β) * (Y r * Y r) + β * (Y r * Y s) = 0 := by
            have : Y r * ((1 - β) * Y r + β * Y s) = 0 := by rw [h4, mul_zero]
            linarith
          have := mul_pos b0 h3
          have := mul_nonneg (sub_nonneg.2 b1.le) (mul_self_nonneg (Y r))
          linarith
        intro i j l hij hi hj hl
        rcases only i hi with rfl | rfl <;> rcases only j hj with rfl | rfl
        · exact hij rfl
        · exact key hi hj l hl
        · rw [openSegment_symm] at hl; exact key hj hi l hl
        · exact hij rfl
  refine Depletion.quiet_solves (x0 := (g T).pos) (d := fun i => (g T).ph i = .done) hR hk G.cinj
    hNL.1 (fun i _ => ?_) (fun i hi => ?_) hNL.2
  · by_cases i1 : i = r
    · rw [i1]; exact h.er.rest hEr
    by_cases i2 : i = s
    · rw [i2]; exact h.es.rest hEs
    · obtain ⟨a1, a2, a3⟩ := h.inn i i1 i2
      rw [← a1] at a3
      exact ⟨rfl, a2, a3.imp id (Or.imp id (Or.imp id fun h => h.2.2.elim))⟩
  · have i1 : i ≠ r := fun h => hi (h ▸ supR)
    have i2 : i ≠ s := fun h => hi (h ▸ supS)
    have hnt : ¬ Tok (g T) i := fun h => hi (tokS i i1 i2 h)
    obtain ⟨a1, a2, a3⟩ := h.inn i i1 i2
    refine ⟨rfl, a2.resolve_right fun h => hnt (Or.inl h), ?_⟩
    rw [a1]
    rcases a3 with a3 | ⟨o, a3, a4, a5, -⟩ | a3 | ⟨-, -, a3⟩
    · exact Or.inl a3
    · right; left
      have : o.1 = cO := a5.resolve_right fun h => hnt (Or.inr ⟨o, _, a3, h⟩)
      rw [a3, ← a4, ← this]
    · exact Or.inr (Or.inr a3)
    · exact a3.elim

/-! ## The start -/

/-- **Three or more robots that start on a line.** -/
theorem line_solves (hR : IsRun start g) (hk : 3 ≤ k) (hL : Lin start r s e X) : Concl g 0 := by
  have hrs : r ≠ s := fun h => by have := hL.rs; rw [h] at this; exact lt_irrefl _ this
  have h0 : L start r s e X (g 0) (fun _ => 0) start := by
    rw [hR.init]
    refine ⟨fun i _ _ => ⟨rfl, Or.inl rfl, Or.inl rfl⟩, ?_, Or.inl ⟨rfl, rfl, rfl, rfl⟩,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro i _ _ (h | ⟨o, f, h, -⟩)
      · exact absurd h (show ¬ cO = cE by decide)
      · cases h
    all_goals
      intro h
      first
        | exact absurd h (by decide)
        | exact absurd h (by unfold Lf; decide)
        | exact absurd h (by unfold Sy; decide)
  by_cases hend : ∃ n st y, L start r s e X (g n) st y ∧ End r s (g n) st ∧
      ∀ m ≤ n, Function.Injective (g m).pos
  · obtain ⟨n, st, y, h1, h2, h3⟩ := hend
    obtain ⟨h4, h5⟩ := line_finish hR hk hL h1 h2
    refine ⟨fun t _ => ?_, h5⟩
    by_cases ht : t ≤ n
    · exact h3 t ht
    · exact h4 t (by omega)
  · exfalso
    let Q : ℕ → Type := fun n => {q : (Fin k → Fin 7) × Config k //
      L start r s e X (g n) q.1 q.2 ∧ ∀ m ≤ n, Function.Injective (g m).pos}
    have hno : ∀ n (q : Q n), ¬ End r s (g n) q.1.1 := fun n q h =>
      hend ⟨n, q.1.1, q.1.2, q.2.1, h, q.2.2⟩
    have hinj : ∀ {n st y}, L start r s e X (g n) st y → Function.Injective (g n).pos := by
      intro n st y h
      obtain ⟨Y, G, -⟩ := h.geo hL
      exact G.cinj
    have hstep : ∀ n (q : Q n), ∃ q' : Q (n + 1), (q.1.1 r).val ≤ (q'.1.1 r).val ∧
        (q.1.1 s).val ≤ (q'.1.1 s).val ∧
          ∀ i, i ≠ r → i ≠ s → (g n).lt i = cE → (g (n + 1)).lt i = cE := by
      intro n q
      obtain ⟨st', y', h1, h2, h3, h4⟩ := q.2.1.step hL (hno n q) (hR.step n)
      refine ⟨⟨(st', y'), h1, fun m hm => ?_⟩, h2, h3, h4⟩
      rcases Nat.lt_or_ge n m with h | h
      · obtain rfl : m = n + 1 := by omega
        exact hinj h1
      · exact q.2.2 m h
    choose F hF1 hF2 hF3 using hstep
    let S : ∀ n, Q n := fun n => Nat.rec (motive := Q) ⟨(fun _ => 0, start), h0, fun m hm => by
      obtain rfl : m = 0 := Nat.le_zero.1 hm
      exact hinj h0⟩ F n
    exact line_ends hR hL (S := fun n => (S n).1) (fun n => (S n).2.1) (fun n => hF1 n (S n))
      (fun n => hF2 n (S n)) (fun n => hF3 n (S n)) (fun n => hno n (S n))

/-- Coordinates of a start on a line. -/
theorem exists_lin (hinj : Function.Injective start) (hk : 3 ≤ k) (hN : ¬ NL start) :
    ∃ r s e X, Lin start r s e X := by
  classical
  unfold NL at hN
  push Not at hN
  set a : Fin k := ⟨0, by omega⟩ with ha
  set b : Fin k := ⟨1, by omega⟩ with hb
  have hab : a ≠ b := by simp [ha, hb]
  have hu : start b - start a ≠ 0 := sub_ne_zero.2 fun h => hab (hinj h).symm
  have hu' : 0 < ‖start b - start a‖ := norm_pos_iff.2 hu
  set e : P := ‖start b - start a‖⁻¹ • (start b - start a) with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu'.ne']
  have hX : ∀ i, ∃ x : ℝ, start i - start a = x • e := by
    intro i
    obtain ⟨μ, hμ⟩ := par (p := start a) (x := start b) (y := start i) (fun h => hab (hinj h).symm)
      (hN a b i)
    refine ⟨μ * ‖start b - start a‖, ?_⟩
    rw [hμ, he, smul_smul, mul_assoc, mul_inv_cancel₀ hu'.ne', mul_one]
  choose X hX using hX
  have hco : ∀ i j, start j - start i = (X j - X i) • e := by
    intro i j
    rw [sub_smul, ← hX, ← hX]; abel
  have hXi : Function.Injective X := by
    intro i j h
    have := hco i j
    rw [h, sub_self, zero_smul] at this
    exact (hinj (sub_eq_zero.1 this)).symm
  obtain ⟨r, -, hr⟩ := Finset.univ.exists_min_image X ⟨a, Finset.mem_univ _⟩
  obtain ⟨s, -, hs⟩ := Finset.univ.exists_max_image X ⟨a, Finset.mem_univ _⟩
  have hr : ∀ i, i ≠ r → X r < X i := fun i hi =>
    lt_of_le_of_ne (hr i (Finset.mem_univ _)) fun h => hi (hXi h).symm
  have hs : ∀ i, i ≠ s → X i < X s := fun i hi =>
    lt_of_le_of_ne (hs i (Finset.mem_univ _)) fun h => hi (hXi h)
  have hrs : r ≠ s := by
    rintro rfl
    by_cases h : a = r
    · have h1 := hr b (fun h' => hab (h.trans h'.symm)); have h2 := hs b (fun h' => hab (h.trans h'.symm))
      linarith
    · have h1 := hr a h; have h2 := hs a h; linarith
  refine ⟨r, s, e, X, ?_, hco, hr s hrs.symm, fun i h1 h2 => ⟨hr i h1, hs i h2⟩, hXi, ?_⟩
  · rw [← inn, real_inner_self_eq_norm_sq, he1, one_pow]
  · have h1 : ({r, s} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
      rw [Finset.card_pair hrs, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
    rw [Finset.mem_insert, Finset.mem_singleton] at hi
    push Not at hi
    exact ⟨i, hi⟩

/-- **The program solves mutual visibility on abstract runs.** -/
theorem solves : SolvesStmt := by
  intro k start hk hinj g hR
  have hC : Concl g 0 := by
    rcases Nat.lt_or_ge 2 k with h3 | h3
    · by_cases hN : NL start
      · refine Depletion.quiet_solves (x0 := start) (d := fun _ => False) hR h3 hinj hN
          (fun i _ => ?_) (fun i _ => ?_) (Or.inl fun _ _ _ h => h.elim)
        · rw [hR.init]; exact ⟨rfl, Or.inl rfl, Or.inl rfl⟩
        · rw [hR.init]; exact ⟨rfl, rfl, Or.inl rfl⟩
      · obtain ⟨r, s, e, X, hL⟩ := exists_lin hinj h3 hN
        exact line_solves hR h3 hL
    · obtain rfl : k = 2 := by omega
      exact two_solves hR hinj (a := 0) (b := 1) (by decide) (by decide)
  exact ⟨fun t => hC.1 t (Nat.zero_le _), hC.2⟩

/-- **[DiLuna2017Mutual] Theorem 5.1 p. 44** in the survey model: a program with three colours solves
mutual visibility, ASYNC, rigid moves, no agreement on the axes. -/
theorem obligation_DiLuna2017Mutual_lights_async_time_0_at_model_proof :
    Claims.mutual_visibility.obligation_DiLuna2017Mutual_lights_async_time_0_at_model :=
  row_of_solves solves

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.LineStart
