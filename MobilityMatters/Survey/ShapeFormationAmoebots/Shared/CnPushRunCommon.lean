module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs
public import MobilityMatters.Survey.ShapeFormationAmoebots.Shared.DupCnPointed

@[expose] public section

/-!
# Shared pusher invariant of `WRainConn` and `WRainWork`

Hub task #6772.  The pusher property of WRain runs (a particle expanded toward the frame's East,
or contracted and holding a decision toward it, has another particle expanded onto its head) was
proved twice, in `WRainConn` (`cn_push_run`) and in `WRainWork` (`wq_push_run`).  It lives here
once; each file applies it under its own private name.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2023Line] (WRain, PDF pp. 8-9) | `dup_Push`, `dup_push_run` | PROVED |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-- The frame's East and South-East differ. -/
theorem dup_E_ne_SE (o : LocalOrientation) : eDir o ≠ seDir o := by
  obtain ⟨r, b⟩ := o
  revert r b
  decide

/-- The decision WRain takes in the common frame: stay, East (the particle is `Pointed`) or
South-East. -/
theorem dup_dec (o o' : LocalOrientation) (h : o'.toGlobal = o.toGlobal)
    (s : Silbot.Shape) (v : Silbot.View) :
    Silbot.resolve s o' (wrain v) = .stay ∨
      (Silbot.resolve s o' (wrain v) = .toward (s.head + eDir o) ∧ PointedV v) ∨
      Silbot.resolve s o' (wrain v) = .toward (s.head + seDir o) := by
  unfold wrain
  split_ifs with h1 h2 h3
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨?_, h2⟩)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 0)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 0))
    rw [h]
  · refine Or.inr (Or.inr ?_)
    show Silbot.Decision.toward (s.head + dirVec (o'.toGlobal 5)) =
      Silbot.Decision.toward (s.head + dirVec (o.toGlobal 5))
    rw [h]
  · exact Or.inl rfl

/-- The outcomes of a move: nothing, a contraction into the (free) tail, an expansion. -/
theorem dup_move_cases {n : ℕ} (c : Fin n → Silbot.Shape) (j : Fin n)
    (a : Silbot.Decision) :
    Silbot.moveShape c j a = c j ∨
      (∃ w, (c j).tail = some w ∧ ¬ Silbot.occupiedAt c w ∧
        Silbot.moveShape c j a = ⟨w, none⟩) ∨
      (∃ x, (c j).tail = none ∧ a = .toward x ∧
        Silbot.moveShape c j a = ⟨(c j).head, some x⟩) := by
  cases ht : (c j).tail with
  | some w =>
    by_cases hw : Silbot.occupiedAt c w
    · exact Or.inl (Silbot.contract_blocked c j w a ht hw)
    · exact Or.inr (Or.inl ⟨w, rfl, hw, Silbot.contract_forced c j w a ht hw⟩)
  | none =>
    cases a with
    | stay => exact Or.inl (by simp [Silbot.moveShape, ht])
    | toward x =>
      by_cases he : lattice.Adj (c j).head x ∧ ¬ Silbot.edgeOccupied c (c j).head x
      · exact Or.inr (Or.inr ⟨x, rfl, rfl, Silbot.expand_on_free_edge c j x ht he.1 he.2⟩)
      · refine Or.inl ?_
        unfold Silbot.moveShape
        rw [ht]
        exact ite_eq_right he

/-- **Pushers**: a particle expanded toward the frame's East, or contracted and holding a decision
toward it, has another particle expanded onto its head. -/
def dup_Push {n : ℕ} (o : LocalOrientation) (s : Silbot.State (Fin n)) : Prop :=
  ∀ i, ((s.shape i).tail = some ((s.shape i).head + eDir o) ∨
      ((s.shape i).tail = none ∧ s.pending i = some (.toward ((s.shape i).head + eDir o)))) →
    ∃ k, (s.shape k).tail = some (s.shape i).head

/-- One step preserves the pusher property. -/
theorem dup_push_step {n : ℕ} (o : LocalOrientation) (ors : Fin n → LocalOrientation)
    (hor : ∀ i, (ors i).toGlobal = o.toGlobal) (s : Silbot.State (Fin n))
    (hv : Silbot.Valid s.shape) (e : Silbot.Event (Fin n)) (h : dup_Push o s) :
    dup_Push o (s.step wrain Silbot.lineReading.sensing ors e) := by
  have hES := dup_E_ne_SE o
  intro i hi
  rcases dup_step_eq s ors e with ⟨hsh, hpe⟩ | ⟨j, -, hsh, hpe⟩ | ⟨j, a, hpj, hsh, hpe⟩
  · rw [hsh, hpe] at hi
    rw [hsh]
    exact h i hi
  · rw [hsh, hpe] at hi
    rw [hsh]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      rcases hi with hi | ⟨hc, hd⟩
      · exact h i (Or.inl hi)
      · rcases dup_dec o (ors i) (hor i) (s.shape i)
          (Silbot.look Silbot.lineReading.sensing s.shape i (ors i)) with
          hx | ⟨hx, hP⟩ | hx
        · rw [hx] at hd
          cases hd
        · exact dup_pointed s.shape hv i (ors i) hc hP
        · rw [hx] at hd
          simp only [Option.some.injEq, Silbot.Decision.toward.injEq, add_right_inj] at hd
          exact absurd hd.symm hES
    · rw [Function.update_of_ne hij] at hi
      exact h i hi
  · rw [hsh, hpe] at hi
    rw [hsh]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_self] at hi
      rw [Function.update_self]
      rcases dup_move_cases s.shape i a with hm | ⟨x, -, -, hm⟩ | ⟨x, hx, ha, hm⟩
      · rw [hm] at hi ⊢
        rcases hi with hi | ⟨-, hi⟩
        · obtain ⟨k, hk⟩ := h i (Or.inl hi)
          refine ⟨k, ?_⟩
          rw [Function.update_eq_self]
          exact hk
        · cases hi
      · rw [hm] at hi
        rcases hi with hi | ⟨-, hi⟩
        · cases hi
        · cases hi
      · rw [hm] at hi ⊢
        rcases hi with hi | ⟨-, hi⟩
        · have hx' : x = (s.shape i).head + eDir o := Option.some.inj hi
          subst ha
          subst hx'
          obtain ⟨k, hk⟩ := h i (Or.inr ⟨hx, hpj⟩)
          have hki : k ≠ i := by
            rintro rfl
            rw [hx] at hk
            cases hk
          refine ⟨k, ?_⟩
          rw [Function.update_of_ne hki]
          exact hk
        · cases hi
    · rw [Function.update_of_ne hij, Function.update_of_ne hij] at hi
      rw [Function.update_of_ne hij]
      obtain ⟨k, hk⟩ := h i hi
      refine ⟨k, ?_⟩
      by_cases hkj : k = j
      · subst hkj
        rw [Function.update_self, Silbot.contract_blocked s.shape k _ a hk ⟨i, rfl⟩]
        exact hk
      · rw [Function.update_of_ne hkj]
        exact hk

/-- The pusher property holds at every step of a run framed by `o`. -/
theorem dup_push_run (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (o : LocalOrientation) (ho : Framed r o) (t : ℕ) : dup_Push o (st w r t) := by
  induction t with
  | zero =>
    intro i hi
    have h0 : ((st w r 0).shape i).tail = none := hw.2.2.2 i
    have hp0 : (st w r 0).pending i = none := rfl
    rcases hi with hi | ⟨-, hi⟩
    · rw [h0] at hi
      cases hi
    · rw [hp0] at hi
      cases hi
  | succ t ih =>
    exact dup_push_step o r.orient ho (st w r t)
      (Silbot.Run.valid r wrain Silbot.lineReading.sensing hw.2.2.1 t) (r.ev t) ih

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
