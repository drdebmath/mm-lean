module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbstract

@[expose] public section

/-!
# The uniform SILBOT candidate: a fair phased run leaves every non-sink abstract state (hub #3150 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3150 route, brief (d) | `stable_is_sink` | PROVED |

`stable_is_sink`: on an admissible run (no orientation, phased, fair) of the candidate whose
reservation abstraction stays good, an abstraction that is constant from time `T` on enables no
abstract step. A `reserve` step would be performed at the next look of the particle (helper
`look_reserves`); a `commit` step at the next move of the particle, directly if it is expanded
(`move_expanded_head`), or after its expansion (`move_contracted_expands`) and its next move,
since its shape changes only at its own move events (`step_shape_of_ne`).
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- A look of an unreserved particle whose decision at the heads is `expand d` reserves a node. -/
theorem look_reserves {ι : Type} [Fintype ι] [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (i : ι) (d : ZMod 6) (hp : s.pending i = none)
    (ht : (absOf s).target i = none)
    (hdec : SilbotUniformGeometry.program (aview (o i) (absOf s).head i) = .expand d) :
    (absOf (s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.look i))).target i ≠ none := by
  have htl : (s.shape i).tail = none := by
    cases h : (s.shape i).tail with
    | none => rfl
    | some w => simp [absOf, h] at ht
  have hact : SilbotUniformGeometry.program (Silbot.look ⟨false, false⟩ s.shape i (o i)) =
      .expand d := (program_look s.shape i (o i)).trans hdec
  have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.look i) =
      {s with pending := Function.update s.pending i (some (Silbot.resolve (s.shape i) (o i)
        (SilbotUniformGeometry.program (Silbot.look ⟨false, false⟩ s.shape i (o i)))))} := by
    simp [Silbot.State.step, hp]
  rw [hs, hact]
  simp [absOf, htl, Silbot.resolve]

/-- A move of an expanded particle of a good state changes its head (it contracts into its
tail, which holds no head). -/
theorem move_expanded_head {ι : Type} [Fintype ι] [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (i : ι) (y : Node) (hg : Good (absOf s))
    (ht : (s.shape i).tail = some y) (hp : s.pending i ≠ none) :
    (absOf (s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i))).head i ≠
      (absOf s).head i := by
  cases ha : s.pending i with
  | none => exact absurd ha hp
  | some a =>
    have hx : (absOf s).target i = some y := by simp [absOf, ht]
    obtain ⟨hadj, hnoh, -⟩ := hg.2 i y hx
    have hno : ¬ Silbot.occupiedAt s.shape y := by
      rintro ⟨j, hj⟩
      exact hnoh j hj
    have hm := Silbot.contract_forced s.shape i y a ht hno
    have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i) =
        ⟨Function.update s.shape i (Silbot.moveShape s.shape i a),
          Function.update s.pending i none⟩ := by
      simp [Silbot.State.step, ha]
    have hh : (absOf (s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i))).head i
        = y := by
      rw [hs]
      simp [absOf, hm]
    rw [hh]
    exact fun h => hadj.ne h.symm

/-- A move of a contracted particle of a good state with a pending expansion toward `w`
expands it into `w`. -/
theorem move_contracted_expands {ι : Type} [Fintype ι] [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (i : ι) (w : Node) (hg : Good (absOf s))
    (ht : (s.shape i).tail = none) (hp : s.pending i = some (.toward w)) :
    ((s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i)).shape i).tail =
      some w := by
  have hx : (absOf s).target i = some w := by simp [absOf, ht, hp]
  obtain ⟨hadj, hnoh, -⟩ := hg.2 i w hx
  have hfree : ¬ Silbot.edgeOccupied s.shape (s.shape i).head w := by
    rintro ⟨k, hk | hk⟩
    · by_cases hki : k = i
      · subst hki
        simp [ht] at hk
      · exact hg.1 k i hki hk.1
    · exact hnoh k hk.1
  have hm := Silbot.expand_on_free_edge s.shape i w ht hadj hfree
  have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i) =
      ⟨Function.update s.shape i (Silbot.moveShape s.shape i (.toward w)),
        Function.update s.pending i none⟩ := by
    simp [Silbot.State.step, hp]
  rw [hs]
  simp [hm]

/-- Only a move event of `i` changes the shape of `i`. -/
theorem step_shape_of_ne {ι : Type} [DecidableEq ι] (s : Silbot.State ι) (P : Silbot.Program)
    (sig : Silbot.Sensing) (o : ι → LocalOrientation) (e : Silbot.Event ι) (i : ι)
    (he : e ≠ .move i) : (s.step P sig o e).shape i = s.shape i := by
  cases e with
  | idle => rfl
  | look j => by_cases hp : s.pending j = none <;> simp [Silbot.State.step, hp]
  | move j =>
    have hj : i ≠ j := fun h => he (h ▸ rfl)
    cases hp : s.pending j <;> simp [Silbot.State.step, hp, Function.update_of_ne hj]

/-- On an admissible run `r` (phased and fair) of the uniform SILBOT candidate on the matter instance `w`,
whose reservation abstraction `absOf` is `Good` at every time (`hgood`), if the abstraction is constant
from time `T` on (`hconst`), then it enables no abstract step `AStep` at time `T`, for any `b`.
A `reserve` step would be performed at the next look of its particle (`look_reserves`), which
would give that particle a target; a `commit` step would be performed at the next move of its
particle, directly if it is expanded (`move_expanded_head` changes the head) or after its
expansion (`move_contracted_expands`) and its next move. Both contradict constancy. Fairness
supplies these later events and phasing ties them to pending reservations. -/
theorem stable_is_sink (w : MatterInstance) (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.scatteringReading SilbotUniformGeometry.program w r)
    (hgood : ∀ t, Good (absOf (r.state SilbotUniformGeometry.program
      Silbot.scatteringReading.sensing w.init t)))
    (T : ℕ) (hconst : ∀ t ≥ T, absOf (r.state SilbotUniformGeometry.program
      Silbot.scatteringReading.sensing w.init t) = absOf (r.state SilbotUniformGeometry.program
      Silbot.scatteringReading.sensing w.init T)) (b : AState (Fin w.n)) :
    ¬ AStep r.orient (absOf (r.state SilbotUniformGeometry.program
      Silbot.scatteringReading.sensing w.init T)) b := by
  intro hstep
  obtain ⟨-, hph, hfair⟩ := hr
  have hfair' : Silbot.Fair r := hfair
  set S := r.state SilbotUniformGeometry.program Silbot.scatteringReading.sensing w.init
    with hSdef
  have hS : ∀ t, S (t + 1) =
      (S t).step SilbotUniformGeometry.program ⟨false, false⟩ r.orient (r.ev t) := fun t => rfl
  have hhead : ∀ t, T ≤ t → (absOf (S t)).head = (absOf (S T)).head := fun t ht => by
    rw [hconst t ht]
  have htgt : ∀ t, T ≤ t → (absOf (S t)).target = (absOf (S T)).target := fun t ht => by
    rw [hconst t ht]
  -- a move of an expanded particle after `T` would change its head
  have hcase1 : ∀ i t, T ≤ t → r.ev t = .move i → ∀ y, ((S t).shape i).tail = some y →
      False := by
    intro i t ht hev y hy
    have hp := (hph t i).2 hev
    have h1 := move_expanded_head (S t) r.orient i y (hgood t) hy hp
    have h2 : S (t + 1) =
        (S t).step SilbotUniformGeometry.program ⟨false, false⟩ r.orient (.move i) := by
      rw [hS t, hev]
    rw [← h2] at h1
    exact h1 (by rw [hhead (t + 1) (by omega), hhead t ht])
  have hkeep : ∀ i t, r.ev t ≠ .move i → (S (t + 1)).shape i = (S t).shape i := by
    intro i t he
    rw [hS t]
    exact step_shape_of_ne _ _ _ _ _ i he
  -- no particle is expanded after `T`
  have hexp : ∀ i t, T ≤ t → ∀ y, ((S t).shape i).tail = some y → False := by
    intro i t ht y hy
    have hpers : ∀ k, ((S (t + k)).shape i).tail = some y := by
      intro k
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        by_cases he : r.ev (t + k) = .move i
        · exact (hcase1 i (t + k) (by omega) he y ih).elim
        · rw [← Nat.add_assoc, hkeep i (t + k) he]
          exact ih
    obtain ⟨u, hu, hev⟩ := (hfair' i t).2
    have hu' := hpers (u - t)
    rw [Nat.add_sub_cancel' hu] at hu'
    exact hcase1 i u (by omega) hev y hu'
  cases hstep with
  | reserve i d hfree hdec =>
    obtain ⟨u, hu, hev⟩ := (hfair' i T).1
    have hp := (hph u i).1 hev
    have hfree' : (absOf (S u)).target i = none := by rw [htgt u hu]; exact hfree
    have hdec' : SilbotUniformGeometry.program (aview (r.orient i) (absOf (S u)).head i) =
        .expand d := by rw [hhead u hu]; exact hdec
    have h1 := look_reserves (S u) r.orient i d hp hfree' hdec'
    have h2 : S (u + 1) =
        (S u).step SilbotUniformGeometry.program ⟨false, false⟩ r.orient (.look i) := by
      rw [hS u, hev]
    rw [← h2, htgt (u + 1) (by omega)] at h1
    exact h1 hfree
  | commit i x hx =>
    obtain ⟨u, hu, hev⟩ := (hfair' i T).2
    have hp := (hph u i).2 hev
    have hx' : (absOf (S u)).target i = some x := by rw [htgt u hu]; exact hx
    cases ht : ((S u).shape i).tail with
    | some y => exact hexp i u hu y ht
    | none =>
      cases hpa : (S u).pending i with
      | none => exact hp hpa
      | some a' =>
        cases a' with
        | stay => simp [absOf, ht, hpa] at hx'
        | toward z =>
          have h1 := move_contracted_expands (S u) r.orient i z (hgood u) ht hpa
          have h2 : S (u + 1) =
              (S u).step SilbotUniformGeometry.program ⟨false, false⟩ r.orient (.move i) := by
            rw [hS u, hev]
          rw [← h2] at h1
          exact hexp i (u + 1) (by omega) z h1

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
