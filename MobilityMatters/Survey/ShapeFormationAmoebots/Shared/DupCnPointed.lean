module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainDefs

@[expose] public section

/-!
# Shared helpers of `WRainConn` and `WRainWork`

Hub task #6615.  Two lemmas about WRain runs that both files needed with the same statement and
proof; they live here once and each file applies them under its own (private) name.

| source | Lean name | status |
|---|---|---|
| helper of [Navarra2023Line] (WRain, PDF pp. 8-9) | `dup_pointed` | PROVED |
| helper of [Navarra2023Line] (WRain, PDF pp. 8-9) | `dup_step_eq` | PROVED |
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open scoped Classical
noncomputable section

/-- A contracted particle that is `Pointed` has another particle expanded onto its head. -/
theorem dup_pointed {n : ℕ} (c : Fin n → Silbot.Shape) (hv : Silbot.Valid c) (i : Fin n)
    (o' : LocalOrientation) (hc : (c i).tail = none)
    (hp : PointedV (Silbot.look Silbot.lineReading.sensing c i o')) :
    ∃ k, (c k).tail = some (c i).head := by
  obtain ⟨d, hd⟩ := hp
  simp only [Silbot.look, decide_eq_true_eq] at hd
  obtain ⟨k, hk⟩ := hd
  rcases hk with ⟨h1, h2⟩ | ⟨-, h2⟩
  · by_cases hki : k = i
    · subst hki
      rw [hc] at h2
      cases h2
    · exact absurd h1 (hv.2 k i hki).1
  · exact ⟨k, h2⟩

/-- One step of a run: nothing changes, a look records a decision, or a move updates one
particle. -/
theorem dup_step_eq {n : ℕ} (s : Silbot.State (Fin n)) (ors : Fin n → LocalOrientation)
    (e : Silbot.Event (Fin n)) :
    ((s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = s.pending) ∨
      (∃ j, s.pending j = none ∧
        (s.step wrain Silbot.lineReading.sensing ors e).shape = s.shape ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending = Function.update s.pending j
          (some (Silbot.resolve (s.shape j) (ors j)
            (wrain (Silbot.look Silbot.lineReading.sensing s.shape j (ors j)))))) ∨
      (∃ j a, s.pending j = some a ∧
        (s.step wrain Silbot.lineReading.sensing ors e).shape =
          Function.update s.shape j (Silbot.moveShape s.shape j a) ∧
        (s.step wrain Silbot.lineReading.sensing ors e).pending =
          Function.update s.pending j none) := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look j =>
    by_cases hp : s.pending j = none
    · have hs : s.step wrain Silbot.lineReading.sensing ors (.look j) =
          ⟨s.shape, Function.update s.pending j (some (Silbot.resolve (s.shape j) (ors j)
            (wrain (Silbot.look Silbot.lineReading.sensing s.shape j (ors j)))))⟩ := by
        simp only [Silbot.State.step]
        exact ite_eq_left hp
      exact Or.inr (Or.inl ⟨j, hp, (congrArg Silbot.State.shape hs).trans rfl,
        congrArg Silbot.State.pending hs⟩)
    · have hs : s.step wrain Silbot.lineReading.sensing ors (.look j) = s := by
        simp only [Silbot.State.step]
        exact ite_eq_right hp
      exact Or.inl ⟨congrArg Silbot.State.shape hs, congrArg Silbot.State.pending hs⟩
  | move j =>
    rcases hpj : s.pending j with _ | a
    · have hs : s.step wrain Silbot.lineReading.sensing ors (.move j) = s := by
        simp only [Silbot.State.step, hpj]
      exact Or.inl ⟨congrArg Silbot.State.shape hs, congrArg Silbot.State.pending hs⟩
    · have hs : s.step wrain Silbot.lineReading.sensing ors (.move j) =
          ⟨Function.update s.shape j (Silbot.moveShape s.shape j a),
            Function.update s.pending j none⟩ := by
        simp only [Silbot.State.step, hpj]
      exact Or.inr (Or.inr ⟨j, a, hpj, congrArg Silbot.State.shape hs,
        congrArg Silbot.State.pending hs⟩)

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain
