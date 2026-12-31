module

public import MobilityMatters.Survey.Gathering.Models.Assumptions.FstaSsync

@[expose] public section

/-!
# The rows of the variant `fsta_ssync` of the family `gathering`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.gathering

open MobilityMatters.Formalization
open MobilityMatters.Survey.Gathering.Models

/-- `obligation_Terai2023Gathering_fsta_ssync_0` at the variant's model `model_fsta_ssync`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Terai2023Gathering_fsta_ssync_0_at_model : Prop :=
  obligation_Terai2023Gathering_fsta_ssync_0 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions)
    (ι := {D : ℝ // 0 < D ∧ D ≤ 2})
    (instances := fun D w => ∀ i j, w.1.2.start i ≠ w.1.2.start j →
      D.1 ≤ dist (w.1.2.start i) (w.1.2.start j))

theorem obligation_Terai2023Gathering_fsta_ssync_0_at_model_iff : obligation_Terai2023Gathering_fsta_ssync_0_at_model ↔
    obligation_Terai2023Gathering_fsta_ssync_0 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions)
    (ι := {D : ℝ // 0 < D ∧ D ≤ 2})
    (instances := fun D w => ∀ i j, w.1.2.start i ≠ w.1.2.start j →
      D.1 ≤ dist (w.1.2.start i) (w.1.2.start j)) :=
  Iff.rfl

/-- The class of instances of `obligation_Terai2023Gathering_fsta_ssync_0_at_model` has a member that `model_fsta_ssync` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Terai2023Gathering_fsta_ssync_0_at_model_inhabited : Prop :=
  ∃ i : {D : ℝ // 0 < D ∧ D ≤ 2}, ∃ alg : model_fsta_ssync.Algo, ∃ w : model_fsta_ssync.World, model_fsta_ssync.admits alg w ∧ (fun D w => ∀ i j, w.1.2.start i ≠ w.1.2.start j →
      D.1 ≤ dist (w.1.2.start i) (w.1.2.start j)) i w

/-- `obligation_Otaka2026TwoState_fsta_ssync_1` at the variant's model `model_fsta_ssync`, the scope parameters bound by `ROW_BINDINGS`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Otaka2026TwoState_fsta_ssync_1_at_model : Prop :=
  obligation_Otaka2026TwoState_fsta_ssync_1 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions)
    (ι := {p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ 4 * p.1 < 1})
    (instances := fun p w => ¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧
        p.1.1 - 2 * p.1.2 ≤ dist a b ∧ dist a b < p.1.1) ∧
      ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧
        2 * p.1.1 - p.1.2 ≤ dist a c ∧ dist a c < 2 * p.1.1 ∧ dist a b = dist b c))

theorem obligation_Otaka2026TwoState_fsta_ssync_1_at_model_iff : obligation_Otaka2026TwoState_fsta_ssync_1_at_model ↔
    obligation_Otaka2026TwoState_fsta_ssync_1 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions)
    (ι := {p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ 4 * p.1 < 1})
    (instances := fun p w => ¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧
        p.1.1 - 2 * p.1.2 ≤ dist a b ∧ dist a b < p.1.1) ∧
      ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧
        2 * p.1.1 - p.1.2 ≤ dist a c ∧ dist a c < 2 * p.1.1 ∧ dist a b = dist b c)) :=
  Iff.rfl

/-- The class of instances of `obligation_Otaka2026TwoState_fsta_ssync_1_at_model` has a member that `model_fsta_ssync` admits for some program (the #706 rule: a row on an empty class is not booked). -/
def obligation_Otaka2026TwoState_fsta_ssync_1_at_model_inhabited : Prop :=
  ∃ i : {p : ℝ × ℝ // 0 < p.2 ∧ p.2 < p.1 ∧ 4 * p.1 < 1}, ∃ alg : model_fsta_ssync.Algo, ∃ w : model_fsta_ssync.World, model_fsta_ssync.admits alg w ∧ (fun p w => ¬ (∃ a b, a ≠ b ∧ Set.range w.1.2.start = {a, b} ∧
        p.1.1 - 2 * p.1.2 ≤ dist a b ∧ dist a b < p.1.1) ∧
      ¬ (∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ Set.range w.1.2.start = {a, b, c} ∧
        2 * p.1.1 - p.1.2 ≤ dist a c ∧ dist a c < 2 * p.1.1 ∧ dist a b = dist b c)) i w

/-- `obligation_lb_Otaka2026TwoState_fsta_ssync_0` at the variant's model `model_fsta_ssync`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model : Prop :=
  obligation_lb_Otaka2026TwoState_fsta_ssync_0 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions)

theorem obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model_iff : obligation_lb_Otaka2026TwoState_fsta_ssync_0_at_model ↔
    obligation_lb_Otaka2026TwoState_fsta_ssync_0 (M := model_fsta_ssync) (hassumptions := model_fsta_ssync_assumptions) :=
  Iff.rfl

end Claims.gathering
