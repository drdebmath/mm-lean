module

public import MobilityMatters.Survey.ExplorationRecolourable.Recolourable

@[expose] public section

/-!
# The rows of the variant `recolourable` of the family `exploration-recolourable`, bound to its model

GENERATED FILE, by `scripts/formalize.py` (`ROW_BINDINGS`; repair 3 of the
formalisation audit of 23 Nov 2026).  For every row of the variant, the row applied
to the variant's generated model, its assumptions theorem and the reviewed bindings
of its scope parameters (`<row>_at_model`), the same at every generated sibling model
(`<row>_at_<sibling>`), and the non-vacuity obligations of its classes.  A proof is
credited to the row only with one of these statements; the ledger is
`Formalization/Bindings.json`.
-/

namespace Claims.exploration_recolourable

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationRecolourable

/-- `obligation_Bockenhauer2023Inports_recolourable_0` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Bockenhauer2023Inports_recolourable_0_at_model : Prop :=
  obligation_Bockenhauer2023Inports_recolourable_0 (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_Bockenhauer2023Inports_recolourable_0_at_model_iff : obligation_Bockenhauer2023Inports_recolourable_0_at_model ↔
    obligation_Bockenhauer2023Inports_recolourable_0 (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

/-- `obligation_Takahashi2025Recolorable_recolourable_1` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_Takahashi2025Recolorable_recolourable_1_at_model : Prop :=
  obligation_Takahashi2025Recolorable_recolourable_1 (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_Takahashi2025Recolorable_recolourable_1_at_model_iff : obligation_Takahashi2025Recolorable_recolourable_1_at_model ↔
    obligation_Takahashi2025Recolorable_recolourable_1 (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Hiraoka2026Block_recolourable_0` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Hiraoka2026Block_recolourable_0_at_model : Prop :=
  obligation_lb_Hiraoka2026Block_recolourable_0 (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_lb_Hiraoka2026Block_recolourable_0_at_model_iff : obligation_lb_Hiraoka2026Block_recolourable_0_at_model ↔
    obligation_lb_Hiraoka2026Block_recolourable_0 (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

/-- `obligation_lb_Bojko2022Dual_recolourable_1` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_lb_Bojko2022Dual_recolourable_1_at_model : Prop :=
  obligation_lb_Bojko2022Dual_recolourable_1 (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_lb_Bojko2022Dual_recolourable_1_at_model_iff : obligation_lb_Bojko2022Dual_recolourable_1_at_model ↔
    obligation_lb_Bojko2022Dual_recolourable_1 (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_colours_recolourable` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_colours_recolourable_at_model : Prop :=
  obligation_optimal_colours_recolourable (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_optimal_colours_recolourable_at_model_iff : obligation_optimal_colours_recolourable_at_model ↔
    obligation_optimal_colours_recolourable (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

/-- `obligation_optimal_memory_recolourable` at the variant's model `model_recolourable`: a proof counts for the row only with this statement (`accept.py`). -/
def obligation_optimal_memory_recolourable_at_model : Prop :=
  obligation_optimal_memory_recolourable (M := model_recolourable) (hassumptions := model_recolourable_assumptions)

theorem obligation_optimal_memory_recolourable_at_model_iff : obligation_optimal_memory_recolourable_at_model ↔
    obligation_optimal_memory_recolourable (M := model_recolourable) (hassumptions := model_recolourable_assumptions) :=
  Iff.rfl

end Claims.exploration_recolourable
