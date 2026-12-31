module

public import MobilityMatters.Formalization.Bound.GatheringGraphs.WeakByzantine
public import MobilityMatters.Formalization.Bound.GatheringGraphs.Byzantine
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakKnown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakUnknown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongKnown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongUnknown
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.WeakLower
public import MobilityMatters.Survey.GatheringGraphs.FaultBudget.StrongLower

@[expose] public section

/-!
# How many good agents Byzantine gathering needs, at the bound statements

Generator step of 25 Dec 2026 for hub tasks #7122 and #7123.  The rows count the good agents, over the
families of models with a fault budget `f`.  This file only combines the proofs of hub tasks #7072 to
#7075 (upper bounds), #7122 and #7123 (lower bounds).

| source | Lean name | status |
|---|---|---|
| [Dieudonne2014Mischief] Thm 3.11 (p. 1:16): `f + 1` good agents, weakly Byzantine, `n` unknown | `obligation_lb_Dieudonne2014Mischief_weak_byzantine_0` | PROVED, with the simultaneous stop |
| [Dieudonne2014Mischief] Thm 4.7 (p. 1:25): `f` good agents, strongly Byzantine, `n` known, `f ≥ 2` | `obligation_lb_Dieudonne2014Mischief_byzantine_0` | PROVED |
| [Dieudonne2014Mischief] p. 1:4 and Thm 3.11: `f + 1` good agents, strongly Byzantine, `n` unknown | `obligation_lb_Dieudonne2014Mischief_byzantine_1` | PROVED, with the simultaneous stop |
| tight for weakly Byzantine agents: `f + 2` (`n` unknown), `1` (`n` known) | `obligation_optimal_team_weak_byzantine` | PROVED, with the simultaneous stop on both sides |
| tight for strongly Byzantine agents: `f + 2` (`n` unknown), `f + 1` (`n` known, lower half for `f ≥ 2`) | `obligation_optimal_team_byzantine` | PROVED, with the simultaneous stop on both sides |
| [Bouchard2022Polynomial] Thm 4.1 (p. 34): the bound row is `StrongTeamRows.bouchard41` | `bouchard2022_at_model_iff` | PROVED (an equivalence; the row itself is proved in `StrongTeam/Row.lean`) |

**The simultaneous stop**: in every run the good agents declare for the first time in one common round and
stop, as [Dieudonne2014Mischief] asks (p. 1:3).  Without it Theorem 3.11 is false at `f = 1`
(`FaultBudget.WeakLower.not_goodQuestionOn_FwU`), since a program may declare in every round.

Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.GatheringGraphs.RowsByzantineTeam

open MobilityMatters.Formalization
open MobilityMatters.Survey.GatheringGraphs

/-- **An impossibility without the simultaneous stop is one with it**, for every property `S`. -/
theorem question_strict {F : FaultFamily} {f₀ : ℕ} {k : ℕ → ℕ} (h : GoodQuestionOnFrom F f₀ k)
    (S : ∀ f, (F.model f).Algo → (F.model f).World → Prop) (f : ℕ) (hf : f₀ ≤ f) :
    ¬ ∃ alg : (F.model f).Algo, (∃ w, (F.model f).admits alg w ∧ F.ExactClass f (k f) w) ∧
      ∀ w, (F.model f).admits alg w → F.ExactClass f (k f) w → (F.model f).Solves alg w ∧ S f alg w := by
  rintro ⟨alg, ⟨w, hw, hc⟩, hs⟩
  exact h f hf ⟨alg, 0, ⟨w, (Covers_finite _ _ _ _).2 hw, hc⟩, trivial, trivial, trivial,
    fun w hw => (hs w ((Covers_finite _ _ _ _).1 hw.1) hw.2).1⟩

/-- **[Dieudonne2014Mischief], Theorem 3.11**, at the bound row. -/
theorem obligation_lb_Dieudonne2014Mischief_weak_byzantine_0 :
    Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_weak_byzantine_0_at_model :=
  FaultBudget.WeakLower.strictQuestionOn_FwUW

/-- **[Dieudonne2014Mischief], Theorem 4.7**, at the bound row. -/
theorem obligation_lb_Dieudonne2014Mischief_byzantine_0 :
    Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_0_at_model :=
  FaultBudget.StrongLower.goodQuestionOnFrom_FsK

/-- **[Dieudonne2014Mischief], Theorem 3.11 against strongly Byzantine agents**, at the bound row. -/
theorem obligation_lb_Dieudonne2014Mischief_byzantine_1 :
    Claims.gathering_graphs.obligation_lb_Dieudonne2014Mischief_byzantine_1_at_model :=
  FaultBudget.WeakLower.strictQuestionOn_FsUW

/-- **The team of weakly Byzantine gathering is tight**: [Dieudonne2014Mischief] Theorems 3.11, 3.10, 3.6. -/
theorem obligation_optimal_team_weak_byzantine :
    Claims.gathering_graphs.obligation_optimal_team_weak_byzantine_at_model :=
  ⟨⟨FaultBudget.WeakLower.strictQuestionOn_FwUW, FaultBudget.StrongUnknown.dieudonne310_strict⟩,
    FaultBudget.WeakKnown.dieudonne36_strict⟩

/-- **The team of strongly Byzantine gathering is tight**: [Dieudonne2014Mischief] Theorems 4.7 and 3.11,
[Bouchard2016Byzantine] Theorems 3.3 and 4.3. -/
theorem obligation_optimal_team_byzantine :
    Claims.gathering_graphs.obligation_optimal_team_byzantine_at_model :=
  ⟨⟨question_strict (FaultBudgetWakeModels.FsKW_goodQuestionOnFrom
      FaultBudget.StrongLower.goodQuestionOnFrom_FsK) _, FaultBudget.StrongKnown.bouchard33_strict⟩,
    FaultBudget.WeakLower.strictQuestionOn_FsUW, FaultBudget.StrongUnknown.bouchard43_strict⟩

/-- The bound row of [Bouchard2022Polynomial] is the statement of hub task #7124. -/
theorem bouchard2022_at_model_iff :
    Claims.gathering_graphs.obligation_Bouchard2022Polynomial_byzantine_2_at_model ↔ StrongTeamRows.bouchard41 :=
  ⟨fun ⟨c, d, a, h, r⟩ => ⟨c, d, a, funext h, r⟩, fun ⟨c, d, a, h, r⟩ => ⟨c, d, a, congrFun h, r⟩⟩

end MobilityMatters.Survey.GatheringGraphs.RowsByzantineTeam
