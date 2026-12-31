module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs

@[expose] public section

/-!
# bfs-agents / dispersed: frozen agents of gvProg (GuessVisitFrozen.lean, gv_frozen) (subtask of hub task 3073)

Proves `GvFrozen`: unfit agents keep `encGuess L B`, and an agent with a raised flag keeps its record.

Proof: one macro round of `gvRun` is `gvUpd` (`gvRun_succ`, by definition); `gvUpd` returns the
record unchanged when the label does not fit the guessed length read from the record or the flag
is raised (`gvUpd_keep`). The start record reads as `gvInit L B` (`gvView_encGuess`), whose
length is `L`; induction on the round gives the unfit case.

| source | Lean name | status |
|---|---|---|
| frozen agents | `gv_frozen` | PROVED |
| one macro round is `gvUpd` | `gvRun_succ` | PROVED (helper) |
| `gvUpd` keeps unfit and finished records | `gvUpd_keep` | PROVED (helper) |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- One macro round of `gvRun` is the update `gvUpd` of `gvProg`. -/
theorem gvRun_succ (w : GraphAgentInstance) (L B k : ℕ) (i : Fin w.team) :
    gvRun w L B (k + 1) i =
      gvUpd (w.G.degree (w.start i)) (w.labels i) (gvRun w L B k i)
        (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) := rfl

/-- `gvUpd` keeps the record of an agent whose label does not fit or whose flag is raised. -/
theorem gvUpd_keep {d l s : ℕ} {me : Option ℕ} {obs : Multiset (ℕ × ℕ × Option ℕ)}
    (h : ¬ (l < 2 ^ (gvView s).L ∧ (gvView s).ok = false)) : gvUpd d l s me obs = s := by
  unfold gvUpd
  simp only [h, ite_false]

/-- Unfit and finished agents keep their record. -/
theorem gv_frozen : GvFrozen := by
  intro w L B hL k i
  constructor
  · intro hl
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [gvRun_succ, ih]
      apply gvUpd_keep
      rw [gvView_encGuess B hL]
      exact fun h => hl h.1
  · intro hok
    rw [gvRun_succ]
    apply gvUpd_keep
    intro h
    unfold gvOk at hok
    rw [h.2] at hok
    exact Bool.false_ne_true hok

end MobilityMatters.Survey.BfsAgents.DispersedAbs
