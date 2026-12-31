module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Rule
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Look

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a robot showing a colour of candFam ∪ pivFam keeps one (b4_stay)

Piece of hub task #3444 (`branch4_once`, case S2 of Lemma 3.1, [Bhagat2024Fat] §3.2-3.5, pp. 87-92).

Rule-level closure lifted to the run: `bRule` maps `cand ↦ vmove/cand`, `vmove ↦ hmove`,
`hmove ↦ amove/hmove/pivot`, `amove ↦ pivot`, `pivot ↦ hmove/pivot/free/expansion`, `free ↦ pivot/free`,
`expansion ↦ pemove/expansion`, `pemove ↦ expanded`, `expanded ↦ pivot/expanded`, all in
`candFam ∪ pivFam`; through `flipX σ` (`gRule`) the colour is the same. A colour change is the
*Compute* of an earlier *Look* with the same colour (`EntryLook.entry_look`, #3440).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1 (piece) | `b4_stay` | PROVED (hub task #3520) |
| rule-level closure of `bRule` on `candFam ∪ pivFam` | `bs_rule` | PROVED |

Status (hub task #3520): `b4_stay` PROVED from `bs_rule` (case analysis of `bRule` on the nine
colours of `candFam ∪ pivFam`) and `EntryLook.entry_look`. Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.B4Stay

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRule

/-- **Rule-level closure**: `bRule` keeps a colour of `candFam ∪ pivFam` in `candFam ∪ pivFam`. -/
theorem bs_rule (p : P) (col : Col) (O : Finset (P × Col)) (h : col ∈ candFam ∪ pivFam) :
    (bRule p col O).1 ∈ candFam ∪ pivFam := by
  have hc : col = cCand ∨ col = cVmove ∨ col = cHmove ∨ col = cAmove ∨ col = cPivot ∨
      col = cPrefree ∨ col = cFree ∨ col = cExpansion ∨ col = cPemove ∨ col = cExpanded := by
    revert h; revert col; decide
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [bRule, ite_true, ite_false]
  all_goals
    first
    | (unfold candRule; split_ifs <;> (dsimp only; decide))
    | (unfold hmoveRule; split_ifs <;> (dsimp only; decide))
    | (unfold pivotRule; split_ifs <;> (dsimp only; decide))
    | (unfold prefreeRule; split_ifs <;> (dsimp only; decide))
    | (unfold freeRule; split_ifs <;> (dsimp only; decide))
    | (unfold expRule; split_ifs <;> (dsimp only; decide))
    | (unfold expandedRule; split_ifs <;> (dsimp only; decide))

theorem b4_stay {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (j : Fin k)
    (h : colAt r t j ∈ candFam ∪ pivFam) : colAt r (t + 1) j ∈ candFam ∪ pivFam := by
  by_cases hne : colAt r (t + 1) j = colAt r t j
  · rw [hne]; exact h
  · obtain ⟨s, -, -, -, hs, σ, -, hc⟩ := EntryLook.entry_look inst r d hadm t j hne
    rw [hc]
    exact bs_rule _ _ _ (hs ▸ h)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.B4Stay

