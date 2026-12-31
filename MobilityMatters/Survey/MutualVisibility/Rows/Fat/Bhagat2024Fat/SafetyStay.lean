module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a *Look* of a robot whose rule never moves it is safe

Piece of hub task #3398 (`Safety.safety`), move class `c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨
    c = cFree ∨ c = cPemove ∨ c = cExpanded ∨ c = cEmove ∨ c = cAlign2 ∨ c = cMv4`.  **To prove** `look_stay`: on every admitted
run from a legal start, while the reservation invariant `SafetyInv.Inv` holds, the new reservation of
a robot whose rule never moves it (`amove`, `pivot`, `free`, `pemove`, `expanded`, `emove`, `align2`, `mv4`: bRule returns its own point, so gRule σ returns `flipX σ (flipX σ p) = p`); the new reservation is its position, and `SepAt` at t+1 is `SepAt` at t is separated under `.touchAtRest` from every other robot's reservation (contact at arrival is
a collision in the model, fidelity item (a) of hub task #924).  Source: Engine and rule reading only (no geometry).

| source | Lean name | status |
|---|---|---|
| Engine and rule reading only (no geometry) | `look_stay` | PROVED (hub task #3430) |
| rule reading: the eight colours keep the own point | `stay_bRule`, `stay_gRule` (helpers) | PROVED |

Status (hub task #3430): PROVED, engine and rule reading only.  `stay_bRule`: for the eight
colours every branch of `bRule` (`pivotRule`, `freeRule`, `expandedRule`, `mvRule` at `mv4`, and
the constant branches) returns the own point; so `gRule σ` returns `flipX σ (flipX σ p) = p`
(`Bridge.fb_flip_flip`).  After the *Look* the robot's target is its position (`tgt_looked`), its
position is unchanged, so its new reservation is the point it held at `t`; every other robot's
reservation shrinks (`si_res_step`), so `SepAt` at `t + 1` follows from `Inv` at `t`.  Fidelity
item (a) of #924 (contact at arrival is a collision) is not touched: the robot does not move.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyStay

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- The rule of the nine staying colours returns the robot's own point. -/
theorem stay_bRule (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cAmove ∨ col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded ∨
      col = cEmove ∨ col = cAlign2 ∨ col = cMv4) : (bRule p col O).2 = p := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [bRule, cOff, cHmove, cAmove,
      cPivot, cPrefree, cFree, cPemove, cExpanded, cVertex, cEmove, cAlign1, cAlign2, cMv4,
      ite_false, ite_true] <;>
    first
      | rfl
      | (unfold pivotRule; split_ifs <;> rfl)
      | (unfold prefreeRule; split_ifs <;> rfl)
      | (unfold freeRule; split_ifs <;> rfl)
      | (unfold expandedRule; split_ifs <;> rfl)

/-- The rule in global coordinates of the nine staying colours returns the own point. -/
theorem stay_gRule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hc : col = cAmove ∨ col = cPivot ∨ col = cPrefree ∨ col = cFree ∨ col = cPemove ∨ col = cExpanded ∨
      col = cEmove ∨ col = cAlign2 ∨ col = cMv4) : (gRule σ p col O).2 = p := by
  show flipX σ (bRule (flipX σ p) col (O.image (fun x => (flipX σ x.1, x.2)))).2 = p
  rw [stay_bRule _ _ _ hc]
  exact Bridge.fb_flip_flip hσ p

/-- **A *Look* of a robot whose rule never moves it is safe.** -/
theorem look_stay : LookSafe (fun c => c = cAmove ∨ c = cPivot ∨ c = cPrefree ∨
    c = cFree ∨ c = cPemove ∨ c = cExpanded ∨ c = cEmove ∨ c = cAlign2 ∨ c = cMv4) := by
  intro k inst hk hinj hfat r d hadm t i hinv hev hidle hC j hji
  have hst : r.posAt (t + 1) i = r.posAt t i ∧ tgt r (t + 1) i = r.posAt (t + 1) i := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨hc, hp⟩ | ⟨-, -, hc, hp⟩ | ⟨he, -⟩ | ⟨y, q, he, -⟩ | ⟨y, he, -⟩
    · obtain ⟨h1, h2⟩ := si_tgt_congr r t i hc hp
      refine ⟨h1, ?_⟩
      rw [h2, h1]
      unfold tgt
      rw [hidle]
    · have h1 : r.posAt (t + 1) i = r.posAt t i := by
        show ((r.state (t + 1)).conf i).1.1 = ((r.state t).conf i).1.1
        rw [hc]
      have hcol : colAt r (t + 1) i = colAt r t i := by
        show ((r.state (t + 1)).conf i).1.2 = ((r.state t).conf i).1.2
        rw [hc]
      obtain ⟨hp1, hc1, σ, hσ, htg⟩ := tgt_looked inst r d hadm (t + 1) i _ _ hp
      refine ⟨h1, ?_⟩
      rw [htg, stay_gRule hσ _ _ _ (by rw [hc1, hcol]; exact hC)]
      exact hp1
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
    · rw [hev] at he; cases he
  have hnl : ¬ (r.ev t = .look j ∧ (r.state t).phase j = .idle) := by
    rintro ⟨h1, -⟩
    rw [hev] at h1
    cases h1
    exact hji rfl
  obtain ⟨hsj, hbj⟩ := si_res_step r t j hnl
  have hsep := hinv t le_rfl i j (Ne.symm hji)
  intro p hp q hq
  have hp' : p = r.posAt t i := by
    unfold res at hp
    rw [hst.2, segment_same, Set.mem_singleton_iff] at hp
    rw [hp, hst.1]
  subst hp'
  obtain ⟨h1, h2⟩ := hsep _ (left_mem_segment ℝ _ _) q (hsj hq)
  refine ⟨h1, ?_⟩
  rcases h2 with ⟨-, hq1⟩ | h2
  · subst hq1
    exact Or.inl ⟨hst.1.symm, (hbj hq).symm⟩
  · exact Or.inr h2

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyStay
