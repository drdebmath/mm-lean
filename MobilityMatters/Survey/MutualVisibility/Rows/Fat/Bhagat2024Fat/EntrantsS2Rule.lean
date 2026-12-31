module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): entering candFam ∪ pivFam is branch 1, 2 or 4 of selectRule from off (entry_rule)

Piece of hub task #3407 (`entrants_s2`, case S2 of Lemma 3.1, pp. 87-88).

Rule-level lemma, no run. Prove entry_rule: if col ∉ candFam ∪ pivFam and (gRule σ p col O).1 ∈ candFam ∪ pivFam (σ = ±1) then col = cOff and aboveS p O = ∅, or some seen robot shows cCand/cMid, or Branch4 p O. Case split bRule on col: mid/vertex/emove/align/mv colours never reach the family; off via offRule: interRule outputs off/cMv1/cAlign1; selectRule branch 1 (aboveS = ∅), 2 (cand/mid line-mate), 4 (Branch4). Transport through flipX σ: aboveS/lineS/pivs of the flipped view are images (flipX injective for σ = ±1, cards kept); with card aboveS = 1, aboveX of the flipped view is σ·(that robot's x), so the |x - aboveX| comparison is unchanged.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1 (piece) | see below | PROVED |
| rule-level case analysis of `bRule` (pp. 87-88, §3.2 pivots selection) | `entry_rule` | PROVED (hub task #3439) |

Status (hub task #3439): `entry_rule` PROVED, a rule-level fact of `bhagatProg` (no run).
Helpers `er_*`: `flipX σ` is injective for `σ = ±1`, and `aboveS`, `lineS`, `pivs` of the
reflected view are the images of the global ones. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRule

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The condition of the fourth branch of `selectRule` (selection of the second pivot), read in
global coordinates: exactly one robot seen above, a `pivot`; one seen robot with a pivot colour;
no seen robot adjusting as a pivot; every seen line-mate nearer to the robot above. -/
def Branch4 (p : P) (O : Finset (P × Col)) : Prop :=
  (aboveS p O).card = 1 ∧ (∀ x ∈ aboveS p O, x.2 = cPivot) ∧ (pivs O).card = 1 ∧
    (∀ x ∈ O, x.2 ∉ candFam) ∧
    ∀ x ∈ lineS p O, |x.1 0 - aboveX p O| ≤ |p 0 - aboveX p O|

/-! Helpers (hub task #3439): the reflection `flipX σ` (`σ = ±1`) and the views it maps. -/

theorem er_fl0 (σ : ℝ) (x : P) : flipX σ x 0 = σ * x 0 := by simp [flipX]

theorem er_fl1 (σ : ℝ) (x : P) : flipX σ x 1 = x 1 := by simp [flipX]

theorem er_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : P} (h : flipX σ a = flipX σ b) : a = b := by
  ext i; fin_cases i
  · have h0 := congrArg (fun z : P => z 0) h
    simp only [er_fl0] at h0
    show a 0 = b 0
    rcases hσ with rfl | rfl <;> linarith
  · have h1 := congrArg (fun z : P => z 1) h
    simp only [er_fl1] at h1
    exact h1

theorem er_finj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Function.Injective (fun x : P × Col => (flipX σ x.1, x.2)) := by
  intro a b h
  have h : (flipX σ a.1, a.2) = (flipX σ b.1, b.2) := h
  exact Prod.ext (er_inj hσ (Prod.mk.inj h).1) (Prod.mk.inj h).2

theorem er_above {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    aboveS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))) =
      (aboveS p O).image (fun x : P × Col => (flipX σ x.1, x.2)) := by
  ext x
  simp only [aboveS, oth, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y, hy, rfl⟩, hne⟩, hlt⟩
    refine ⟨y, ⟨⟨hy, fun h => hne (by rw [h])⟩, ?_⟩, rfl⟩
    simpa only [er_fl1] using hlt
  · rintro ⟨y, ⟨⟨hy, hne⟩, hlt⟩, rfl⟩
    refine ⟨⟨⟨y, hy, rfl⟩, fun h => hne (er_inj hσ h)⟩, ?_⟩
    simpa only [er_fl1] using hlt

theorem er_line {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col)) :
    lineS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))) =
      (lineS p O).image (fun x : P × Col => (flipX σ x.1, x.2)) := by
  ext x
  simp only [lineS, oth, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨y, hy, rfl⟩, hne⟩, hlt⟩
    refine ⟨y, ⟨⟨hy, fun h => hne (by rw [h])⟩, ?_⟩, rfl⟩
    simpa only [er_fl1] using hlt
  · rintro ⟨y, ⟨⟨hy, hne⟩, hlt⟩, rfl⟩
    refine ⟨⟨⟨y, hy, rfl⟩, fun h => hne (er_inj hσ h)⟩, ?_⟩
    simpa only [er_fl1] using hlt

theorem er_pivs (σ : ℝ) (O : Finset (P × Col)) :
    pivs (O.image (fun x : P × Col => (flipX σ x.1, x.2))) =
      (pivs O).image (fun x : P × Col => (flipX σ x.1, x.2)) := by
  ext x
  simp only [pivs, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hc⟩
    exact ⟨y, ⟨hy, hc⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hc⟩

theorem er_aboveX {p : P} {O : Finset (P × Col)} {a : P × Col} (h : aboveS p O = {a}) :
    aboveX p O = a.1 0 := by
  have ha : a ∈ aboveS p O := by rw [h]; exact Finset.mem_singleton_self a
  unfold aboveX
  rw [dite_eq_left_of_eq_true (eq_true ⟨a, ha⟩)]
  apply le_antisymm
  · apply Finset.sup'_le
    intro b hb
    rw [h, Finset.mem_singleton] at hb
    rw [hb]
  · exact Finset.le_sup' (fun x : P × Col => x.1 0) ha

theorem er_branch4 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (b4 : (aboveS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2)))).card = 1 ∧
      (∀ x ∈ aboveS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))),
        x.2 = cPivot) ∧
      (pivs (O.image (fun x : P × Col => (flipX σ x.1, x.2)))).card = 1 ∧
      (∀ x ∈ O.image (fun x : P × Col => (flipX σ x.1, x.2)), x.2 ∉ candFam) ∧
      (∀ x ∈ lineS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))),
        |x.1 0 - aboveX (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2)))| ≤
          |(flipX σ p) 0 - aboveX (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2)))|)) :
    Branch4 p O := by
  obtain ⟨hc, hpv, hpc, hcf, hln⟩ := b4
  rw [er_above hσ, Finset.card_image_of_injective _ (er_finj hσ)] at hc
  rw [er_pivs, Finset.card_image_of_injective _ (er_finj hσ)] at hpc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
  have hX : aboveX p O = a.1 0 := er_aboveX ha
  have hX' : aboveX (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))) =
      σ * a.1 0 := by
    rw [er_aboveX (a := (flipX σ a.1, a.2)), er_fl0]
    rw [er_above hσ, ha, Finset.image_singleton]
  have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨hc, ?_, hpc, ?_, ?_⟩
  · intro x hx
    exact hpv (flipX σ x.1, x.2) (by rw [er_above hσ]; exact Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hx)
  · intro x hx
    exact hcf (flipX σ x.1, x.2) (Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hx)
  · intro x hx
    have h := hln _ (by rw [er_line hσ]; exact Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hx)
    rw [hX', er_fl0] at h
    have h' : |σ * x.1 0 - σ * a.1 0| ≤ |σ * p 0 - σ * a.1 0| := by
      simpa only [er_fl0] using h
    rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, hs, one_mul, one_mul] at h'
    rw [hX]
    exact h'

theorem er_ite {c : Prop} {dc : Decidable c} {a b : Col × P} {S : Finset Col}
    (h : (if c then a else b).1 ∈ S) : (c ∧ a.1 ∈ S) ∨ (¬ c ∧ b.1 ∈ S) := by
  by_cases hc : c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h; exact Or.inl ⟨hc, h⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h; exact Or.inr ⟨hc, h⟩

theorem er_nEmove : cEmove ∉ candFam ∪ pivFam := by decide
theorem er_nVertex : cVertex ∉ candFam ∪ pivFam := by decide
theorem er_nAlign1 : cAlign1 ∉ candFam ∪ pivFam := by decide
theorem er_nAlign2 : cAlign2 ∉ candFam ∪ pivFam := by decide
theorem er_nOff : cOff ∉ candFam ∪ pivFam := by decide
theorem er_nMv1 : cMv1 ∉ candFam ∪ pivFam := by decide
theorem er_nMv2 : cMv2 ∉ candFam ∪ pivFam := by decide
theorem er_nMv3 : cMv3 ∉ candFam ∪ pivFam := by decide
theorem er_nMv4 : cMv4 ∉ candFam ∪ pivFam := by decide

/-- **Entering the leader colours** (rule level): a colour outside `candFam ∪ pivFam` that
`gRule σ` sends into it is `off`, and the view satisfies branch 1 (nothing seen above),
branch 2 (a seen `cand`/`mid` robot) or branch 4 (`Branch4`) of `selectRule`. -/
theorem entry_rule (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col ∉ candFam ∪ pivFam) (hin : (gRule σ p col O).1 ∈ candFam ∪ pivFam) :
    col = cOff ∧ (aboveS p O = ∅ ∨ (∃ x ∈ O, x.2 = cCand ∨ x.2 = cMid) ∨ Branch4 p O) := by
  simp only [gRule] at hin
  unfold bRule at hin
  by_cases hc : col = cOff ∨ col = cMid
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at hin
    unfold offRule at hin
    split at hin
    · unfold interRule at hin
      split_ifs at hin <;>
        first
        | exact absurd hin hcol
        | exact absurd hin er_nMv1
        | exact absurd hin er_nAlign1
        | exact absurd hin (show cAlign1o ∉ candFam ∪ pivFam by decide)
    · unfold selectRule at hin
      split at hin
      · exact absurd hin hcol
      · rename_i h0
        refine ⟨not_not.1 h0, ?_⟩
        split at hin
        · rename_i b1
          left
          have h := b1.1
          rw [er_above hσ] at h
          exact Finset.image_eq_empty.1 h
        · split at hin
          · rename_i b2
            right; left
            obtain ⟨x, hx, hxc⟩ := b2.2.2
            rw [er_line hσ] at hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
            exact ⟨y, (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).1, hxc⟩
          · split at hin
            · rename_i b4
              right; right
              exact er_branch4 hσ p O b4
            · exact absurd hin hcol
  · exfalso
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hin
    unfold vertexRule mvRule at hin
    repeat' (obtain ⟨_, hin⟩ | ⟨_, hin⟩ := er_ite hin)
    all_goals
      first
      | exact absurd hin hcol
      | exact absurd hin er_nEmove
      | exact absurd hin er_nVertex
      | exact absurd hin er_nAlign1
      | exact absurd hin er_nAlign2
      | exact absurd hin er_nOff
      | exact absurd hin er_nMv2
      | exact absurd hin er_nMv3
      | exact absurd hin er_nMv4
      | (subst_vars; exact hcol (by decide))

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRule
