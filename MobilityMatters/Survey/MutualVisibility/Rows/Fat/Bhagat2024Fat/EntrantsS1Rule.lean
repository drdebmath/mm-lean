module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2Rule

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): entering candFam ∪ pivFam is a corner mark (MarkEntry) or branch 4 of selectRule from off (entry_rule_s1)

Piece of hub task #3408 (`entrants_s1`, case S1 of #3403 `pivots_unique`, plan of #924), [Bhagat2024Fat] §3.2-3.5, Lemma 3.1 (pp. 87-88). 

Rule level, no run. If col ∉ candFam ∪ pivFam and (gRule σ p col O).1 ∈ candFam ∪ pivFam (σ = ±1), then col = cOff and the view satisfies MarkEntry (branch 1 or 2 of selectRule with markCol = cCand, i.e. IsCorner; an empty line is a corner) or EntryRule.Branch4 (from #3439's file). Unfold gRule/bRule/offRule: interRule, mvRule, vertexRule, align rules never produce a colour of the family; cMid gives (cMid, p) in selectRule. flipX σ is a bijection preserving y, so aboveS/lineS of the flipped view are images, IsCorner is reflection invariant (it is ¬(left ∧ right)), and Branch4's |x - aboveX| is invariant because aboveS is a singleton there.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1, case S1 (piece) | `entry_rule_s1` | PROVED (hub task #3448) |

Status (hub task #3448): `entry_rule_s1` PROVED, a rule-level fact of `bhagatProg` (no run).
Helpers `s1_*`: `IsCorner` is invariant under the reflection `flipX σ` (`σ = ±1`), and a
`markCol` in the family is `cCand`, i.e. a corner. Reuses the `er_*` helpers of hub task #3439.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRuleS1

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The view of an `off` robot under which `selectRule` marks it `cand` or sends it up from its
line: branch 1 (nothing seen above, every seen robot `off`/`cand`/`mid`, a corner of its line,
which includes an empty line) or branch 2 (robots seen above, all in `moverS1`, a seen line-mate
`cand`/`mid`, a corner of its line). -/
def MarkEntry (p : P) (O : Finset (P × Col)) : Prop :=
  (aboveS p O = ∅ ∧ (∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) ∧ IsCorner p O) ∨
  ((aboveS p O).Nonempty ∧ (∀ x ∈ aboveS p O, x.2 ∈ moverS1) ∧
    (∃ x ∈ lineS p O, x.2 = cCand ∨ x.2 = cMid) ∧ IsCorner p O)

/-- `IsCorner` of the reflected view gives `IsCorner` of the global view. -/
theorem s1_corner {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (h : IsCorner (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2)))) :
    IsCorner p O := by
  rintro ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyr⟩⟩
  apply h
  have hx' : (flipX σ x.1, x.2) ∈
      lineS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))) := by
    rw [EntryRule.er_line hσ]
    exact Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hx
  have hy' : (flipX σ y.1, y.2) ∈
      lineS (flipX σ p) (O.image (fun x : P × Col => (flipX σ x.1, x.2))) := by
    rw [EntryRule.er_line hσ]
    exact Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hy
  rcases hσ with rfl | rfl
  · exact ⟨⟨_, hx', by simp only [EntryRule.er_fl0]; linarith⟩,
      ⟨_, hy', by simp only [EntryRule.er_fl0]; linarith⟩⟩
  · exact ⟨⟨_, hy', by simp only [EntryRule.er_fl0]; linarith⟩,
      ⟨_, hx', by simp only [EntryRule.er_fl0]; linarith⟩⟩

/-- A mark of the family is `cand`, given at a corner. -/
theorem s1_mark {p : P} {O : Finset (P × Col)} (h : markCol p O ∈ candFam ∪ pivFam) :
    IsCorner p O := by
  by_contra hc
  simp only [markCol, hc, ite_false] at h
  exact absurd h (by decide)

theorem entry_rule_s1 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (col : Col) (O : Finset (P × Col))
    (hcol : col ∉ candFam ∪ pivFam) (hin : (gRule σ p col O).1 ∈ candFam ∪ pivFam) :
    col = cOff ∧ (MarkEntry p O ∨ EntryRule.Branch4 p O) := by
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
        | exact absurd hin EntryRule.er_nMv1
        | exact absurd hin EntryRule.er_nAlign1
        | exact absurd hin (show cAlign1o ∉ candFam ∪ pivFam by decide)
    · unfold selectRule at hin
      split at hin
      · exact absurd hin hcol
      · rename_i h0
        refine ⟨not_not.1 h0, ?_⟩
        split at hin
        · rename_i b1
          left; left
          have ha := b1.1
          rw [EntryRule.er_above hσ] at ha
          refine ⟨Finset.image_eq_empty.1 ha, fun x hx => b1.2 (flipX σ x.1, x.2)
            (Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hx), ?_⟩
          split at hin
          · rename_i hl
            rw [EntryRule.er_line hσ] at hl
            have hl' := Finset.image_eq_empty.1 hl
            rintro ⟨⟨x, hx, -⟩, -⟩
            rw [hl'] at hx
            exact absurd hx (Finset.notMem_empty x)
          · exact s1_corner hσ p O (s1_mark hin)
        · split at hin
          · rename_i b2
            left; right
            obtain ⟨⟨z, hz⟩, hmv, ⟨x, hx, hxc⟩⟩ := b2
            rw [EntryRule.er_above hσ] at hz
            obtain ⟨z', hz', -⟩ := Finset.mem_image.1 hz
            rw [EntryRule.er_line hσ] at hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
            refine ⟨⟨z', hz'⟩, fun w hw => hmv (flipX σ w.1, w.2) ?_, ⟨y, hy, hxc⟩,
              s1_corner hσ p O (s1_mark hin)⟩
            rw [EntryRule.er_above hσ]
            exact Finset.mem_image_of_mem (fun x : P × Col => (flipX σ x.1, x.2)) hw
          · split at hin
            · rename_i b4
              right
              exact EntryRule.er_branch4 hσ p O b4
            · exact absurd hin hcol
  · exfalso
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hin
    unfold vertexRule mvRule at hin
    repeat' (obtain ⟨_, hin⟩ | ⟨_, hin⟩ := EntryRule.er_ite hin)
    all_goals
      first
      | exact absurd hin hcol
      | exact absurd hin EntryRule.er_nEmove
      | exact absurd hin EntryRule.er_nVertex
      | exact absurd hin EntryRule.er_nAlign1
      | exact absurd hin EntryRule.er_nAlign2
      | exact absurd hin EntryRule.er_nOff
      | exact absurd hin EntryRule.er_nMv2
      | exact absurd hin EntryRule.er_nMv3
      | exact absurd hin EntryRule.er_nMv4
      | (subst_vars; exact hcol (by decide))

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryRuleS1
