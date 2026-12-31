module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): the rule of an `off` robot and of a `cand` corner on the topmost line (up_rule)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**To prove** `up_rule_off`, `up_rule_cand`, `up_rule_vmove`: in global coordinates (`gRule σ`,
`σ = ±1`), (1) an `off` robot that sees no two pivots on one line, only `moverS1` colours above it,
only `off`/`cand`/`mid` on or below its line, and either nothing above it or a `cand`/`mid` robot on
its line, leaves `off` (branch 1 or 2 of `selectRule`); (2) a `cand` robot all of whose seen
line-mates are `cand`/`mid` turns `vertical move` (`candRule`); (3) `vertical move` turns
`horizontal move`.  Route: unfold `gRule`, `bRule`, `offRule`, `selectRule`, `candRule`; `flipX σ`
keeps heights, colours and distinctness of points.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_rule_off` | PROVED (hub task #3614) |
| [Bhagat2024Fat] §3.3, `cand` corner turns `vertical move` | `up_rule_cand` | PROVED (hub task #3614) |
| [Bhagat2024Fat] §3.3, `vertical move` turns `horizontal move` | `up_rule_vmove` | PROVED (hub task #3614) |
| helper: `TwoPiv` is invariant under `flipX σ`, `σ = ±1` | `twoPiv_flipX` | PROVED |

Rule-level lemmas only (no runs).  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpRule

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- `flipX σ` is injective for `σ = ±1`. -/
theorem flipX_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {a b : P} (h : flipX σ a = flipX σ b) :
    a = b := by
  have h' := congrArg (flipX σ) h
  rwa [Bridge.fb_flip_flip hσ, Bridge.fb_flip_flip hσ] at h'

/-- `TwoPiv` is invariant under the reflection `flipX σ`, `σ = ±1`. -/
theorem twoPiv_flipX {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (O : Finset (P × Col)) :
    TwoPiv (O.image (fun x => (flipX σ x.1, x.2))) ↔ TwoPiv O := by
  have ginj : Function.Injective (fun x : P × Col => (flipX σ x.1, x.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (flipX_inj hσ h.1) h.2
  have hp : pivs (O.image (fun x => (flipX σ x.1, x.2))) =
      (pivs O).image (fun x => (flipX σ x.1, x.2)) := by
    ext x
    simp only [pivs, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hc⟩
      exact ⟨y, ⟨hy, hc⟩, rfl⟩
    · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hc⟩
  have hne : ∀ h : ((pivs O).image (fun x : P × Col => (flipX σ x.1, x.2))).Nonempty,
      (pivs O).Nonempty := by
    intro h
    obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy, -⟩ := Finset.mem_image.1 hx
    exact ⟨y, hy⟩
  have h1 : pyMin (O.image (fun x => (flipX σ x.1, x.2))) = pyMin O := by
    unfold pyMin
    rw [hp]
    by_cases hn : (pivs O).Nonempty
    · rw [dite_eq_left (hn.image _), dite_eq_left hn, Finset.inf'_image]
      rfl
    · rw [dite_eq_right (fun h => hn (hne h)), dite_eq_right hn]
  have h2 : pY (O.image (fun x => (flipX σ x.1, x.2))) = pY O := by
    unfold pY
    rw [hp]
    by_cases hn : (pivs O).Nonempty
    · rw [dite_eq_left (hn.image _), dite_eq_left hn, Finset.sup'_image]
      rfl
    · rw [dite_eq_right (fun h => hn (hne h)), dite_eq_right hn]
  unfold TwoPiv
  rw [hp, Finset.card_image_of_injective _ ginj, h1, h2]

theorem markCol_ne_off (q : P) (O : Finset (P × Col)) : markCol q O ≠ cOff := by
  unfold markCol
  split_ifs
  · decide
  · decide

/-- **An `off` robot of the topmost line leaves `off`** when branch 1 or 2 of `selectRule` applies. -/
theorem up_rule_off (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hT : ¬ TwoPiv O)
    (habove : ∀ x ∈ O, p 1 < x.1 1 → x.2 ∈ moverS1)
    (hlow : ∀ x ∈ O, x.1 1 ≤ p 1 → x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
    (hline : (∀ x ∈ O, x.1 1 ≤ p 1) ∨
      ∃ x ∈ O, x.1 ≠ p ∧ x.1 1 = p 1 ∧ (x.2 = cCand ∨ x.2 = cMid)) :
    (gRule σ p cOff O).1 ≠ cOff := by
  have hT' : ¬ TwoPiv (O.image (fun x => (flipX σ x.1, x.2))) :=
    fun h => hT ((twoPiv_flipX hσ O).1 h)
  show (bRule (flipX σ p) cOff (O.image (fun x => (flipX σ x.1, x.2)))).1 ≠ cOff
  generalize hO' : O.image (fun x => (flipX σ x.1, x.2)) = O' at hT'
  have hmem : ∀ x, x ∈ O' ↔ ∃ y ∈ O, (flipX σ y.1, y.2) = x := by
    intro x
    rw [← hO', Finset.mem_image]
  have hb : bRule (flipX σ p) cOff O' = offRule (flipX σ p) cOff O' := by
    unfold bRule
    rw [ite_eq_left (Or.inl rfl)]
  have ho : offRule (flipX σ p) cOff O' = selectRule (flipX σ p) cOff O' := by
    unfold offRule
    rw [ite_eq_right (fun h => hT' h.1)]
  rw [hb, ho]
  unfold selectRule
  rw [ite_eq_right (fun h => h rfl)]
  by_cases hA : ∀ x ∈ O, x.1 1 ≤ p 1
  · have hc1 : aboveS (flipX σ p) O' = ∅ ∧
        ∀ x ∈ O', x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid := by
      refine ⟨Finset.eq_empty_iff_forall_notMem.2 ?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, hlt⟩ := Finset.mem_filter.1 hx
        obtain ⟨hxO, -⟩ := Finset.mem_filter.1 hx1
        obtain ⟨y, hy, rfl⟩ := (hmem x).1 hxO
        exact (not_le.2 hlt) (hA y hy)
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := (hmem x).1 hx
        exact hlow y hy (hA y hy)
    rw [ite_eq_left hc1]
    split_ifs
    · exact (by decide : cVmove ≠ cOff)
    · exact markCol_ne_off _ _
  · push Not at hA
    obtain ⟨y, hy, hlt⟩ := hA
    have hyp : y.1 ≠ p := by
      intro h
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hAne : (aboveS (flipX σ p) O').Nonempty :=
      ⟨(flipX σ y.1, y.2), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨(hmem _).2 ⟨y, hy, rfl⟩, fun h => hyp (flipX_inj hσ h)⟩, hlt⟩⟩
    have hn1 : ¬ (aboveS (flipX σ p) O' = ∅ ∧
        ∀ x ∈ O', x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid) :=
      fun h => hAne.ne_empty h.1
    obtain ⟨z, hz, hzne, hzh, hzc⟩ := hline.resolve_left (fun h => not_le.2 hlt (h y hy))
    have hc2 : (aboveS (flipX σ p) O').Nonempty ∧ (∀ x ∈ aboveS (flipX σ p) O', x.2 ∈ moverS1) ∧
        (∃ x ∈ lineS (flipX σ p) O', x.2 = cCand ∨ x.2 = cMid) := by
      refine ⟨hAne, ?_, ⟨(flipX σ z.1, z.2), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨(hmem _).2 ⟨z, hz, rfl⟩, fun h => hzne (flipX_inj hσ h)⟩, hzh⟩, hzc⟩⟩
      intro x hx
      obtain ⟨hx1, hlt'⟩ := Finset.mem_filter.1 hx
      obtain ⟨hxO, -⟩ := Finset.mem_filter.1 hx1
      obtain ⟨w, hw, rfl⟩ := (hmem x).1 hxO
      exact habove w hw hlt'
    rw [ite_eq_right hn1, ite_eq_left hc2]
    exact markCol_ne_off _ _

/-- **A `cand` corner whose seen line-mates are marked turns `vertical move`.** -/
theorem up_rule_cand (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hline : ∀ x ∈ O, x.1 ≠ p → x.1 1 = p 1 → x.2 = cCand ∨ x.2 = cMid) :
    (gRule σ p cCand O).1 = cVmove := by
  clear hσ
  show (bRule (flipX σ p) cCand (O.image (fun x => (flipX σ x.1, x.2)))).1 = cVmove
  unfold bRule
  rw [ite_eq_right (by decide : ¬ (cCand = cOff ∨ cCand = cMid)), ite_eq_left rfl]
  unfold candRule
  rw [ite_eq_left]
  intro x hx
  obtain ⟨hx1, hh⟩ := Finset.mem_filter.1 hx
  obtain ⟨hxO, hne⟩ := Finset.mem_filter.1 hx1
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hxO
  exact hline y hy (fun h => hne (by rw [h])) hh

/-- **`vertical move` turns `horizontal move`.** -/
theorem up_rule_vmove (σ : ℝ) (p : P) (O : Finset (P × Col)) :
    (gRule σ p cVmove O).1 = cHmove := by
  show (bRule (flipX σ p) cVmove (O.image (fun x => (flipX σ x.1, x.2)))).1 = cHmove
  unfold bRule
  rw [ite_eq_right (by decide : ¬ (cVmove = cOff ∨ cVmove = cMid)),
    ite_eq_right (by decide : ¬ cVmove = cCand), ite_eq_left rfl]

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpRule
