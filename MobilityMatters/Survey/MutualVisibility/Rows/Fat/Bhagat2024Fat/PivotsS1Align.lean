module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1AlignMono
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1AlignQuiet

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, the two pivots align (align_s1)

Piece of hub task #3405 (`ready_s1`, case S1 of #3400), [Bhagat2024Fat] §3.3, Lemmas 3.2-3.4
(pp. 88-89).  Common hypotheses: the S1 start of `ready_s1` (`i ≠ j` on the topmost line `Y = start i 1`) and
its two ends `a ≠ b` (least and largest `x` on the topmost start line).
**Statement** of `align_s1`: if at time `s₀` both ends show `horizontal move`, `horizontal alignment move`
or `pivot`, every other robot is `off`/`mid` at its start point, and no time before `s₀` is ready,
then within any `2 k + 10` epochs from a time `s ≥ s₀` some time `t ≥ s₀` is ready (two robots `pivot`
on one horizontal line, every other robot `off`/`mid`, more than 8 below).  (Route: the remaining
`off` robots of the topmost line mark themselves within `k` epochs; then the higher end turns
`pivot` (hmoveRule), the lower one sees it and aligns (`cAmove` to its line, or `pivot` → `horizontal
move` → `cAmove` by the demotion of pivotRule), then `pivot`.  The sibling piece
`PivotsS1Inv.inv_s1` (#3405 split) gives the invariant.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.2-3.4, case S1 (piece) | `align_s1` | PROVED (hub task #3502, with the pieces #3616-#3618) |

Status (hub task #3502): `align_s1` PROVED here by a potential argument, as `PivotsS1Up.corners_up`.
Suppose no time in `[s₀, T]` is ready (so none `≤ T`).  The first epoch `[s, s₁)` flushes every
snapshot taken before `s₀`.  The potential `PivotsS1AlignMono.alPot` (the `off` inner robots of the
topmost line, plus a rank `≤ 3` per end: lower end `horizontal move` 2, alignment 1, `pivot` 3;
higher or level end `pivot` 0, else 1) is at most `k + 6` (`al_pot_le`), never increases after `s₁`
and drops at each colour change of the line (`al_mono`, #3616); an epoch with no colour change of
the line is impossible (`al_quiet`, #3617; geometry `al_sight`, #3618).  So it drops in each of the
remaining `2 k + 9 > k + 6` epochs, a contradiction.  No `sorry` in the import chain.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Align

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3502). -/

/-- A ready time (the formula of the statement). -/
def AlRdy {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
    r.posAt t x 1 = r.posAt t y 1 ∧
    ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t x 1

theorem al_ep_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (C : Set (Fin k)) (T : ℕ) : ∀ m u, r.EpochsOn C m u T → u ≤ T := by
  intro m
  induction m with
  | zero => intro u h; exact h
  | succ m ih => intro u ⟨v, hv, hr⟩; exact hv.1.trans (ih v hr)

theorem al_endRk_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (t : ℕ) (c e : Fin k) : PivotsS1AlignMono.endRk r t c e ≤ 3 := by
  unfold PivotsS1AlignMono.endRk; split_ifs <;> omega

theorem al_pot_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst)
    (Y : ℝ) (a b : Fin k) (t : ℕ) : PivotsS1AlignMono.alPot r Y a b t ≤ k + 6 := by
  have h1 : PivotsS1AlignMono.offCnt r Y a b t ≤ k := by
    unfold PivotsS1AlignMono.offCnt
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h2 := al_endRk_le r t a b
  have h3 := al_endRk_le r t b a
  unfold PivotsS1AlignMono.alPot
  omega

/-- **The two pivots align within `2 k + 10` epochs.** -/
theorem align_s1 (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ s₀, (colAt r s₀ a ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        colAt r s₀ b ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
        ∀ l, l ≠ a → l ≠ b → (colAt r s₀ l = cOff ∨ colAt r s₀ l = cMid) ∧
          r.posAt s₀ l = inst.start l) →
      (∀ t' < s₀, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
          r.posAt t' x 1 = r.posAt t' y 1 ∧
          ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
            r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      ∀ s T, s₀ ≤ s → r.EpochsOn d.crashedᶜ (2 * k + 10) s T →
        ∃ t, s₀ ≤ t ∧ t ≤ T ∧ (∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
            r.posAt t x 1 = r.posAt t y 1 ∧
            ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
              r.posAt t l 1 + 8 < r.posAt t x 1) := by
  intro s₀ h0 hpre s T hs hE
  by_contra hno
  have hNR : ∀ t' ≤ T, ¬ AlRdy r t' := by
    intro t' ht' hr
    by_cases h : t' < s₀
    · exact hpre t' h hr
    · exact hno ⟨t', not_lt.mp h, ht', hr⟩
  have hk10 : 2 * k + 10 = (2 * k + 9) + 1 := by ring
  rw [hk10] at hE
  obtain ⟨s₁, hE1, hrest⟩ := hE
  have M := PivotsS1AlignMono.al_mono k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb
    hend s₀ h0 s s₁ T hs hE1 hNR
  have hind : ∀ m s', s₁ ≤ s' → r.EpochsOn d.crashedᶜ m s' T →
      PivotsS1AlignMono.alPot r (inst.start i 1) a b T + m ≤
        PivotsS1AlignMono.alPot r (inst.start i 1) a b s' := by
    intro m
    induction m with
    | zero =>
      intro s' h1 h
      have := (M s' T h1 h le_rfl).1
      omega
    | succ m ih =>
      intro s' h1 ⟨u, hu, hr⟩
      have huT := al_ep_le r _ T m u hr
      have hsu := hu.1
      have h2 := ih u (h1.trans hsu) hr
      have hlt : PivotsS1AlignMono.alPot r (inst.start i 1) a b u <
          PivotsS1AlignMono.alPot r (inst.start i 1) a b s' := by
        rcases lt_or_eq_of_le (M s' u h1 hsu huT).1 with h | h
        · exact h
        · exfalso
          refine PivotsS1AlignQuiet.al_quiet k inst hk hinj hfat r d hadm i j hij hy htop a b hab
            ha hb hend s₀ h0 s s₁ s' u hs hE1 h1 hu (fun t' ht' => hNR t' (ht'.trans huT)) ?_
          intro τ h3 h4 l hl
          by_contra hne
          have m1 := (M s' τ h1 h3 (h4.trans huT)).2 ⟨l, hl, hne⟩
          have m2 := (M τ u (h1.trans h3) h4 huT).1
          omega
      omega
  have h1 := hind _ s₁ le_rfl hrest
  have h2 := al_pot_le r (inst.start i 1) a b s₁
  omega

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Align
