module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1Inv

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, invariant and monotone progress of the topmost line (up_mono)

Piece of hub task #3501 (`PivotsS1Up.corners_up`, case S1 of `ready_s1`, #3405), [Bhagat2024Fat]
§3.2 case S1 and §3.3 (pp. 87-89).  Common hypotheses (where present): the S1 start of `ready_s1`
(`i ≠ j` on the topmost line `Y = start i 1`) and its two ends `a ≠ b` (least and largest `x` on the
topmost start line).  "No ready time up to `u`": no time `≤ u` has two robots `pivot` on one
horizontal line with every other robot `off`/`mid` and more than 8 below.
**Statement** of `up_mono`: before a ready time, (1) every robot other than the ends is `off`/`mid`
at its start point (from `PivotsS1Inv.inv_s1`), (2) each end shows `off`, `cand`, `vertical move`,
`horizontal move`, `horizontal alignment move` or `pivot` (from `inv_s1`), and (3) the progress
classes of a robot of the topmost start line never go back: `off` < `cand` < `vertical move` <
the rest.  Route for (3): one event at a time; a colour changes only at a *Compute*
(`Bridge.compute_gRule`); `bRule` sends `mid` to `mid` (no `off` output of `offRule` from `mid`),
`cand` to `cand`/`vertical move`, `vertical move` to `horizontal move`, `horizontal move` /
`horizontal alignment move` / `pivot` into `{horizontal move, horizontal alignment move, pivot,
free, expansion}`, and `inv_s1` at the next time excludes `free`/`expansion`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S1 (piece of #3501) | `up_mono` | PROVED (hub task #3609) |
| rule classes of `bRule` from `off`, `cand`, `mid`, `vertical move`, `horizontal move`, `horizontal alignment move`, `pivot` | `um_rule` | PROVED |
| one event keeps the classes | `um_step` | PROVED |

Status (hub task #3609): (1) and (2) are `PivotsS1Inv.inv_s1` at `t`.  (3): a colour change at step
`s` is the *Compute* of a *Look* with the colour of `s` (`EntryLook.entry_look`), so the new colour is
`(bRule q c O).1` for the current colour `c`; `inv_s1` at `s` puts `c` in
`{off, cand, mid, vertical move, horizontal move, horizontal alignment move, pivot}`, and `um_rule`
checks the classes for each of these (`mid` gives `mid`/`moving`/`moving`, `pivot` gives
`horizontal move`/`pivot`/`free`/`expansion`, none of them in `{off, cand, vertical move}`).
Induction over the steps from `s` to `t`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpMono

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3609). -/

/-- The three monotone progress classes from colour `c` to colour `c'`. -/
def UMono (c c' : Col) : Prop :=
  (c ≠ cOff → c' ≠ cOff) ∧
    (c ∉ ({cOff, cCand} : Finset Col) → c' ∉ ({cOff, cCand} : Finset Col)) ∧
    (c ∉ ({cOff, cCand, cVmove} : Finset Col) → c' ∉ ({cOff, cCand, cVmove} : Finset Col))

/-- `UMono` is reflexive: `UMono c c` for every colour `c`. -/
theorem umono_refl (c : Col) : UMono c c := ⟨id, id, id⟩

/-- `UMono` is transitive: `UMono c c'` and `UMono c' c''` give `UMono c c''`. -/
theorem umono_trans {c c' c'' : Col} (h : UMono c c') (h' : UMono c' c'') : UMono c c'' :=
  ⟨fun x => h'.1 (h.1 x), fun x => h'.2.1 (h.2.1 x), fun x => h'.2.2 (h.2.2 x)⟩

/-- The colour produced by `interRule p col O` is the input colour `col` itself, or one of the intermediate colours `cMv1`, `cAlign1`, `cAlign1o`. -/
theorem um_inter (p : P) (col : Col) (O : Finset (P × Col)) :
    (interRule p col O).1 = col ∨ (interRule p col O).1 = cMv1 ∨ (interRule p col O).1 = cAlign1 ∨
      (interRule p col O).1 = cAlign1o := by
  unfold interRule
  split_ifs <;> simp

/-- From `cMid`, `bRule p cMid O` produces `cMid` itself, or one of the intermediate colours `cMv1`, `cAlign1`, `cAlign1o`. -/
theorem um_mid (p : P) (O : Finset (P × Col)) :
    (bRule p cMid O).1 = cMid ∨ (bRule p cMid O).1 = cMv1 ∨ (bRule p cMid O).1 = cAlign1 ∨
      (bRule p cMid O).1 = cAlign1o := by
  have h : bRule p cMid O = offRule p cMid O := by
    unfold bRule
    rw [if_pos (Or.inr rfl)]
  rw [h]
  unfold offRule
  split_ifs
  · exact um_inter p cMid O
  · rw [PivotsS1Inv.iv_sel_mid]
    left; rfl

/-- The colour produced by `pivotRule p O` is `cHmove`, `cPivot`, `cPrefree`, or `cExpansion`. -/
theorem um_pivot (p : P) (O : Finset (P × Col)) :
    (pivotRule p O).1 = cHmove ∨ (pivotRule p O).1 = cPivot ∨ (pivotRule p O).1 = cPrefree ∨
      (pivotRule p O).1 = cExpansion := by
  unfold pivotRule
  split_ifs <;> simp

/-- The colour classes of the rule from the colours a robot of the topmost line can show. -/
theorem um_rule (q : P) (c : Col) (O : Finset (P × Col))
    (hc : c = cOff ∨ c = cCand ∨ c = cMid ∨ c = cVmove ∨ c = cHmove ∨ c = cAmove ∨ c = cPivot) :
    UMono c (bRule q c O).1 := by
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd rfl h, fun h => absurd (by decide) h, fun h => absurd (by decide) h⟩
  · rw [PivotsS1Inv.iv_b_cand]
    rcases PivotsS1Inv.iv_cand q O with h | h <;> rw [h] <;> (try dsimp only) <;> unfold UMono <;> decide
  · rcases um_mid q O with h | h | h | h <;> rw [h] <;> unfold UMono <;> decide
  · rw [PivotsS1Inv.iv_b_vmove]; (try dsimp only); unfold UMono; decide
  · rw [PivotsS1Inv.iv_b_hmove]
    rcases (PivotsS1Inv.iv_hmove q O).1 with h | h | h <;> rw [h] <;> unfold UMono <;> decide
  · rw [PivotsS1Inv.iv_b_amove]; (try dsimp only); unfold UMono; decide
  · rw [PivotsS1Inv.iv_b_pivot]
    rcases um_pivot q O with h | h | h | h <;> rw [h] <;> unfold UMono <;> decide

/-- One event keeps the classes of a robot showing one of the colours of `um_rule`. -/
theorem um_step {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (s : ℕ) (l : Fin k)
    (hc : colAt r s l = cOff ∨ colAt r s l = cCand ∨ colAt r s l = cMid ∨ colAt r s l = cVmove ∨
      colAt r s l = cHmove ∨ colAt r s l = cAmove ∨ colAt r s l = cPivot) :
    UMono (colAt r s l) (colAt r (s + 1) l) := by
  by_cases hne : colAt r (s + 1) l = colAt r s l
  · rw [hne]; exact umono_refl _
  · obtain ⟨s0, -, -, -, hc0, σ, -, hnew⟩ := EntryLook.entry_look inst r d hadm s l hne
    rw [hnew, hc0]
    exact um_rule _ _ _ hc

/-- **Invariant and monotone progress** of the robots of the topmost start line before a ready time. -/
theorem up_mono (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ t, (∀ t' ≤ t, ¬ (∃ x y : Fin k, x ≠ y ∧ colAt r t' x = cPivot ∧ colAt r t' y = cPivot ∧
        r.posAt t' x 1 = r.posAt t' y 1 ∧
        ∀ l, l ≠ x → l ≠ y → (colAt r t' l = cOff ∨ colAt r t' l = cMid) ∧
          r.posAt t' l 1 + 8 < r.posAt t' x 1)) →
      (∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
        r.posAt t l = inst.start l) ∧
      (∀ c, (c = a ∨ c = b) →
        colAt r t c ∈ ({cOff, cCand, cVmove, cHmove, cAmove, cPivot} : Finset Col)) ∧
      (∀ s l, s ≤ t → inst.start l 1 = inst.start i 1 →
        (colAt r s l ≠ cOff → colAt r t l ≠ cOff) ∧
        (colAt r s l ∉ ({cOff, cCand} : Finset Col) →
          colAt r t l ∉ ({cOff, cCand} : Finset Col)) ∧
        (colAt r s l ∉ ({cOff, cCand, cVmove} : Finset Col) →
          colAt r t l ∉ ({cOff, cCand, cVmove} : Finset Col))) := by
  intro t ht
  have hinv := fun u (hu : u ≤ t) => PivotsS1Inv.inv_s1 k inst hk hinj hfat r d hadm i j hij hy
    htop a b hab ha hb hend u (fun t' h => ht t' (by omega))
  have hcls : ∀ u, u ≤ t → ∀ l, inst.start l 1 = inst.start i 1 →
      (colAt r u l = cOff ∨ colAt r u l = cCand ∨ colAt r u l = cMid ∨ colAt r u l = cVmove ∨
        colAt r u l = cHmove ∨ colAt r u l = cAmove ∨ colAt r u l = cPivot) := by
    intro u hu l _
    obtain ⟨h1, h2⟩ := hinv u hu
    by_cases hl : l = a ∨ l = b
    · rcases h2 l hl with ⟨hc | hc, -⟩ | ⟨hc, -⟩ | ⟨hc | hc | hc, -⟩
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))
    · simp only [not_or] at hl
      rcases (h1 l hl.1 hl.2).1 with hc | hc
      · exact Or.inl hc
      · exact Or.inr (Or.inr (Or.inl hc))
  refine ⟨fun l hla hlb => ?_, fun c hc => ?_, fun s l hst hl => ?_⟩
  · obtain ⟨h1, h2, -⟩ := (hinv t le_rfl).1 l hla hlb
    exact ⟨h1, h2⟩
  · rcases (hinv t le_rfl).2 c hc with ⟨hc' | hc', -⟩ | ⟨hc', -⟩ | ⟨hc' | hc' | hc', -⟩ <;>
      rw [hc'] <;> decide
  · have key : ∀ n, s + n ≤ t → UMono (colAt r s l) (colAt r (s + n) l) := by
      intro n
      induction n with
      | zero => intro _; exact umono_refl _
      | succ n ih =>
        intro hn
        exact umono_trans (ih (by omega))
          (um_step inst r d hadm (s + n) l (hcls (s + n) (by omega) l hl))
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hst
    exact key n le_rfl

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1UpMono
