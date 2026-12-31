module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleAlgorithm
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleLockedCore
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFinishSectors
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleTargetNoAxisUnique
public import MobilityMatters.Survey.UniformCircleFormation.Shared.Helpers02Finish

@[expose] public section

/-!
# Uniform circle formation in ASYNC: finish set and locked walkers of the standard rules (n > 5)

Source: [Flocchini2017Uniform] (arXiv version), §4.1 pp. 25-31: Obs. 4.1.19 (locked case, via
Props. 4.1.16-4.1.18), Props. 4.1.20-4.1.22 for `finishSet`, and the finish-set stability in the
proof of Lemma 5.3.10 p. 65. Leaf of #758: `AsyncCircleStdRulesOk` derives the `RulesOk` fields of
`stdWalker`/`stdFinish` from these statements.

Each statement is derived here from the subtask stubs of #1077 (`AsyncCircleLockedCore`),
#1078 (`AsyncCircleFinishSectors`) and #1079 (`AsyncCircleTargetNoAxisUnique`); the derivations
are complete and the three subtask files are proved (no `sorry`), so every statement is proved.
Closure: this file has 68 files against the budget of 60; the excess comes from the subtask files
(#1079's `AsyncCircleTargetNoAxisUnique` alone has 63), flagged to the coordinator on #1059.

| Source | Lean name | Status |
| --- | --- | --- |
| Obs. 4.1.19, locked case | `locked_unlocking_unsatisfied` | PROVED (via `lc_unlocking_unsatisfied`, #1077) |
| Prop. 4.1.20 | `finishSet_corr` | PROVED (via `lc_finishSet_reloc` #1077; `fs_*` #1078) |
| Prop. 4.1.22 | `finishSet_analogous` | PROVED (via `tna_tentative_analogous`, #1079) |
| Prop. 4.1.21 | `finishSet_reach` | PROVED (via `fs_reach` #1078, `finishSet_onSEC` in `Shared/Helpers02Finish`) |
| proof of Lemma 5.3.10 | `finishSet_stable` | PROVED (via `fs_move_sed` #1078, `tna_image_stable` #1079) |
| finish set by cases (helper) | `sfc_finishSet_cases`, `sfcFin`, `sfc_finishSet_eq` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane

/-- Observation 4.1.19, locked case (via Props. 4.1.16-4.1.18, pp. 27-29): a locked Valid set
with more than five points, all on its `SEC`, has an unlocking analogy class containing a point
that is not satisfied. -/
theorem locked_unlocking_unsatisfied {n : ℕ} (hn : 5 < n) {S : Finset P} (hcard : S.card = n)
    (hS : IsValid S) (hW : IsWaiting S) (hsec : ∀ x ∈ S, OnSEC S x) (hl : IsLocked S) :
    ∃ x ∈ S, IsUnlocking S (analogyClass S x) ∧ ∃ y ∈ analogyClass S x, ¬ Satisfied S y := by
  exact lc_unlocking_unsatisfied hn hcard hS hW hsec hl

/-- Proposition 4.1.20 for the finish set: an order-preserving correspondence of `I(S)` with the
finish set within occupied sectors exists, its values on `I(S)` are unique, and the finish set
lies on `SEC(S)`. -/
theorem finishSet_corr {n : ℕ} (hn : 5 < n) {S : Finset P} (hcard : S.card = n)
    (hS : IsValid S) (hR : IsReady S) :
    (∃ g, IsFinishCorr S g (finishSet S)) ∧ (∀ x ∈ finishSet S, OnSEC S x) ∧
      ∀ g g', IsFinishCorr S g (finishSet S) → IsFinishCorr S g' (finishSet S) →
        ∀ x ∈ intPts S, g x = g' x := by
  classical
  have hrel := lc_finishSet_reloc (by omega) hS hR
  refine ⟨fs_corr_of_reloc hS hrel, finishSet_onSEC hS, ?_⟩
  intro g g' hg hg' x hx
  obtain ⟨e, he⟩ := fs_ext_nonempty hS
  have heq := fs_orderIso_eq hS.2.1 hg.1 hg'.1 (Finset.mem_filter.1 he).1
    (by simp only [he, ite_true])
  have hxE : x ∉ extPts S := fun h => (Finset.mem_filter.1 hx).2 (Finset.mem_filter.1 h).2
  simpa only [hxE, ite_false] using heq x (Finset.mem_filter.1 hx).1

/-- The three shapes of the finish set. -/
theorem sfc_finishSet_cases (S : Finset P) :
    finishSet S = tentativeFinish S ∨ (∃ q, finishSet S = {q}) ∨
      IsAnalogyClass (extPts S ∪ finishSet S) (finishSet S) := by
  unfold finishSet
  dsimp only
  split_ifs with h₁ h₂ h₃ h₄
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Classical.choose_spec h₄.exists).2.2.2)
  · exact Or.inl rfl
  · exact Or.inl rfl

/-- Proposition 4.1.22 for the finish set: its points off `E(S)` are analogous in
`E(S) ∪ finishSet S`. -/
theorem finishSet_analogous {n : ℕ} (hn : 5 < n) {S : Finset P} (hcard : S.card = n)
    (hS : IsValid S) (hR : IsReady S) :
    ∀ x ∈ finishSet S, ∀ y ∈ finishSet S, x ∉ extPts S → y ∉ extPts S →
      mu (extPts S ∪ finishSet S) x = mu (extPts S ∪ finishSet S) y := by
  intro x hx y hy _ _
  rcases sfc_finishSet_cases S with h | ⟨q, h⟩ | ⟨z, -, hz⟩
  · rw [h] at hx hy ⊢
    exact tna_tentative_analogous (by omega) hS hR x hx y hy
  · rw [h, Finset.mem_singleton] at hx hy
    rw [hx, hy]
  · rw [hz] at hx hy
    exact (Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm

/-- Proposition 4.1.21, in the form used by Lemma 5.3.10, for any finish correspondence `g`:
while some internal point is off its finish line, one such point reaches the point of its finish
line on `SEC/3` with no other point co-radial with the segment. -/
theorem finishSet_reach {n : ℕ} (hn : 5 < n) {S : Finset P} (hcard : S.card = n)
    (hS : IsValid S) (hR : IsReady S) (g : P → P) (hg : IsFinishCorr S g (finishSet S))
    (hoff : ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S)) :
    ∃ x ∈ intPts S, ¬ SameRay ℝ (x - center S) (g x - center S) ∧
      ∀ y ∈ segment ℝ x (antiFoot S (g x)), ∀ z ∈ S, z ≠ x →
        ¬ SameRay ℝ (y - center S) (z - center S) := by
  -- `hn`, `hcard` are part of the fixed stub statement; `fs_reach` does not need them.
  have _hn := hn
  have _hcard := hcard
  exact fs_reach hS hR (finishSet_onSEC hS) g hg hoff

open Classical in
/-- `finishSet` as a function of the data of `S` it reads. -/
noncomputable def sfcFin (R E : Finset P) (FO : Finset P → Prop) (UF : Finset P → Finset P → P → Prop)
    (Rel : Finset P → Prop) (Ant : P → P → Prop) : Finset P :=
  let T := E ∪ R
  if IsLocked T ∧ IsUnlocking T R ∧ FO R then
    if IsUniAperiodic T then
      (if h : ∃! q, UF T R q then {Classical.choose h.exists} else R)
    else
      (if h : ∃! R', Rel R' ∧ R'.card = 2 ∧ (∀ x ∈ R', ∀ y ∈ R', x ≠ y → Ant x y) ∧
          IsAnalogyClass (E ∪ R') R'
        then Classical.choose h.exists else R)
  else R

theorem sfc_finishSet_eq (S : Finset P) :
    finishSet S = sfcFin (tentativeFinish S) (extPts S) (FinishOverride S) (UniFinishPt S)
      (IsRelocation S) (Antipodal S) := rfl

/-- Stability of the finish set (proof of Lemma 5.3.10, p. 65): moving the internal points within
their occupied sectors, keeping their order and the external points, does not change the finish
points off `E(S)`. -/
theorem finishSet_stable {n : ℕ} (hn : 5 < n) {S S' : Finset P} (hcard : S.card = n)
    (hcard' : S'.card = n) (hS : IsValid S) (hR : IsReady S) (hS' : IsValid S')
    (hR' : IsReady S') (hE : extPts S' = extPts S)
    (hg : ∃ g, IsOrderIso S S' g ∧ (∀ x ∈ extPts S, g x = x) ∧
      ∀ x ∈ intPts S, SameSector (center S) (extPts S) x (g x)) :
    finishSet S' \ extPts S' = finishSet S \ extPts S := by
  obtain ⟨hc, hr, hrel⟩ := fs_move_sed hS hR hS' hR' hE hg
  have hcd : S'.card = S.card := by omega
  have himg := tna_image_stable (by omega) hcd hS hR hS' hR' hE hg
  suffices h : finishSet S' = finishSet S by rw [h, hE]
  have hRel : IsRelocation S' = IsRelocation S := funext fun R => propext (hrel R)
  have hPR : IsPrincipalRelocation S' = IsPrincipalRelocation S := by
    funext R
    unfold IsPrincipalRelocation
    rw [hRel, hE]
  have hprin : principalReloc S' = principalReloc S := by
    unfold principalReloc
    rw [hPR]
  have htent : tentativeFinish S' = tentativeFinish S := by
    unfold tentativeFinish
    rw [hprin, hE, himg, hRel]
  have hOn : OnSEC S' = OnSEC S := by
    funext x
    unfold OnSEC
    rw [hc, hr]
  have hAnt : Antipodal S' = Antipodal S := by
    funext x y
    unfold Antipodal
    rw [hOn, hc]
  have hUF : UniFinishPt S' = UniFinishPt S := by
    funext T R q
    unfold UniFinishPt antipode
    rw [hc]
  have hFO : FinishOverride S' = FinishOverride S := by
    funext R
    unfold FinishOverride
    rw [hcd, himg, hE]
  rw [sfc_finishSet_eq, sfc_finishSet_eq, htent, hE, hFO, hUF, hRel, hAnt]

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
