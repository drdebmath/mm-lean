module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleFrameGeom
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverBi
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverPeriodic
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverAperiodic

@[expose] public section

/-!
# Uniform circle formation in ASYNC: critical sets covering Pre-regular configurations (§5.2)

Source: [Flocchini2017Uniform] (arXiv version), §4.2.1 and §5.2 (Thms 5.2.2, 5.2.4, 5.2.5,
5.2.11, 5.2.19, 5.2.22, 5.2.29, 5.2.32, Lemma 5.2.31, Obs. 5.2.33, Lemma 5.2.34, pp. 40-57).
Subtask of #750.

`exists_critCover_std`: one similarity-equivariant critical-point rule which stops robots
leaving a boundary in the open annulus, has finitely many stops per robot over one cautious
move, and contains every Pre-regular configuration first formed during a cautious move in the
critical set computed at every earlier instant of that move.

| Source | Lean statement | Status |
| --- | --- | --- |
| §5.2 | `CritCover` | DEFINITION |
| §5.2 | `crStd`, `crPick` | DEFINITION (critical-point rule: `crHalf` plus the class rule) |
| §5.2 (Thms 5.2.11, 5.2.19, 5.2.22, 5.2.29, 5.2.32) | `exists_critCover_std` | PROVED (from the class subtasks #1088-#1091) |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

/-- A critical-point rule `Cr` covers Pre-regular configurations for `n` robots. It has three parts. `annulus_stop`: when a cautious job moves a robot lying on the smallest enclosing circle, every stop it makes away from its node lies strictly between a third of the radius and the radius. `finite_stops`: over one cautious move in an ASYNC run, each moving robot has only finitely many possible stops. `cover`: a Pre-regular configuration first formed at time `t + 1` of a cautious move lies in the critical set `Cr` computes at every earlier instant `s` of that move. -/
structure CritCover (Cr : CritRule) (n : ℕ) : Prop where
  annulus_stop : ∀ {S M : Finset P} {dir : Bool}, S.card = n →
    cautiousJob stdWalker stdFinish S = some (dir, M) → ∀ x ∈ M,
      (if dir then OnSEC3 S x else OnSEC S x) →
      ∀ y ∈ cautiousDest S M (Cr S) dir x, y ≠ x →
        radius S / 3 < dist y (center S) ∧ dist y (center S) < radius S
  finite_stops : ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start dir movers}, FrozenAt r start →
      ∃ stops : Fin n → Finset P, ∀ {t}, CautiousPrefix stdWalker stdFinish r start t dir movers →
        (∀ s ≤ t, Function.Injective (r.posAt s)) →
        ∀ i ∈ movers, ∀ y ∈ cautiousDest (cfgAt r t) (movers.image (r.posAt t))
          (Cr (cfgAt r t)) dir (r.posAt t i), y ≠ r.posAt t i → y ∈ stops i
  cover : ∀ {tg : View .none → P}, GenSpec tg stdWalker stdFinish Cr →
    ∀ (r : PlaneEventRun axes_async (localAlgo n tg)) {start t dir movers}, FrozenAt r start →
      CautiousPrefix stdWalker stdFinish r start t dir movers →
      (∀ s ≤ t + 1, Function.Injective (r.posAt s)) →
      IsPreRegular (cfgAt r (t + 1)) →
      ∀ s, start ≤ s → s ≤ t → cfgAt r (t + 1) ⊆ Cr (cfgAt r s)

/-- The class index is at most `4`. -/
theorem ucfClass_le (S : Finset P) : ucfClass S ≤ 4 := by
  unfold ucfClass
  split_ifs <;> omega

/-- A cautious job is never selected for a Co-radial set. -/
theorem not_coRadial_of_cautiousJob {W : WalkerRule} {Fs : FinishRule} {S : Finset P}
    {p : Bool × Finset P} (h : cautiousJob W Fs S = some p) : ¬ IsCoRadial S := by
  intro hco
  unfold cautiousJob at h
  by_cases h1 : IsRegular S
  · simp [h1] at h
  by_cases h2 : IsPreRegular S
  · simp [h1, h2] at h
  by_cases h3 : IsCentral S
  · simp [h1, h2, h3] at h
  by_cases h4 : IsHalfDisk S
  · simp [h1, h2, h3, h4] at h
  simp [h1, h2, h3, h4, hco] at h

/-- The five class rules, indexed by `ucfClass`. -/
def crPick (C0 C1 C2 C3 C4 : CritRule) (k : ℕ) : CritRule :=
  if k = 0 then C0 else if k = 1 then C1 else if k = 2 then C2 else if k = 3 then C3 else C4

open Classical in
/-- The assembled critical-point rule: nothing for Co-radial sets (no cautious move is made
there), otherwise the auxiliary points `crHalf` and the rule of the class of the set. -/
noncomputable def crStd (C : ℕ → CritRule) (S : Finset P) : Finset P :=
  if IsCoRadial S then ∅ else crHalf S ∪ C (ucfClass S) S

/-- There is a similarity-equivariant critical-point rule `Cr` that satisfies `CritCover Cr n` for every `n > 5`. It is assembled as `crStd` from `crHalf` and the five class rules given by the class subtasks, picked by `ucfClass` through `crPick`. -/
theorem exists_critCover_std :
    ∃ Cr : CritRule, CritEquivariant Cr ∧ ∀ n, 5 < n → CritCover Cr n := by
  obtain ⟨C0, h0⟩ := exists_classCover_equiangular
  obtain ⟨C1, h1⟩ := exists_classCover_biangular
  obtain ⟨C2, h2⟩ := exists_classCover_doubleBiangular
  obtain ⟨C3, h3⟩ := exists_classCover_periodic
  obtain ⟨C4, h4⟩ := exists_classCover_aperiodic
  have hC : ∀ k, k ≤ 4 → ClassCover k (crPick C0 C1 C2 C3 C4 k) := by
    intro k hk
    interval_cases k
    · simpa [crPick] using h0
    · simpa [crPick] using h1
    · simpa [crPick] using h2
    · simpa [crPick] using h3
    · simpa [crPick] using h4
  have hCr : ∀ k, ∀ S, ¬ IsCoRadial S → ucfClass S = k →
      crStd (crPick C0 C1 C2 C3 C4) S = crHalf S ∪ crPick C0 C1 C2 C3 C4 k S := by
    intro k S hS hk
    rw [crStd, ite_eq_right hS, hk]
  refine ⟨crStd (crPick C0 C1 C2 C3 C4), ?_, ?_⟩
  · intro F S
    have hCo : IsCoRadial (S.image F.toLocal) ↔ IsCoRadial S := by
      rcases S.eq_empty_or_nonempty with h | h
      · subst h
        simp [IsCoRadial]
      · exact isCoRadial_frame F h
    by_cases hS : IsCoRadial S
    · rw [crStd, crStd, ite_eq_left hS, ite_eq_left (hCo.2 hS), Finset.image_empty]
    · rw [hCr _ _ (mt hCo.1 hS) (ucfClass_frame F hS), hCr _ S hS rfl, crHalf_frame F S,
        (hC _ (ucfClass_le S)).1 F S hS rfl, Finset.image_union]
  · intro n hn
    have hk : ∀ k, k ≤ 4 → CritCoverOn (fun S => ucfClass S = k)
        (crStd (crPick C0 C1 C2 C3 C4)) n :=
      fun k hk => (hC k hk).2 n hn _ (hCr k)
    refine ⟨?_, ?_, ?_⟩
    · intro S M dir hcard hJ x _ hon y hy hyx
      have hS := not_coRadial_of_cautiousJob hJ
      have hsub : crHalf S ⊆ crStd (crPick C0 C1 C2 C3 C4) S := by
        rw [hCr _ S hS rfl]
        exact Finset.subset_union_left
      exact annulus_of_crHalf (by omega) hsub hon hy hyx
    · intro tg hG r start dir movers hF
      exact (hk _ (ucfClass_le (cfgAt r start))).finite_stops hG r hF rfl
    · intro tg hG r start t dir movers hF hP hI hpre s h1 h2
      exact (hk _ (ucfClass_le (cfgAt r start))).cover hG r hF rfl hP hI hpre s h1 h2


end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
