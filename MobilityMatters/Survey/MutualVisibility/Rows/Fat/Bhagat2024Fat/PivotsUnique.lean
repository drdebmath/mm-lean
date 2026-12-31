module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PhaseCertificate

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): at most two robots ever show a pivot colour (Lemma 3.1)

Piece of hub task #3400 (S2 of #3395, plan of #924), [Bhagat2024Fat] §3.2-3.3, Lemma 3.1
(pp. 87-88), read over the whole run.  **Proved here:** `pivots_unique`: in every admitted event run of
`bhagatProg` from a fat injective start of `k ≥ 3` robots, all robots that ever show a colour of
`pivFam` (`pivot`, `free`, `expansion`, `pivot expand moving`, `expanded`) are among two robots
`a ≠ b`.  This covers every phase: no `off`/`mid` robot re-enters the selection (the fourth branch
of `selectRule`) and no `cand` corner appears after the pivots are chosen.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1 (exactly two pivots) | `pivots_unique` | PROVED (hub task #6196, from `PhaseCertificate.entrants_cert`) |
| every robot starts `off` | `pu_col0` | PROVED |
| a robot showing a leader colour entered `candFam ∪ pivFam` at some step | `pu_entry` | PROVED |
| the topmost start line holds one robot (S2) or several (S1) | `pu_top_cases` | PROVED |

Status (hub task #6196): `PhaseCertificate.entrants_cert` (hub task #3721) gives two robots `a ≠ b`
such that only they ever show a colour of `candFam ∪ pivFam`; `pivFam` is a part of that union.
The run facts `pu_col0`, `pu_entry`, `pu_top_cases` (hub task #3403) are kept.  The earlier route
through `EntrantsS1.entrants_s1` and `EntrantsS2.entrants_s2` is no longer used.
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsUnique

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- Helper (hub task #3403): every robot starts `off`. -/
theorem pu_col0 {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) :
    colAt r 0 l = cOff := by
  obtain ⟨h0, -⟩ := hadm
  show ((r.c₀ l).1.2) = cOff
  rw [h0]
  rfl

theorem pu_notmem : cOff ∉ candFam ∪ pivFam := by decide

/-- Helper (hub task #3403): a robot showing a leader colour entered `candFam ∪ pivFam` at some
step. -/
theorem pu_entry {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (l : Fin k) :
    ∀ t, colAt r t l ∈ candFam ∪ pivFam →
      ∃ t', colAt r t' l ∉ candFam ∪ pivFam ∧ colAt r (t' + 1) l ∈ candFam ∪ pivFam := by
  intro t
  induction t with
  | zero => intro h; rw [pu_col0 inst r d hadm l] at h; exact absurd h pu_notmem
  | succ t ih =>
    intro h
    by_cases ht : colAt r t l ∈ candFam ∪ pivFam
    · exact ih ht
    · exact ⟨t, ht, h⟩

/-- Helper (hub task #3403, as `Pivots.top_cases`): one robot alone on the topmost start line,
or two on it. -/
theorem pu_top_cases {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k) :
    ∃ i : Fin k, (∀ j, j ≠ i → inst.start j 1 < inst.start i 1) ∨
      (∃ j, i ≠ j ∧ inst.start i 1 = inst.start j 1 ∧ ∀ l, inst.start l 1 ≤ inst.start i 1) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun l : Fin k => inst.start l 1)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i, ?_⟩
  by_cases h : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1
  · exact Or.inl h
  · push Not at h
    obtain ⟨j, hji, hj⟩ := h
    exact Or.inr ⟨j, fun h => hji h.symm, le_antisymm hj (hi j (Finset.mem_univ _)) ▸ rfl,
      fun l => hi l (Finset.mem_univ _)⟩

/-- **At most two pivots** ([Bhagat2024Fat] Lemma 3.1). -/
theorem pivots_unique (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∃ a b : Fin k, a ≠ b ∧ ∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b := by
  obtain ⟨a, b, hab, h⟩ := PhaseCertificate.entrants_cert k inst hk hinj hfat r d hadm
  exact ⟨a, b, hab, fun t l hl => h t l (Finset.mem_union_right _ hl)⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsUnique
