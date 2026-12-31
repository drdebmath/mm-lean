module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsUnique
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS2

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots selection and adjustment (S2)

Piece S2 of hub task #3395 (plan of hub task #924), [Bhagat2024Fat] §3.2-3.3, Lemmas 3.1-3.5
(pp. 87-89).  **Proved** `pivots_ready`: in every admitted event run of `bhagatProg` from a fat
injective start of `k ≥ 3` robots, exactly two robots `a ≠ b` ever show a pivot colour
(`pivFam`, Lemma 3.1), and by the end of any `4 k + 20` epochs there is a time at which both show
`pivot` on one horizontal line and every other robot shows `off` or `mid` and lies more than 8
below that line (Lemma 3.2, "the distance between `L_p` and `L_s` is greater than 8", p. 89).  The
`4 k` term pays for the marking of the topmost line (`cand`/`mid`, which may spread one robot per
epoch); the paper's bound is 6 rounds (Lemma 3.4).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.1, 3.2, 3.4 | `PivotsReady`, `pivots_ready` | DEFINED, PROVED |

Status (hub task #3400): `pivots_ready` PROVED here from `PivotsUnique.pivots_unique` (hub task
#3403, Lemma 3.1 over the whole run), `PivotsS2.ready_s2` (#3404, case S2, one robot alone on the
topmost start line) and `PivotsS1.ready_s1` (#3405, case S1, two robots on it), all PROVED; no
`sorry` in the import chain.  `top_cases` splits the start by the topmost line; the pair of the case
lemma is the pair of `pivots_unique` (both show `pivot` in `pivFam`), up to order, and
`PivotsReady` is symmetric in it.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Pivots

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-- The pivots `a`, `b` are ready: both `pivot`, on one horizontal line, every other robot
`off` or `mid` and more than 8 below. -/
def PivotsReady {k : ℕ} (c : Config k) (col : Fin k → Col) (a b : Fin k) : Prop :=
  a ≠ b ∧ col a = cPivot ∧ col b = cPivot ∧ c a 1 = c b 1 ∧
  ∀ l, l ≠ a → l ≠ b → (col l = cOff ∨ col l = cMid) ∧ c l 1 + 8 < c a 1

/-- Helper (hub task #3400): the start has one robot alone on the topmost line (S2) or two on it (S1). -/
theorem top_cases {k : ℕ} (inst : PlaneInstance k) (hk : 3 ≤ k) :
    ∃ i : Fin k, (∀ j, j ≠ i → inst.start j 1 < inst.start i 1) ∨
      (∃ j, i ≠ j ∧ inst.start i 1 = inst.start j 1 ∧ ∀ l, inst.start l 1 ≤ inst.start i 1) := by
  exact PivotsUnique.pu_top_cases inst hk

theorem cPivot_mem : cPivot ∈ pivFam := by
  unfold pivFam cPivot; decide

/-- **Pivots selection and adjustment** ([Bhagat2024Fat] Lemmas 3.1, 3.2, 3.4). -/
theorem pivots_ready (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) :
    ∃ a b : Fin k, a ≠ b ∧ (∀ t l, colAt r t l ∈ pivFam → l = a ∨ l = b) ∧
      ∀ T, r.EpochsOn d.crashedᶜ (4 * k + 20) 0 T →
        ∃ t ≤ T, PivotsReady (r.posAt t) (colAt r t) a b := by
  obtain ⟨a, b, hab, hU⟩ := PivotsUnique.pivots_unique k inst hk hinj hfat r d hadm
  refine ⟨a, b, hab, hU, fun T hT => ?_⟩
  obtain ⟨t, htT, a', b', hne, ha', hb', hy, hoth⟩ : ∃ t ≤ T, ∃ a b : Fin k, a ≠ b ∧
      colAt r t a = cPivot ∧ colAt r t b = cPivot ∧ r.posAt t a 1 = r.posAt t b 1 ∧
      ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
        r.posAt t l 1 + 8 < r.posAt t a 1 := by
    obtain ⟨i, hi | ⟨j, hij, hy, htop⟩⟩ := top_cases inst hk
    · exact PivotsS2.ready_s2 k inst hk hinj hfat r d hadm i hi T hT
    · exact PivotsS1.ready_s1 k inst hk hinj hfat r d hadm i j hij hy htop T hT
  refine ⟨t, htT, ?_⟩
  have ma := hU t a' (ha' ▸ cPivot_mem)
  have mb := hU t b' (hb' ▸ cPivot_mem)
  rcases ma with rfl | rfl <;> rcases mb with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨hab, ha', hb', hy, hoth⟩
  · refine ⟨hab, hb', ha', hy.symm, fun l hla hlb => ?_⟩
    obtain ⟨h1, h2⟩ := hoth l hlb hla
    exact ⟨h1, hy ▸ h2⟩
  · exact absurd rfl hne

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Pivots
