module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): vdest_pos_low

Piece of hub task #3462 (`SafetyOffVdest.look_off_vdest`).  **To prove** `vdest_pos_low`: in the
setting of `look_off_vdest` (an idle `off` robot `i` looks at `t` and, in the flipped frame, sees
no robot strictly above it: `aboveS p O = ∅`), no robot is strictly above `i` at time `t`.
Route: the snapshot `cf` is the configuration at `t` (`SafetyInv.si_cases`, `hph`); the centres
are pairwise at distance `≥ 2` (`Inv r t`, both reservations contain the positions); then
`SeesAbove.sees_above` (EntrantsS2SeesAbove.lean, PROVED, hub task #3441) gives a seen robot strictly
above `i`, whose flipped entry lies in `aboveS p O` (`flipX` keeps the `y` coordinate).

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 (S2), Lemma 3.1 (piece) | `vdest_pos_low` | PROVED (hub task #3538) |

Status (hub task #3538): PROVED, with the helpers `vp_flip1` and `vp_seen` (the snapshot of a
*Look* of an idle robot is the configuration at that time).  Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestPos

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- `flipX` keeps the `y` coordinate. -/
theorem vp_flip1 (σ : ℝ) (x : P) : flipX σ x 1 = x 1 := by simp [flipX]

/-- The snapshot taken by a *Look* of an idle robot is the configuration at that time. -/
theorem vp_seen {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ)
    (i : Fin k) (hidle : (r.state t).phase i = .idle) (a : PlaneAdv k) (cf : Fin k → P × Col)
    (hph : (r.state (t + 1)).phase i = .looked a cf) : ∀ l, (cf l).1 = r.posAt t l := by
  have hcf : cf = (r.state t).seen := by
    rcases si_cases (r.state t) (r.adv t) (r.ev t) i (r.state (t + 1)) rfl with
      ⟨-, hp'⟩ | ⟨-, -, -, hp'⟩ | ⟨-, a', cf', hl, -⟩ | ⟨y, q, -, hl, -⟩ | ⟨y, -, hl, -⟩
    · rw [hp', hidle] at hph; cases hph
    · rw [hp'] at hph
      injection hph with _ h2
      exact h2.symm
    · rw [hidle] at hl; cases hl
    · rw [hidle] at hl; cases hl
    · rw [hidle] at hl; cases hl
  intro l
  rw [hcf]
  rfl

/-- **No robot is above `i`** (see the module docstring). -/
theorem vdest_pos_low (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (i : Fin k) (hinv : ∀ s ≤ t, Inv r s)
    (hev : r.ev t = .look i) (hidle : (r.state t).phase i = .idle)
    (a : PlaneAdv k) (cf : Fin k → P × Col) (hph : (r.state (t + 1)).phase i = .looked a cf)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hp : p = flipX σ (r.posAt t i))
    (hO : O = (gviewF cf i).image (fun x => (flipX σ x.1, x.2)))
    (hcol : colAt r t i = cOff)
    (hnot : ¬ (TwoPiv O ∧ p 1 < pY O))
    (habove : aboveS p O = ∅) (hcols : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cCand ∨ x.2 = cMid)
    (hline : lineS p O = ∅) :
    ∀ j, j ≠ i → r.posAt t j 1 ≤ r.posAt t i 1 := by
  intro j hji
  have hpos := vp_seen r t i hidle a cf hph
  have hsep : ∀ a b, a ≠ b → 2 ≤ dist ((fun l => (cf l).1) a) ((fun l => (cf l).1) b) := by
    intro a b hab
    show 2 ≤ dist (cf a).1 (cf b).1
    rw [hpos, hpos]
    exact (hinv t le_rfl a b hab (r.posAt t a) (left_mem_segment ℝ _ _) (r.posAt t b)
      (left_mem_segment ℝ _ _)).1
  by_contra hlt0
  have hlt := not_le.1 hlt0
  have hex : ∃ e, (fun l => (cf l).1) i 1 < (fun l => (cf l).1) e 1 := by
    refine ⟨j, ?_⟩
    show (cf i).1 1 < (cf j).1 1
    rw [hpos, hpos]
    exact hlt
  obtain ⟨e, hei, he1, hsee⟩ := SeesAbove.sees_above (fun l => (cf l).1) hsep i hex
  have he1' : (cf i).1 1 < (cf e).1 1 := he1
  have hmem : cf e ∈ gviewF cf i := (Bridge.fb_mem_gviewF cf i (cf e)).2 ⟨e, Or.inr ⟨hei, hsee⟩, rfl⟩
  have hO' : (flipX σ (cf e).1, (cf e).2) ∈ O := by
    rw [hO]
    exact Finset.mem_image_of_mem (fun x => (flipX σ x.1, x.2)) hmem
  have hp1 : p 1 = (cf i).1 1 := by rw [hp, vp_flip1, hpos]
  have hA : (flipX σ (cf e).1, (cf e).2) ∈ aboveS p O := by
    unfold aboveS oth
    simp only [Finset.mem_filter]
    refine ⟨⟨hO', ?_⟩, ?_⟩
    · intro heq
      have h1 := congrArg (fun z : P => z 1) heq
      simp only [vp_flip1] at h1
      rw [hp1] at h1
      linarith
    · rw [vp_flip1, hp1]
      exact he1'
  rw [habove] at hA
  exact absurd hA (Finset.notMem_empty _)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestPos
