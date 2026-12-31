module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyInv
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.SafetyOffVdestPos

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): in an S2 view the looking robot is strictly the highest (vt_strict)

Piece of hub task #3539 (`SafetyOffVdestTgt.vdest_tgt_low`).  **To prove** `vt_strict`: in the setting
of `SafetyOffVdest.look_off_vdest` (selection S2 of `selectRule`: nothing seen above, no seen
line-mate), every other robot is strictly below `i` at `t`.  Route: `SafetyOffVdestPos.vdest_pos_low`
(PROVED, hub task #3538) gives `≤` (copy its proof or import it); a robot on the horizontal line of
`i` would give a seen line-mate: the nearest robot of that line on that side is in sight (no robot is
above the line, the centres are `≥ 2` apart by `Inv r t`, and a disc of a robot strictly below the
line does not meet the segment joining the top points of the two discs; sight is
`SeesFatBoundary` of the snapshot `cf`, which is the configuration at `t`, `SafetyOffVdestPos.vp_seen`).
Plane geometry plus the snapshot; no run invariant.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2 (S2) (piece) | `vt_strict` | PROVED (hub task #3677) |

Status (hub task #3677): PROVED.  `vdest_pos_low` gives `≤`.  If some robot `j ≠ i` is on the
line of `i`, take the line-mate `e` of `i` nearest in `x` (`Finset.exists_min_image`).  The geometry
lemma `vs_sees_line` shows that the segment joining the top points of `i` and `e` misses every third
closed unit disc: a disc centred at or below the line `y = c i 1` meets the line `y = c i 1 + 1`
only in its top point, so the third robot is a line-mate whose `x` lies between `i` and `e`, and the
minimality of `e` with separation `≥ 2` forces it to be `e`.  The flipped entry of `e` then lies in
`lineS p O = ∅`.  Helpers `vs_dist1`, `vs_sees_line`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestTgtStrict

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyInv

/-- The top point of a unit disc is at distance `1` from its centre. -/
theorem vs_dist1 (x c : P) (h0 : x 0 = c 0) (h1 : x 1 = c 1 + 1) : dist x c = 1 := by
  have h2 := SeesAbove.sa_dsq x c
  rw [h0, h1] at h2
  have h3 : dist x c ^ 2 = 1 := by rw [h2]; ring
  nlinarith [dist_nonneg (x := x) (y := c)]

/-- **A robot sees its nearest line-mate** when no robot is above its line: the segment joining
the top points of the two discs misses every third closed unit disc. -/
theorem vs_sees_line {k : ℕ} (c : Fin k → P) (hsep : ∀ a b, a ≠ b → 2 ≤ dist (c a) (c b))
    (d e : Fin k) (hed : e ≠ d) (hlow : ∀ l, c l 1 ≤ c d 1) (he1 : c e 1 = c d 1)
    (hmin : ∀ l, l ≠ d → c l 1 = c d 1 → |c e 0 - c d 0| ≤ |c l 0 - c d 0|) :
    SeesFatBoundary c d e := by
  set p : P := !₂[c d 0, c d 1 + 1] with hpdef
  set q : P := !₂[c e 0, c d 1 + 1] with hqdef
  have hp0 : p 0 = c d 0 := by simp [p]
  have hp1 : p 1 = c d 1 + 1 := by simp [p]
  have hq0 : q 0 = c e 0 := by simp [q]
  have hq1 : q 1 = c d 1 + 1 := by simp [q]
  have hΔ : 4 ≤ (c e 0 - c d 0) ^ 2 := by
    have := SeesAbove.sa_ge2 (hsep e d hed)
    rw [he1] at this
    nlinarith
  refine ⟨p, Metric.mem_sphere.2 (vs_dist1 _ _ hp0 hp1), q,
    Metric.mem_sphere.2 (vs_dist1 _ _ hq0 (by rw [hq1, he1])), fun l hld hle => ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro w ⟨hw, hwb⟩
  rw [segment_eq_image'] at hw
  obtain ⟨θ, hθ, rfl⟩ := hw
  rw [Metric.mem_closedBall] at hwb
  have hb := SeesAbove.sa_le1 hwb
  have hwi : ∀ m, (p + θ • (q - p)) m = p m + θ * (q m - p m) := by intro m; simp
  rw [hwi, hwi, hp0, hp1, hq0, hq1] at hb
  have hy : c d 1 + 1 + θ * (c d 1 + 1 - (c d 1 + 1)) - c l 1 = c d 1 + 1 - c l 1 := by ring
  rw [hy] at hb
  have hl1 := hlow l
  have hu : 1 ≤ (c d 1 + 1 - c l 1) ^ 2 := by nlinarith
  have hx : (c d 0 + θ * (c e 0 - c d 0) - c l 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (c d 0 + θ * (c e 0 - c d 0) - c l 0)]
  have hx0 : c l 0 = c d 0 + θ * (c e 0 - c d 0) := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hx
    linarith
  have hl1eq : c l 1 = c d 1 := by
    have hu1 : (c d 1 + 1 - c l 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (c d 0 + θ * (c e 0 - c d 0) - c l 0)]
    nlinarith
  have hm := hmin l hld hl1eq
  rw [hx0, show c d 0 + θ * (c e 0 - c d 0) - c d 0 = θ * (c e 0 - c d 0) by ring, abs_mul,
    abs_of_nonneg hθ.1] at hm
  have hX : 0 < |c e 0 - c d 0| := by
    apply abs_pos.2
    intro h0
    rw [h0] at hΔ
    norm_num at hΔ
  have hθ1 : θ = 1 := by
    have : 1 ≤ θ := by
      by_contra hlt
      have hlt' : θ < 1 := lt_of_not_ge hlt
      nlinarith
    linarith [hθ.2]
  rw [hθ1] at hx0
  have h4 := SeesAbove.sa_ge2 (hsep l e hle)
  rw [hx0, hl1eq, he1] at h4
  nlinarith

/-- **Every other robot is strictly below `i`** (see the module docstring). -/
theorem vt_strict
    (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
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
    ∀ j, j ≠ i → r.posAt t j 1 < r.posAt t i 1 := by
  classical
  intro j hji
  have hpos := SafetyOffVdestPos.vp_seen r t i hidle a cf hph
  have hle := SafetyOffVdestPos.vdest_pos_low k inst hk hinj hfat r d hadm t i hinv hev hidle a
    cf hph σ hσ p O hp hO hcol hnot habove hcols hline
  have hsep : ∀ a b, a ≠ b → 2 ≤ dist ((fun l => (cf l).1) a) ((fun l => (cf l).1) b) := by
    intro a b hab
    show 2 ≤ dist (cf a).1 (cf b).1
    rw [hpos, hpos]
    exact (hinv t le_rfl a b hab (r.posAt t a) (left_mem_segment ℝ _ _) (r.posAt t b)
      (left_mem_segment ℝ _ _)).1
  rcases lt_or_eq_of_le (hle j hji) with h | h
  · exact h
  exfalso
  obtain ⟨e, he, hemin⟩ :=
    (Finset.univ.filter (fun l => l ≠ i ∧ (cf l).1 1 = (cf i).1 1)).exists_min_image
      (fun l => |(cf l).1 0 - (cf i).1 0|)
      ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, by rw [hpos, hpos]; exact h⟩⟩
  obtain ⟨-, hei, he1⟩ := Finset.mem_filter.1 he
  have hlow : ∀ l, (fun l => (cf l).1) l 1 ≤ (fun l => (cf l).1) i 1 := by
    intro l
    show (cf l).1 1 ≤ (cf i).1 1
    by_cases hl : l = i
    · rw [hl]
    · rw [hpos, hpos]; exact hle l hl
  have hmin : ∀ l, l ≠ i → (fun l => (cf l).1) l 1 = (fun l => (cf l).1) i 1 →
      |(fun l => (cf l).1) e 0 - (fun l => (cf l).1) i 0| ≤
        |(fun l => (cf l).1) l 0 - (fun l => (cf l).1) i 0| := by
    intro l hl hl1
    exact hemin l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl, hl1⟩)
  have hsee := vs_sees_line (fun l => (cf l).1) hsep i e hei hlow he1 hmin
  have hmem : cf e ∈ gviewF cf i :=
    (Bridge.fb_mem_gviewF cf i (cf e)).2 ⟨e, Or.inr ⟨hei, hsee⟩, rfl⟩
  have hO' : (flipX σ (cf e).1, (cf e).2) ∈ O := by
    rw [hO]
    exact Finset.mem_image_of_mem (fun x => (flipX σ x.1, x.2)) hmem
  have hp1 : p 1 = (cf i).1 1 := by rw [hp, SafetyOffVdestPos.vp_flip1, hpos]
  have hL : (flipX σ (cf e).1, (cf e).2) ∈ lineS p O := by
    unfold lineS oth
    simp only [Finset.mem_filter]
    refine ⟨⟨hO', ?_⟩, ?_⟩
    · intro heq
      have h2 := congrArg (flipX σ) heq
      rw [Bridge.fb_flip_flip hσ, hp, Bridge.fb_flip_flip hσ, ← hpos i] at h2
      have h3 := hsep e i hei
      have h4 : (fun l => (cf l).1) e = (fun l => (cf l).1) i := h2
      rw [h4, dist_self] at h3
      norm_num at h3
    · rw [SafetyOffVdestPos.vp_flip1, hp1]
      exact he1
  rw [hline] at hL
  exact absurd hL (Finset.notMem_empty _)

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.SafetyOffVdestTgtStrict
