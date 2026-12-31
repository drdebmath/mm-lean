module

public import MobilityMatters.Survey.Separation.Opaque.Codes
public import MobilityMatters.Survey.Separation.Opaque.Stages

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: from the semicircle to the grid points

Hub task #6895, part of the plan of #6840 for [Pyati2026Separation], Theorem 1, over **the revised program
(repairs G1 to G14, R1 to R5)** of `Opaque/Revised.lean`, not the algorithm as printed.  The statements are
those of `Opaque/Stages.lean` (#6877).  **`Lemma4` is proved.  `ReturnG9` is NOT PROVED as stated**: it is
proved from the grid points at which no leader shows a wrong jump command (`Honest`), and `grid_misleads` shows
that `Grid` alone does not exclude such a leader.  Theorem 1 and the survey's row are not proved here.

## Source

[Pyati2026Separation], arXiv version 2510.22434 (the journal version was not read).

| source | Lean name | status |
|---|---|---|
| Lemma 4, p. 20, to the grid points, for `revStep` | `lemma4_revStep` | PROVED, every constant `c >= 1`; hypotheses: `Run` (two robots of every colour, fair SSYNC, distinct positions at all times), two colours |
| Lemma 4, for any step rule | `lemma4_of_packFact` | PROVED from `PackFact` |
| stage 3, p. 11, is a round of `PStep` | `packFact_revStep` | PROVED |
| repair G9, the return, as stated in `Opaque/Stages.lean` | `Stages.ReturnG9` | NOT PROVED (open, restated in #6899); reason: `grid_misleads`; exact gap: the hypothesis of `returnG9_of_honest` |
| the same from the grid points with `Honest` | `returnG9Honest_revStep` | PROVED (CONDITIONAL: `Honest` at the start), every `c >= 1`; other hypotheses as for Lemma 4 |
| the same for any step rule | `returnG9_of_facts` | PROVED from `G9Facts`, with `Honest` |
| signalling, pp. 12-13, with diameter robots of two colours | `g9Facts_revStep` | PROVED |
| a grid-point configuration from which one round spoils the return | `grid_misleads` | PROVED |
| what is left of `ReturnG9` | `returnG9_of_honest` | PROVED (the implication only) |

"Distinct positions at all times" is the field `inj` of `Run`.  That the revised rule keeps them is not
used or claimed here (`KeepsDistinct`, #6894).

## Lemma 4

If the grid test fails, it fails for all robots (`gridOK_iff`: all are in sight), so all active robots run
stage 3.  In each half the order is kept (`order_keep`), so the ranks are kept (`rk_keep`) and a robot on the
grid point of its rank stays.  If a robot is not there, some robot has a free way (`exists_free`), and the way
stays free until this robot is active (`free_keep`).  So every epoch brings one more robot to its grid point
(`late_epoch`).  The robot at the lowest point counts as the last one of both halves; it may choose
another half in every round, and it is needed only when all others have arrived.

## The return of G9

With diameter robots of two colours: of two leaders one goes back to a grid point; without a leader
one is elected; a single leader shows a jump command for a robot with the colour of an end; and this robot
jumps.  Each step takes at most one epoch (`crit`), three in all, and there are at least four robots.

**The gap.**  A robot does not see its own colour, so it cannot check a jump command.  `Grid` only asks that
the robots are on grid points or on the signalling arc, so a leader may stand by accident at the code point of
a wrong jump command.  In `grid_misleads` (four robots, two colours) the robot obeys, the extreme robots still
have two colours, and the robots are on no semicircle any more, so the stages 1 to 3 have to follow, and
nothing here excludes a second accident after them.  This does not refute `ReturnG9` for large constants: in a
scratch simulation (`ownscratch/lane7/t6895/mis.py`, no proof) such starts with four robots recover, in 7
epochs in the synchronous schedule.

## What survives a change of the rule

The dynamics use only `PackFact` and `G9Facts`, which are about one round with all robots on the semicircle.
A change of the short moves of the stages 1 and 2 changes neither.

`Codes` is about the number of grid arcs of the program of #6853.  The first section proves the same lemmas for
the number of repair R4.  From `InnerPoint` and `Codes` only facts are used that do not depend on the rule.
-/

namespace MobilityMatters.Survey.Separation.Opaque.StageGrid

open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Survey.Separation
open MobilityMatters.Survey.Separation.OpaqueModel
open MobilityMatters.Survey.Separation.Opaque.Program
open MobilityMatters.Survey.Separation.Opaque.InnerPoint (Diam UnitWorld refl unitOf allOthers unitWorld
  polar_sq eq_polar side_pm ownSide_pm sin_inj)
open MobilityMatters.Survey.Separation.Opaque.Codes (side_polar side_refl refl_polar')
open MobilityMatters.Survey.Separation.Opaque.Revised (View)
open MobilityMatters.Survey.Separation.Opaque.Stages

noncomputable section

open Classical

/-! ## Grid points and codes of the revised rule

The lemmas of `Codes` with the number of grid arcs of repair R4. -/

section Num

variable {m : ℕ} {D : View m}

theorem I_pos (hk : 0 < m) : 0 < D.I := by
  have : 0 < D.n := Nat.succ_pos _
  unfold View.I; positivity

theorem alpha_pos (hk : 0 < m) : 0 < D.alpha := by
  have : (0 : ℝ) < D.I := by exact_mod_cast I_pos (D := D) hk
  unfold View.alpha; have := Real.pi_pos; positivity

theorem I_alpha (hk : 0 < m) : (D.I : ℝ) * D.alpha = Real.pi / 2 := by
  have : (0 : ℝ) < D.I := by exact_mod_cast I_pos (D := D) hk
  unfold View.alpha; field_simp

theorem idx_spec {z : ℝ × ℝ} (h : 0 < D.idx z) :
    D.idx z < D.I ∧ z.2 = -Real.sin (D.idx z * D.alpha) := by
  unfold View.idx at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').2
  · exact absurd h (lt_irrefl _)

theorem code_spec {z : ℝ × ℝ} (h : 0 < D.code z) :
    z.1 ≠ 0 ∧ z.2 = -Real.sin (Real.pi / 2 - D.alpha * (D.code z + 1) / (D.G + 1)) := by
  unfold View.code at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').2
  · exact absurd h (lt_irrefl _)

theorem k_pos_of_I {i : ℕ} (h : i < D.I) : 0 < m := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have : D.I = 0 := by unfold View.I; exact Nat.mul_eq_zero.2 (Or.inr h0)
  omega

theorem grid_off_axis {z : ℝ × ℝ} (hC : OnC z) (h : 0 < D.idx z) : z.1 ≠ 0 := by
  obtain ⟨h1, h2⟩ := idx_spec h
  have hk := k_pos_of_I h1
  obtain ⟨s, hs, e⟩ := eq_polar hC h2
  have ha := alpha_pos (D := D) hk
  have h3 : (D.idx z : ℝ) * D.alpha < Real.pi / 2 := by
    rw [← I_alpha (D := D) hk]; exact mul_lt_mul_of_pos_right (by exact_mod_cast h1) ha
  have h4 : 0 < (D.idx z : ℝ) * D.alpha := mul_pos (by exact_mod_cast h) ha
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h3⟩
  rw [congrArg Prod.fst e]
  show s * 1 * Real.cos _ ≠ 0
  have : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  exact mul_ne_zero (mul_ne_zero this one_ne_zero) hc.ne'

theorem grid_ang (hk : 0 < m) {i : ℕ} (hi : i ≤ D.I) :
    0 ≤ (i : ℝ) * D.alpha ∧ (i : ℝ) * D.alpha ≤ Real.pi / 2 := by
  have ha := alpha_pos (D := D) hk
  refine ⟨by positivity, ?_⟩
  rw [← I_alpha (D := D) hk]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) ha.le

/-- Grid points of different indices have different heights. -/
theorem grid_height_inj (hk : 0 < m) {i i' : ℕ} (hi : i ≤ D.I) (hi' : i' ≤ D.I)
    (h : Real.sin (i * D.alpha) = Real.sin (i' * D.alpha)) : i = i' := by
  have e := sin_inj (grid_ang hk hi).1 (grid_ang hk hi).2 (grid_ang hk hi').1 (grid_ang hk hi').2 h
  exact_mod_cast mul_right_cancel₀ (alpha_pos (D := D) hk).ne' e

theorem grid_cos {i : ℕ} (hi : i < D.I) : 0 < Real.cos (i * D.alpha) := by
  have hk := k_pos_of_I hi
  have h1 := (grid_ang hk hi.le).1
  have h2 : (i : ℝ) * D.alpha < Real.pi / 2 := by
    rw [← I_alpha (D := D) hk]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hi) (alpha_pos (D := D) hk)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩

theorem side_grid {s : ℝ} (hs : s = 1 ∨ s = -1) {i : ℕ} (hi : i < D.I) :
    side (D.grid s i) = s := side_polar hs (grid_cos hi)

theorem idx_eq {z : ℝ × ℝ} {i : ℕ} (h0 : 0 < i) (hi : i < D.I)
    (h : z.2 = -Real.sin (i * D.alpha)) : D.idx z = i := by
  have hex : ∃ i : ℕ, 0 < i ∧ i < D.I ∧ z.2 = -Real.sin (i * D.alpha) := ⟨i, h0, hi, h⟩
  have hp : 0 < D.idx z := by
    unfold View.idx
    rw [dite_eq_left hex]
    exact (Nat.find_spec hex).1
  obtain ⟨h1, h2⟩ := idx_spec hp
  exact grid_height_inj (k_pos_of_I hi) h1.le hi.le (neg_inj.1 (h2.symm.trans h))

/-- **The index of a grid point is read back.** -/
theorem idx_grid (s : ℝ) {i : ℕ} (h0 : 0 < i) (hi : i < D.I) : D.idx (D.grid s i) = i :=
  idx_eq h0 hi (by simp [View.grid, polar])

/-- The angle of the code `g`. -/
def codeAng (D : View m) (g : ℕ) : ℝ := Real.pi / 2 - D.alpha * (g + 1) / (D.G + 1)

/-- The codes lie strictly between the last grid point before the lowest point and the lowest
point. -/
theorem codeAng_mem (hk : 0 < m) {g : ℕ} (hg : g < D.G) :
    ((D.I : ℝ) - 1) * D.alpha < codeAng D g ∧ codeAng D g < Real.pi / 2 := by
  have ha := alpha_pos (D := D) hk
  have hG : (0 : ℝ) < (D.G : ℝ) + 1 := by positivity
  have h1 : D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) < D.alpha := by
    rw [div_lt_iff₀ hG]
    have : (g : ℝ) < D.G := by exact_mod_cast hg
    exact mul_lt_mul_of_pos_left (by linarith) ha
  have h2 : 0 < D.alpha * ((g : ℝ) + 1) / ((D.G : ℝ) + 1) := by positivity
  have h3 := I_alpha (D := D) hk
  unfold codeAng
  constructor
  · rw [sub_mul, h3]; linarith
  · linarith

theorem codeAng_nonneg (hk : 0 < m) {g : ℕ} (hg : g < D.G) : 0 ≤ codeAng D g := by
  have h := (codeAng_mem hk hg).1
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos (D := D) hk
  have : 0 ≤ ((D.I : ℝ) - 1) * D.alpha := mul_nonneg (by linarith) (alpha_pos (D := D) hk).le
  linarith

theorem codeAng_inj (hk : 0 < m) {g g' : ℕ} (h : codeAng D g = codeAng D g') : g = g' := by
  have hG : (D.G : ℝ) + 1 ≠ 0 := by positivity
  unfold codeAng at h
  have h1 := (div_left_inj' hG).1 (sub_right_inj.1 h)
  have h2 := mul_left_cancel₀ (alpha_pos (D := D) hk).ne' h1
  exact_mod_cast add_right_cancel h2

theorem code_height_inj (hk : 0 < m) {g g' : ℕ} (hg : g < D.G) (hg' : g' < D.G)
    (h : Real.sin (codeAng D g) = Real.sin (codeAng D g')) : g = g' :=
  codeAng_inj hk (sin_inj (codeAng_nonneg hk hg) (codeAng_mem hk hg).2.le (codeAng_nonneg hk hg')
    (codeAng_mem hk hg').2.le h)

theorem code_cos (hk : 0 < m) {g : ℕ} (hg : g < D.G) : 0 < Real.cos (codeAng D g) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, codeAng_nonneg hk hg], (codeAng_mem hk hg).2⟩

theorem side_codePt (hk : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    side (D.codePt s g) = s := side_polar hs (code_cos hk hg)

theorem code_lt {z : ℝ × ℝ} (h : 0 < D.code z) : D.code z < D.G := by
  unfold View.code at *
  split_ifs at h ⊢ with h'
  · exact (Nat.find_spec h').1
  · exact absurd h (lt_irrefl _)

/-- **The code that is shown is read back**, for every one of the `G` codes. -/
theorem code_codePt (hk : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    D.code (D.codePt s g) = g := by
  have h1 : (D.codePt s g).1 ≠ 0 := by
    have hc := (code_cos hk hg).ne'
    show s * 1 * Real.cos (codeAng D g) ≠ 0
    rcases hs with rfl | rfl <;> simpa using hc
  have h2 : (D.codePt s g).2 = -Real.sin (codeAng D g) := by
    simp [View.codePt, polar, codeAng]
  have hex : ∃ g' : ℕ, g' < D.G ∧ (D.codePt s g).1 ≠ 0 ∧
      (D.codePt s g).2 = -Real.sin (Real.pi / 2 - D.alpha * (g' + 1) / (D.G + 1)) :=
    ⟨g, hg, h1, h2⟩
  unfold View.code
  rw [dite_eq_left hex]
  obtain ⟨h3, -, h4⟩ := Nat.find_spec hex
  exact code_height_inj hk h3 hg (neg_inj.1 (h4.symm.trans h2))

/-- A robot that shows a code is on the signalling arc, so it is known as a leader. -/
theorem arc_codePt (hk : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) {g : ℕ} (hg : g < D.G) :
    D.Arc (D.codePt s g) := by
  refine ⟨by have := polar_sq hs (codeAng D g) 1; rw [one_pow] at this; exact this, ?_⟩
  have h := codeAng_mem hk hg
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos (D := D) hk
  have h0 : 0 ≤ ((D.I : ℝ) - 1) * D.alpha := mul_nonneg (by linarith) (alpha_pos (D := D) hk).le
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h.2.le h.1
  show -(1 * Real.sin (codeAng D g)) < _
  linarith

/-- A place on the signalling arc has no index. -/
theorem idx_of_arc {z : ℝ × ℝ} (h : D.Arc z) : D.idx z = 0 := by
  by_contra h0
  obtain ⟨h1, h2⟩ := idx_spec (Nat.pos_of_ne_zero h0)
  have hk := k_pos_of_I h1
  have hle : (D.idx z : ℝ) ≤ (D.I : ℝ) - 1 := by
    have : ((D.idx z + 1 : ℕ) : ℝ) ≤ D.I := by exact_mod_cast h1
    push_cast at this; linarith
  have h3 : ((D.I : ℝ) - 1) * D.alpha ≤ Real.pi / 2 := by
    rw [← I_alpha (D := D) hk]; exact mul_le_mul_of_nonneg_right (by linarith) (alpha_pos (D := D) hk).le
  have := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [Real.pi_pos, (grid_ang hk h1.le).1]) h3
    (mul_le_mul_of_nonneg_right hle (alpha_pos (D := D) hk).le)
  have h4 := h.2
  linarith

/-- **No robot on a grid point is taken for a leader, and it shows no code.** -/
theorem code_of_idx {z : ℝ × ℝ} (h : 0 < D.idx z) : ¬ D.Arc z ∧ D.code z = 0 := by
  refine ⟨fun h1 => h.ne' (idx_of_arc h1), ?_⟩
  by_contra h0
  have hc := code_lt (Nat.pos_of_ne_zero h0)
  obtain ⟨-, h2⟩ := code_spec (Nat.pos_of_ne_zero h0)
  obtain ⟨h3, h4⟩ := idx_spec h
  have hk := k_pos_of_I h3
  have h5 : Real.sin (D.idx z * D.alpha) = Real.sin (codeAng D (D.code z)) :=
    neg_inj.1 (h4.symm.trans h2)
  have h6 := sin_inj (grid_ang hk h3.le).1 (grid_ang hk h3.le).2 (codeAng_nonneg hk hc)
    (codeAng_mem hk hc).2.le h5
  have h7 := (codeAng_mem hk hc).1
  rw [← h6] at h7
  have h8 := lt_of_mul_lt_mul_right h7 (alpha_pos (D := D) hk).le
  have : ((D.idx z + 1 : ℕ) : ℝ) ≤ D.I := by exact_mod_cast h3
  push_cast at this; linarith

/-- **A command is read back**: index and target. -/
theorem mv_inj {i i' t t' : ℕ} (ht : t < D.M) (ht' : t' < D.M) (h : D.mv i t = D.mv i' t') :
    i = i' ∧ t = t' := by
  unfold View.mv at h
  have hi : i = i' := by
    rcases lt_trichotomy i i' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
    · exact h1
    · have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at this; omega
  subst hi
  exact ⟨rfl, by omega⟩

/-- Every command is one of the codes. -/
theorem mv_lt {i t : ℕ} (hi : i < D.I) (ht : t < D.M) : D.mv i t < D.G := by
  have := Nat.mul_le_mul_right D.M (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  unfold View.mv View.G; omega

/-- The first free slot of sector 1 is a grid point other than the lowest point. -/
theorem free_le (hk : 0 < m) (hn : 2 ≤ D.n) (s : ℝ) :
    1 ≤ D.freeSlot s 1 ∧ D.freeSlot s 1 < D.I := by
  have hI : D.n + 1 ≤ D.I := by
    unfold View.I
    calc D.n + 1 ≤ 2 * D.n * 1 := by omega
      _ ≤ 2 * D.n * m := Nat.mul_le_mul_left _ hk
  obtain ⟨t, ht1, ht2, hfree⟩ : ∃ t : ℕ, 1 ≤ t ∧ t ≤ D.n ∧
      ∀ o ∈ D.rest, o.1 ≠ D.grid s ((1 - 1) * (2 * D.n) + t) := by
    have hinj : Set.InjOn (fun t => (D.grid s t).2) (Finset.Icc 1 D.n) := by
      intro t ht t' ht' e
      have ht := Finset.mem_Icc.1 (Finset.mem_coe.1 ht)
      have ht' := Finset.mem_Icc.1 (Finset.mem_coe.1 ht')
      simp only [View.grid, polar, one_mul, neg_inj] at e
      exact grid_height_inj hk (by omega) (by omega) e
    have hr : D.rest.card < D.n := by
      refine Nat.lt_succ_of_le (Finset.card_le_card ?_)
      exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hc : (D.rest.image fun o => o.1.2).card <
        ((Finset.Icc 1 D.n).image fun t => (D.grid s t).2).card := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
      have := (Finset.card_image_le (s := D.rest) (f := fun o => o.1.2)).trans_lt hr
      omega
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨t, (Finset.mem_Icc.1 ht).1, (Finset.mem_Icc.1 ht).2,
      fun o ho e => hz' (Finset.mem_image.2 ⟨o, ho, ?_⟩)⟩
    rw [e]; simp
  have hex : ∃ t : ℕ, 1 ≤ t ∧ ∀ o ∈ D.rest, o.1 ≠ D.grid s ((1 - 1) * (2 * D.n) + t) :=
    ⟨t, ht1, hfree⟩
  have e : D.freeSlot s 1 = (1 - 1) * (2 * D.n) + Nat.find hex := by
    unfold View.freeSlot; rw [dite_eq_left hex]
  have h3 : Nat.find hex ≤ t := Nat.find_min' hex ⟨ht1, hfree⟩
  have h4 := (Nat.find_spec hex).1
  omega

/-- The points `lowPt` are on the signalling arc, in their half, and show nothing. -/
theorem lowPt_spec (hk : 0 < m) {s : ℝ} (hs : s = 1 ∨ s = -1) (t : ℕ) :
    D.Arc (D.lowPt s t) ∧ side (D.lowPt s t) = s ∧ D.code (D.lowPt s t) = 0 := by
  have ha := alpha_pos (D := D) hk
  have hG : (0 : ℝ) < (D.G : ℝ) + 1 := by positivity
  have hI : (1 : ℝ) ≤ D.I := by exact_mod_cast I_pos (D := D) hk
  have hIa := I_alpha (D := D) hk
  set d := D.alpha / (((D.G : ℝ) + 1) * ((t : ℝ) + 2)) with hd
  have hd0 : 0 < d := by positivity
  have hd1 : d < D.alpha / ((D.G : ℝ) + 1) := by
    rw [hd]
    refine div_lt_div_of_pos_left ha hG ?_
    have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    nlinarith
  have hd2 : D.alpha / ((D.G : ℝ) + 1) ≤ D.alpha :=
    div_le_self ha.le (by linarith [(Nat.cast_nonneg D.G : (0 : ℝ) ≤ D.G)])
  have h0 : 0 ≤ ((D.I : ℝ) - 1) * D.alpha := mul_nonneg (by linarith) ha.le
  have h1 : ((D.I : ℝ) - 1) * D.alpha < Real.pi / 2 - d := by rw [sub_mul, hIa]; linarith
  have hc : 0 < Real.cos (Real.pi / 2 - d) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  refine ⟨⟨by have := polar_sq hs (Real.pi / 2 - d) 1; rw [one_pow] at this; exact this, ?_⟩,
    side_polar hs hc, ?_⟩
  · have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) h1
    show -(1 * Real.sin (Real.pi / 2 - d)) < _
    linarith
  · by_contra h
    have hg := code_lt (Nat.pos_of_ne_zero h)
    obtain ⟨-, h2⟩ := code_spec (Nat.pos_of_ne_zero h)
    have h3 : Real.sin (Real.pi / 2 - d) = Real.sin (codeAng D (D.code (D.lowPt s t))) := by
      have : (D.lowPt s t).2 = -(1 * Real.sin (Real.pi / 2 - d)) := rfl
      rw [this, one_mul] at h2
      exact neg_inj.1 h2
    have h4 := sin_inj (by linarith) (by linarith) (codeAng_nonneg hk hg) (codeAng_mem hk hg).2.le h3
    unfold codeAng at h4
    have h5 : D.alpha / ((D.G : ℝ) + 1) ≤
        D.alpha * ((D.code (D.lowPt s t) : ℝ) + 1) / ((D.G : ℝ) + 1) := by
      refine div_le_div_of_nonneg_right ?_ hG.le
      nlinarith [(Nat.cast_nonneg (D.code (D.lowPt s t)) : (0 : ℝ) ≤ _)]
    linarith

/-! Two views with the same number of robots have the same grid and the same codes. -/

section Same

variable {D' : View m} (h : D.n = D'.n)
include h

theorem I_num : D.I = D'.I := by unfold View.I; rw [h]
theorem alpha_num : D.alpha = D'.alpha := by unfold View.alpha; rw [I_num h]
theorem M_num : D.M = D'.M := by unfold View.M; rw [I_num h]
theorem G_num : D.G = D'.G := by unfold View.G; rw [M_num h, I_num h]
theorem grid_num : D.grid = D'.grid := by funext s i; unfold View.grid; rw [alpha_num h]
theorem codePt_num : D.codePt = D'.codePt := by
  funext s i; unfold View.codePt; rw [alpha_num h, G_num h]
theorem mv_num : D.mv = D'.mv := by funext s i; unfold View.mv; rw [M_num h]
theorem arc_num : D.Arc = D'.Arc := by funext z; unfold View.Arc; rw [alpha_num h, I_num h]
theorem idx_num : D.idx = D'.idx := by funext z; unfold View.idx; simp only [alpha_num h, I_num h]
theorem code_num : D.code = D'.code := by funext z; unfold View.code; simp only [alpha_num h, G_num h]

end Same

theorem arc_refl {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : D.Arc (refl s z) ↔ D.Arc z := by
  unfold View.Arc OnC InnerPoint.refl
  rcases hs with rfl | rfl <;> simp
theorem code_refl {s : ℝ} (hs : s = 1 ∨ s = -1) (z : ℝ × ℝ) : D.code (refl s z) = D.code z := by
  unfold View.code InnerPoint.refl
  rcases hs with rfl | rfl <;> simp
theorem idx_refl (s : ℝ) (z : ℝ × ℝ) : D.idx (refl s z) = D.idx z := rfl
theorem refl_grid (s e : ℝ) (i : ℕ) : refl s (D.grid e i) = D.grid (s * e) i := refl_polar' _ _ _ _
theorem refl_codePt (s e : ℝ) (g : ℕ) : refl s (D.codePt e g) = D.codePt (s * e) g :=
  refl_polar' _ _ _ _

end Num

/-! ## The dynamics of stage 3, without geometry

`S i` is the half of robot `i` (`0` for the lowest point), `y i` its height, `O` the set of robots
that are no diameter robots, and `g r` the height of the grid point with index `r`. -/

section Pack

variable {n : ℕ} {O : Finset (Fin n)} {S y S' y' : Fin n → ℝ} {g : ℕ → ℝ} {A : Set (Fin n)}

/-- Distinct places on the semicircle, given by half and height. -/
structure Semi (O : Finset (Fin n)) (S y : Fin n → ℝ) : Prop where
  sgn : ∀ i ∈ O, S i = 1 ∨ S i = -1 ∨ S i = 0
  low : ∀ i ∈ O, S i = 0 → y i = -1
  high : ∀ i ∈ O, S i ≠ 0 → -1 < y i
  inj : ∀ i ∈ O, ∀ j ∈ O, S i = S j → y i = y j → i = j

/-- The rank of robot `i` in the half `e`, from the diameter robot on. -/
def Rk (O : Finset (Fin n)) (S y : Fin n → ℝ) (e : ℝ) (i : Fin n) : ℕ :=
  (O.filter fun j => S j = e ∧ y i < y j).card + 1

/-- Another robot is on the arc from robot `i` to the grid point of its rank. -/
def Blk (O : Finset (Fin n)) (S y : Fin n → ℝ) (g : ℕ → ℝ) (e : ℝ) (i : Fin n) : Prop :=
  ∃ j ∈ O, j ≠ i ∧ (S j = e ∨ S j = 0) ∧ min (g (Rk O S y e i)) (y i) ≤ y j ∧
    y j ≤ max (g (Rk O S y e i)) (y i)

/-- **One round of stage 3**: an active robot goes to the grid point of its rank, unless the arc is
occupied; the robot at the lowest point may choose either half. -/
def PStep (O : Finset (Fin n)) (g : ℕ → ℝ) (A : Set (Fin n)) (S y S' y' : Fin n → ℝ) : Prop :=
  ∀ i ∈ O, (S' i = S i ∧ y' i = y i ∧
      (i ∈ A → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (S i = e ∨ S i = 0) ∧ Blk O S y g e i)) ∨
    (i ∈ A ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (S i = e ∨ S i = 0) ∧ ¬ Blk O S y g e i ∧ S' i = e ∧
      y' i = g (Rk O S y e i))

/-- The robot is on the grid point of its rank. -/
def AtT (O : Finset (Fin n)) (S y : Fin n → ℝ) (g : ℕ → ℝ) (i : Fin n) : Prop :=
  S i ≠ 0 ∧ y i = g (Rk O S y (S i) i)

/-- The robot is not there, and its way is free. -/
def Free (O : Finset (Fin n)) (S y : Fin n → ℝ) (g : ℕ → ℝ) (i : Fin n) : Prop :=
  i ∈ O ∧ ¬ AtT O S y g i ∧ ∀ e : ℝ, (e = 1 ∨ e = -1) → (S i = e ∨ S i = 0) → ¬ Blk O S y g e i

theorem pm_ne {e : ℝ} (he : e = 1 ∨ e = -1) : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num

theorem rk_le {i : Fin n} (hi : i ∈ O) (e : ℝ) : Rk O S y e i ≤ n := by
  have h : (O.filter fun j => S j = e ∧ y i < y j) ⊂ O :=
    (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2
      ⟨i, hi, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩
  have h1 := Finset.card_lt_card h
  have h2 := O.card_le_univ
  rw [Fintype.card_fin] at h2
  unfold Rk; omega

theorem rk_lt {e : ℝ} {i j : Fin n} (hj : j ∈ O) (hS : S j = e) (h : y i < y j) :
    Rk O S y e j < Rk O S y e i := by
  refine Nat.succ_lt_succ (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2
    ⟨j, Finset.mem_filter.2 ⟨hj, hS, h⟩, fun h => lt_irrefl _ (Finset.mem_filter.1 h).2.2⟩))
  have := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨this.1, this.2.1, h.trans this.2.2⟩

variable (hg : ∀ r r', r < r' → r' ≤ n → g r' < g r) (hg1 : ∀ r ≤ n, -1 < g r)

/-- A robot of the half `e` stays in it. -/
theorem side_keep (hst : PStep O g A S y S' y') {i : Fin n} (hi : i ∈ O) (h : S i ≠ 0) :
    S' i = S i := by
  rcases hst i hi with h1 | ⟨-, e, he, h1, -, h2, -⟩
  · exact h1.1
  · rw [h2]; exact (h1.resolve_right h).symm

/-- Where a robot comes from. -/
theorem side_from (hst : PStep O g A S y S' y') {i : Fin n} (hi : i ∈ O) {e : ℝ}
    (h : S' i = e ∨ S' i = 0) : S i = e ∨ S i = 0 := by
  by_cases h0 : S i = 0
  · exact Or.inr h0
  · rw [side_keep hst hi h0] at h; exact h

/-- What a round does to a robot that is in the half `e` or at the lowest point afterwards. -/
theorem moved (hst : PStep O g A S y S' y') {i : Fin n} (hi : i ∈ O) {e : ℝ}
    (h : S' i = e ∨ S' i = 0) :
    y' i = y i ∨ (¬ Blk O S y g e i ∧ y' i = g (Rk O S y e i)) := by
  rcases hst i hi with h1 | ⟨-, e', he, h1, h3, h2, h4⟩
  · exact Or.inl h1.2.1
  · have : e' = e := by
      rcases h with h | h
      · rw [← h2, h]
      · exact absurd (h2.symm.trans h) (pm_ne he)
    subst this
    exact Or.inr ⟨h3, h4⟩

include hg in
/-- **The order in a half is kept.** -/
theorem order_keep (hst : PStep O g A S y S' y') {e : ℝ} (he : e = 1 ∨ e = -1) {i j : Fin n}
    (hi : i ∈ O) (hj : j ∈ O) (hSi : S' i = e ∨ S' i = 0) (hSj : S j = e) (h : y i < y j) :
    y' i < y' j := by
  have hne : i ≠ j := fun e => by rw [e] at h; exact lt_irrefl _ h
  have hSj' : S' j = e := by rw [side_keep hst hj (by rw [hSj]; exact pm_ne he), hSj]
  have hT := hg _ _ (rk_lt (i := i) hj hSj h) (rk_le hi e)
  have hSi0 := side_from hst hi hSi
  rcases moved hst hi hSi with h1 | ⟨h1, h2⟩ <;>
    rcases moved hst hj (Or.inl hSj') with h3 | ⟨h3, h4⟩
  · rw [h1, h3]; exact h
  · rw [h1, h4]
    by_contra h5
    exact h3 ⟨i, hi, hne, hSi0, (min_le_left _ _).trans (not_lt.1 h5), h.le.trans (le_max_right _ _)⟩
  · rw [h2, h3]
    by_contra h5
    exact h1 ⟨j, hj, hne.symm, Or.inl hSj, (min_le_right _ _).trans h.le,
      (not_lt.1 h5).trans (le_max_left _ _)⟩
  · rw [h2, h4]; exact hT

include hg in
/-- **The ranks are kept.** -/
theorem rk_keep (hS : Semi O S y) (hst : PStep O g A S y S' y') {e : ℝ} (he : e = 1 ∨ e = -1)
    {i : Fin n} (hi : i ∈ O) (hSi : S' i = e ∨ S' i = 0) : Rk O S' y' e i = Rk O S y e i := by
  have h0 := pm_ne he
  have hSi0 := side_from hst hi hSi
  unfold Rk
  congr 2
  refine Finset.filter_congr fun k hk => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩
  · have hki : k ≠ i := fun e => by rw [e] at h2; exact lt_irrefl _ h2
    rcases side_from hst hk (Or.inl h1) with h3 | h3
    · refine ⟨h3, ?_⟩
      rcases hSi0 with h4 | h4
      · rcases lt_trichotomy (y i) (y k) with h5 | h5 | h5
        · exact h5
        · exact absurd (hS.inj i hi k hk (h4.trans h3.symm) h5).symm hki
        · exact absurd (order_keep hg hst he hk hi (Or.inl h1) h4 h5) (not_lt.2 h2.le)
      · rw [hS.low i hi h4]; exact hS.high k hk (by rw [h3]; exact h0)
    · rcases hSi0 with h4 | h4
      · have h5 : y k < y i := by
          rw [hS.low k hk h3]; exact hS.high i hi (by rw [h4]; exact h0)
        exact absurd (order_keep hg hst he hk hi (Or.inl h1) h4 h5) (not_lt.2 h2.le)
      · exact absurd (hS.inj k hk i hi (h3.trans h4.symm)
          ((hS.low k hk h3).trans (hS.low i hi h4).symm)) hki
  · rw [side_keep hst hk (by rw [h1]; exact h0), h1]
  · exact order_keep hg hst he hi hk hSi h1 h2

include hg in
/-- A robot on the grid point of its rank stays there. -/
theorem atT_keep (hS : Semi O S y) (hst : PStep O g A S y S' y') {i : Fin n} (hi : i ∈ O)
    (h : AtT O S y g i) : AtT O S' y' g i := by
  have h1 := side_keep hst hi h.1
  have he : S i = 1 ∨ S i = -1 := by
    rcases hS.sgn i hi with h2 | h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2
    · exact absurd h2 h.1
  have h2 := rk_keep hg hS hst he hi (Or.inl h1)
  refine ⟨by rw [h1]; exact h.1, ?_⟩
  rw [h1, h2]
  rcases moved hst hi (Or.inl h1) with h3 | ⟨-, h3⟩
  · rw [h3]; exact h.2
  · exact h3

include hg in
/-- A robot with a free way arrives when it is active. -/
theorem free_active (hS : Semi O S y) (hst : PStep O g A S y S' y') {i : Fin n}
    (h : Free O S y g i) (hA : i ∈ A) : AtT O S' y' g i := by
  obtain ⟨hi, -, h2⟩ := h
  rcases hst i hi with h1 | ⟨-, e, he, h1, -, h3, h4⟩
  · obtain ⟨e, he, h3, h4⟩ := h1.2.2 hA
    exact absurd h4 (h2 e he h3)
  · refine ⟨by rw [h3]; exact pm_ne he, ?_⟩
    rw [h3, rk_keep hg hS hst he hi (Or.inl h3)]; exact h4

include hg in
/-- **A free way stays free** until the robot is active. -/
theorem free_keep (hS : Semi O S y) (hst : PStep O g A S y S' y') {i : Fin n}
    (h : Free O S y g i) (hA : i ∉ A) : Free O S' y' g i := by
  obtain ⟨hi, h1, h2⟩ := h
  obtain ⟨hSi, hyi⟩ : S' i = S i ∧ y' i = y i := by
    rcases hst i hi with h3 | h3
    · exact ⟨h3.1, h3.2.1⟩
    · exact absurd h3.1 hA
  have hrk : ∀ e : ℝ, (e = 1 ∨ e = -1) → (S i = e ∨ S i = 0) →
      Rk O S' y' e i = Rk O S y e i := fun e he h => rk_keep hg hS hst he hi (by rwa [hSi])
  refine ⟨hi, fun h3 => h1 ?_, fun e he h3 => ?_⟩
  · have h4 := h3.1
    rw [hSi] at h4
    have he : S i = 1 ∨ S i = -1 := by
      rcases hS.sgn i hi with h5 | h5 | h5
      · exact Or.inl h5
      · exact Or.inr h5
      · exact absurd h5 h4
    refine ⟨h4, ?_⟩
    rw [← hyi, h3.2, hSi, hrk _ he (Or.inl rfl)]
  · rw [hSi] at h3
    have hB := h2 e he h3
    rintro ⟨j, hj, hji, hSj, h4, h5⟩
    rw [hrk e he h3, hyi] at h4 h5
    have hSj0 := side_from hst hj hSj
    set T := g (Rk O S y e i) with hT
    -- the robot `j` was above both or below both
    rcases lt_or_ge (y j) (min T (y i)) with h6 | h6
    · -- below
      have h7 : y j < y i := h6.trans_le (min_le_right _ _)
      have h8 : y j < T := h6.trans_le (min_le_left _ _)
      have h9 : y' j < T := by
        rcases moved hst hj hSj with h10 | ⟨-, h10⟩
        · rw [h10]; exact h8
        · rw [h10]
          rcases h3 with h3 | h3
          · exact hg _ _ (rk_lt hi h3 h7) (rk_le hj e)
          · exact absurd h7 (not_lt.2 (by
              rw [hS.low i hi h3]
              by_cases h0 : S j = 0
              · exact (hS.low j hj h0).ge
              · exact (hS.high j hj h0).le))
      have h10 : y' j < y i := by
        rcases h3 with h3 | h3
        · have := order_keep hg hst he hj hi hSj h3 h7
          rwa [hyi] at this
        · exact absurd h7 (not_lt.2 (by
            rw [hS.low i hi h3]
            by_cases h0 : S j = 0
            · exact (hS.low j hj h0).ge
            · exact (hS.high j hj h0).le))
      exact absurd h4 (not_le.2 (lt_min h9 h10))
    · -- above
      have h7 : max T (y i) < y j := by
        by_contra h7
        exact hB ⟨j, hj, hji, hSj0, h6, not_lt.1 h7⟩
      have h8 := (le_max_right _ _).trans_lt h7
      have hje : S j = e := by
        rcases hSj0 with h | h
        · exact h
        · rw [hS.low j hj h] at h8
          rcases h3 with h3 | h3
          · exact absurd (hS.high i hi (by rw [h3]; exact pm_ne he)) (not_lt.2 h8.le)
          · rw [hS.low i hi h3] at h8; exact absurd h8 (lt_irrefl _)
      have h9 : T < y' j := by
        rcases moved hst hj hSj with h10 | ⟨-, h10⟩
        · rw [h10]; exact (le_max_left _ _).trans_lt h7
        · rw [h10]; exact hg _ _ (rk_lt hj hje h8) (rk_le hi e)
      have h10 : y i < y' j := by
        have := order_keep hg hst he hi hj (by rwa [hSi]) hje h8
        rwa [hyi] at this
      exact absurd h5 (not_le.2 (max_lt h9 h10))

include hg hg1 in
/-- **Some way is free** as long as some robot is not on the grid point of its rank: the topmost one
of those that go up, or else the lowest one of those that go down, or else the one at the lowest
point. -/
theorem exists_free (hS : Semi O S y) (h : ∃ i ∈ O, ¬ AtT O S y g i) : ∃ i, Free O S y g i := by
  -- blocking robots are never at the lowest point
  by_cases h1 : ∃ i ∈ O, S i ≠ 0 ∧ ¬ AtT O S y g i
  · by_cases h2 : ∃ i ∈ O, S i ≠ 0 ∧ y i < g (Rk O S y (S i) i)
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
        (O.filter fun i => S i ≠ 0 ∧ y i < g (Rk O S y (S i) i)) y
        (by obtain ⟨i, hi, h⟩ := h2; exact ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
      obtain ⟨hi, h0, h3⟩ := Finset.mem_filter.1 hi
      refine ⟨i, hi, fun h => h3.ne h.2, fun e he h4 => ?_⟩
      obtain rfl := h4.resolve_right h0
      rintro ⟨j, hj, hji, h5, h6, h7⟩
      rw [min_eq_right h3.le] at h6
      rw [max_eq_left h3.le] at h7
      have h8 : S j ≠ 0 := fun h => by
        rw [hS.low j hj h] at h6
        exact absurd (hS.high i hi h0) (not_lt.2 h6)
      have h5 := h5.resolve_right h8
      have h9 : y i < y j := lt_of_le_of_ne h6 fun e => hji (hS.inj i hi j hj h5.symm e).symm
      have h10 := hg _ _ (rk_lt (i := i) hj h5 h9) (rk_le hi _)
      refine absurd (hmax j (Finset.mem_filter.2 ⟨hj, h8, ?_⟩)) (not_le.2 h9)
      rw [h5]; exact h7.trans_lt h10
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
        (O.filter fun i => S i ≠ 0 ∧ ¬ AtT O S y g i) y
        (by obtain ⟨i, hi, h⟩ := h1; exact ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
      obtain ⟨hi, h0, h3⟩ := Finset.mem_filter.1 hi
      have h4 : g (Rk O S y (S i) i) < y i :=
        lt_of_le_of_ne (not_lt.1 fun h => h2 ⟨i, hi, h0, h⟩) fun e => h3 ⟨h0, e.symm⟩
      refine ⟨i, hi, h3, fun e he h5 => ?_⟩
      obtain rfl := h5.resolve_right h0
      rintro ⟨j, hj, hji, h5, h6, h7⟩
      rw [min_eq_left h4.le] at h6
      rw [max_eq_right h4.le] at h7
      have h8 : S j ≠ 0 := fun h => by
        rw [hS.low j hj h] at h6
        exact absurd (hg1 _ (rk_le hi (S i))) (not_lt.2 h6)
      have h5 := h5.resolve_right h8
      have h9 : y j < y i := lt_of_le_of_ne h7 fun e => hji (hS.inj j hj i hi h5 e)
      have h10 := hg _ _ (rk_lt (S := S) (e := S i) (i := j) hi rfl h9) (rk_le hj _)
      refine absurd (hmin j (Finset.mem_filter.2 ⟨hj, h8, fun h => ?_⟩)) (not_le.2 h9)
      have := h.2
      rw [h5] at this
      linarith
  · obtain ⟨i, hi, h2⟩ := h
    have h0 : S i = 0 := by_contra fun h => h1 ⟨i, hi, h, h2⟩
    refine ⟨i, hi, h2, fun e he _ => ?_⟩
    rintro ⟨j, hj, hji, h5, h6, h7⟩
    have h8 : S j ≠ 0 := fun h => hji
      (hS.inj j hj i hi (h.trans h0.symm) ((hS.low j hj h).trans (hS.low i hi h0).symm))
    have h5 := h5.resolve_right h8
    have h9 : AtT O S y g j := by_contra fun h => h1 ⟨j, hj, h8, h⟩
    have h10 : y i < y j := by rw [hS.low i hi h0]; exact hS.high j hj h8
    have h11 := hg _ _ (rk_lt (i := i) hj h5 h10) (rk_le hi _)
    have h12 := h9.2
    rw [h5] at h12
    rw [max_eq_left (by rw [hS.low i hi h0]; exact (hg1 _ (rk_le hi e)).le)] at h7
    linarith

/-- The robots that are not on the grid point of their rank. -/
def late (O : Finset (Fin n)) (g : ℕ → ℝ) (S y : Fin n → ℝ) : ℕ :=
  (O.filter fun i => ¬ AtT O S y g i).card

include hg hg1 in
/-- **In every epoch of stage 3 one more robot reaches the grid point of its rank.** -/
theorem late_epoch {σ : RoundSchedule (Fin n)} {S y : ℕ → Fin n → ℝ} {s u : ℕ}
    (hep : RoundEpoch σ s u) (hS : ∀ r, s ≤ r → r ≤ u → Semi O (S r) (y r))
    (hst : ∀ r, s ≤ r → r < u → PStep O g (σ r) (S r) (y r) (S (r + 1)) (y (r + 1)))
    (h : ∃ i ∈ O, ¬ AtT O (S s) (y s) g i) : late O g (S u) (y u) < late O g (S s) (y s) := by
  obtain ⟨i, hf⟩ := exists_free hg hg1 (hS s le_rfl hep.1) h
  have key : ∀ d, s + d ≤ u → late O g (S (s + d)) (y (s + d)) < late O g (S s) (y s) ∨
      (late O g (S (s + d)) (y (s + d)) ≤ late O g (S s) (y s) ∧ Free O (S (s + d)) (y (s + d)) g i ∧
        ∀ r, s ≤ r → r < s + d → i ∉ σ r) := by
    intro d
    induction d with
    | zero => intro _; exact Or.inr ⟨le_rfl, hf, fun r h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      have hS' := hS (s + d) (by omega) (by omega)
      have hst' := hst (s + d) (by omega) (by omega)
      have hsub : (O.filter fun i => ¬ AtT O (S (s + d + 1)) (y (s + d + 1)) g i) ⊆
          O.filter fun i => ¬ AtT O (S (s + d)) (y (s + d)) g i := fun k hk => by
        have := Finset.mem_filter.1 hk
        exact Finset.mem_filter.2 ⟨this.1, fun h => this.2 (atT_keep hg hS' hst' this.1 h)⟩
      have hle : late O g (S (s + d + 1)) (y (s + d + 1)) ≤ late O g (S (s + d)) (y (s + d)) :=
        Finset.card_le_card hsub
      rcases ih (by omega) with h1 | ⟨h1, h2, h3⟩
      · exact Or.inl (hle.trans_lt h1)
      · by_cases hA : i ∈ σ (s + d)
        · refine Or.inl (lt_of_lt_of_le (Finset.card_lt_card
            ((Finset.ssubset_iff_of_subset hsub).2 ⟨i, Finset.mem_filter.2 ⟨h2.1, h2.2.1⟩, fun h =>
              (Finset.mem_filter.1 h).2 (free_active hg hS' hst' h2 hA)⟩)) h1)
        · refine Or.inr ⟨hle.trans h1, free_keep hg hS' hst' h2 hA, fun r h4 h5 => ?_⟩
          rcases Nat.lt_or_ge r (s + d) with h6 | h6
          · exact h3 r h4 h6
          · rw [show r = s + d by omega]; exact hA
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hep.1
  obtain ⟨r, h1, h2, h3⟩ := hep.2 i
  rcases key d le_rfl with h4 | h4
  · exact h4
  · exact absurd h3 (h4.2.2 r h1 h2)

end Pack

/-! ## The view of a robot on the semicircle -/

section Views

variable {n m : ℕ} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b : Fin n}

theorem grid_lt {D : View m} (hk : 0 < m) (e e' : ℝ) {r r' : ℕ} (h : r < r') (h' : r' ≤ D.I) :
    (D.grid e r').2 < (D.grid e' r).2 := by
  have h1 := grid_ang (D := D) hk h'
  have h2 := grid_ang (D := D) hk (h.le.trans h')
  have h3 : (r : ℝ) * D.alpha < r' * D.alpha :=
    mul_lt_mul_of_pos_right (by exact_mod_cast h) (alpha_pos hk)
  have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h1.2 h3
  show -(1 * Real.sin _) < -(1 * Real.sin _)
  linarith

theorem grid_bottom {D : View m} (hk : 0 < m) (e : ℝ) : (D.grid e D.I).2 = -1 := by
  show -(1 * Real.sin _) = -1
  rw [I_alpha hk, Real.sin_pi_div_two, one_mul]

theorem grid_top {D : View m} (e : ℝ) : (D.grid e 0).2 = 0 := by
  show -(1 * Real.sin _) = 0
  simp

theorem grid_onC {D : View m} {e : ℝ} (he : e = 1 ∨ e = -1) (r : ℕ) : OnC (D.grid e r) := by
  have := polar_sq he (r * D.alpha) 1; rw [one_pow] at this; exact this

/-- Places on the semicircle: both ends of the diameter, all others below it, no two at one point, and
every colour on two robots. -/
structure SemiWorld (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b : Fin n) : Prop
    extends UnitWorld w col a b where
  onC : ∀ i, OnC (w i)

/-- The robots that are no diameter robots. -/
def body (a b : Fin n) : Finset (Fin n) := Finset.univ.filter fun j => j ≠ a ∧ j ≠ b

theorem mem_body {j : Fin n} : j ∈ body a b ↔ j ≠ a ∧ j ≠ b := by simp [body]

theorem side_zero {z : ℝ × ℝ} : side z = 0 ↔ z.1 = 0 := by
  constructor
  · intro h
    by_contra h0
    rcases side_pm h0 with h1 | h1 <;> rw [h1] at h <;> norm_num at h
  · intro h; unfold side; simp [h]

/-- A place on the circle is given by its half and its height. -/
theorem place_eq {z z' : ℝ × ℝ} (h : OnC z) (h' : OnC z') (hs : side z = side z') (hy : z.2 = z'.2) :
    z = z' := by
  refine Prod.ext ?_ hy
  have h1 : z.1 ^ 2 = z'.1 ^ 2 := by unfold OnC at h h'; rw [hy] at h; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
  · exact h2
  · have h3 : side z = -side z' := by
      have := side_refl (s := -1) (Or.inr rfl) z'
      rw [neg_one_mul] at this
      rw [← this]
      have e : z = refl (-1) z' := Prod.ext (by simp [InnerPoint.refl, h2]) hy
      rw [e]
    have h4 : side z = 0 := by linarith
    rw [side_zero.1 h4, side_zero.1 (hs ▸ h4)]

theorem semi_of (H : SemiWorld w col a b) :
    Semi (body a b) (fun j => side (w j)) fun j => (w j).2 where
  sgn i _ := by
    by_cases h : (w i).1 = 0
    · exact Or.inr (Or.inr (side_zero.2 h))
    · rcases side_pm h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  low i hi h := by
    have h1 := H.onC i
    have h2 := H.below i (mem_body.1 hi).1 (mem_body.1 hi).2
    unfold OnC at h1
    rw [side_zero.1 h] at h1
    show (w i).2 = -1
    nlinarith
  high i hi h := by
    have h1 := H.onC i
    have h2 := H.below i (mem_body.1 hi).1 (mem_body.1 hi).2
    have h3 : 0 < (w i).1 ^ 2 := by
      have : (w i).1 ≠ 0 := fun h0 => h (side_zero.2 h0)
      positivity
    unfold OnC at h1
    show -1 < (w i).2
    nlinarith
  inj i _ j _ hs hy := H.inj (place_eq (H.onC i) (H.onC j) hs hy)

/-- The view of robot `i` with all robots in sight, in a frame of sign `s`. -/
def rv (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (s : ℝ) (i : Fin n) : View m :=
  ⟨(InnerPoint.viewIn w col s i).me, (InnerPoint.viewIn w col s i).seen⟩

/-- Every present colour is seen, and there are two. -/
theorem rv_k (H : SemiWorld w col a b) (h2 : ∃ i j, col i ≠ col j) (s : ℝ) (i : Fin n) :
    1 < (rv w col s i).k := by
  have : (rv w col s i).k = (Finset.univ.image col).card := InnerPoint.viewIn_k H.toUnitWorld s i
  rw [this]
  obtain ⟨x, y, h⟩ := h2
  exact Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ x), _,
    Finset.mem_image_of_mem _ (Finset.mem_univ y), h⟩

variable (H : SemiWorld w col a b) {s : ℝ} (hs : s = 1 ∨ s = -1) {i : Fin n} {R : View m}
  (hR : R.n = n)
include H hs

theorem rv_n (i : Fin n) : (rv w col s i).n = n := InnerPoint.viewIn_n H.toUnitWorld hs i

theorem rv_others {o : (ℝ × ℝ) × Fin m} : o ∈ (rv w col s i).others ↔
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ o = (refl s (w j), col j) :=
  InnerPoint.mem_others H.toUnitWorld hs

include hR

theorem rv_same (i : Fin n) : (rv w col s i).n = R.n := (rv_n H hs i).trans hR.symm

theorem rv_arc (j : Fin n) : (rv w col s i).Arc (refl s (w j)) ↔ R.Arc (w j) := by
  rw [arc_num (rv_same H hs hR i), arc_refl hs]

theorem rv_arcs {o : (ℝ × ℝ) × Fin m} : o ∈ (rv w col s i).arcs ↔
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ R.Arc (w j) ∧ o = (refl s (w j), col j) := by
  unfold View.arcs
  rw [Finset.mem_filter, rv_others H hs]
  constructor
  · rintro ⟨⟨j, h1, h2, h3, rfl⟩, h4⟩
    exact ⟨j, h1, h2, h3, (rv_arc H hs hR j).1 h4, rfl⟩
  · rintro ⟨j, h1, h2, h3, h4, rfl⟩
    exact ⟨⟨j, h1, h2, h3, rfl⟩, (rv_arc H hs hR j).2 h4⟩

theorem rv_rest {o : (ℝ × ℝ) × Fin m} : o ∈ (rv w col s i).rest ↔
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ ¬ R.Arc (w j) ∧ o = (refl s (w j), col j) := by
  unfold View.rest
  rw [Finset.mem_filter, rv_others H hs]
  constructor
  · rintro ⟨⟨j, h1, h2, h3, rfl⟩, h4⟩
    exact ⟨j, h1, h2, h3, fun h => h4 ((rv_arc H hs hR j).2 h), rfl⟩
  · rintro ⟨j, h1, h2, h3, h4, rfl⟩
    exact ⟨⟨j, h1, h2, h3, rfl⟩, fun h => h4 ((rv_arc H hs hR j).1 h)⟩

omit hR in
theorem onC_refl (j : Fin n) : OnC (refl s (w j)) := by
  have := H.onC j
  unfold OnC InnerPoint.refl at *
  rcases hs with rfl | rfl <;> simpa using this

theorem rv_onW {o : (ℝ × ℝ) × Fin m} : o ∈ (rv w col s i).onW ↔
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ ¬ R.Arc (w j) ∧ o = (refl s (w j), col j) := by
  unfold View.onW
  rw [Finset.mem_filter, rv_rest H hs hR]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨j, -, -, -, -, rfl⟩ := h
  exact onC_refl H hs j

omit hR in
theorem rv_inner : (rv w col s i).inner = ∅ := by
  unfold View.inner
  refine Finset.filter_eq_empty_iff.2 fun o ho => not_not.2 ?_
  obtain ⟨j, -, -, -, rfl⟩ := (rv_others H hs).1 (Finset.mem_filter.1 ho).1
  exact onC_refl H hs j

omit H hs hR in
/-- **The grid test, without an observer**: every robot below the diameter is a leader or on a grid
point, and two leaders are in different halves. -/
def GW (R : View m) (w : Fin n → ℝ × ℝ) (a b : Fin n) : Prop :=
  (∀ j j', j ≠ a → j ≠ b → j' ≠ a → j' ≠ b → j ≠ j' → R.Arc (w j) → R.Arc (w j') →
    side (w j) * side (w j') = -1) ∧
  ∀ j, j ≠ a → j ≠ b → R.Arc (w j) ∨ 0 < R.idx (w j)

omit H hs hR in
theorem no_three {x y z : ℝ} (h1 : x * y = -1) (h2 : x * z = -1) (h3 : y * z = -1) : False := by
  have : (x * y) * (x * z) = x ^ 2 * (y * z) := by ring
  rw [h1, h2, h3] at this
  nlinarith [sq_nonneg x]

omit H hR in
theorem side_mul (z z' : ℝ × ℝ) : side (refl s z) * side (refl s z') = side z * side z' := by
  rw [side_refl hs, side_refl hs]
  rcases hs with rfl | rfl <;> ring

/-- **All robots agree on the grid test**, whatever their frames, since all are in sight. -/
theorem gridOK_iff (ha : i ≠ a) (hb : i ≠ b) : (rv w col s i).GridOK ↔ GW R w a b := by
  have hme : (rv w col s i).me = refl s (w i) := rfl
  have hidx : ∀ j, (rv w col s i).idx (refl s (w j)) = R.idx (w j) := fun j => by
    rw [idx_num (rv_same H hs hR i)]; rfl
  have hinj : ∀ {j j' : Fin n}, (refl s (w j), col j) = (refl s (w j'), col j') → j = j' :=
    fun h => H.inj (InnerPoint.refl_inj hs (congrArg Prod.fst h))
  constructor
  · rintro ⟨hA, hW, hM⟩
    constructor
    · intro j j' h1 h2 h3 h4 hne h5 h6
      rw [← side_mul hs]
      rcases hA with ⟨h7, h8⟩ | ⟨h7, h8⟩
      · -- the observer is a leader
        have key : ∀ x, x ≠ i → x ≠ a → x ≠ b → R.Arc (w x) →
            side (refl s (w x)) * side (refl s (w i)) = -1 := by
          intro x hx hxa hxb hxA
          have hm := (rv_arcs H hs hR).2 ⟨x, hx, hxa, hxb, hxA, rfl⟩
          rcases h8 with h8 | ⟨o, h8, h9⟩
          · rw [h8] at hm; exact absurd hm (Finset.notMem_empty _)
          · rw [h8, Finset.mem_singleton] at hm; rw [← hm] at h9; exact h9
        by_cases e : j = i
        · subst e; rw [mul_comm]; exact key j' hne.symm h3 h4 h6
        by_cases e' : j' = i
        · subst e'; exact key j hne h1 h2 h5
        exfalso
        have hm := (rv_arcs H hs hR).2 ⟨j, e, h1, h2, h5, rfl⟩
        have hm' := (rv_arcs H hs hR).2 ⟨j', e', h3, h4, h6, rfl⟩
        rcases h8 with h8 | ⟨o, h8, h9⟩
        · rw [h8] at hm; exact absurd hm (Finset.notMem_empty _)
        · rw [h8, Finset.mem_singleton] at hm hm'
          exact hne (hinj (hm.trans hm'.symm))
      · rw [hme, rv_arc H hs hR] at h7
        have hm := (rv_arcs H hs hR).2
          ⟨j, fun e : j = i => h7 (e ▸ h5), h1, h2, h5, rfl⟩
        have hm' := (rv_arcs H hs hR).2
          ⟨j', fun e : j' = i => h7 (e ▸ h6), h3, h4, h6, rfl⟩
        rcases h8 with h8 | ⟨o, o', h8, h9⟩
        · exact absurd (hinj (Finset.card_le_one.1 h8 _ hm _ hm')) hne
        · rw [h8, Finset.mem_insert, Finset.mem_singleton] at hm hm'
          rcases hm with hm | hm <;> rcases hm' with hm' | hm'
          · exact absurd (hinj (hm.trans hm'.symm)) hne
          · rw [← hm, ← hm'] at h9; exact h9
          · rw [← hm, ← hm', mul_comm] at h9; exact h9
          · exact absurd (hinj (hm.trans hm'.symm)) hne
    · intro j h1 h2
      by_contra h
      rw [not_or] at h
      by_cases e : j = i
      · subst e
        refine h.2 ?_
        rw [← hidx j]
        exact hM (onC_refl H hs j) (fun h' => h.1 ((rv_arc H hs hR j).1 h'))
      · refine h.2 ?_
        rw [← hidx j]
        exact hW _ ((rv_onW H hs hR).2 ⟨j, e, h1, h2, h.1, rfl⟩)
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · by_cases h3 : R.Arc (w i)
      · refine Or.inl ⟨(rv_arc H hs hR i).2 h3, ?_⟩
        rcases Finset.eq_empty_or_nonempty (rv w col s i).arcs with h4 | ⟨o, ho⟩
        · exact Or.inl h4
        · obtain ⟨j, hj, hja, hjb, hjA, rfl⟩ := (rv_arcs H hs hR).1 ho
          refine Or.inr ⟨_, Finset.eq_singleton_iff_unique_mem.2 ⟨ho, fun o' ho' => ?_⟩, ?_⟩
          · obtain ⟨j', hj', hja', hjb', hjA', rfl⟩ := (rv_arcs H hs hR).1 ho'
            by_cases e : j = j'
            · rw [e]
            · exact (no_three (h1 i j ha hb hja hjb hj.symm h3 hjA)
                (h1 i j' ha hb hja' hjb' hj'.symm h3 hjA')
                (h1 j j' hja hjb hja' hjb' e hjA hjA')).elim
          · show side (refl s (w j)) * side (refl s (w i)) = -1
            rw [side_mul hs]; exact h1 j i hja hjb ha hb hj hjA h3
      · refine Or.inr ⟨fun h => h3 ((rv_arc H hs hR i).1 h), ?_⟩
        by_cases h4 : (rv w col s i).arcs.card ≤ 1
        · exact Or.inl h4
        · obtain ⟨o, ho, o', ho', hne⟩ := Finset.one_lt_card.1 (not_le.1 h4)
          have ho0 := ho
          have ho0' := ho'
          obtain ⟨j, hj, hja, hjb, hjA, rfl⟩ := (rv_arcs H hs hR).1 ho
          obtain ⟨j', hj', hja', hjb', hjA', rfl⟩ := (rv_arcs H hs hR).1 ho'
          have hjj : j ≠ j' := fun e => hne (by rw [e])
          have h5 := h1 j j' hja hjb hja' hjb' hjj hjA hjA'
          refine Or.inr ⟨(refl s (w j), col j), (refl s (w j'), col j'), Finset.Subset.antisymm (fun o'' ho'' => ?_) ?_, ?_⟩
          · obtain ⟨x, hx, hxa, hxb, hxA, rfl⟩ := (rv_arcs H hs hR).1 ho''
            by_cases e : x = j
            · rw [e]; exact Finset.mem_insert_self _ _
            by_cases e' : x = j'
            · rw [e']; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact (no_three h5 (h1 j x hja hjb hxa hxb (Ne.symm e) hjA hxA)
              (h1 j' x hja' hjb' hxa hxb (Ne.symm e') hjA' hxA)).elim
          · intro o'' ho''
            rcases Finset.mem_insert.1 ho'' with e | e
            · rw [e]; exact ho0
            · rw [Finset.mem_singleton.1 e]; exact ho0'
          · show side (refl s (w j)) * side (refl s (w j')) = -1
            rw [side_mul hs]; exact h5
    · intro o ho
      obtain ⟨j, hj, hja, hjb, hjA, rfl⟩ := (rv_onW H hs hR).1 ho
      show 0 < (rv w col s i).idx (refl s (w j))
      rw [hidx j]; exact (h2 j hja hjb).resolve_left hjA
    · intro _ h
      show 0 < (rv w col s i).idx (refl s (w i))
      rw [hidx i]
      exact (h2 i ha hb).resolve_left fun h' => h ((rv_arc H hs hR i).2 h')

/-- **What a robot does in stage 3**, seen from outside. -/
theorem pack_rv (ha : i ≠ a) (hb : i ≠ b) : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
    (side (w i) = e ∨ side (w i) = 0) ∧
    ((Blk (body a b) (fun j => side (w j)) (fun j => (w j).2) (fun r => (R.grid 1 r).2) e i ∧
        (rv w col s i).pack = .stay) ∨
      (¬ Blk (body a b) (fun j => side (w j)) (fun j => (w j).2) (fun r => (R.grid 1 r).2) e i ∧
        (rv w col s i).pack = .go (refl s
          (R.grid e (Rk (body a b) (fun j => side (w j)) (fun j => (w j).2) e i))))) := by
  set D := rv w col s i with hD
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs0 : s ≠ 0 := pm_ne hs
  have hS := semi_of H
  have hi : i ∈ body a b := mem_body.2 ⟨ha, hb⟩
  have hown := ownSide_pm (refl s (w i))
  have hme : D.me = refl s (w i) := rfl
  set e := s * ownSide (refl s (w i)) with he
  have he1 : e = 1 ∨ e = -1 := by
    rcases hs with h | h <;> rcases hown with h' | h' <;> rw [he, h', h] <;> norm_num
  have hside : side (w i) = e ∨ side (w i) = 0 := by
    by_cases h0 : side (refl s (w i)) = 0
    · right
      rw [side_refl hs] at h0
      exact (mul_eq_zero.1 h0).resolve_left hs0
    · left
      rw [he]; unfold ownSide
      rw [ite_eq_right h0, side_refl hs, ← mul_assoc, hss, one_mul]
  have hhalf : ∀ o, o ∈ D.half ↔ ∃ j ∈ body a b, j ≠ i ∧ (side (w j) = e ∨ side (w j) = 0) ∧
      o = (refl s (w j), col j) := by
    intro o
    unfold View.half
    rw [Finset.mem_filter, rv_others H hs]
    have h1 : ∀ j, side (refl s (w j)) = ownSide D.me ↔ side (w j) = e := fun j => by
      rw [side_refl hs, hme, he]
      constructor
      · intro h; rw [← h, ← mul_assoc, hss, one_mul]
      · intro h; rw [h, ← mul_assoc, hss, one_mul]
    constructor
    · rintro ⟨⟨j, h2, h3, h4, rfl⟩, h5⟩
      refine ⟨j, mem_body.2 ⟨h3, h4⟩, h2, ?_, rfl⟩
      rcases h5 with h5 | h5
      · exact Or.inl ((h1 j).1 h5)
      · have := h5.1
        rw [side_refl hs] at this
        exact Or.inr ((mul_eq_zero.1 this).resolve_left hs0)
    · rintro ⟨j, h3, h2, h5, rfl⟩
      refine ⟨⟨j, h2, (mem_body.1 h3).1, (mem_body.1 h3).2, rfl⟩, ?_⟩
      rcases h5 with h5 | h5
      · exact Or.inl ((h1 j).2 h5)
      · refine Or.inr ⟨by show side (refl s (w j)) = 0; rw [side_refl hs, h5, mul_zero], ?_⟩
        rw [hme, side_refl hs]
        refine mul_ne_zero hs0 fun h6 => h2 ?_
        exact hS.inj j h3 i hi (h5.trans h6.symm) ((hS.low j h3 h5).trans (hS.low i hi h6).symm)
  have hcard : (D.half.filter fun o => D.me.2 < o.1.2).card + 1 =
      Rk (body a b) (fun j => side (w j)) (fun j => (w j).2) e i := by
    unfold Rk
    congr 1
    have : (D.half.filter fun o => D.me.2 < o.1.2) =
        ((body a b).filter fun j => side (w j) = e ∧ (w i).2 < (w j).2).image
          fun j => (refl s (w j), col j) := by
      ext o
      rw [Finset.mem_filter, hhalf, Finset.mem_image]
      constructor
      · rintro ⟨⟨j, h1, h2, h3, rfl⟩, h4⟩
        have h4 : (w i).2 < (w j).2 := h4
        refine ⟨j, Finset.mem_filter.2 ⟨h1, h3.resolve_right fun h5 => ?_, h4⟩, rfl⟩
        have h6 : (w j).2 = -1 := hS.low j h1 h5
        by_cases h7 : side (w i) = 0
        · have h8 : (w i).2 = -1 := hS.low i hi h7
          linarith
        · have h8 : -1 < (w i).2 := hS.high i hi h7
          linarith
      · rintro ⟨j, h1, rfl⟩
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 h1
        exact ⟨⟨j, h1, fun h => by rw [h] at h3; exact lt_irrefl _ h3, Or.inl h2, rfl⟩, h3⟩
    rw [this, Finset.card_image_of_injective _
      fun j j' h => H.inj (InnerPoint.refl_inj hs (congrArg Prod.fst h))]
  have hpt : D.packPt = refl s
      (R.grid e (Rk (body a b) (fun j => side (w j)) (fun j => (w j).2) e i)) := by
    unfold View.packPt
    rw [hcard, refl_grid, he, ← mul_assoc, hss, one_mul, grid_num (rv_same H hs hR i), hme]
  refine ⟨e, he1, hside, ?_⟩
  have hiff : (∃ o ∈ D.half, min D.packPt.2 D.me.2 ≤ o.1.2 ∧ o.1.2 ≤ max D.packPt.2 D.me.2) ↔
      Blk (body a b) (fun j => side (w j)) (fun j => (w j).2) (fun r => (R.grid 1 r).2) e i := by
    rw [hpt]
    constructor
    · rintro ⟨o, ho, h1, h2⟩
      obtain ⟨j, h3, h4, h5, rfl⟩ := (hhalf o).1 ho
      exact ⟨j, h3, h4, h5, h1, h2⟩
    · rintro ⟨j, h3, h4, h5, h1, h2⟩
      exact ⟨_, (hhalf _).2 ⟨j, h3, h4, h5, rfl⟩, h1, h2⟩
  by_cases hB : Blk (body a b) (fun j => side (w j)) (fun j => (w j).2) (fun r => (R.grid 1 r).2) e i
  · refine Or.inl ⟨hB, ?_⟩
    unfold View.pack; rw [ite_eq_left (hiff.2 hB)]
  · refine Or.inr ⟨hB, ?_⟩
    unfold View.pack; rw [ite_eq_right (mt hiff.1 hB), hpt]

/-! ### Unequal ends: commands to jump -/

omit H hs hR in
/-- The diameter robot on the side `e`. -/
def endI (a b : Fin n) (e : ℝ) : Fin n := if 0 < e then b else a

omit H hs hR in
/-- The target a leader has to name for robot `j`: jump over the end of the own half if the other
end has its colour, over the other end otherwise. -/
def tgt (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b j : Fin n) : ℕ :=
  if col j = col (endI a b (-side (w j))) then R.I + 1 else R.I + 2

omit H hs hR in
/-- The robot has the colour of a diameter robot. -/
def EndCol (col : Fin n → Fin m) (a b j : Fin n) : Prop := col j = col a ∨ col j = col b

omit H hs hR in
/-- The diameter robot on the side `e` has the smaller colour. -/
def SmallS (col : Fin n → Fin m) (a b : Fin n) (e : ℝ) : Prop :=
  col (endI a b e) < col (endI a b (-e))

omit H hs hR in
theorem tgt_mem (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b j : Fin n) :
    R.I < tgt R w col a b j ∧ tgt R w col a b j < R.M := by
  unfold tgt View.M; split_ifs <;> omega

omit H hs hR in
theorem endCol_iff {e : ℝ} (he : e = 1 ∨ e = -1) {j : Fin n} :
    EndCol col a b j ↔ col j = col (endI a b (-e)) ∨ col j = col (endI a b e) := by
  unfold EndCol endI
  rcases he with rfl | rfl <;> norm_num [or_comm]

omit hR in
theorem rv_end {e : ℝ} (he : e = 1 ∨ e = -1) (ha : i ≠ a) (hb : i ≠ b) (c : Fin m) :
    (endAt e, c) ∈ (rv w col s i).seen ↔ c = col (endI a b (s * e)) :=
  Codes.mem_end H.toUnitWorld hs he ha hb c

omit hR in
theorem rv_sameEnds (hab : col a ≠ col b) (ha : i ≠ a) (hb : i ≠ b) :
    ¬ (rv w col s i).SameEnds := fun h =>
  hab ((Codes.sameEnds_iff H.toUnitWorld hs ha hb).1 h)

omit hR in
theorem rv_not_legit (hab : col a ≠ col b) (ha : i ≠ a) (hb : i ≠ b) : ¬ (rv w col s i).Legit :=
  fun h => rv_sameEnds H hs hab ha hb h.1.1.2.1

omit H hR in
theorem ss_mul (x : ℝ) : s * (s * x) = x := by rcases hs with rfl | rfl <;> ring

omit hR in
theorem rv_smaller (ha : i ≠ a) (hb : i ≠ b) (h0 : side (w i) = 1 ∨ side (w i) = -1) :
    (rv w col s i).SmallerEnd (side (rv w col s i).me) ↔ SmallS col a b (side (w i)) := by
  have hme : side (rv w col s i).me = s * side (w i) := side_refl hs _
  have h1 : s * side (w i) = 1 ∨ s * side (w i) = -1 := by
    rcases hs with h | h <;> rcases h0 with h' | h' <;> rw [h, h'] <;> norm_num
  rw [hme]
  refine (Codes.smallerEnd_iff H.toUnitWorld hs h1 ha hb).trans ?_
  rw [ss_mul hs]
  unfold SmallS endI
  rcases h0 with h' | h' <;> rw [h'] <;> norm_num

omit H hs hR in
/-- A robot on a grid point is off the axis. -/
theorem side_of_idx (hC : OnC (w i)) (h : 0 < R.idx (w i)) : side (w i) = 1 ∨ side (w i) = -1 :=
  side_pm (grid_off_axis hC h)

omit H hs hR in
theorem side_of_grid (hC : OnC (w i)) (h : 0 < R.idx (w i)) :
    w i = R.grid (side (w i)) (R.idx (w i)) := by
  have h1 := idx_spec h
  have h2 := side_of_idx hC h
  refine place_eq hC (grid_onC h2 _) (side_grid h2 h1.1).symm ?_
  rw [h1.2]; show _ = -(1 * Real.sin _); rw [one_mul]

theorem colAt_rv {j : Fin n} (hj : j ≠ i) (ha : j ≠ a) (hb : j ≠ b) (hA : ¬ R.Arc (w j)) :
    (rv w col s i).colAt (refl s (w j)) = some (col j) := by
  have hex : ∃ c, (refl s (w j), c) ∈ (rv w col s i).rest :=
    ⟨_, (rv_rest H hs hR).2 ⟨j, hj, ha, hb, hA, rfl⟩⟩
  unfold View.colAt
  rw [dite_eq_left hex]
  obtain ⟨j', -, -, -, -, h⟩ := (rv_rest H hs hR).1 hex.choose_spec
  have h1 := H.inj (InnerPoint.refl_inj hs (congrArg Prod.fst h))
  rw [show hex.choose = col j' from congrArg Prod.snd h, ← h1]

/-- **The command for robot `j`.** -/
theorem task_rv (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {j : Fin n} (hj : j ≠ i)
    (ha : j ≠ a) (hb : j ≠ b) (hA : ¬ R.Arc (w j)) (h0 : 0 < R.idx (w j)) :
    (rv w col s i).task (s * side (w j)) (R.idx (w j)) =
      if EndCol col a b j then R.mv (R.idx (w j)) (tgt R w col a b j) else 0 := by
  have h1 := side_of_idx (H.onC j) h0
  have hse : s * side (w j) = 1 ∨ s * side (w j) = -1 := by
    rcases hs with h | h <;> rcases h1 with h' | h' <;> rw [h, h'] <;> norm_num
  have hse' : -(s * side (w j)) = 1 ∨ -(s * side (w j)) = -1 := by
    rcases hse with h | h <;> rw [h] <;> norm_num
  have hg : (rv w col s i).grid (s * side (w j)) (R.idx (w j)) = refl s (w j) := by
    rw [grid_num (rv_same H hs hR i), ← refl_grid, ← side_of_grid (H.onC j) h0]
  have e1 : (endAt (-(s * side (w j))), col j) ∈ (rv w col s i).seen ↔
      col j = col (endI a b (-side (w j))) := by
    rw [rv_end H hs hse' hia hib, mul_neg, ss_mul hs]
  have e2 : (endAt (s * side (w j)), col j) ∈ (rv w col s i).seen ↔
      col j = col (endI a b (side (w j))) := by
    rw [rv_end H hs hse hia hib, ss_mul hs]
  unfold View.task
  rw [hg, colAt_rv H hs hR hj ha hb hA]
  simp only
  rw [ite_eq_right (rv_sameEnds H hs hab hia hib), mv_num (rv_same H hs hR i),
    I_num (rv_same H hs hR i)]
  simp only [e1, e2, endCol_iff h1]
  unfold tgt
  by_cases h2 : col j = col (endI a b (-side (w j)))
  · simp [h2]
  · by_cases h3 : col j = col (endI a b (side (w j)))
    · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_left (Or.inr h3), ite_eq_right h2]
    · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right (not_or.2 ⟨h2, h3⟩)]

/-- A command is always for a robot with the colour of an end. -/
theorem task_from (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {e : ℝ} (he : e = 1 ∨ e = -1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < R.I) (h : 0 < (rv w col s i).task e k) :
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ ¬ R.Arc (w j) ∧ side (w j) = s * e ∧ R.idx (w j) = k ∧
      EndCol col a b j ∧ (rv w col s i).task e k = R.mv k (tgt R w col a b j) := by
  rcases hc : (rv w col s i).colAt ((rv w col s i).grid e k) with _ | c
  · unfold View.task at h; rw [hc] at h; exact absurd h (lt_irrefl _)
  · have hm : ((rv w col s i).grid e k, c) ∈ (rv w col s i).rest := by
      unfold View.colAt at hc
      split_ifs at hc with hex
      rw [← Option.some.inj hc]; exact hex.choose_spec
    obtain ⟨j, h1, h2, h3, h4, h5⟩ := (rv_rest H hs hR).1 hm
    have h6 : (rv w col s i).grid e k = refl s (w j) := congrArg Prod.fst h5
    rw [grid_num (rv_same H hs hR i)] at h6
    have h7 : R.idx (w j) = k := by
      have : R.idx (refl s (w j)) = R.idx (w j) := rfl
      rw [← this, ← h6]; exact idx_grid e hk1 hk
    have h8 : side (w j) = s * e := by
      have := congrArg side h6
      rw [side_grid he hk, side_refl hs] at this
      rw [this, ss_mul hs]
    have h9 := task_rv H hs hR hab hia hib h1 h2 h3 h4 (by omega)
    rw [h8, ss_mul hs, h7] at h9
    by_cases h10 : EndCol col a b j
    · rw [ite_eq_left h10] at h9
      exact ⟨j, h1, h2, h3, h4, h8, h7, h10, h9⟩
    · rw [ite_eq_right h10] at h9; omega

/-- **Who can be commanded**: exactly the robots with the colour of an end. -/
theorem canCmd_rv (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {two : Prop} (h2 : ¬ two)
    {j : Fin n} (hj : j ≠ i) (ha : j ≠ a) (hb : j ≠ b) (hA : ¬ R.Arc (w j)) (h0 : 0 < R.idx (w j))
    (hc : EndCol col a b j) : (rv w col s i).CanCmd two (s * side (w j)) (R.idx (w j)) := by
  have h1 := side_of_idx (H.onC j) h0
  refine ⟨h0, by rw [I_num (rv_same H hs hR i)]; exact (idx_spec h0).1, ?_, fun h => absurd h h2, ?_⟩
  · rcases hs with h | h <;> rcases h1 with h' | h' <;> rw [h, h'] <;> norm_num
  · rw [task_rv H hs hR hab hia hib hj ha hb hA h0, ite_eq_left hc]
    unfold View.mv; omega

/-- **A command that is still right is kept.** -/
theorem keep_rv (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {two : Prop} (h2 : ¬ two)
    (hiA : R.Arc (w i)) {j : Fin n} (hj : j ≠ i) (ha : j ≠ a) (hb : j ≠ b) (hA : ¬ R.Arc (w j))
    (h0 : 0 < R.idx (w j)) (hc : EndCol col a b j) (hsd : side (w j) = side (w i))
    (hcode : R.code (w i) = R.mv (R.idx (w j)) (tgt R w col a b j)) :
    (rv w col s i).Keep two := by
  have hme : side (rv w col s i).me = s * side (w j) := (side_refl hs _).trans (by rw [hsd])
  have hc1 : (rv w col s i).code (rv w col s i).me = R.mv (R.idx (w j)) (tgt R w col a b j) := by
    rw [code_num (rv_same H hs hR i), ← hcode]; exact code_refl hs _
  have ht := task_rv H hs hR hab hia hib hj ha hb hA h0
  rw [ite_eq_left hc] at ht
  refine ⟨(rv_arc H hs hR i).2 hiA, R.idx (w j), tgt R w col a b j, ?_, ?_, ?_, Or.inl ?_⟩
  · rw [M_num (rv_same H hs hR i)]; exact (tgt_mem R w col a b j).2
  · rw [hc1, mv_num (rv_same H hs hR i)]
  · rw [hme]; exact canCmd_rv H hs hR hab hia hib h2 hj ha hb hA h0 hc
  · rw [hc1, hme, ht]

/-- A leader that keeps its place shows a right command. -/
theorem of_keep (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {two : Prop}
    (h : (rv w col s i).Keep two) : ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ ¬ R.Arc (w j) ∧
      side (w j) = side (w i) ∧ 0 < R.idx (w j) ∧ EndCol col a b j ∧
      R.code (w i) = R.mv (R.idx (w j)) (tgt R w col a b j) := by
  obtain ⟨-, k, t, -, -, ⟨hk1, hk, he, -, hpos⟩, h3⟩ := h
  have h3 := h3.resolve_right fun h => rv_sameEnds H hs hab hia hib h.1
  rw [I_num (rv_same H hs hR i)] at hk
  obtain ⟨j, h4, h5, h6, h7, h8, h9, h10, h11⟩ := task_from H hs hR hab hia hib he hk1 hk hpos
  refine ⟨j, h4, h5, h6, h7, ?_, by omega, h10, ?_⟩
  · rw [h8, show side (rv w col s i).me = s * side (w i) from side_refl hs _, ss_mul hs]
  · rw [h11, h9.symm, code_num (rv_same H hs hR i)] at h3
    rw [← h3]; exact (code_refl hs _).symm

omit hs hR in
/-- Among the robots below the diameter, two have the colours of the ends; one of them is not `i`. -/
theorem exists_endCol (hab : col a ≠ col b) (i : Fin n) :
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ EndCol col a b j := by
  obtain ⟨x, hx, hxc⟩ := H.twice a
  obtain ⟨y, hy, hyc⟩ := H.twice b
  by_cases h : x = i
  · refine ⟨y, fun e => hab ?_, fun e => hab ?_, hy, Or.inr hyc⟩
    · rw [← hxc, ← hyc, h, e]
    · rw [← hyc, e]
  · exact ⟨x, h, hx, fun e => hab (by rw [← hxc, e]), Or.inl hxc⟩

/-- **A single leader shows a right command** (the signalling procedure of p. 12 in Case 1 with G9):
it goes to the code point of a command for a robot with the colour of an end. -/
theorem cmd_rv (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) {two : Prop} (h2 : ¬ two)
    (hno : ¬ (rv w col s i).Keep two) (hW : ∀ j, j ≠ i → j ≠ a → j ≠ b → ¬ R.Arc (w j) ∧ 0 < R.idx (w j)) :
    ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧ EndCol col a b j ∧
      (rv w col s i).cmd two =
        refl s (R.codePt (side (w j)) (R.mv (R.idx (w j)) (tgt R w col a b j))) := by
  obtain ⟨j0, h1, h3, h4, h5⟩ := exists_endCol H hab i
  have hex : ∃ k, ∃ e, (rv w col s i).CanCmd two e k :=
    ⟨_, _, canCmd_rv H hs hR hab hia hib h2 h1 h3 h4 (hW j0 h1 h3 h4).1 (hW j0 h1 h3 h4).2 h5⟩
  have key : ∀ e, (rv w col s i).CanCmd two e (Nat.find hex) → ∃ j, j ≠ i ∧ j ≠ a ∧ j ≠ b ∧
      EndCol col a b j ∧ (rv w col s i).codePt e ((rv w col s i).task e (Nat.find hex)) =
        refl s (R.codePt (side (w j)) (R.mv (R.idx (w j)) (tgt R w col a b j))) := by
    rintro e ⟨hk1, hk, he, -, hpos⟩
    rw [I_num (rv_same H hs hR i)] at hk
    obtain ⟨j, h4, h5, h6, h7, h8, h9, h10, h11⟩ := task_from H hs hR hab hia hib he hk1 hk hpos
    refine ⟨j, h4, h5, h6, h10, ?_⟩
    rw [h11, h8, refl_codePt, ss_mul hs, h9, codePt_num (rv_same H hs hR i)]
  unfold View.cmd
  rw [ite_eq_right hno, dite_eq_left hex]
  by_cases h6 : (rv w col s i).CanCmd two (ownSide (rv w col s i).me) (Nat.find hex)
  · rw [ite_eq_left h6]; exact key _ h6
  · rw [ite_eq_right h6]
    refine key _ ?_
    obtain ⟨e, h7⟩ := Nat.find_spec hex
    have h8 := h7.2.2.1
    have h9 := ownSide_pm (rv w col s i).me
    have h10 : e = -ownSide (rv w col s i).me := by
      by_contra h11
      refine h6 ?_
      have : e = ownSide (rv w col s i).me := by
        rcases h8 with h8 | h8 <;> rcases h9 with h9 | h9 <;> rw [h8, h9] at h11 ⊢ <;>
          first | rfl | (exfalso; exact h11 (by norm_num))
      rw [← this]; exact h7
    rw [← h10]; exact h7

/-! ### The actions with unequal ends -/

omit H hs hR in
/-- `l` is the only leader. -/
structure Only (R : View m) (w : Fin n → ℝ × ℝ) (a b l : Fin n) : Prop where
  la : l ≠ a
  lb : l ≠ b
  arc : R.Arc (w l)
  only : ∀ j, j ≠ a → j ≠ b → R.Arc (w j) → j = l

theorem rv_act (hk : ∃ i j, col i ≠ col j) (hG : (rv w col s i).GridOK) :
    (rv w col s i).act = if R.Arc (w i) then (rv w col s i).lead
      else if (rv w col s i).arcs.Nonempty then (rv w col s i).follow else (rv w col s i).unled := by
  have hC : OnC (rv w col s i).me := onC_refl H hs i
  have hA : (rv w col s i).Arc (rv w col s i).me ↔ R.Arc (w i) := rv_arc H hs hR i
  unfold View.act
  rw [ite_eq_right (not_le.2 (rv_k H hk s i)), ite_eq_right (not_not.2 hC),
    ite_eq_right (not_not.2 hG)]
  simp only [hA]

theorem told2_rv (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) (hiA : ¬ R.Arc (w i))
    {l : Fin n} (hl : Only R w a b l) (t : ℕ) : (rv w col s i).Told2 t ↔
      R.I < t ∧ t < R.M ∧ side (w l) = side (w i) ∧ R.code (w l) = R.mv (R.idx (w i)) t := by
  have hli : l ≠ i := fun e => hiA (e ▸ hl.arc)
  have harcs : (rv w col s i).arcs = {(refl s (w l), col l)} := by
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨(rv_arcs H hs hR).2 ⟨l, hli, hl.la, hl.lb, hl.arc, rfl⟩, fun o ho => ?_⟩
    obtain ⟨j, -, h2, h3, h4, rfl⟩ := (rv_arcs H hs hR).1 ho
    rw [hl.only j h2 h3 h4]
  have h1 : side (refl s (w l)) = side (rv w col s i).me ↔ side (w l) = side (w i) := by
    rw [show side (rv w col s i).me = s * side (w i) from side_refl hs _, side_refl hs]
    exact mul_right_inj' (pm_ne hs)
  have h2 : (rv w col s i).code (refl s (w l)) = R.code (w l) := by
    rw [code_num (rv_same H hs hR i), code_refl hs]
  have h3 : (rv w col s i).idx (rv w col s i).me = R.idx (w i) := by
    rw [idx_num (rv_same H hs hR i)]; rfl
  unfold View.Told2
  simp only [harcs, Finset.mem_singleton, exists_eq_left, Finset.card_singleton, h1, h2, h3,
    rv_inner H hs, rv_sameEnds H hs hab hia hib, mv_num (rv_same H hs hR i),
    M_num (rv_same H hs hR i), I_num (rv_same H hs hR i)]
  tauto

omit hR in
/-- Without a command a robot stays while there is a leader. -/
theorem follow_stay (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b)
    (h : ∀ t, ¬ (rv w col s i).Told2 t) : (rv w col s i).follow = .stay := by
  unfold View.follow
  rw [dite_eq_right (fun ⟨t, ht⟩ => h t ht), ite_eq_left (rv_not_legit H hs hab hia hib)]

/-- **A commanded robot jumps.** -/
theorem follow_jump (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) (hiA : ¬ R.Arc (w i))
    {l : Fin n} (hl : Only R w a b l) {t : ℕ} (ht : R.I < t) (htM : t < R.M)
    (hsd : side (w l) = side (w i)) (hc : R.code (w l) = R.mv (R.idx (w i)) t) :
    (rv w col s i).follow =
      if t = R.I + 1 then .jump (s * side (w i)) else .jump (s * -side (w i)) := by
  have hex : ∃ t, (rv w col s i).Told2 t :=
    ⟨t, (told2_rv H hs hR hab hia hib hiA hl t).2 ⟨ht, htM, hsd, hc⟩⟩
  have h1 := (told2_rv H hs hR hab hia hib hiA hl _).1 (Nat.find_spec hex)
  have h2 : Nat.find hex = t := (mv_inj h1.2.1 htM (h1.2.2.2.symm.trans hc)).2
  have hme : side (rv w col s i).me = s * side (w i) := side_refl hs _
  unfold View.follow
  rw [dite_eq_left hex]
  simp only [h2, I_num (rv_same H hs hR i), hme, mul_neg]
  rw [ite_eq_left ht]

/-- **Of two leaders**, the one on the side of the greater colour goes back to a grid point, and the other
one shows nothing. -/
theorem lead_two (hab : col a ≠ col b) (hk : ∃ i j, col i ≠ col j) (hG : GW R w a b) (hia : i ≠ a)
    (hib : i ≠ b) (hiA : R.Arc (w i)) {l : Fin n} (hli : l ≠ i) (hla : l ≠ a) (hlb : l ≠ b)
    (hlA : R.Arc (w l)) : ∃ z, (rv w col s i).act = .go (refl s z) ∧ OnC z ∧ z.2 < 0 ∧
      side z = side (w i) ∧
      (SmallS col a b (side (w i)) → R.Arc z ∧ R.code z = 0) ∧
      (¬ SmallS col a b (side (w i)) → ¬ R.Arc z ∧ 0 < R.idx z) := by
  have hm : 0 < m := (col a).pos
  have hn : 2 ≤ R.n := by
    rw [hR]
    have := Finset.card_le_univ ({i, l} : Finset (Fin n))
    rwa [Finset.card_pair hli.symm, Fintype.card_fin] at this
  have hsame := rv_same (col := col) H hs hR i
  have hne : (rv w col s i).arcs.Nonempty := ⟨_, (rv_arcs H hs hR).2 ⟨l, hli, hla, hlb, hlA, rfl⟩⟩
  have hpr := hG.1 i l hia hib hla hlb hli.symm hiA hlA
  have h0 : side (w i) = 1 ∨ side (w i) = -1 := by
    refine side_pm fun h => ?_
    rw [side_zero.2 h] at hpr; norm_num at hpr
  have hme : side (rv w col s i).me = s * side (w i) := side_refl hs _
  have hse : s * side (w i) = 1 ∨ s * side (w i) = -1 := by
    rcases hs with h | h <;> rcases h0 with h' | h' <;> rw [h, h'] <;> norm_num
  have hact : (rv w col s i).act = (rv w col s i).lead := by
    rw [rv_act H hs hR hk ((gridOK_iff H hs hR hia hib).2 hG), ite_eq_left hiA]
  rw [hact]
  unfold View.lead
  rw [ite_eq_left ⟨hne, rv_sameEnds H hs hab hia hib⟩]
  by_cases h1 : SmallS col a b (side (w i))
  · rw [ite_eq_left (Or.inl ((rv_smaller H hs hia hib h0).2 h1)), hme]
    have low : ∀ t, ∃ z, Act.go ((rv w col s i).lowPt (s * side (w i)) t) = .go (refl s z) ∧
        OnC z ∧ z.2 < 0 ∧ side z = side (w i) ∧ R.Arc z ∧ R.code z = 0 := fun t => by
      have h2 := lowPt_spec (D := R) hm h0 t
      refine ⟨R.lowPt (side (w i)) t, ?_, h2.1.1, ?_, h2.2.1, h2.1, h2.2.2⟩
      · congr 1
        unfold View.lowPt
        rw [refl_polar', alpha_num hsame, G_num hsame]
      · have h3 := h2.1.2
        have hI : (1 : ℝ) ≤ R.I := by exact_mod_cast I_pos (D := R) hm
        have h4 : ((R.I : ℝ) - 1) * R.alpha ≤ Real.pi / 2 := by
          rw [← I_alpha hm]
          exact mul_le_mul_of_nonneg_right (by linarith) (alpha_pos (D := R) hm).le
        have h5 : 0 ≤ Real.sin (((R.I : ℝ) - 1) * R.alpha) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (mul_nonneg (by linarith) (alpha_pos (D := R) hm).le) (by linarith [Real.pi_pos])
        linarith
    unfold View.nothing
    split_ifs with h2 h3
    · refine ⟨w i, rfl, H.onC i, H.below i hia hib, rfl, fun _ => ⟨hiA, ?_⟩, fun h => absurd h1 h⟩
      have h4 := h2.2.2
      rw [code_num hsame] at h4
      rw [← h4]; exact (code_refl hs _).symm
    · obtain ⟨z, e, h4, h5, h6, h7⟩ := low (Nat.find h3)
      exact ⟨z, e, h4, h5, h6, fun _ => h7, fun h => absurd h1 h⟩
    · obtain ⟨z, e, h4, h5, h6, h7⟩ := low 0
      exact ⟨z, e, h4, h5, h6, fun _ => h7, fun h => absurd h1 h⟩
  · rw [ite_eq_right (by
      rintro (h | h)
      · exact h1 ((rv_smaller H hs hia hib h0).1 h)
      · rw [rv_inner H hs] at h; exact Finset.not_nonempty_empty h), hme]
    have h2 := free_le (D := rv w col s i) hm (by rw [hsame]; exact hn) (s * side (w i))
    set f := (rv w col s i).freeSlot (s * side (w i)) 1 with hf
    rw [I_num hsame] at h2
    have h3 : R.idx (R.grid (side (w i)) f) = f := idx_grid _ h2.1 h2.2
    refine ⟨R.grid (side (w i)) f, ?_, grid_onC h0 _, ?_, side_grid h0 h2.2, fun h => absurd h h1,
      fun _ => ⟨(code_of_idx (by rw [h3]; exact h2.1)).1, by rw [h3]; exact h2.1⟩⟩
    · rw [refl_grid, grid_num hsame]
    · have := grid_lt (D := R) hm (side (w i)) (side (w i)) h2.1 h2.2.le
      rwa [grid_top] at this

/-- With two leaders all other robots stay. -/
theorem others_two (hab : col a ≠ col b) (hk : ∃ i j, col i ≠ col j) (hG : GW R w a b) (hia : i ≠ a)
    (hib : i ≠ b) (hiA : ¬ R.Arc (w i)) {l l' : Fin n} (hll : l ≠ l') (hla : l ≠ a) (hlb : l ≠ b)
    (hlA : R.Arc (w l)) (hla' : l' ≠ a) (hlb' : l' ≠ b) (hlA' : R.Arc (w l')) :
    (rv w col s i).act = .stay := by
  have h1 := (rv_arcs (col := col) H hs hR (i := i)).2
    ⟨l, fun e => hiA (e ▸ hlA), hla, hlb, hlA, rfl⟩
  have h2 := (rv_arcs (col := col) H hs hR (i := i)).2
    ⟨l', fun e => hiA (e ▸ hlA'), hla', hlb', hlA', rfl⟩
  rw [rv_act H hs hR hk ((gridOK_iff H hs hR hia hib).2 hG),
    ite_eq_right hiA, ite_eq_left ⟨_, h1⟩]
  refine follow_stay H hs hab hia hib fun t ht => ?_
  rcases ht.2.2.2 with h | h
  · exact rv_sameEnds H hs hab hia hib h.1
  · have := Finset.card_le_one.1 h.2.2.le _ h1 _ h2
    exact hll (H.inj (InnerPoint.refl_inj hs (congrArg Prod.fst this)))

/-- The only leader follows the signalling procedure. -/
theorem lead_one (hab : col a ≠ col b) (hk : ∃ i j, col i ≠ col j) (hG : GW R w a b)
    (hl : Only R w a b i) : ∃ two : Prop, ¬ two ∧
      (rv w col s i).act = .go ((rv w col s i).cmd two) := by
  have hne : ¬ (rv w col s i).arcs.Nonempty := by
    rintro ⟨o, ho⟩
    obtain ⟨j, h1, h2, h3, h4, -⟩ := (rv_arcs H hs hR).1 ho
    exact h1 (hl.only j h2 h3 h4)
  refine ⟨_, hne, ?_⟩
  rw [rv_act H hs hR hk ((gridOK_iff H hs hR hl.la hl.lb).2 hG),
    ite_eq_left hl.arc]
  unfold View.lead
  rw [ite_eq_right (fun h => hne h.1),
    ite_eq_right (fun h => rv_sameEnds H hs hab hl.la hl.lb h.1.2.1),
    ite_eq_right (by rw [rv_inner H hs]; exact Finset.not_nonempty_empty)]

/-- With one leader the other robots follow. -/
theorem follow_one (hk : ∃ i j, col i ≠ col j) (hG : GW R w a b) (hia : i ≠ a)
    (hib : i ≠ b) (hiA : ¬ R.Arc (w i)) {l : Fin n} (hl : Only R w a b l) :
    (rv w col s i).act = (rv w col s i).follow := by
  rw [rv_act H hs hR hk ((gridOK_iff H hs hR hia hib).2 hG),
    ite_eq_right hiA,
    ite_eq_left ⟨_, (rv_arcs H hs hR).2 ⟨l, fun e => hiA (e ▸ hl.arc), hl.la, hl.lb, hl.arc, rfl⟩⟩]

omit H hs hR in
/-- Robot `l` is the one to be elected: the lowest one, on the side of the smaller colour if two are
lowest. -/
structure Elect (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l : Fin n) : Prop where
  la : l ≠ a
  lb : l ≠ b
  low : ∀ j, j ≠ a → j ≠ b → (w l).2 ≤ (w j).2
  tie : ∀ j, j ≠ a → j ≠ b → j ≠ l → (w j).2 = (w l).2 → SmallS col a b (side (w l))

/-- **The election** with unequal ends: the elected robot follows the signalling procedure, and all others
stay. -/
theorem unled_rv (hab : col a ≠ col b) (hk : ∃ i j, col i ≠ col j) (hG : GW R w a b)
    (hN : ∀ j, j ≠ a → j ≠ b → ¬ R.Arc (w j)) (hia : i ≠ a) (hib : i ≠ b) {l : Fin n}
    (hl : Elect w col a b l) :
    (i = l → ∃ two : Prop, ¬ two ∧ (rv w col s i).act = .go ((rv w col s i).cmd two)) ∧
      (i ≠ l → (rv w col s i).act = .stay) := by
  have hne : ¬ (rv w col s i).arcs.Nonempty := by
    rintro ⟨o, ho⟩
    obtain ⟨j, -, h2, h3, h4, -⟩ := (rv_arcs H hs hR).1 ho
    exact hN j h2 h3 h4
  have hact : (rv w col s i).act = (rv w col s i).unled := by
    rw [rv_act H hs hR hk ((gridOK_iff H hs hR hia hib).2 hG),
      ite_eq_right (hN i hia hib), ite_eq_right hne]
  have hSE := rv_sameEnds (s := s) (i := i) H hs hab hia hib
  have hskip : ∀ o, ¬ (rv w col s i).Skip o := fun o h => hSE h.2.2.1
  have hside : ∀ j, j ≠ a → j ≠ b → side (w j) = 1 ∨ side (w j) = -1 := fun j h1 h2 =>
    side_of_idx (H.onC j) ((hG.2 j h1 h2).resolve_left (hN j h1 h2))
  have hmem : ∀ j, j ≠ i → j ≠ a → j ≠ b → (refl s (w j), col j) ∈ (rv w col s i).onW :=
    fun j h1 h2 h3 => (rv_onW H hs hR).2 ⟨j, h1, h2, h3, hN j h2 h3, rfl⟩
  have hsm := rv_smaller (col := col) H hs hia hib (hside i hia hib)
  rw [hact]
  unfold View.unled
  rw [ite_eq_right (rv_not_legit H hs hab hia hib)]
  constructor
  · rintro rfl
    refine ⟨(rv w col s i).Tie ∧ (rv w col s i).SameEnds, fun h => hSE h.2, ?_⟩
    rw [ite_eq_right, ite_eq_right, ite_eq_right]
    · rw [rv_inner H hs]; exact Finset.not_nonempty_empty
    · rintro ⟨⟨o, ho, -, h1⟩, -, h2⟩
      obtain ⟨j, h3, h4, h5, -, rfl⟩ := (rv_onW H hs hR).1 ho
      exact h2 (hsm.2 (hl.tie j h4 h5 h3 h1))
    · rintro ⟨o, ho, -, h1⟩
      obtain ⟨j, h3, h4, h5, -, rfl⟩ := (rv_onW H hs hR).1 ho
      exact absurd (hl.low j h4 h5) (not_le.2 h1)
  · intro hil
    have ho := hmem l (Ne.symm hil) hl.la hl.lb
    rcases (hl.low i hia hib).lt_or_eq with h1 | h1
    · rw [ite_eq_left ⟨_, ho, hskip _, h1⟩]
    · split_ifs with h2 h3
      · rfl
      · rfl
      all_goals
        exfalso
        refine h3 ⟨⟨_, ho, hskip _, h1⟩, hSE, fun h4 => ?_⟩
        have h4 := hsm.1 h4
        have h5 := hl.tie i hia hib hil h1.symm
        have h6 : side (w i) ≠ side (w l) := fun h =>
          hil (H.inj (place_eq (H.onC i) (H.onC l) h h1.symm))
        have h7 : side (w i) = -side (w l) := by
          rcases hside i hia hib with h | h <;> rcases hside l hl.la hl.lb with h' | h' <;>
            rw [h, h'] at h6 ⊢ <;> first | exact absurd rfl h6 | norm_num
        unfold SmallS at h4 h5
        rw [h7, neg_neg] at h4
        exact lt_asymm h4 h5

end Views

/-! ## One round of the revised program with all robots on the semicircle -/

section Round

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b : Fin n}

/-- All robots are on the semicircle over the diameter `a b`. -/
structure Ring (p : Config n) (a b : Fin n) : Prop where
  diam : Diam p a b
  onC : ∀ i, OnC (unitOf p a b i)

theorem Ring.circle (h : Ring p a b) : Circle p := ⟨a, b, h.diam, h.onC⟩

theorem Ring.world (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) :
    SemiWorld (unitOf p a b) col a b :=
  { toUnitWorld := unitWorld h.diam hp htw, onC := h.onC }

/-- The diameter robots are unique. -/
theorem diam_unique {a' b' : Fin n} (H : Diam p a b) (H' : Diam p a' b') : a' = a ∧ b' = b := by
  have key : ∀ {a b a' b' : Fin n}, Diam p a b → Diam p a' b' → a' ≠ a → p a 0 < p a' 0 := by
    intro a b a' b' H _ h
    by_cases h2 : a' = b
    · rw [h2]; exact H.left
    · exact (H.between h h2).1
  have key' : ∀ {a b a' b' : Fin n}, Diam p a b → Diam p a' b' → b' ≠ b → p b' 0 < p b 0 := by
    intro a b a' b' H _ h
    by_cases h2 : b' = a
    · rw [h2]; exact H.left
    · exact (H.between h2 h).2
  constructor
  · by_contra h
    exact lt_asymm (key H H' h) (key H' H (Ne.symm h))
  · by_contra h
    exact lt_asymm (key' H H' h) (key' H' H (Ne.symm h))

/-- With a horizontal diameter, the flag of G9 says that the diameter robots have one colour. -/
theorem sameExt_iff (H : Diam p a b) : SameExt col p ↔ col a = col b := by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    have hx : x = a := by
      by_contra h
      have h4 : p a 0 < p x 0 := by
        by_cases h5 : x = b
        · rw [h5]; exact H.left
        · exact (H.between h h5).1
      by_cases h5 : a = y
      · rw [h5] at h4; exact lt_asymm h1 h4
      · exact lt_asymm h4 (h3 a (Ne.symm h) h5).1
    have hy : y = b := by
      by_contra h
      have h4 : p y 0 < p b 0 := by
        by_cases h5 : y = a
        · rw [h5]; exact H.left
        · exact (H.between h5 h).2
      by_cases h5 : b = x
      · rw [h5] at h4; exact lt_asymm h1 h4
      · exact lt_asymm h4 (h3 b h5 (Ne.symm h)).2
    rw [← hx, ← hy]; exact h2
  · exact fun h => ⟨a, b, H.left, h, fun i ha hb => H.between ha hb⟩

/-- The view of the revised rule on the semicircle. -/
theorem viewOf_rv (h : Ring p a b) (hp : Function.Injective p) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    Revised.viewOf col s p i = rv (unitOf p a b) col s i := by
  have h1 := InnerPoint.viewOf_eq (col := col) h.diam (fun _ _ hij => h.circle.sees hp hij) hs ha hb
  have e : Revised.viewOf col s p i =
      ⟨(InnerPoint.viewOf col s p i).me, (InnerPoint.viewOf col s p i).seen⟩ := rfl
  rw [e, h1]; rfl

/-- **`Grid` without an observer.** -/
theorem grid_iff (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) {R : View m}
    (hR : R.n = n) : Grid col p ↔ GW R (unitOf p a b) a b := by
  have H := h.world hp htw
  constructor
  · rintro ⟨a', b', h1, -, h3⟩
    obtain ⟨rfl, rfl⟩ := diam_unique h.diam h1
    by_cases hi : ∃ i, i ≠ a' ∧ i ≠ b'
    · obtain ⟨i, hia, hib⟩ := hi
      have h4 := h3 i hia hib
      rw [viewOf_rv h hp (Or.inl rfl) hia hib] at h4
      exact (gridOK_iff H (Or.inl rfl) hR hia hib).1 h4
    · exact ⟨fun j _ h4 h5 => absurd ⟨j, h4, h5⟩ hi, fun j h4 h5 => absurd ⟨j, h4, h5⟩ hi⟩
  · intro h1
    refine ⟨a, b, h.diam, h.onC, fun i hia hib => ?_⟩
    rw [viewOf_rv h hp (Or.inl rfl) hia hib]
    exact (gridOK_iff H (Or.inl rfl) hR hia hib).2 h1

theorem lowOf_le {A : Type} {S : Finset A} (f : A → ℝ) {x : A} (hx : x ∈ S) : lowOf S f ≤ f x := by
  unfold lowOf; rw [dite_eq_left ⟨x, hx⟩]; exact Finset.inf'_le _ hx
theorem le_highOf {A : Type} {S : Finset A} (f : A → ℝ) {x : A} (hx : x ∈ S) : f x ≤ highOf S f := by
  have := lowOf_le (fun q => -f q) hx
  unfold highOf; linarith

/-- **A jump ends outside of all robots in sight.** -/
theorem jump_out {A B z : P} {S : Finset P} (hr : 0 < radius A B) (d : ℝ) {x : P} (hx : x ∈ S) :
    ((d < 0 → Program.perform A B z S (.jump d) 0 < x 0) ∧
      (0 < d → x 0 < Program.perform A B z S (.jump d) 0)) ∧
      Program.perform A B z S (.jump d) 1 < x 1 := by
  have hm : x ∈ insert z S := Finset.mem_insert_of_mem hx
  have h1 := lowOf_le (fun q : P => q 1) hm
  refine ⟨⟨fun hd => ?_, fun hd => ?_⟩, ?_⟩
  · have h2 := le_highOf (fun q : P => q 1 - q 0) hm
    simp only [Program.perform, ite_eq_left hd, dropL, bottom, PiLp.toLp_apply, Matrix.cons_val_zero]
      at h1 h2 ⊢
    linarith
  · have h2 := le_highOf (fun q : P => q 1 + q 0) hm
    simp only [Program.perform, ite_eq_right (not_lt.2 hd.le), dropR, bottom, PiLp.toLp_apply,
      Matrix.cons_val_zero] at h1 h2 ⊢
    linarith
  · simp only [Program.perform]
    split_ifs <;> simp only [dropL, dropR, bottom, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1 ⊢ <;> linarith

/-- **The destination of a robot** below the diameter, in the global frame. -/
theorem dest_rv (h : Ring p a b) (hp : Function.Injective p) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {i : Fin n} (ha : i ≠ a) (hb : i ≠ b) :
    ((rv (unitOf p a b) col s i).act = .stay →
        Revised.destOf Revised.revised col s p i = p i) ∧
      (∀ u, (rv (unitOf p a b) col s i).act = .go u →
        Program.unit (p a) (p b) (Revised.destOf Revised.revised col s p i) = refl s u) ∧
      ∀ d, (rv (unitOf p a b) col s i).act = .jump d →
        ((0 < s * d → ∀ j, j ≠ i → p j 0 < Revised.destOf Revised.revised col s p i 0) ∧
          (s * d < 0 → ∀ j, j ≠ i → Revised.destOf Revised.revised col s p i 0 < p j 0)) ∧
          ∀ j, j ≠ i → Revised.destOf Revised.revised col s p i 1 < p j 1 := by
  have H := h.diam
  have hr := H.radius_pos.ne'
  unfold Revised.destOf Revised.revised
  rw [InnerPoint.globalView_all fun _ _ hij => h.circle.sees hp hij]
  rcases hs with rfl | rfl
  · have e1 : Revised.viewIn p a b col i = rv (unitOf p a b) col 1 i := by
      unfold Revised.viewIn rv InnerPoint.viewIn InnerPoint.discOf
      simp only [InnerPoint.refl_one]
    simp only [InnerPoint.flip_one]
    rw [Revised.rule_below H ha hb, e1]
    refine ⟨fun e => by rw [e]; rfl, fun u e => ?_, fun d e => ?_⟩
    · rw [e]
      refine Prod.ext ?_ ?_
      · simp only [Revised.perform, Program.perform, Program.unit, PiLp.toLp_apply,
          Matrix.cons_val_zero, InnerPoint.refl]
        field_simp; ring
      · simp only [Revised.perform, Program.perform, Program.unit, PiLp.toLp_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, InnerPoint.refl]
        field_simp; ring
    · rw [e, one_mul]
      have key := fun j (hj : j ≠ i) => jump_out (z := p i) H.radius_pos d
        (x := p j)
        ((InnerPoint.mem_pos (q := p) (col := col) (i := i)).2 ⟨j, hj, rfl⟩)
      exact ⟨⟨fun hd j hj => (key j hj).1.2 hd, fun hd j hj => (key j hj).1.1 hd⟩,
        fun j hj => (key j hj).2⟩
  · have H' := InnerPoint.diam_mirror H
    have e0 := Revised.rule_below (col := col) H' hb ha
    have e1 : Revised.viewIn (fun j => flip (-1) (p j)) b a col i = rv (unitOf p a b) col (-1) i := by
      unfold Revised.viewIn rv InnerPoint.viewIn InnerPoint.discOf
      simp only [InnerPoint.unitOf_mirror H]
    rw [e1] at e0
    rw [e0]
    have e2 : |-p a 0 - -p b 0| = |p b 0 - p a 0| := by congr 1; ring
    have hr2 : |p b 0 - p a 0| ≠ 0 := fun h0 => hr (by unfold radius; rw [h0, zero_div])
    refine ⟨fun e => by rw [e]; exact flip_flip (Or.inr rfl) _, fun u e => ?_, fun d e => ?_⟩
    · rw [e]
      refine Prod.ext ?_ ?_
      · simp only [Revised.perform, Program.perform, Program.unit, InnerPoint.refl, midX, radius,
          InnerPoint.flip_fst, InnerPoint.flip_snd, Matrix.cons_val_zero, neg_mul,
          one_mul, e2]
        field_simp; ring
      · simp only [Revised.perform, Program.perform, Program.unit, InnerPoint.refl, midX, radius,
          InnerPoint.flip_fst, InnerPoint.flip_snd, Matrix.cons_val_zero,
          Matrix.cons_val_one, neg_mul, one_mul, e2, H.level]
        field_simp; ring
    · rw [e]
      have key := fun j (hj : j ≠ i) => jump_out (z := flip (-1) (p i)) H'.radius_pos d
        (x := flip (-1) (p j))
        ((InnerPoint.mem_pos (q := fun j => flip (-1) (p j)) (col := col) (i := i)).2 ⟨j, hj, rfl⟩)
      simp only [InnerPoint.flip_fst, InnerPoint.flip_snd] at key ⊢
      refine ⟨⟨?_, ?_⟩, fun j hj => (key j hj).2⟩
      · intro hd j hj
        have := (key j hj).1.1 (by linarith)
        have e3 : ∀ S, Revised.perform (flip (-1) (p b)) (flip (-1) (p a)) (flip (-1) (p i)) S
          (.jump d) = Program.perform (flip (-1) (p b)) (flip (-1) (p a)) (flip (-1) (p i)) S
          (.jump d) := fun _ => rfl
        rw [e3]; linarith
      · intro hd j hj
        have := (key j hj).1.2 (by linarith)
        have e3 : ∀ S, Revised.perform (flip (-1) (p b)) (flip (-1) (p a)) (flip (-1) (p i)) S
          (.jump d) = Program.perform (flip (-1) (p b)) (flip (-1) (p a)) (flip (-1) (p i)) S
          (.jump d) := fun _ => rfl
        rw [e3]; linarith

theorem dest_ends (h : Ring p a b) (hp : Function.Injective p) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Revised.destOf Revised.revised col s p a = p a ∧
      Revised.destOf Revised.revised col s p b = p b := by
  unfold Revised.destOf Revised.revised
  rw [InnerPoint.globalView_all fun _ _ hij => h.circle.sees hp hij,
    InnerPoint.globalView_all fun _ _ hij => h.circle.sees hp hij]
  rcases hs with rfl | rfl
  · simp only [InnerPoint.flip_one]; exact Revised.rule_ends h.diam
  · have e := Revised.rule_ends (col := col) (InnerPoint.diam_mirror h.diam)
    rw [e.1, e.2]
    exact ⟨flip_flip (Or.inr rfl) _, flip_flip (Or.inr rfl) _⟩

/-- If the diameter robots stay and all others are on the semicircle below them, the diameter is the
same. -/
theorem ring_next (h : Ring p a b) (ha : q a = p a) (hb : q b = p b)
    (hq : ∀ j, j ≠ a → j ≠ b → OnC (Program.unit (p a) (p b) (q j)) ∧
      (Program.unit (p a) (p b) (q j)).2 < 0) : Ring q a b := by
  have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
    unfold unitOf; rw [ha, hb]
  have hr := h.diam.radius_pos
  refine ⟨⟨by rw [ha, hb]; exact h.diam.level, by rw [ha, hb]; exact h.diam.left, fun j h1 h2 => ?_⟩,
    fun j => ?_⟩
  · obtain ⟨h3, h4⟩ := hq j h1 h2
    unfold OnC Program.unit at h3
    unfold Program.unit at h4
    simp only at h3 h4
    rw [ha, hb]
    constructor
    · have := (div_neg_iff.1 h4).resolve_left fun h => lt_asymm h.2 hr
      linarith [this.1]
    · unfold InDisc
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)] at h3
      exact h3.le
  · by_cases h1 : j = a
    · rw [hu, h1, ha]; exact h.onC a
    · by_cases h2 : j = b
      · rw [hu, h2, hb]; exact h.onC b
      · rw [hu]; exact (hq j h1 h2).1

/-- The parameters of the grid for `n` robots and `m` colours of the palette, as a view: `I`, `alpha`,
`M`, `G`, `grid`, `codePt`, `idx`, `code`, `mv` and `Arc` depend on nothing else. -/
def numV (n m : ℕ) : View m :=
  ⟨(0, 0), if h : 0 < m then (Finset.range (n - 1)).image fun i : ℕ => (((i : ℝ), 0), ⟨0, h⟩) else ∅⟩

theorem numV_n (hn : 0 < n) (hm : 0 < m) : (numV n m).n = n := by
  unfold View.n numV
  simp only [dite_eq_left hm]
  rw [Finset.card_image_of_injective, Finset.card_range]
  · omega
  · intro i j h
    have h1 : (i : ℝ) = j := congrArg (fun o : (ℝ × ℝ) × Fin m => o.1.1) h
    exact_mod_cast h1

/-- The heights of the grid points, by index. -/
def gh (n m : ℕ) (r : ℕ) : ℝ := ((numV n m).grid 1 r).2

theorem I_gt (hn : 0 < n) (hm : 0 < m) : n < (numV n m).I := by
  unfold View.I
  rw [numV_n hn hm]
  calc n < 2 * n * 1 := by omega
    _ ≤ 2 * n * m := Nat.mul_le_mul_left _ hm

/-- The half of each robot. -/
def halfOf (p : Config n) (a b j : Fin n) : ℝ := side (unitOf p a b j)
/-- The height of each robot. -/
def heightOf (p : Config n) (a b j : Fin n) : ℝ := (unitOf p a b j).2

/-- If every robot is on the grid point of its rank, the configuration is a grid-point configuration. -/
theorem grid_of_atT (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col)
    (hA : ∀ i ∈ body a b, AtT (body a b) (halfOf p a b) (heightOf p a b) (gh n m) i) :
    Grid col p := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  rw [grid_iff h hp htw (numV_n hn hm)]
  have key : ∀ j, j ≠ a → j ≠ b → 0 < (numV n m).idx (unitOf p a b j) := by
    intro j h1 h2
    have hj := mem_body.2 ⟨h1, h2⟩
    have h3 := (hA j hj).2
    have h4 := rk_le (S := halfOf p a b) (y := heightOf p a b) hj (halfOf p a b j)
    rw [idx_eq (i := Rk (body a b) (halfOf p a b) (heightOf p a b) (halfOf p a b j) j)
      (Nat.succ_pos _) (h4.trans_lt (I_gt hn hm))
      (h3.trans (show -(1 * Real.sin _) = _ by rw [one_mul]))]
    exact Nat.succ_pos _
  exact ⟨fun j j' h1 h2 h3 h4 _ h5 _ => absurd h5 (code_of_idx (key j h1 h2)).1,
    fun j h1 h2 => Or.inr (key j h1 h2)⟩

variable {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- What one round of the revised program does to each robot. -/
theorem round_rv (h : Ring p a b) (hp : Function.Injective p) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hq : q = revStep n m col σ s p) :
    q a = p a ∧ q b = p b ∧ (∀ i, i ∉ σ → q i = p i) ∧ ∀ i, i ≠ a → i ≠ b → i ∈ σ →
      ((rv (unitOf p a b) col (s i) i).act = .stay → q i = p i) ∧
      (∀ z, (rv (unitOf p a b) col (s i) i).act = .go (refl (s i) z) →
        Program.unit (p a) (p b) (q i) = z) ∧
      ∀ d, (rv (unitOf p a b) col (s i) i).act = .jump (s i * d) →
        ((0 < d → ∀ j, j ≠ i → p j 0 < q i 0) ∧ (d < 0 → ∀ j, j ≠ i → q i 0 < p j 0)) ∧
          ∀ j, j ≠ i → q i 1 < p j 1 := by
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf Revised.revised col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  refine ⟨?_, ?_, hout, fun i ha hb hi => ?_⟩
  · by_cases hi : a ∈ σ
    · rw [hin a hi]; exact (dest_ends h hp (hs a)).1
    · exact hout a hi
  · by_cases hi : b ∈ σ
    · rw [hin b hi]; exact (dest_ends h hp (hs b)).2
    · exact hout b hi
  · obtain ⟨h1, h2, h3⟩ := dest_rv (col := col) h hp (hs i) ha hb
    rw [hin i hi]
    refine ⟨h1, fun z e => ?_, fun d e => ?_⟩
    · rw [h2 _ e, InnerPoint.refl_refl (hs i)]
    · have := h3 _ e
      rw [ss_mul (hs i)] at this
      exact this

end Round

/-! ## Lemma 4 -/

/-- **The fact about the rule that Lemma 4 uses**: if all robots are on the semicircle, two colours are
present and the grid test fails, one round is a round of stage 3 (`PStep`), with the same diameter. -/
def PackFact (St : StepRule) : Prop :=
  ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n) (a b : Fin n),
    Twice col → TwoColours col → (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p → Ring p a b →
    ¬ Grid col p → Ring (St n m col σ s p) a b ∧
      PStep (body a b) (gh n m) σ (halfOf p a b) (heightOf p a b)
        (halfOf (St n m col σ s p) a b) (heightOf (St n m col σ s p) a b)

/-- The revised program has this fact. -/
theorem packFact_revStep : PackFact revStep := by
  intro n m col σ s p a b htw h2 hs hp h hG
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have H := h.world hp htw
  rw [grid_iff h hp htw hR] at hG
  obtain ⟨q, hq⟩ : ∃ q, q = revStep n m col σ s p := ⟨_, rfl⟩
  rw [← hq]
  obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
  have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
    unfold unitOf; rw [hqa, hqb]
  have hstay : ∀ j, q j = p j → unitOf q a b j = unitOf p a b j := fun j e => by rw [hu, e]; rfl
  have hpack : ∀ i, i ≠ a → i ≠ b → (rv (unitOf p a b) col (s i) i).act =
      (rv (unitOf p a b) col (s i) i).pack := fun i ha hb => by
    have hC : OnC (rv (unitOf p a b) col (s i) i).me := onC_refl H (hs i) i
    unfold View.act
    rw [ite_eq_right (not_le.2 (rv_k H h2 (s i) i)), ite_eq_right (not_not.2 hC),
      ite_eq_left (mt (gridOK_iff H (hs i) hR ha hb).1 hG), ite_eq_left (rv_inner H (hs i))]
  -- each robot stays, or goes to the grid point of its rank
  have key : ∀ i ∈ body a b, (unitOf q a b i = unitOf p a b i ∧ (i ∈ σ → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
          Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i)) ∨
      (i ∈ σ ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
        ¬ Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i ∧
        unitOf q a b i =
          (numV n m).grid e (Rk (body a b) (halfOf p a b) (heightOf p a b) e i)) := by
    intro i hi
    obtain ⟨ha, hb⟩ := mem_body.1 hi
    by_cases hA : i ∈ σ
    · obtain ⟨e, he, h3, h4 | h4⟩ := pack_rv H (hs i) hR ha hb
      · exact Or.inl ⟨hstay i ((hact i ha hb hA).1 ((hpack i ha hb).trans h4.2)),
          fun _ => ⟨e, he, h3, h4.1⟩⟩
      · refine Or.inr ⟨hA, e, he, h3, h4.1, ?_⟩
        rw [hu]
        exact (hact i ha hb hA).2.1 _ ((hpack i ha hb).trans h4.2)
    · exact Or.inl ⟨hstay i (hout i hA), fun h => absurd h hA⟩
  have hrk : ∀ i ∈ body a b, ∀ e, Rk (body a b) (halfOf p a b) (heightOf p a b) e i < (numV n m).I :=
    fun i hi e => (rk_le hi e).trans_lt (I_gt hn hm)
  constructor
  · refine ring_next h hqa hqb fun j h3 h4 => ?_
    rw [← hu]
    rcases key j (mem_body.2 ⟨h3, h4⟩) with h5 | ⟨-, e, he, -, -, h5⟩
    · rw [h5.1]; exact ⟨h.onC j, H.below j h3 h4⟩
    · rw [h5]
      refine ⟨grid_onC he _, ?_⟩
      have := grid_lt (D := numV n m) hm e e (Nat.succ_pos _) (hrk j (mem_body.2 ⟨h3, h4⟩) e).le
      rwa [grid_top] at this
  · intro i hi
    rcases key i hi with h5 | ⟨hA, e, he, h3, h4, h5⟩
    · exact Or.inl ⟨congrArg side h5.1, congrArg Prod.snd h5.1, h5.2⟩
    · exact Or.inr ⟨hA, e, he, h3, h4, (congrArg side h5).trans (side_grid he (hrk i hi e)),
        by show (unitOf q a b i).2 = _; rw [h5]; rfl⟩

/-- **From an invariant and a potential to the goal**: `I` lasts until `B`, and the potential drops in
every epoch without `B`. -/
theorem reach {n : ℕ} {σ : RoundSchedule (Fin n)} {I B : ℕ → Prop} {Φ : ℕ → ℕ}
    (hI : ∀ s, I s → ¬ B s → I (s + 1))
    (hd : ∀ s u, RoundEpoch σ s u → (∀ r, s ≤ r → r ≤ u → I r ∧ ¬ B r) → Φ u < Φ s) :
    ∀ k s T, I s → Φ s < k → EpochsBetween σ k s T → ∃ u, s ≤ u ∧ u ≤ T ∧ B u := by
  intro k
  induction k with
  | zero => intro s _ _ h; omega
  | succ k ih =>
    rintro s T hs hk ⟨v, hv, hrest⟩
    by_cases hB : ∃ r, s ≤ r ∧ r ≤ v ∧ B r
    · obtain ⟨r, h1, h2, h3⟩ := hB
      exact ⟨r, h1, h2.trans hrest.le, h3⟩
    · have hall : ∀ d, s + d ≤ v → I (s + d) := by
        intro d
        induction d with
        | zero => intro _; exact hs
        | succ d ih' => intro h; exact hI _ (ih' (by omega)) fun h' => hB ⟨s + d, by omega, by omega, h'⟩
      have hall' : ∀ r, s ≤ r → r ≤ v → I r ∧ ¬ B r := fun r h1 h2 => by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
        exact ⟨hall d h2, fun h' => hB ⟨_, h1, h2, h'⟩⟩
      have := hd s v hv hall'
      obtain ⟨u, h1, h2, h3⟩ := ih v T (hall' v hv.1 le_rfl).1 (by omega) hrest
      exact ⟨u, hv.1.trans h1, h2, h3⟩

/-- **Lemma 4 (p. 20) for every step rule with `PackFact`**: `n` epochs lead from the semicircle to the
grid points. -/
theorem lemma4_of_packFact {St : StepRule} (hSt : PackFact St) : Lemma4 St 1 := by
  rintro f n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hF⟩ hT
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hI := I_gt hn hm
  have hflag : f = true → col a = col b := fun hf => (sameExt_iff hD).1 (hF hf)
  have hG : ∀ r, Ring (p r) a b → ¬ (Grid col (p r) ∧ Flag f col (p r)) → ¬ Grid col (p r) :=
    fun r h h1 h3 => h1 ⟨h3, fun hf => (sameExt_iff h.diam).2 (hflag hf)⟩
  have hstep : ∀ r, Ring (p r) a b → ¬ (Grid col (p r) ∧ Flag f col (p r)) →
      Ring (p (r + 1)) a b ∧ PStep (body a b) (gh n m) (σ r) (halfOf (p r) a b) (heightOf (p r) a b)
        (halfOf (p (r + 1)) a b) (heightOf (p (r + 1)) a b) := fun r h h1 => by
    obtain ⟨s, hs, e⟩ := hr.step r
    rw [e]; exact hSt n m col (σ r) s (p r) a b hr.twice h2 hs (hr.inj r) h (hG r h h1)
  refine reach (I := fun r => Ring (p r) a b) (B := fun r => Grid col (p r) ∧ Flag f col (p r))
    (Φ := fun r => late (body a b) (gh n m) (halfOf (p r) a b) (heightOf (p r) a b))
    (fun r h h1 => (hstep r h h1).1) (fun s u hu hall => ?_) (1 * n) t T ⟨hD, hC⟩ ?_ hT
  · refine late_epoch (fun r r' h h' => grid_lt hm 1 1 h (h'.trans hI.le)) (fun r h => ?_) hu
      (fun r h1 h3 => semi_of ((hall r h1 h3).1.world (hr.inj r) hr.twice))
      (fun r h1 h3 => (hstep r (hall r h1 h3.le).1 (hall r h1 h3.le).2).2) ?_
    · have := grid_lt (D := numV n m) hm 1 1 (h.trans_lt hI) le_rfl
      rwa [grid_bottom hm] at this
    · by_contra h
      have h1 := hall s le_rfl hu.1
      refine hG s h1.1 h1.2 (grid_of_atT h1.1 (hr.inj s) hr.twice fun i hi => ?_)
      by_contra h3
      exact h ⟨i, hi, h3⟩
  · rw [one_mul]
    refine (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt ?_
    have h1 : body a b ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨a, Finset.mem_univ _, fun h => (mem_body.1 h).1 rfl⟩
    have := Finset.card_lt_card h1
    rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **Lemma 4 (p. 20) for the revised program**, with one epoch per robot. -/
theorem lemma4_revStep {c : ℕ} (hc : 1 ≤ c) : Lemma4 revStep c :=
  fun f => (lemma4_of_packFact packFact_revStep f).mono hc

/-! ## The return of repair G9 -/

section G9

variable {n m : ℕ} {w w' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b l l' i : Fin n} {R : View m}

/-- **The leader `l` does not mislead**: if it shows a jump command to a robot, this is the right one, and
the robot has the colour of an end.  A robot cannot check this, since it does not see its own colour. -/
def Hon (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l : Fin n) : Prop :=
  ∀ i, i ≠ a → i ≠ b → ¬ R.Arc (w i) → side (w l) = side (w i) → ∀ t, R.I < t → t < R.M →
    R.code (w l) = R.mv (R.idx (w i)) t → t = tgt R w col a b i ∧ EndCol col a b i

/-- Two leaders, `l` on the side of the greater colour. -/
structure PTwo (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l l' : Fin n) : Prop where
  gw : GW R w a b
  la : l ≠ a
  lb : l ≠ b
  la' : l' ≠ a
  lb' : l' ≠ b
  ne : l ≠ l'
  arc : R.Arc (w l)
  arc' : R.Arc (w l')
  big : ¬ SmallS col a b (side (w l))
  small : SmallS col a b (side (w l'))
  hon : Hon R w col a b l'

/-- No leader; `l` is the robot to be elected. -/
structure PNone (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l : Fin n) : Prop where
  gw : GW R w a b
  no : ∀ j, j ≠ a → j ≠ b → ¬ R.Arc (w j)
  elect : Elect w col a b l

/-- One leader, who does not mislead. -/
structure POne (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l : Fin n) : Prop where
  gw : GW R w a b
  only : Only R w a b l
  hon : Hon R w col a b l

/-- One leader `l`, who shows the right command to robot `i`. -/
structure PVal (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l i : Fin n) : Prop where
  gw : GW R w a b
  only : Only R w a b l
  ia : i ≠ a
  ib : i ≠ b
  iA : ¬ R.Arc (w i)
  sd : side (w l) = side (w i)
  cl : EndCol col a b i
  code : R.code (w l) = R.mv (R.idx (w i)) (tgt R w col a b i)

theorem idx_pos_of (h : GW R w a b) (ha : i ≠ a) (hb : i ≠ b) (hA : ¬ R.Arc (w i)) :
    0 < R.idx (w i) := (h.2 i ha hb).resolve_left hA

/-- A leader that has just gone to the code point of a right command. -/
theorem pval_new (hm : 0 < m) (hC : ∀ j, OnC (w j)) (hla : l ≠ a) (hlb : l ≠ b)
    (hW : ∀ j, j ≠ l → j ≠ a → j ≠ b → ¬ R.Arc (w j) ∧ 0 < R.idx (w j)) (hil : i ≠ l) (ha : i ≠ a)
    (hb : i ≠ b) (hc : EndCol col a b i) (hw : ∀ j, j ≠ l → w' j = w j)
    (hw' : w' l = R.codePt (side (w i)) (R.mv (R.idx (w i)) (tgt R w col a b i))) :
    PVal R w' col a b l i := by
  obtain ⟨hA, h0⟩ := hW i hil ha hb
  have hs := side_of_idx (hC i) h0
  have hg : R.mv (R.idx (w i)) (tgt R w col a b i) < R.G :=
    mv_lt (idx_spec h0).1 (tgt_mem R w col a b i).2
  have hlA : R.Arc (w' l) := by rw [hw']; exact arc_codePt hm hs hg
  have ho : Only R w' a b l := ⟨hla, hlb, hlA, fun j h1 h2 h3 => by
    by_contra h4
    rw [hw j h4] at h3; exact (hW j h4 h1 h2).1 h3⟩
  refine ⟨⟨fun j j' h1 h2 h3 h4 h5 h6 h7 => ?_, fun j h1 h2 => ?_⟩, ho, ha, hb, ?_, ?_, hc, ?_⟩
  · exact absurd ((ho.only j h1 h2 h6).trans (ho.only j' h3 h4 h7).symm) h5
  · by_cases h3 : j = l
    · exact Or.inl (h3 ▸ hlA)
    · rw [hw j h3]; exact Or.inr (hW j h3 h1 h2).2
  · rw [hw i hil]; exact hA
  · rw [hw', hw i hil]; exact side_codePt hm hs hg
  · have : tgt R w' col a b i = tgt R w col a b i := by unfold tgt; rw [hw i hil]
    rw [this, hw i hil, hw']; exact code_codePt hm hs hg

/-- Two robots at the end of a round have the colours of the extreme robots. -/
theorem sameExt_jump {p q : Config n} (H : Diam p a b) (hq : ∀ j, j ≠ i → q j = p j) (ha : i ≠ a)
    (hb : i ≠ b) {d : ℝ} (hd : d = 1 ∨ d = -1)
    (h1 : 0 < d → ∀ j, j ≠ i → p j 0 < q i 0) (h2 : d < 0 → ∀ j, j ≠ i → q i 0 < p j 0) :
    SameExt col q ↔ col i = col (endI a b (-d)) := by
  have hbt : ∀ j, j ≠ a → p a 0 < p j 0 := fun j h => by
    by_cases h3 : j = b
    · rw [h3]; exact H.left
    · exact (H.between h h3).1
  have hbt' : ∀ j, j ≠ b → p j 0 < p b 0 := fun j h => by
    by_cases h3 : j = a
    · rw [h3]; exact H.left
    · exact (H.between h3 h).2
  -- the extreme robots after the jump
  have key : ∀ x y : Fin n, x ≠ y → (∀ j, j ≠ x → q x 0 < q j 0) → (∀ j, j ≠ y → q j 0 < q y 0) →
      (SameExt col q ↔ col x = col y) := by
    intro x y hxy hx hy
    constructor
    · rintro ⟨x', y', h3, h4, h5⟩
      have e1 : x' = x := by
        by_contra h
        by_cases h6 : x = y'
        · rw [← h6] at h3; exact lt_asymm h3 (hx x' h)
        · exact lt_asymm (h5 x (Ne.symm h) h6).1 (hx x' h)
      have e2 : y' = y := by
        by_contra h
        by_cases h6 : y = x'
        · rw [← h6] at h3; exact lt_asymm h3 (hy y' h)
        · exact lt_asymm (h5 y h6 (Ne.symm h)).2 (hy y' h)
      rw [← e1, ← e2]; exact h4
    · exact fun h => ⟨x, y, hx y hxy.symm, h, fun j h3 h4 => ⟨hx j h3, hy j h4⟩⟩
  rcases hd with rfl | rfl
  · have e : endI a b (-1 : ℝ) = a := by unfold endI; rw [ite_eq_right (by norm_num)]
    have h1 := h1 one_pos
    rw [e, key a i ha.symm (fun j hj => ?_) (fun j hj => ?_), eq_comm]
    · rw [hq a ha.symm]
      by_cases h3 : j = i
      · rw [h3]; exact h1 a ha.symm
      · rw [hq j h3]; exact hbt j hj
    · rw [hq j hj]; exact h1 j hj
  · have e : endI a b (- -1 : ℝ) = b := by unfold endI; rw [ite_eq_left (by norm_num)]
    have h2 := h2 (by norm_num)
    rw [e, key i b hb (fun j hj => ?_) (fun j hj => ?_)]
    · rw [hq j hj]; exact h2 j hj
    · rw [hq b hb.symm]
      by_cases h3 : j = i
      · rw [h3]; exact h2 b hb.symm
      · rw [hq j h3]; exact hbt' j hj

/-- **The facts about the rule that the return of G9 uses**, for the grid points with diameter robots of
two colours: what a round does with two leaders, no leader, and one leader. -/
structure G9Facts (St : StepRule) : Prop where
  two : ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n)
    (a b l l' : Fin n), Twice col → col a ≠ col b → (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p →
    Ring p a b → PTwo (numV n m) (unitOf p a b) col a b l l' →
    Ring (St n m col σ s p) a b ∧
      (l ∈ σ → POne (numV n m) (unitOf (St n m col σ s p) a b) col a b l') ∧
      (l ∉ σ → PTwo (numV n m) (unitOf (St n m col σ s p) a b) col a b l l')
  none : ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n)
    (a b l : Fin n), Twice col → col a ≠ col b → (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p →
    Ring p a b → PNone (numV n m) (unitOf p a b) col a b l →
    Ring (St n m col σ s p) a b ∧
      (l ∈ σ → ∃ i, PVal (numV n m) (unitOf (St n m col σ s p) a b) col a b l i) ∧
      (l ∉ σ → PNone (numV n m) (unitOf (St n m col σ s p) a b) col a b l)
  one : ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n)
    (a b l : Fin n), Twice col → col a ≠ col b → (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p →
    Ring p a b → POne (numV n m) (unitOf p a b) col a b l →
    SameExt col (St n m col σ s p) ∨ Ring (St n m col σ s p) a b ∧
      (l ∈ σ → ∃ i, PVal (numV n m) (unitOf (St n m col σ s p) a b) col a b l i) ∧
      (l ∉ σ → POne (numV n m) (unitOf (St n m col σ s p) a b) col a b l)
  val : ∀ (n m : ℕ) (col : Fin n → Fin m) (σ : Set (Fin n)) (s : Fin n → ℝ) (p : Config n)
    (a b l i : Fin n), Twice col → col a ≠ col b → (∀ i, s i = 1 ∨ s i = -1) → Function.Injective p →
    Ring p a b → PVal (numV n m) (unitOf p a b) col a b l i →
    (i ∈ σ → SameExt col (St n m col σ s p)) ∧ (i ∉ σ → St n m col σ s p = p)

section Rev

variable {p q : Config n} {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- Only the commanded robot moves, and it jumps. -/
theorem val_round (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hR : R.n = n)
    (hV : PVal R (unitOf p a b) col a b l i) (hq : q = revStep n m col σ s p) :
    (i ∈ σ → SameExt col q) ∧ (i ∉ σ → q = p) := by
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
  have hil : i ≠ l := fun e => hV.iA (e ▸ hV.only.arc)
  have h0 := idx_pos_of hV.gw hV.ia hV.ib hV.iA
  -- the leader keeps its place
  have hl : q l = p l := by
    by_cases hA : l ∈ σ
    · obtain ⟨two, h3, h4⟩ := lead_one H (hs l) hR hab h2 hV.gw hV.only
      have h5 := keep_rv H (hs l) hR hab hV.only.la hV.only.lb h3 hV.only.arc hil hV.ia hV.ib hV.iA
        h0 hV.cl hV.sd.symm hV.code
      have h6 : (rv (unitOf p a b) col (s l) l).cmd two = refl (s l) (unitOf p a b l) := by
        unfold View.cmd; rw [ite_eq_left h5]; rfl
      rw [h6] at h4
      exact InnerPoint.unit_inj h.diam ((hact l hV.only.la hV.only.lb hA).2.1 _ h4)
    · exact hout l hA
  -- the robots without a command stay
  have hoth : ∀ j, j ≠ i → q j = p j := by
    intro j hj
    by_cases h3 : j = a
    · rw [h3]; exact hqa
    by_cases h4 : j = b
    · rw [h4]; exact hqb
    by_cases h5 : j = l
    · rw [h5]; exact hl
    by_cases hA : j ∈ σ
    · have h6 : ¬ R.Arc (unitOf p a b j) := fun h' => h5 (hV.only.only j h3 h4 h')
      refine (hact j h3 h4 hA).1 ?_
      rw [follow_one H (hs j) hR h2 hV.gw h3 h4 h6 hV.only]
      refine follow_stay H (hs j) hab h3 h4 fun t ht => hj ?_
      obtain ⟨-, h7, h8, h9⟩ := (told2_rv H (hs j) hR hab h3 h4 h6 hV.only t).1 ht
      have h10 := (mv_inj h7 (tgt_mem R _ col a b i).2 (h9.symm.trans hV.code)).1
      have h11 := idx_spec (idx_pos_of hV.gw h3 h4 h6)
      have h12 := idx_spec h0
      refine H.inj (place_eq (H.onC j) (H.onC i) (h8.symm.trans hV.sd) ?_)
      rw [h11.2, h12.2, h10]
    · exact hout j hA
  constructor
  · intro hA
    have h3 := follow_jump H (hs i) hR hab hV.ia hV.ib hV.iA hV.only (tgt_mem R _ col a b i).1
      (tgt_mem R _ col a b i).2 hV.sd hV.code
    rw [← follow_one H (hs i) hR h2 hV.gw hV.ia hV.ib hV.iA hV.only] at h3
    have h4 := side_of_idx (H.onC i) h0
    have h5 := (hact i hV.ia hV.ib hA).2.2
    unfold tgt at h3
    by_cases h6 : col i = col (endI a b (-side (unitOf p a b i)))
    · rw [ite_eq_left h6, ite_eq_left rfl] at h3
      exact (sameExt_jump h.diam hoth hV.ia hV.ib h4 (h5 _ h3).1.1 (h5 _ h3).1.2).2 h6
    · rw [ite_eq_right h6, ite_eq_right (by omega)] at h3
      have h7 := ((endCol_iff h4).1 hV.cl).resolve_left h6
      refine (sameExt_jump h.diam hoth hV.ia hV.ib (d := -side (unitOf p a b i)) ?_
        (h5 _ h3).1.1 (h5 _ h3).1.2).2 (by rw [neg_neg]; exact h7)
      rcases h4 with h | h <;> rw [h] <;> norm_num
  · intro hA
    funext j
    by_cases h3 : j = i
    · rw [h3]; exact hout i hA
    · exact hoth j h3

/-- A robot that follows the signalling procedure without a command to keep shows a right command after
the round, if no other robot moves. -/
theorem new_command (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hR : R.n = n) (hla : l ≠ a) (hlb : l ≠ b)
    (hq : q = revStep n m col σ s p) (hA : l ∈ σ)
    (hW : ∀ j, j ≠ l → j ≠ a → j ≠ b → ¬ R.Arc (unitOf p a b j) ∧ 0 < R.idx (unitOf p a b j))
    {two : Prop} (h2 : ¬ two) (hno : ¬ (rv (unitOf p a b) col (s l) l).Keep two)
    (hact : (rv (unitOf p a b) col (s l) l).act = .go ((rv (unitOf p a b) col (s l) l).cmd two))
    (hoth : ∀ j, j ≠ l → q j = p j) :
    Ring q a b ∧ ∃ i, PVal R (unitOf q a b) col a b l i := by
  have H := h.world hp htw
  have hm : 0 < m := (col a).pos
  obtain ⟨hqa, hqb, -, hgo⟩ := round_rv h hp hs hq
  have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
    unfold unitOf; rw [hqa, hqb]
  obtain ⟨i, h3, h4, h5, h6, h7⟩ := cmd_rv H (hs l) hR hab hla hlb h2 hno hW
  rw [h7] at hact
  have h8 := (hgo l hla hlb hA).2.1 _ hact
  have hs' := side_of_idx (H.onC i) (hW i h3 h4 h5).2
  have hg : R.mv (R.idx (unitOf p a b i)) (tgt R (unitOf p a b) col a b i) < R.G :=
    mv_lt (idx_spec (hW i h3 h4 h5).2).1 (tgt_mem R _ col a b i).2
  refine ⟨ring_next h hqa hqb fun j h9 h10 => ?_, i, pval_new hm H.onC hla hlb hW h3 h4 h5 h6
    (fun j hj => by rw [hu, hoth j hj]; rfl) ((hu l).trans h8)⟩
  by_cases h11 : j = l
  · rw [h11, h8]
    have h12 := arc_codePt (D := R) hm hs' hg
    refine ⟨h12.1, ?_⟩
    have h13 := codeAng_mem (D := R) hm hg
    have h14 := codeAng_nonneg (D := R) hm hg
    have hI : (1 : ℝ) < R.I := by
      have h15 := (idx_spec (hW i h3 h4 h5).2).1
      have h16 := (hW i h3 h4 h5).2
      have : 1 < R.I := by omega
      exact_mod_cast this
    have h15 : 0 < codeAng R (R.mv (R.idx (unitOf p a b i)) (tgt R (unitOf p a b) col a b i)) :=
      (mul_pos (by linarith) (alpha_pos (D := R) hm)).trans h13.1
    have := Real.sin_pos_of_pos_of_lt_pi h15 (by linarith [Real.pi_pos])
    show -(1 * Real.sin (codeAng R _)) < 0
    linarith
  · rw [hoth j h11]; exact ⟨H.onC j, H.below j h9 h10⟩

/-- **The revised program has the facts.** -/
theorem g9Facts_revStep : G9Facts revStep where
  two := by
    intro n m col σ s p a b l l' htw hab hs hp h hT
    have hR := numV_n a.pos (col a).pos
    have H := h.world hp htw
    have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
    obtain ⟨q, hq⟩ : ∃ q, q = revStep n m col σ s p := ⟨_, rfl⟩
    rw [← hq]
    obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
    have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
      unfold unitOf; rw [hqa, hqb]
    have hstay : ∀ j, q j = p j → unitOf q a b j = unitOf p a b j := fun j e => by rw [hu, e]; rfl
    have hpr := hT.gw.1 l l' hT.la hT.lb hT.la' hT.lb' hT.ne hT.arc hT.arc'
    have hno : ∀ j, j ≠ a → j ≠ b → j ≠ l → j ≠ l' → ¬ (numV n m).Arc (unitOf p a b j) :=
      fun j h3 h4 h5 h6 h7 => no_three hpr
        (hT.gw.1 l j hT.la hT.lb h3 h4 (Ne.symm h5) hT.arc h7)
        (hT.gw.1 l' j hT.la' hT.lb' h3 h4 (Ne.symm h6) hT.arc' h7)
    have hoth : ∀ j, j ≠ l → j ≠ l' → unitOf q a b j = unitOf p a b j := by
      intro j h5 h6
      by_cases h3 : j = a
      · rw [h3]; exact hstay a hqa
      by_cases h4 : j = b
      · rw [h4]; exact hstay b hqb
      by_cases hA : j ∈ σ
      · exact hstay j ((hact j h3 h4 hA).1 (others_two H (hs j) hR hab h2 hT.gw h3 h4
          (hno j h3 h4 h5 h6) hT.ne hT.la hT.lb hT.arc hT.la' hT.lb' hT.arc'))
      · exact hstay j (hout j hA)
    -- the leader on the side of the smaller colour
    have hl' : OnC (unitOf q a b l') ∧ (unitOf q a b l').2 < 0 ∧
        side (unitOf q a b l') = side (unitOf p a b l') ∧ (numV n m).Arc (unitOf q a b l') ∧
        ((numV n m).code (unitOf q a b l') = 0 ∨ unitOf q a b l' = unitOf p a b l') := by
      by_cases hA : l' ∈ σ
      · obtain ⟨z, h3, h4, h5, h6, h7, -⟩ := lead_two H (hs l') hR hab h2 hT.gw hT.la' hT.lb'
          hT.arc' hT.ne hT.la hT.lb hT.arc
        have e : unitOf q a b l' = z := (hu l').trans ((hact l' hT.la' hT.lb' hA).2.1 _ h3)
        rw [e]; exact ⟨h4, h5, h6, (h7 hT.small).1, Or.inl (h7 hT.small).2⟩
      · rw [hstay l' (hout l' hA)]
        exact ⟨H.onC l', H.below l' hT.la' hT.lb', rfl, hT.arc', Or.inr rfl⟩
    -- the other leader
    have hl : OnC (unitOf q a b l) ∧ (unitOf q a b l).2 < 0 ∧
        side (unitOf q a b l) = side (unitOf p a b l) ∧
        (l ∈ σ → ¬ (numV n m).Arc (unitOf q a b l) ∧ 0 < (numV n m).idx (unitOf q a b l)) ∧
        (l ∉ σ → unitOf q a b l = unitOf p a b l) := by
      by_cases hA : l ∈ σ
      · obtain ⟨z, h3, h4, h5, h6, -, h7⟩ := lead_two H (hs l) hR hab h2 hT.gw hT.la hT.lb
          hT.arc hT.ne.symm hT.la' hT.lb' hT.arc'
        have e : unitOf q a b l = z := (hu l).trans ((hact l hT.la hT.lb hA).2.1 _ h3)
        rw [e]; exact ⟨h4, h5, h6, fun _ => h7 hT.big, fun h => absurd hA h⟩
      · rw [hstay l (hout l hA)]
        exact ⟨H.onC l, H.below l hT.la hT.lb, rfl, fun h => absurd h hA, fun _ => rfl⟩
    have hon : Hon (numV n m) (unitOf q a b) col a b l' := by
      intro i h3 h4 h5 h6 t h7 h8 h9
      rcases hl'.2.2.2.2 with h10 | h10
      · rw [h10] at h9; unfold View.mv at h9; omega
      · have h11 : i ≠ l' := fun e => h5 (e ▸ hl'.2.2.2.1)
        have h12 : i ≠ l := fun e => by
          rw [e, hl'.2.2.1, hl.2.2.1] at h6
          rw [h6] at hpr
          nlinarith [sq_nonneg (side (unitOf p a b l))]
        have h13 := hoth i h12 h11
        rw [h13, h10] at h6 h9
        rw [h13] at h5
        have := hT.hon i h3 h4 h5 h6 t h7 h8 h9
        unfold tgt at this ⊢
        rw [h13]; exact this
    have hgw : GW (numV n m) (unitOf q a b) a b := by
      constructor
      · intro j j' h3 h4 h5 h6 h7 h8 h9
        have hin : ∀ j, j ≠ a → j ≠ b → (numV n m).Arc (unitOf q a b j) → j = l ∨ j = l' := by
          intro j h3 h4 h5
          by_contra h6
          rw [not_or] at h6
          rw [hoth j h6.1 h6.2] at h5
          exact hno j h3 h4 h6.1 h6.2 h5
        rcases hin j h3 h4 h8 with e | e <;> rcases hin j' h5 h6 h9 with e' | e' <;> rw [e, e']
        · exact absurd (e.trans e'.symm) h7
        · rw [hl.2.2.1, hl'.2.2.1]; exact hpr
        · rw [hl.2.2.1, hl'.2.2.1, mul_comm]; exact hpr
        · exact absurd (e.trans e'.symm) h7
      · intro j h3 h4
        by_cases h5 : j = l
        · rw [h5]
          by_cases hA : l ∈ σ
          · exact Or.inr (hl.2.2.2.1 hA).2
          · rw [hl.2.2.2.2 hA]; exact Or.inl hT.arc
        by_cases h6 : j = l'
        · rw [h6]; exact Or.inl hl'.2.2.2.1
        · rw [hoth j h5 h6]; exact hT.gw.2 j h3 h4
    refine ⟨ring_next h hqa hqb fun j h3 h4 => ?_, fun hA => ⟨hgw, ⟨hT.la', hT.lb', hl'.2.2.2.1,
      fun j h3 h4 h5 => ?_⟩, hon⟩, fun hA => ⟨hgw, hT.la, hT.lb, hT.la', hT.lb', hT.ne, ?_,
        hl'.2.2.2.1, ?_, ?_, hon⟩⟩
    · rw [← hu]
      by_cases h5 : j = l
      · rw [h5]; exact ⟨hl.1, hl.2.1⟩
      by_cases h6 : j = l'
      · rw [h6]; exact ⟨hl'.1, hl'.2.1⟩
      · rw [hoth j h5 h6]; exact ⟨H.onC j, H.below j h3 h4⟩
    · by_contra h6
      by_cases h7 : j = l
      · rw [h7] at h5; exact (hl.2.2.2.1 hA).1 h5
      · rw [hoth j h7 h6] at h5; exact hno j h3 h4 h7 h6 h5
    · rw [hl.2.2.2.2 hA]; exact hT.arc
    · rw [hl.2.2.1]; exact hT.big
    · rw [hl'.2.2.1]; exact hT.small
  none := by
    intro n m col σ s p a b l htw hab hs hp h hN
    have hR := numV_n a.pos (col a).pos
    have H := h.world hp htw
    have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
    obtain ⟨q, hq⟩ : ∃ q, q = revStep n m col σ s p := ⟨_, rfl⟩
    rw [← hq]
    obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
    have hoth : ∀ j, j ≠ l → q j = p j := by
      intro j h5
      by_cases h3 : j = a
      · rw [h3]; exact hqa
      by_cases h4 : j = b
      · rw [h4]; exact hqb
      by_cases hA : j ∈ σ
      · exact (hact j h3 h4 hA).1
          ((unled_rv H (hs j) hR hab h2 hN.gw hN.no h3 h4 hN.elect).2 h5)
      · exact hout j hA
    have hW : ∀ j, j ≠ l → j ≠ a → j ≠ b →
        ¬ (numV n m).Arc (unitOf p a b j) ∧ 0 < (numV n m).idx (unitOf p a b j) :=
      fun j _ h3 h4 => ⟨hN.no j h3 h4, idx_pos_of hN.gw h3 h4 (hN.no j h3 h4)⟩
    by_cases hA : l ∈ σ
    · obtain ⟨two, h3, h4⟩ :=
        (unled_rv H (hs l) hR hab h2 hN.gw hN.no hN.elect.la hN.elect.lb hN.elect).1 rfl
      obtain ⟨h5, h6⟩ := new_command htw hab hs hp h hR hN.elect.la hN.elect.lb hq hA hW h3
        (fun h => hN.no l hN.elect.la hN.elect.lb ((rv_arc H (hs l) hR l).1 h.1)) h4 hoth
      exact ⟨h5, fun _ => h6, fun h => absurd hA h⟩
    · have e : q = p := by
        funext j
        by_cases h3 : j = l
        · rw [h3]; exact hout l hA
        · exact hoth j h3
      rw [e]; exact ⟨h, fun h => absurd h hA, fun _ => hN⟩
  one := by
    intro n m col σ s p a b l htw hab hs hp h hO
    have hR := numV_n a.pos (col a).pos
    have H := h.world hp htw
    have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
    obtain ⟨q, hq⟩ : ∃ q, q = revStep n m col σ s p := ⟨_, rfl⟩
    rw [← hq]
    by_cases hV : ∃ i, PVal (numV n m) (unitOf p a b) col a b l i
    · obtain ⟨i, hV⟩ := hV
      have h3 := val_round htw hab hs hp h hR hV hq
      by_cases hA : i ∈ σ
      · exact Or.inl (h3.1 hA)
      · rw [h3.2 hA]; exact Or.inr ⟨h, fun _ => ⟨i, hV⟩, fun _ => hO⟩
    · obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
      have hno : ∀ j, j ≠ l → j ≠ a → j ≠ b → ¬ (numV n m).Arc (unitOf p a b j) :=
        fun j h5 h3 h4 h6 => h5 (hO.only.only j h3 h4 h6)
      have hoth : ∀ j, j ≠ l → q j = p j := by
        intro j h5
        by_cases h3 : j = a
        · rw [h3]; exact hqa
        by_cases h4 : j = b
        · rw [h4]; exact hqb
        by_cases hA : j ∈ σ
        · have h6 := hno j h5 h3 h4
          refine (hact j h3 h4 hA).1 ?_
          rw [follow_one H (hs j) hR h2 hO.gw h3 h4 h6 hO.only]
          refine follow_stay H (hs j) hab h3 h4 fun t ht => hV ?_
          obtain ⟨h7, h8, h9, h10⟩ := (told2_rv H (hs j) hR hab h3 h4 h6 hO.only t).1 ht
          obtain ⟨rfl, h12⟩ := hO.hon j h3 h4 h6 h9 t h7 h8 h10
          exact ⟨j, hO.gw, hO.only, h3, h4, h6, h9, h12, h10⟩
        · exact hout j hA
      by_cases hA : l ∈ σ
      · obtain ⟨two, h3, h4⟩ := lead_one H (hs l) hR hab h2 hO.gw hO.only
        have hK : ¬ (rv (unitOf p a b) col (s l) l).Keep two := fun h' => hV <| by
          obtain ⟨j, -, h6, h7, h8, h9, -, h11, h12⟩ :=
            of_keep H (hs l) hR hab hO.only.la hO.only.lb h'
          exact ⟨j, hO.gw, hO.only, h6, h7, h8, h9.symm, h11, h12⟩
        obtain ⟨h5, h6⟩ := new_command htw hab hs hp h hR hO.only.la hO.only.lb hq hA
          (fun j h5 h6 h7 => ⟨hno j h5 h6 h7, idx_pos_of hO.gw h6 h7 (hno j h5 h6 h7)⟩) h3 hK h4 hoth
        exact Or.inr ⟨h5, fun _ => h6, fun h => absurd hA h⟩
      · have e : q = p := by
          funext j
          by_cases h3 : j = l
          · rw [h3]; exact hout l hA
          · exact hoth j h3
        rw [e]; exact Or.inr ⟨h, fun h => absurd h hA, fun _ => hO⟩
  val := fun n m col σ s p a b l i htw hab hs hp h hV =>
    val_round htw hab hs hp h (numV_n a.pos (col a).pos) hV rfl

end Rev

/-- **No leader misleads**: if the diameter robots have two colours, a jump command that a leader shows to
a robot of its half is the right one. -/
def Honest (col : Fin n → Fin m) (p : Config n) : Prop :=
  ∀ a b, Diam p a b → col a ≠ col b → ∀ l, l ≠ a → l ≠ b → (numV n m).Arc (unitOf p a b l) →
    Hon (numV n m) (unitOf p a b) col a b l

/-- **`ReturnG9` from the grid points without a misleading leader.** -/
def ReturnG9Honest (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Grid col p ∧ Honest col p) (fun _ _ col p => SameExt col p)

/-- **One robot, one epoch**: the state `X` lasts until `Y`, and `Y` holds after the first round in which
robot `i` is active. -/
theorem crit {σ : RoundSchedule (Fin n)} {X Y : ℕ → Prop} (i : Fin n)
    (h : ∀ r, X r → Y (r + 1) ∨ (i ∉ σ r ∧ X (r + 1))) {s u : ℕ} (hs : X s) (hu : RoundEpoch σ s u) :
    ∃ r, s ≤ r ∧ r ≤ u ∧ Y r := by
  by_contra hn
  have key : ∀ d, s + d ≤ u → X (s + d) ∧ ∀ r, s ≤ r → r < s + d → i ∉ σ r := by
    intro d
    induction d with
    | zero => intro _; exact ⟨hs, fun r h1 h2 => by omega⟩
    | succ d ih =>
      intro hd
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases h _ h1 with h3 | ⟨h3, h4⟩
      · exact absurd ⟨s + d + 1, by omega, hd, h3⟩ hn
      · refine ⟨h4, fun r h5 h6 => ?_⟩
        rcases Nat.lt_or_ge r (s + d) with h7 | h7
        · exact h2 r h5 h7
        · rw [show r = s + d by omega]; exact h3
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu.1
  obtain ⟨r, h1, h2, h3⟩ := hu.2 i
  exact (key d le_rfl).2 r h1 h2 h3

/-- **The return of G9 for every step rule with `G9Facts`**, from the grid points without a misleading
leader: three epochs are enough (one leader is left; it shows a right command; the robot jumps), and
there are at least four robots. -/
theorem returnG9_of_facts {St : StepRule} (hSt : G9Facts St) : ReturnG9Honest St 1 := by
  rintro n m col σ p hr t T ⟨-, hG, hH⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have h : Ring (p t) a b := ⟨hD, hC⟩
  by_cases hab : col a = col b
  · exact ⟨t, le_rfl, hT.le, (sameExt_iff hD).2 hab⟩
  have hR := numV_n a.pos (col a).pos
  have H := h.world (hr.inj t) hr.twice
  have hgw := (grid_iff h (hr.inj t) hr.twice hR).1 hG
  -- there are four robots
  have hn : 3 ≤ 1 * n := by
    obtain ⟨x, hx, hxa, hxb, -⟩ := exists_endCol H hab a
    have := Finset.card_le_univ ({a, b, x} : Finset (Fin n))
    rwa [Finset.card_insert_of_notMem (by simp [hD.ne, hxa.symm]), Finset.card_pair hxb.symm,
      Fintype.card_fin, ← one_mul n] at this
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, hT'⟩ := hT.mono hn
  set w := fun r => unitOf (p r) a b with hw
  let Y : ℕ → Prop := fun r => SameExt col (p r)
  let V : ℕ → Prop := fun r => Ring (p r) a b ∧ ∃ l i, PVal (numV n m) (w r) col a b l i
  let O : ℕ → Prop := fun r => Ring (p r) a b ∧ ∃ l, POne (numV n m) (w r) col a b l
  -- the three epochs
  have s3 : ∀ s u, RoundEpoch σ s u → V s → ∃ r, s ≤ r ∧ r ≤ u ∧ Y r := by
    rintro s u hu ⟨h1, l, i, h2⟩
    refine crit (X := fun r => Ring (p r) a b ∧ PVal (numV n m) (w r) col a b l i) i
      (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    have h4 := hSt.val n m col (σ r) s' (p r) a b l i hr.twice hab hs' (hr.inj r) h3.1 h3.2
    rw [← e] at h4
    by_cases hA : i ∈ σ r
    · exact Or.inl (h4.1 hA)
    · refine Or.inr ⟨hA, ?_⟩
      have h5 := h4.2 hA
      simp only [hw, h5]; exact h3
  have s2 : ∀ s u, RoundEpoch σ s u → O s → ∃ r, s ≤ r ∧ r ≤ u ∧ (Y r ∨ V r) := by
    rintro s u hu ⟨h1, l, h2⟩
    refine crit (Y := fun r => Y r ∨ V r)
      (X := fun r => Ring (p r) a b ∧ POne (numV n m) (w r) col a b l) l (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    have h4 := hSt.one n m col (σ r) s' (p r) a b l hr.twice hab hs' (hr.inj r) h3.1 h3.2
    rw [← e] at h4
    rcases h4 with h4 | ⟨h4, h5, h6⟩
    · exact Or.inl (Or.inl h4)
    · by_cases hA : l ∈ σ r
      · exact Or.inl (Or.inr ⟨h4, l, h5 hA⟩)
      · exact Or.inr ⟨hA, h4, h6 hA⟩
  have s1 : ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
    by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w t l)
    · obtain ⟨l, hla, hlb, hlA⟩ := h1
      by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w t l') ∧ l ≠ l'
      · -- two leaders
        obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
        have two : ∀ x y, PTwo (numV n m) (w t) col a b x y → ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
          intro x y h3
          refine crit (Y := fun r => O r ∨ V r)
            (X := fun r => Ring (p r) a b ∧ PTwo (numV n m) (w r) col a b x y) x (fun r h4 => ?_)
            ⟨h, h3⟩ hu1
          obtain ⟨s', hs', e⟩ := hr.step r
          have h5 := hSt.two n m col (σ r) s' (p r) a b x y hr.twice hab hs' (hr.inj r) h4.1 h4.2
          rw [← e] at h5
          by_cases hA : x ∈ σ r
          · exact Or.inl (Or.inl ⟨h5.1, y, h5.2.1 hA⟩)
          · exact Or.inr ⟨hA, h5.1, h5.2.2 hA⟩
        have hpr := hgw.1 l l' hla hlb hla' hlb' hne hlA hlA'
        have hs1 : side (w t l) = 1 ∨ side (w t l) = -1 := by
          refine side_pm fun h0 => ?_
          rw [side_zero.2 h0] at hpr; norm_num at hpr
        have hs2 : side (w t l') = -side (w t l) := by
          have hpr : side (w t l) * side (w t l') = -1 := hpr
          rcases hs1 with h | h <;> rw [h] at hpr ⊢ <;> linarith
        have hne' : col (endI a b (side (w t l))) ≠ col (endI a b (-side (w t l))) := by
          unfold endI
          rcases hs1 with h | h <;> rw [h] <;> norm_num
          · exact Ne.symm hab
          · exact hab
        by_cases h3 : SmallS col a b (side (w t l))
        · refine two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3,
            hH a b hD hab l hla hlb hlA⟩
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
        · refine two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_,
            hH a b hD hab l' hla' hlb' hlA'⟩
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
      · -- one leader
        refine ⟨t, le_rfl, hu1.1, Or.inl ⟨h, l, hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩,
          hH a b hD hab l hla hlb hlA⟩⟩
        by_contra h6
        exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
    · -- no leader
      have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w t j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
      have hside : ∀ j, j ≠ a → j ≠ b → side (w t j) = 1 ∨ side (w t j) = -1 := fun j h2 h3 =>
        side_of_idx (H.onC j) (idx_pos_of hgw h2 h3 (hno j h2 h3))
      obtain ⟨x, -, hxa, hxb, -⟩ := exists_endCol H hab a
      obtain ⟨l0, hl0, hmin⟩ := Finset.exists_min_image (body a b) (fun j => (w t j).2)
        ⟨x, mem_body.2 ⟨hxa, hxb⟩⟩
      obtain ⟨hla, hlb⟩ := mem_body.1 hl0
      have hel : ∃ l, Elect (w t) col a b l := by
        by_cases h2 : SmallS col a b (side (w t l0))
        · exact ⟨l0, hla, hlb, fun j h3 h4 => hmin j (mem_body.2 ⟨h3, h4⟩), fun _ _ _ _ _ => h2⟩
        by_cases h3 : ∃ l1, l1 ≠ a ∧ l1 ≠ b ∧ l1 ≠ l0 ∧ (w t l1).2 = (w t l0).2
        · obtain ⟨l1, h4, h5, h6, h7⟩ := h3
          refine ⟨l1, h4, h5, fun j h8 h9 => by rw [h7]; exact hmin j (mem_body.2 ⟨h8, h9⟩),
            fun _ _ _ _ _ => ?_⟩
          have h8 : side (w t l1) ≠ side (w t l0) := fun h' =>
            h6 (H.inj (place_eq (H.onC l1) (H.onC l0) h' h7))
          unfold SmallS endI at h2 ⊢
          rcases hside l0 hla hlb with h | h <;> rcases hside l1 h4 h5 with h' | h' <;>
            rw [h, h'] at h8 <;> rw [h] at h2 <;> rw [h'] <;>
            first | exact absurd rfl h8 | norm_num at h2 ⊢
          · exact lt_of_le_of_ne h2 hab
          · exact lt_of_le_of_ne h2 (Ne.symm hab)
        · exact ⟨l0, hla, hlb, fun j h4 h5 => hmin j (mem_body.2 ⟨h4, h5⟩),
            fun j h4 h5 h6 h7 => absurd ⟨j, h4, h5, h6, h7⟩ h3⟩
      obtain ⟨l, hel⟩ := hel
      refine crit (Y := fun r => O r ∨ V r)
        (X := fun r => Ring (p r) a b ∧ PNone (numV n m) (w r) col a b l) l (fun r h4 => ?_)
        ⟨h, hgw, hno, hel⟩ hu1
      obtain ⟨s', hs', e⟩ := hr.step r
      have h5 := hSt.none n m col (σ r) s' (p r) a b l hr.twice hab hs' (hr.inj r) h4.1 h4.2
      rw [← e] at h5
      by_cases hA : l ∈ σ r
      · exact Or.inl (Or.inr ⟨h5.1, l, h5.2.1 hA⟩)
      · exact Or.inr ⟨hA, h5.1, h5.2.2 hA⟩
  have ext : ∀ {s s' u : ℕ}, s ≤ s' → RoundEpoch σ s' u → RoundEpoch σ s u := fun h1 h2 =>
    ⟨h1.trans h2.1, fun i => by
      obtain ⟨r, h3, h4, h5⟩ := h2.2 i
      exact ⟨r, h1.trans h3, h4, h5⟩⟩
  have hT' : u3 ≤ T := hT'
  obtain ⟨r1, h1, h2, h3⟩ := s1
  have he2 := ext h2 hu2
  have hu23 := hu3.1
  rcases h3 with h3 | h3
  · obtain ⟨r2, h4, h5, h6 | h6⟩ := s2 r1 u2 he2 h3
    · exact ⟨r2, h1.trans h4, by omega, h6⟩
    · obtain ⟨r3, h7, h8, h9⟩ := s3 r2 u3 (ext h5 hu3) h6
      exact ⟨r3, by omega, by omega, h9⟩
  · obtain ⟨r2, h4, h5, h6⟩ := s3 r1 u2 he2 h3
    exact ⟨r2, h1.trans h4, by omega, h6⟩

/-- **The return of G9 for the revised program**, from the grid points without a misleading leader. -/
theorem returnG9Honest_revStep {c : ℕ} (hc : 1 ≤ c) : ReturnG9Honest revStep c :=
  (returnG9_of_facts g9Facts_revStep).mono hc

/-- **What is left of `ReturnG9`**: from all grid-point configurations, extreme robots of one colour or a
grid-point configuration without a misleading leader have to be reached.  This is NOT PROVED. -/
theorem returnG9_of_honest {St : StepRule} (hSt : G9Facts St) {c : ℕ}
    (h : LeadsTo St c (fun _ _ col p => TwoColours col ∧ Grid col p)
      fun _ _ col p => SameExt col p ∨ (TwoColours col ∧ Grid col p ∧ Honest col p)) :
    ReturnG9 St (c + 1) :=
  (h.trans_or ((returnG9_of_facts hSt).imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)).imp
    (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id

/-! ### Why `ReturnG9` needs a leader that does not mislead -/

/-- **A misled robot spoils the return**: a single leader shows robot `i` a jump command that is not the
right one.  If only `i` is active, then after the round the extreme robots have two colours, and the robots
are not on a semicircle. -/
theorem misled_jump {p : Config n} {σ : Set (Fin n)} {s : Fin n → ℝ} (htw : Twice col)
    (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p) (h : Ring p a b)
    (hG : Grid col p) (hl : Only (numV n m) (unitOf p a b) a b l) (ha : i ≠ a) (hb : i ≠ b)
    (hil : i ≠ l) (hsd : side (unitOf p a b l) = side (unitOf p a b i))
    {t : ℕ} (ht : (numV n m).I < t) (htM : t < (numV n m).M)
    (hcode : (numV n m).code (unitOf p a b l) = (numV n m).mv ((numV n m).idx (unitOf p a b i)) t)
    (hne : t ≠ tgt (numV n m) (unitOf p a b) col a b i) (hσ : σ = {i}) :
    ¬ SameExt col (revStep n m col σ s p) ∧ ¬ Circle (revStep n m col σ s p) := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  have hgw := (grid_iff h hp htw hR).1 hG
  obtain ⟨-, -, hout, hact⟩ := round_rv h hp hs (q := revStep n m col σ s p) rfl
  have hiA : ¬ (numV n m).Arc (unitOf p a b i) := fun h' => hil (hl.only i ha hb h')
  have h4 := side_of_idx (H.onC i) (idx_pos_of hgw ha hb hiA)
  have h3 := follow_jump H (hs i) hR hab ha hb hiA hl ht htM hsd hcode
  rw [← follow_one H (hs i) hR h2 hgw ha hb hiA hl] at h3
  have h5 := (hact i ha hb (by rw [hσ]; rfl)).2.2
  have hoth : ∀ j, j ≠ i → revStep n m col σ s p j = p j := fun j hj => hout j (by rw [hσ]; exact hj)
  have hM : t = (numV n m).I + 1 ∨ t = (numV n m).I + 2 := by unfold View.M at htM; omega
  have hends : col (endI a b (side (unitOf p a b i))) ≠ col (endI a b (-side (unitOf p a b i))) := by
    unfold endI
    rcases h4 with h | h <;> rw [h] <;> norm_num
    · exact Ne.symm hab
    · exact hab
  -- the robot below all others and outside of them is in no semicircle
  have hcirc : ∀ d : ℝ, (d = 1 ∨ d = -1) → (0 < d → ∀ j, j ≠ i → p j 0 < revStep n m col σ s p i 0) →
      (d < 0 → ∀ j, j ≠ i → revStep n m col σ s p i 0 < p j 0) →
      (∀ j, j ≠ i → revStep n m col σ s p i 1 < p j 1) → ¬ Circle (revStep n m col σ s p) := by
    rintro d hd h6 h7 h8 ⟨a', b', hD, -⟩
    have h9 : i ≠ a' := fun e => by
      have h10 := h8 b' (fun e' => hD.ne (e.symm.trans e'.symm))
      rw [← hoth b' (fun e' => hD.ne (e.symm.trans e'.symm)), ← hD.level, e] at h10
      exact lt_irrefl _ h10
    have h11 : i ≠ b' := fun e => by
      have h10 := h8 a' (Ne.symm h9)
      rw [← hoth a' (Ne.symm h9), hD.level, e] at h10
      exact lt_irrefl _ h10
    have h12 := hD.between h9 h11
    rw [hoth a' (Ne.symm h9), hoth b' (Ne.symm h11)] at h12
    rcases hd with rfl | rfl
    · exact lt_asymm h12.2 (h6 one_pos b' (Ne.symm h11))
    · exact lt_asymm h12.1 (h7 (by norm_num) a' (Ne.symm h9))
  unfold tgt at hne
  rcases hM with hM | hM
  · rw [ite_eq_left hM] at h3
    refine ⟨?_, hcirc _ h4 (h5 _ h3).1.1 (h5 _ h3).1.2 (h5 _ h3).2⟩
    rw [sameExt_jump h.diam hoth ha hb h4 (h5 _ h3).1.1 (h5 _ h3).1.2]
    intro h6
    rw [ite_eq_left h6] at hne; exact hne hM
  · rw [ite_eq_right (by omega)] at h3
    have h6 : -side (unitOf p a b i) = 1 ∨ -side (unitOf p a b i) = -1 := by
      rcases h4 with h | h <;> rw [h] <;> norm_num
    refine ⟨?_, hcirc _ h6 (h5 _ h3).1.1 (h5 _ h3).1.2 (h5 _ h3).2⟩
    rw [sameExt_jump h.diam hoth ha hb (d := -side (unitOf p a b i)) h6 (h5 _ h3).1.1 (h5 _ h3).1.2, neg_neg]
    intro h6
    rw [ite_eq_right (by rw [h6]; exact hends)] at hne; exact hne hM

/-! An example with four robots and two colours. -/

/-- The colours: the ends `0` and `1` have the colours `0` and `1`, the leader `2` has the colour `0`,
and robot `3` has the colour `1`. -/
def misCol : Fin 4 → Fin 2 := ![0, 1, 0, 1]
/-- The grid of the example. -/
abbrev misV : View 2 := numV 4 2
/-- The places: robot `3` is on the first grid point of the right half, and robot `2` shows it the
command to jump over the right end. -/
def misW : Fin 4 → ℝ × ℝ := ![(-1, 0), (1, 0), misV.codePt 1 (misV.mv 1 (misV.I + 1)), misV.grid 1 1]
/-- The configuration. -/
def mis : Config 4 := fun i => !₂[(misW i).1, (misW i).2]

/-- **`Grid` does not exclude a misleading leader**: in the configuration `mis` all robots are on the
grid points, two colours are present, the ends have two colours, and if robot `3` alone is active, the
extreme robots still have two colours after the round, and the robots are not on a semicircle any more. -/
theorem grid_misleads : Twice misCol ∧ TwoColours misCol ∧ Function.Injective mis ∧
    Grid misCol mis ∧ ¬ Honest misCol mis ∧ ∀ s : Fin 4 → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      ¬ SameExt misCol (revStep 4 2 misCol {3} s mis) ∧ ¬ Circle (revStep 4 2 misCol {3} s mis) := by
  have hm : 0 < 2 := by norm_num
  have hR : misV.n = 4 := numV_n (by norm_num) hm
  have hI : misV.I = 16 := by unfold View.I; rw [hR]
  have hM : misV.M = 19 := by unfold View.M; rw [hI]
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hg : misV.mv 1 (misV.I + 1) < misV.G := mv_lt (by rw [hI]; norm_num) (by rw [hM, hI]; norm_num)
  have hA := arc_codePt (D := misV) hm h1 hg
  have hidx : misV.idx (misV.grid 1 1) = 1 := idx_grid 1 one_pos (by rw [hI]; norm_num)
  have hA' : ¬ misV.Arc (misV.grid 1 1) := (code_of_idx (by rw [hidx]; exact one_pos)).1
  have hy3 : (misV.grid 1 1).2 < 0 := by
    have := grid_lt (D := misV) hm 1 1 one_pos (by rw [hI]; norm_num)
    rwa [grid_top] at this
  have hy2 : (misV.codePt 1 (misV.mv 1 (misV.I + 1))).2 < (misV.grid 1 1).2 := by
    have h2 := grid_lt (D := misV) hm 1 1 (show 1 < 15 by norm_num) (by rw [hI]; norm_num)
    have h3 := hA.2
    have e : (misV.grid 1 15).2 = -Real.sin (((misV.I : ℝ) - 1) * misV.alpha) := by
      show -(1 * Real.sin (((15 : ℕ) : ℝ) * misV.alpha)) = _
      rw [hI]; norm_num
    rw [e] at h2; linarith
  have hx2 : (misV.codePt 1 (misV.mv 1 (misV.I + 1))).1 ^ 2 +
      (misV.codePt 1 (misV.mv 1 (misV.I + 1))).2 ^ 2 = 1 := hA.1
  have hx3 : (misV.grid 1 1).1 ^ 2 + (misV.grid 1 1).2 ^ 2 = 1 := grid_onC h1 1
  have hs2 := side_codePt (D := misV) hm h1 hg
  have hs3 := side_grid (D := misV) h1 (i := 1) (by rw [hI]; norm_num)
  have hc2 := code_codePt (D := misV) hm h1 hg
  have e0 : midX (mis 0) (mis 1) = 0 := by simp [midX, mis, misW]
  have e1 : radius (mis 0) (mis 1) = 1 := by simp [radius, mis, misW]; norm_num
  have hw : ∀ i, unitOf mis 0 1 i = misW i := fun i => by
    unfold unitOf Program.unit
    rw [e0, e1]
    simp [mis, misW]
  have hw2 : unitOf mis 0 1 2 = misV.codePt 1 (misV.mv 1 (misV.I + 1)) := hw 2
  have hw3 : unitOf mis 0 1 3 = misV.grid 1 1 := hw 3
  have hD : Diam mis 0 1 := by
    refine ⟨by simp [mis, misW], by simp [mis, misW], fun i h0 h2 => ?_⟩
    unfold InDisc
    rw [e0, e1]
    fin_cases i
    · exact absurd rfl h0
    · exact absurd rfl h2
    · simp only [mis, misW]
      simp
      exact ⟨hy2.trans hy3, hx2.le⟩
    · simp only [mis, misW]
      simp
      exact ⟨hy3, hx3.le⟩
  have hC : ∀ i, OnC (unitOf mis 0 1 i) := fun i => by
    rw [hw i]
    fin_cases i
    · show OnC ((-1 : ℝ), (0 : ℝ)); norm_num [OnC]
    · show OnC ((1 : ℝ), (0 : ℝ)); norm_num [OnC]
    · exact hA.1
    · exact grid_onC h1 1
  have hinj : Function.Injective mis := by
    intro i j e
    have h2 : (misW i).2 = (misW j).2 := by
      have := congrArg (fun q : P => q 1) e
      simpa [mis] using this
    have h3 : (misW i).1 = (misW j).1 := by
      have := congrArg (fun q : P => q 0) e
      simpa [mis] using this
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [misW] at h2 h3; try linarith)
  have htw : Twice misCol := by unfold Twice misCol; decide
  have hab : misCol 0 ≠ misCol 1 := by unfold misCol; decide
  have hring : Ring mis 0 1 := ⟨hD, hC⟩
  have honly : Only misV (unitOf mis 0 1) 0 1 2 := by
    refine ⟨by decide, by decide, by rw [hw2]; exact hA, fun j h2 h3 h4 => ?_⟩
    fin_cases j
    · exact absurd rfl h2
    · exact absurd rfl h3
    · rfl
    · exact absurd (hw3 ▸ h4) hA'
  have hG : Grid misCol mis := by
    rw [grid_iff hring hinj htw hR]
    refine ⟨fun j j' h2 h3 h4 h5 h6 h7 h8 =>
      absurd ((honly.only j h2 h3 h7).trans (honly.only j' h4 h5 h8).symm) h6, fun j h2 h3 => ?_⟩
    fin_cases j
    · exact absurd rfl h2
    · exact absurd rfl h3
    · exact Or.inl honly.arc
    · refine Or.inr ?_
      show 0 < misV.idx (unitOf mis 0 1 3)
      rw [hw3, hidx]; exact one_pos
  have hsd : side (unitOf mis 0 1 2) = side (unitOf mis 0 1 3) := by rw [hw2, hw3, hs2, hs3]
  have hcode : misV.code (unitOf mis 0 1 2) = misV.mv (misV.idx (unitOf mis 0 1 3)) (misV.I + 1) := by
    rw [hw2, hw3, hidx]; exact hc2
  have htgt : misV.I + 1 ≠ tgt misV (unitOf mis 0 1) misCol 0 1 3 := by
    unfold tgt
    rw [hw3, hs3]
    have : ¬ misCol 3 = misCol (endI 0 1 (-1 : ℝ)) := by
      unfold endI; rw [ite_eq_right (by norm_num)]; unfold misCol; decide
    rw [ite_eq_right this]; omega
  refine ⟨htw, ⟨0, 1, hab⟩, hinj, hG, fun h => ?_, fun s hs => ?_⟩
  · exact htgt (h 0 1 hD hab 2 (by decide) (by decide) honly.arc 3 (by decide) (by decide)
      (by rw [hw3]; exact hA') hsd (misV.I + 1) (Nat.lt_succ_self _) (by rw [hM, hI]; norm_num) hcode).1
  · exact misled_jump htw hab hs hinj hring hG honly (by decide) (by decide) (by decide) hsd
      (Nat.lt_succ_self _) (by rw [hM, hI]; norm_num) hcode htgt rfl

end G9

end

end MobilityMatters.Survey.Separation.Opaque.StageGrid
