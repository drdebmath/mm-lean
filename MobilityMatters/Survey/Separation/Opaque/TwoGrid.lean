module

public import Mathlib.Analysis.Real.Pi.Bounds
public import MobilityMatters.Survey.Separation.Opaque.StageGrid
public import MobilityMatters.Survey.Separation.Opaque.RevisedTwo

@[expose] public section

/-!
# Separation of opaque robots in SSYNC: stage 3 and the return, for the second revision of the program

Hub task #6980, for [Pyati2026Separation], Theorem 1 (arXiv version 2510.22434; the journal version was not
read), over **the revised program, second revision** (R6 to R14, `Opaque/RevisedTwo.lean`), not the algorithm as
printed.  The task asks for `∃ c, Lemma4' revStep2 c` and `∃ c, ReturnG9' revStep2 c`.  **Neither is proved here.**
Both are derived from one statement, `Rebuild`, about the stages 1 and 2, which is NOT PROVED.  All of stage 3 and
all of the signalling with diameter robots of two colours is proved without it.

| source | Lean name | status |
|---|---|---|
| Lemma 4, p. 20, start with the flag | `lemma4_flag` | PROVED, 2 epochs per robot |
| Lemma 4, p. 20, nobody on a heir place | `to_grid_noHeir` | PROVED, 2 epochs per robot |
| the same, the arcs of the leaders being silent | `to_grid_silent` | PROVED, 2 epochs per robot |
| repair R9, somebody on a heir place: an end goes inside | `heir_opened` | PROVED, 1 epoch per robot |
| signalling, pp. 12-13, from the grid with ends of any colours | `grid_opened` | PROVED, 4 epochs per robot; its goal is `SameExt2` and `OneCircle`, OR `Opened` |
| repair G9, start with `Honest` codes | `returnG9_honest` | PROVED (CONDITIONAL: `Honest` at the start), 4 epochs per robot |
| from `Opened` back to the semicircle (Lemmas 1 to 3, pp. 16-19) | `Rebuild` | STATED ONLY, not proved for `revStep2` |
| Lemma 4, `Lemma4' revStep2 (c + 3)` | `lemma4'_of_rebuild` | PROVED (CONDITIONAL: `Rebuild revStep2 c`) |
| repair G9, `ReturnG9' revStep2 (c + 10)` | `returnG9'_of_rebuild` | PROVED (CONDITIONAL: `Rebuild revStep2 c`) |
| Theorem 1, p. 23 | `OpaqueModel.Theorem1` | NOT PROVED here |

Every row from `LeadsTo` also has the hypotheses in `Run`: two robots of every colour, fair SSYNC, and distinct
positions at all times (field `inj`); and two colours are used.  No survey row is booked.

## Why the semicircle alone is not enough

* `Lemma4'` with `f = false` admits a robot that is on a heir place from the start.  An end then goes inside.
* `ReturnG9'` admits a leader that shows a wrong code by accident (`StageGrid.grid_misleads`).  A robot of the wrong
  colour is then sent to a heir place, and an end goes inside.

After this the extreme robots need not be level (`Opened`: all on one circle, not above its middle, no diameter).
So the stages 1 and 2 must run again.  `Lemma1'` and `Lemma3'` do not give this as they are stated: their goal
allows a heir or a wrong code again, so the same accident could come back.  `Rebuild` asks for the semicircle with
`NoHeir` and `Silent` (no code but 0 for the diameter robots).

## The second revision is superseded

`Lemma3' revStep2 c` is false for every `c` (#6979, `TwoLanding.not_lemma3'_revStep2`), so the statements here
cannot give Theorem 1 for `revStep2`.  That start is not `Circle`, `Grid` or `Opened`: a robot outside of the disc
is hidden by one inside.  So it refutes none of the statements of this file.  Whether it can be reached from an
`Opened` configuration is not proved; the search below did not meet a deadlock.

## Search (scratch, `ownscratch/lane1/6980/sim`, 1500 bits, not exact, no proof)

* 27120 starts on the semicircle with a heir and 26724 on the grid with a misleading code, `n ≤ 6`: the goal was
  always reached, after at most 1.83 and 2.75 epochs per robot.
* About 69000 `Opened` starts, `n ≤ 9`: the goal of `Rebuild` was always reached, after at most 1.56 epochs per robot.

## What a third revision can use

The proofs use the rule only through `rule2_circle`, `rule2_left`, `rule2_right` and the fact that all robots
on a semicircle see each other.  A rule that agrees with `rule2` when all robots are on the semicircle needs only
those three lemmas again, with the same `act2` (by reading, not compiled for another rule).
-/

namespace MobilityMatters.Survey.Separation.Opaque.TwoGrid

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
open MobilityMatters.Survey.Separation.Opaque.StageGrid
open MobilityMatters.Survey.Separation.Opaque.RevisedTwo

noncomputable section

open Classical

/-! ## The destinations of the second revision on the semicircle -/

section Dest

variable {n m : ℕ} {p q : Config n} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b i : Fin n}
  {R : View m} {s e : ℝ}

theorem pm_mul (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) : s * e = 1 ∨ s * e = -1 := by
  rcases hs with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num

theorem heirPt_num {D D' : View m} (h : D.n = D'.n) : heirPt D = heirPt D' := by
  funext s; unfold heirPt; rw [alpha_num h]

theorem refl_heirPt (D : View m) (s e : ℝ) : refl s (heirPt D e) = heirPt D (s * e) :=
  refl_polar' _ _ _ _

/-- Nobody is on a heir place. -/
def NoH (R : View m) (w : Fin n → ℝ × ℝ) (a b : Fin n) : Prop :=
  ∀ j, j ≠ a → j ≠ b → ∀ e : ℝ, (e = 1 ∨ e = -1) → w j ≠ heirPt R e

theorem heirIn_iff (H : SemiWorld w col a b) (hs : s = 1 ∨ s = -1) (hR : R.n = n) (ha : i ≠ a)
    (hb : i ≠ b) : HeirIn (rv w col s i) ↔ ¬ NoH R w a b := by
  have hsame := heirPt_num (rv_same (col := col) H hs hR i)
  constructor
  · rintro ⟨e, he, h⟩ hN
    have key : ∀ j, refl s (w j) = heirPt (rv w col s i) e → w j = heirPt R (s * e) := fun j h => by
      rw [← refl_heirPt, ← hsame, ← h, InnerPoint.refl_refl hs]
    rcases h with h | ⟨o, ho, h⟩
    · exact hN i ha hb _ (pm_mul hs he) (key i h)
    · obtain ⟨j, -, h1, h2, rfl⟩ := (rv_others H hs).1 ho
      exact hN j h1 h2 _ (pm_mul hs he) (key j h)
  · intro h
    unfold NoH at h
    push Not at h
    obtain ⟨j, h1, h2, e, he, h⟩ := h
    have h3 : refl s (w j) = heirPt (rv w col s i) (s * e) := by rw [h, refl_heirPt, hsame]
    refine ⟨s * e, pm_mul hs he, ?_⟩
    by_cases hj : j = i
    · subst hj; exact Or.inl h3
    · exact Or.inr ⟨_, (rv_others H hs).2 ⟨j, hj, h1, h2, rfl⟩, h3⟩

/-- The destination of robot `i` in the global frame, all robots in sight. -/
def ruleAt (q : Config n) (col : Fin n → Fin m) (i : Fin n) : P := rule2 (q i) (allOthers q col i)

theorem dest_eq (h : Circle p) (hp : Function.Injective p) (s : ℝ) (i : Fin n) :
    Revised.destOf revisedTwo col s p i = flip s (ruleAt (fun j => flip s (p j)) col i) := by
  unfold Revised.destOf
  rw [InnerPoint.globalView_all fun _ _ hij => h.sees hp hij]
  rfl

theorem onC_mirror {z : ℝ × ℝ} (h : OnC z) : OnC (refl (-1) z) := by
  unfold OnC InnerPoint.refl at *; simpa using h

theorem ring_mirror (h : Ring p a b) : Ring (fun j => flip (-1) (p j)) b a :=
  ⟨InnerPoint.diam_mirror h.diam, fun i => by
    rw [InnerPoint.unitOf_mirror h.diam]; exact onC_mirror (h.onC i)⟩

theorem unit_mirror (H : Diam p a b) (x : P) : Program.unit (p a) (p b) (flip (-1) x) =
    refl (-1) (Program.unit (flip (-1) (p b)) (flip (-1) (p a)) x) := by
  have e : |-p a 0 - -p b 0| = |p b 0 - p a 0| := by congr 1; ring
  refine Prod.ext ?_ ?_
  · simp only [Program.unit, InnerPoint.refl, midX, radius, InnerPoint.flip_fst, neg_mul, one_mul, e]
    ring
  · simp only [Program.unit, InnerPoint.refl, radius, InnerPoint.flip_fst, InnerPoint.flip_snd,
      neg_mul, one_mul, e, H.level]

theorem rv_mirror (H : Diam p a b) (i : Fin n) : rv (unitOf p a b) col (-1) i =
    rv (unitOf (fun j => flip (-1) (p j)) b a) col 1 i := by
  unfold rv InnerPoint.viewIn InnerPoint.discOf
  simp only [InnerPoint.unitOf_mirror H, InnerPoint.refl_one]

theorem rv_one (p : Config n) (a b i : Fin n) :
    Revised.viewIn p a b col i = rv (unitOf p a b) col 1 i := by
  unfold Revised.viewIn rv InnerPoint.viewIn InnerPoint.discOf
  simp only [InnerPoint.refl_one]

/-- **A small shift of robot `i` along the semicircle**: outwards by less than a third of the distance to
every other column, to no rational point. -/
structure Sh (w : Fin n → ℝ × ℝ) (i : Fin n) (u : ℝ × ℝ) : Prop where
  onC : OnC u
  low : u.2 < 0
  rat : ∀ q r : ℚ, u ≠ (r * Real.cos (q * Real.pi), -(r * Real.sin (q * Real.pi)))
  far : ∃ δ : ℝ, 0 < δ ∧ u.1 = (w i).1 + side (w i) * δ ∧
    ∀ j, j ≠ i → (w j).1 ≠ (w i).1 → 3 * δ < |(w j).1 - (w i).1|

theorem sh_mirror {u : ℝ × ℝ} (h : Sh (fun j => refl (-1) (w j)) i u) : Sh w i (refl (-1) u) where
  onC := onC_mirror h.onC
  low := h.low
  rat q r e := by
    refine h.rat (1 - q) r ?_
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [InnerPoint.refl] at e1 e2
    have h1 : ((1 - q : ℚ) : ℝ) * Real.pi = Real.pi - q * Real.pi := by push_cast; ring
    rw [h1, Real.cos_pi_sub, Real.sin_pi_sub]
    exact Prod.ext (by simp only; linarith) e2
  far := by
    obtain ⟨δ, h1, h2, h3⟩ := h.far
    refine ⟨δ, h1, ?_, fun j hj hx => ?_⟩
    · rw [side_refl (Or.inr rfl)] at h2
      simp only [InnerPoint.refl] at h2 ⊢; linarith
    · have := h3 j hj (by simpa [InnerPoint.refl] using hx)
      simp only [InnerPoint.refl] at this
      rwa [show -1 * (w j).1 - -1 * (w i).1 = -((w j).1 - (w i).1) by ring, abs_neg] at this

theorem shift_sh (h : Ring p a b) (ha : i ≠ a) (hb : i ≠ b) (h0 : (unitOf p a b i).1 ≠ 0) :
    Sh (unitOf p a b) i (Program.unit (p a) (p b)
      (shift (p a) (p b) (p i) ((allOthers p col i).image Prod.fst))) := by
  have H := h.diam
  have hr := H.radius_pos
  obtain ⟨h1, h2⟩ := H.between ha hb
  set S := (allOthers p col i).image Prod.fst with hS
  have hA : p a ∈ S := InnerPoint.mem_pos.2 ⟨a, ha.symm, rfl⟩
  have hB : p b ∈ S := InnerPoint.mem_pos.2 ⟨b, hb.symm, rfl⟩
  have hgood := shift_good hA hB h1 h2 fun _ => ⟨(H.below i ha hb).1, onCirc_of_onC H (h.onC i)⟩
  have hz := horiz_pos ⟨p a, hA, h1.ne⟩
  obtain ⟨v, ⟨⟨v0, v1⟩, -⟩, e⟩ := aim_eq (S := S) (z := p i)
    fun v => lower (p a) (p b) (col3 (p i) S (away (p a) (p b) (p i) * v.1))
  have e' : shift (p a) (p b) (p i) S =
    lower (p a) (p b) (col3 (p i) S (away (p a) (p b) (p i) * v.1)) := e
  have haw : away (p a) (p b) (p i) = side (unitOf p a b i) := by
    have h3 : (unitOf p a b i).1 = (p i 0 - midX (p a) (p b)) / radius (p a) (p b) := rfl
    unfold away side
    rw [h3] at h0 ⊢
    by_cases h4 : p i 0 < midX (p a) (p b)
    · have h5 : (p i 0 - midX (p a) (p b)) / radius (p a) (p b) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hr
      rw [ite_eq_left h4, ite_eq_right (not_lt.2 h5.le), ite_eq_left h5]
    · have h5 : 0 < (p i 0 - midX (p a) (p b)) / radius (p a) (p b) :=
        lt_of_le_of_ne (div_nonneg (by linarith) hr.le) (Ne.symm h0)
      rw [ite_eq_right h4, ite_eq_left h5]
  have hsd := side_pm h0
  obtain ⟨h3, h4⟩ := col3_between hA hB h1 h2 (w := away (p a) (p b) (p i) * v.1) (by
    rw [haw, abs_lt]; rcases hsd with h | h <;> rw [h] <;> constructor <;> linarith)
  set x := col3 (p i) S (away (p a) (p b) (p i) * v.1) with hx
  have hrad := H.radius_eq
  have hin : 0 < radius (p a) (p b) ^ 2 - (x - midX (p a) (p b)) ^ 2 := by
    rw [hrad]; unfold midX; nlinarith
  have hsq := Real.sqrt_pos.2 hin
  have hsq2 := Real.sq_sqrt hin.le
  set y := √(radius (p a) (p b) ^ 2 - (x - midX (p a) (p b)) ^ 2) with hy
  have hu : Program.unit (p a) (p b) (shift (p a) (p b) (p i) S) =
      ((x - midX (p a) (p b)) / radius (p a) (p b), -y / radius (p a) (p b)) := by
    rw [e']
    refine Prod.ext ?_ ?_
    · simp [Program.unit, lower]
    · simp only [Program.unit, lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      congr 1; rw [← hy]; ring
  refine ⟨?_, ?_, fun c d hc => ?_, v.1 * (horiz (p i) S / 3) / radius (p a) (p b), by positivity,
    ?_, fun j hj hne => ?_⟩
  · rw [hu]; unfold OnC; simp only; field_simp; linarith
  · rw [hu]; exact div_neg_of_neg_of_pos (by linarith) hr
  · rw [hu] at hc
    have e1 := (div_eq_iff hr.ne').1 (congrArg Prod.fst hc)
    have e2 := (div_eq_iff hr.ne').1 (congrArg Prod.snd hc)
    have hout : ∀ t : P, out (p i) t 1 = t := fun t => P_ext (by simp [out]) (by simp [out])
    have h5 := hgood.1 (p a) (Finset.mem_insert_of_mem hA) (p b) (Finset.mem_insert_of_mem hB) 1 1
      le_rfl le_rfl (by rw [hout, hout]; exact H.level) (by rw [hout, hout]; exact H.left)
    rw [hout, hout, e'] at h5
    refine h5 ⟨⟨?_, ?_, ?_⟩, c, d, ?_, ?_⟩
    · simpa [lower] using h3.le
    · simpa [lower] using h4.le
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hy]; linarith
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_zero]; linarith
    · simp only [lower, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hy]; linarith
  · rw [hu]
    show (x - midX (p a) (p b)) / radius (p a) (p b) =
      (p i 0 - midX (p a) (p b)) / radius (p a) (p b) + _
    rw [hx, haw]; unfold col3; field_simp; ring
  · have h5 : p j 0 ≠ p i 0 := fun h => hne (by
      show (p j 0 - _) / _ = (p i 0 - _) / _; rw [h])
    have h6 := horiz_le (InnerPoint.mem_pos.2 ⟨j, hj, rfl⟩ : p j ∈ S) h5
    have h7 : (unitOf p a b j).1 - (unitOf p a b i).1 = (p j 0 - p i 0) / radius (p a) (p b) := by
      show (p j 0 - _) / _ - (p i 0 - _) / _ = _; ring
    rw [h7, abs_div, abs_of_pos hr, show 3 * (v.1 * (horiz (p i) S / 3) / radius (p a) (p b)) =
      v.1 * horiz (p i) S / radius (p a) (p b) by ring]
    exact div_lt_div_of_pos_right (by nlinarith) hr

/-- The destination of a robot between the ends, in the global frame. -/
theorem mid_one (h : Ring p a b) (ha : i ≠ a) (hb : i ≠ b) :
    (act2 (rv (unitOf p a b) col 1 i) = .stay → ruleAt p col i = p i) ∧
      (∀ u, act2 (rv (unitOf p a b) col 1 i) = .go u →
        Program.unit (p a) (p b) (ruleAt p col i) = u) ∧
      (act2 (rv (unitOf p a b) col 1 i) = .project → (unitOf p a b i).1 ≠ 0 →
        Sh (unitOf p a b) i (Program.unit (p a) (p b) (ruleAt p col i))) := by
  have hr := h.diam.radius_pos.ne'
  unfold ruleAt
  rw [rule2_circle h.diam h.onC ha hb, rv_one]
  refine ⟨fun e => by rw [e]; rfl, fun u e => ?_, fun e h0 => ?_⟩
  · rw [e]
    refine Prod.ext ?_ ?_
    · simp only [perform2, Program.perform, Program.unit, PiLp.toLp_apply, Matrix.cons_val_zero]
      field_simp; ring
    · simp only [perform2, Program.perform, Program.unit, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp; ring
  · rw [e]; exact shift_sh h ha hb h0

/-- **The destination of a robot between the ends**, for both signs. -/
theorem mid_dest (h : Ring p a b) (hp : Function.Injective p) (hs : s = 1 ∨ s = -1) (ha : i ≠ a)
    (hb : i ≠ b) :
    (act2 (rv (unitOf p a b) col s i) = .stay → Revised.destOf revisedTwo col s p i = p i) ∧
      (∀ u, act2 (rv (unitOf p a b) col s i) = .go u →
        Program.unit (p a) (p b) (Revised.destOf revisedTwo col s p i) = refl s u) ∧
      (act2 (rv (unitOf p a b) col s i) = .project → (unitOf p a b i).1 ≠ 0 →
        Sh (unitOf p a b) i (Program.unit (p a) (p b) (Revised.destOf revisedTwo col s p i))) := by
  rw [dest_eq h.circle hp]
  rcases hs with rfl | rfl
  · simp only [InnerPoint.flip_one, InnerPoint.refl_one]
    exact mid_one h ha hb
  · obtain ⟨h1, h2, h3⟩ := mid_one (col := col) (ring_mirror h) hb ha
    rw [rv_mirror h.diam]
    refine ⟨fun e => by rw [h1 e]; exact flip_flip (Or.inr rfl) _, fun u e => ?_, fun e h0 => ?_⟩
    · rw [unit_mirror h.diam, h2 u e]
    · rw [unit_mirror h.diam]
      have h4 := h3 e (by rw [InnerPoint.unitOf_mirror h.diam]; simpa [InnerPoint.refl] using h0)
      rw [show unitOf (fun j => flip (-1) (p j)) b a = fun j => refl (-1) (unitOf p a b j) from
        funext (InnerPoint.unitOf_mirror h.diam)] at h4
      exact sh_mirror h4

/-- One of the first `n` grid points of a half is free. -/
theorem exists_free_grid (_H : SemiWorld w col a b) (hR : R.n = n) (e : ℝ) :
    ∃ f : ℕ, 1 ≤ f ∧ f ≤ n ∧ ∀ j, j ≠ a → j ≠ b → w j ≠ R.grid e f := by
  by_contra hno
  push Not at hno
  have hm : 0 < m := (col a).pos
  have hI : n < R.I := by
    unfold View.I; rw [hR]
    calc n < 2 * n * 1 := by have := a.pos; omega
      _ ≤ 2 * n * m := Nat.mul_le_mul_left _ hm
  have h1 : ∀ f : ℕ, ∃ j, 1 ≤ f → f ≤ n → j ≠ a ∧ j ≠ b ∧ w j = R.grid e f := fun f => by
    by_cases h : 1 ≤ f ∧ f ≤ n
    · obtain ⟨j, h1, h2, h3⟩ := hno f h.1 h.2
      exact ⟨j, fun _ _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨a, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using h1
  have h2 := Finset.card_le_card_of_injOn (s := Finset.Icc 1 n) (t := body a b) g
    (fun f hf => by
      have := Finset.mem_Icc.1 hf
      exact mem_body.2 ⟨(hg f this.1 this.2).1, (hg f this.1 this.2).2.1⟩)
    (fun f hf f' hf' hff => by
      have h3 := Finset.mem_Icc.1 hf
      have h4 := Finset.mem_Icc.1 hf'
      have h5 : R.grid e f = R.grid e f' := by
        rw [← (hg f h3.1 h3.2).2.2, ← (hg f' h4.1 h4.2).2.2, hff]
      rcases lt_trichotomy f f' with h | h | h
      · exact absurd (congrArg Prod.snd h5) (grid_lt hm e e h (h4.2.trans hI.le)).ne'
      · exact h
      · exact absurd (congrArg Prod.snd h5) (grid_lt hm e e h (h3.2.trans hI.le)).ne)
  have h3 : body a b ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
    ⟨a, Finset.mem_univ _, fun h => (mem_body.1 h).1 rfl⟩
  have h4 := Finset.card_lt_card h3
  rw [Finset.card_univ, Fintype.card_fin] at h4
  rw [Nat.card_Icc] at h2
  omega

theorem endI_one (a b : Fin n) : endI a b 1 = b := by unfold endI; rw [ite_eq_left one_pos]
theorem endI_neg (a b : Fin n) : endI a b (-1) = a := by
  unfold endI; rw [ite_eq_right (by norm_num)]

/-- What the end `E` does: with a robot on the heir place of its side it goes to a free grid point of this
side, and else it stays. -/
def EndDoes (R : View m) (w : Fin n → ℝ × ℝ) (a b : Fin n) (e : ℝ) (z : P) (x : P) (u : ℝ × ℝ) : Prop :=
  ((∃ j, j ≠ a ∧ j ≠ b ∧ w j = heirPt R e) → ∃ f : ℕ, 1 ≤ f ∧ f ≤ n ∧ u = R.grid e f) ∧
    ((¬ ∃ j, j ≠ a ∧ j ≠ b ∧ w j = heirPt R e) → x = z)

theorem end_one (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (h2 : TwoColours col)
    (hR : R.n = n) (he : e = 1 ∨ e = -1) :
    EndDoes R (unitOf p a b) a b e (p (endI a b e)) (ruleAt p col (endI a b e))
      (Program.unit (p a) (p b) (ruleAt p col (endI a b e))) := by
  have H := h.world hp htw
  have hr := h.diam.radius_pos.ne'
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  -- the test of the rule
  have hL : ∀ E : Fin n, (E = a ∨ E = b) → (Leaves (p a) (p b) (p E) (allOthers p col E)
      ((allOthers p col E).image Prod.fst) e ↔ ∃ j, j ≠ a ∧ j ≠ b ∧ unitOf p a b j = heirPt R e) := by
    intro E hE
    unfold Leaves
    rw [Revised.viewAt_all, rv_one, heirPt_num (rv_same (col := col) H h1 hR E)]
    constructor
    · rintro ⟨-, -, -, o, ho, h3⟩
      obtain ⟨j, -, h4, h5, rfl⟩ := (rv_others H h1).1 ho
      exact ⟨j, h4, h5, by rw [← h3]; exact (InnerPoint.refl_one _).symm⟩
    · rintro ⟨j, h4, h5, h3⟩
      refine ⟨h.diam.level, fun x hx hxa hxb => ?_, rv_k H h2 1 E, _, (rv_others H h1).2
        ⟨j, by rcases hE with rfl | rfl <;> assumption, h4, h5, rfl⟩, by rw [← h3]; exact InnerPoint.refl_one _⟩
      obtain ⟨k, -, rfl⟩ := InnerPoint.mem_pos.1 hx
      exact ⟨(h.diam.below k (fun e => hxa (by rw [e])) fun e => hxb (by rw [e])).1,
        onCirc_of_onC h.diam (h.onC k)⟩
  -- the free grid point
  have hF : ∀ E : Fin n, 1 ≤ freeIdx (Revised.viewIn p a b col E) e ∧
      freeIdx (Revised.viewIn p a b col E) e ≤ n := by
    intro E
    rw [rv_one]
    obtain ⟨f, h3, h4, h5⟩ := exists_free_grid H hR e
    have h6 : 1 ≤ f ∧ ∀ o ∈ (rv (unitOf p a b) col 1 E).others,
        o.1 ≠ (rv (unitOf p a b) col 1 E).grid e f := by
      refine ⟨h3, fun o ho => ?_⟩
      obtain ⟨j, -, h7, h8, rfl⟩ := (rv_others H h1).1 ho
      rw [grid_num (rv_same H h1 hR E)]
      simp only [InnerPoint.refl_one]
      exact h5 j h7 h8
    have h7 : ∃ i : ℕ, 1 ≤ i ∧ ∀ o ∈ (rv (unitOf p a b) col 1 E).others,
        o.1 ≠ (rv (unitOf p a b) col 1 E).grid e i := ⟨f, h6⟩
    unfold freeIdx
    rw [dite_eq_left h7]
    exact ⟨(Nat.find_spec h7).1, (Nat.find_min' h7 h6).trans h4⟩
  have hgr : ∀ E, (Revised.viewIn p a b col E).grid = R.grid := fun E => by
    rw [rv_one]; exact grid_num (rv_same H h1 hR E)
  have hun : ∀ u : ℝ × ℝ, Program.unit (p a) (p b)
      !₂[midX (p a) (p b) + radius (p a) (p b) * u.1, p a 1 + radius (p a) (p b) * u.2] = u := by
    intro u
    refine Prod.ext ?_ ?_
    · simp only [Program.unit, Matrix.cons_val_zero]; field_simp; ring
    · simp only [Program.unit, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp; ring
  rcases he with rfl | rfl
  · rw [endI_one]
    unfold ruleAt
    rw [rule2_right h.diam]
    constructor
    · intro h3
      rw [ite_eq_left ((hL b (Or.inr rfl)).2 h3), hun, hgr]
      exact ⟨_, (hF b).1, (hF b).2, rfl⟩
    · intro h3; rw [ite_eq_right (mt (hL b (Or.inr rfl)).1 h3)]
  · rw [endI_neg]
    unfold ruleAt
    rw [rule2_left h.diam]
    constructor
    · intro h3
      rw [ite_eq_left ((hL a (Or.inl rfl)).2 h3), hun, hgr]
      exact ⟨_, (hF a).1, (hF a).2, rfl⟩
    · intro h3; rw [ite_eq_right (mt (hL a (Or.inl rfl)).1 h3)]

/-- **The destination of an end**, for both signs. -/
theorem end_dest (h : Ring p a b) (hp : Function.Injective p) (htw : Twice col) (h2 : TwoColours col)
    (hR : R.n = n) (hs : s = 1 ∨ s = -1) (he : e = 1 ∨ e = -1) :
    EndDoes R (unitOf p a b) a b e (p (endI a b e))
      (Revised.destOf revisedTwo col s p (endI a b e))
      (Program.unit (p a) (p b) (Revised.destOf revisedTwo col s p (endI a b e))) := by
  rw [dest_eq h.circle hp]
  rcases hs with rfl | rfl
  · simp only [InnerPoint.flip_one]; exact end_one h hp htw h2 hR he
  · have hp' : Function.Injective fun j => flip (-1) (p j) := fun x y hxy => hp (by
      have := congrArg (flip (-1)) hxy
      simpa only [flip_flip (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1)] using this)
    have hE : endI b a (-e) = endI a b e := by
      rcases he with rfl | rfl
      · rw [endI_neg, endI_one]
      · rw [neg_neg, endI_neg, endI_one]
    have h3 := end_one (ring_mirror h) hp' htw h2 hR (e := -e) (by
      rcases he with rfl | rfl <;> norm_num)
    rw [hE] at h3
    have hiff : (∃ j, j ≠ b ∧ j ≠ a ∧ unitOf (fun j => flip (-1) (p j)) b a j = heirPt R (-e)) ↔
        ∃ j, j ≠ a ∧ j ≠ b ∧ unitOf p a b j = heirPt R e := by
      refine exists_congr fun j => ?_
      rw [InnerPoint.unitOf_mirror h.diam, ← neg_one_mul e, ← refl_heirPt]
      exact ⟨fun h => ⟨h.2.1, h.1, InnerPoint.refl_inj (Or.inr rfl) h.2.2⟩,
        fun h => ⟨h.2.1, h.1, by rw [h.2.2]⟩⟩
    unfold EndDoes at h3 ⊢
    rw [hiff] at h3
    refine ⟨fun h4 => ?_, fun h4 => ?_⟩
    · obtain ⟨f, h5, h6, h7⟩ := h3.1 h4
      refine ⟨f, h5, h6, ?_⟩
      rw [unit_mirror h.diam, h7, refl_grid]; congr 1; ring
    · rw [h3.2 h4]; exact flip_flip (Or.inr rfl) _

end Dest

/-! ## Heir places, shifts and codes -/

section Places

variable {n m : ℕ} {w : Fin n → ℝ × ℝ} {i : Fin n} {D : View m} {u : ℝ × ℝ} {e : ℝ}

theorem I_two (hm : 0 < m) : 2 ≤ D.I := by
  have h1 : 0 < D.n := Nat.succ_pos _
  have h2 := Nat.mul_pos h1 hm
  unfold View.I; rw [Nat.mul_assoc]; omega

theorem sin_heir (hm : 0 < m) {t : ℝ} (h1 : D.alpha ≤ t) (h2 : t ≤ Real.pi / 2) :
    Real.sin (D.alpha / 2) < Real.sin t := by
  have h3 := alpha_pos (D := D) hm
  exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) h2 (by linarith)

theorem heir_snd (D : View m) (e : ℝ) : (heirPt D e).2 = -Real.sin (D.alpha / 2) := by
  show -(1 * Real.sin _) = _; rw [one_mul]

/-- The heir places are above all grid points. -/
theorem grid_below_heir (hm : 0 < m) (e e' : ℝ) {f : ℕ} (h1 : 1 ≤ f) (h2 : f ≤ D.I) :
    (D.grid e f).2 < (heirPt D e').2 := by
  have h3 := alpha_pos (D := D) hm
  have h4 : (1 : ℝ) ≤ f := by exact_mod_cast h1
  have h5 : (f : ℝ) * D.alpha ≤ Real.pi / 2 := by
    rw [← I_alpha (D := D) hm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2) h3.le
  have := sin_heir (D := D) hm (t := f * D.alpha) (by nlinarith) h5
  rw [heir_snd]; show -(1 * Real.sin _) < _; linarith

/-- Leaders and robots on grid points are below the heir places. -/
theorem below_heir (hm : 0 < m) (e : ℝ) (h : D.Arc u ∨ 0 < D.idx u) : u.2 < (heirPt D e).2 := by
  have h3 := alpha_pos (D := D) hm
  rw [heir_snd]
  rcases h with h | h
  · have h4 : (2 : ℝ) ≤ D.I := by exact_mod_cast I_two (D := D) hm
    have := sin_heir (D := D) hm (t := ((D.I : ℝ) - 1) * D.alpha) (by nlinarith)
      (by have := I_alpha (D := D) hm; nlinarith)
    linarith [h.2]
  · obtain ⟨h1, h2⟩ := idx_spec h
    have h4 : (1 : ℝ) ≤ D.idx u := by exact_mod_cast h
    have h5 : (D.idx u : ℝ) * D.alpha ≤ Real.pi / 2 := by
      rw [← I_alpha (D := D) hm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1.le) h3.le
    have := sin_heir (D := D) hm (t := D.idx u * D.alpha) (by nlinarith) h5
    rw [h2]; linarith

theorem heir_neg (hm : 0 < m) (e : ℝ) : (heirPt D e).2 < 0 := by
  have h3 := alpha_pos (D := D) hm
  have h4 : (2 : ℝ) ≤ D.I := by exact_mod_cast I_two (D := D) hm
  have := Real.sin_pos_of_pos_of_lt_pi (x := D.alpha / 2) (by linarith)
    (by have := I_alpha (D := D) hm; nlinarith)
  rw [heir_snd]; linarith

theorem heir_onC (he : e = 1 ∨ e = -1) : OnC (heirPt D e) := by
  have := polar_sq he (D.alpha / 2) 1; rw [one_pow] at this; exact this

theorem noH_of_gw {R : View m} {a b : Fin n} (hm : 0 < m) (h : GW R w a b) : NoH R w a b :=
  fun j h1 h2 e _ h3 => by
    have := below_heir hm e (h.2 j h1 h2)
    rw [h3] at this; exact lt_irrefl _ this

/-- A small shift does not end at a rational multiple of `π`. -/
theorem Sh.ne_polar (h : Sh w i u) (he : e = 1 ∨ e = -1) (t : ℚ) : u ≠ polar e (t * Real.pi) 1 := by
  intro h1
  rcases he with rfl | rfl
  · refine h.rat t 1 (h1.trans ?_)
    unfold polar; push_cast; simp
  · refine h.rat (1 - t) 1 (h1.trans ?_)
    have h2 : ((1 - t : ℚ) : ℝ) * Real.pi = Real.pi - t * Real.pi := by push_cast; ring
    rw [h2, Real.cos_pi_sub, Real.sin_pi_sub]
    unfold polar; push_cast; simp

theorem Sh.ne_heir (h : Sh w i u) (he : e = 1 ∨ e = -1) : u ≠ heirPt D e := by
  have h1 : D.alpha / 2 = ((1 / (4 * (D.I : ℚ)) : ℚ) : ℝ) * Real.pi := by
    unfold View.alpha; push_cast; ring
  unfold heirPt; rw [h1]; exact h.ne_polar he _

/-- After a small shift a leader shows nothing. -/
theorem Sh.code (h : Sh w i u) : D.code u = 0 := by
  by_contra h0
  obtain ⟨-, h1⟩ := code_spec (Nat.pos_of_ne_zero h0)
  obtain ⟨e, he, h2⟩ := eq_polar h.onC h1
  have h3 : Real.pi / 2 - D.alpha * (D.code u + 1) / (D.G + 1) =
      ((1 / 2 - 1 / (2 * (D.I : ℚ)) * (D.code u + 1) / (D.G + 1) : ℚ) : ℝ) * Real.pi := by
    unfold View.alpha; push_cast; ring
  rw [h3] at h2
  exact h.ne_polar he _ h2

/-- **A shift from the signalling arc ends far below the first `n` grid points.** -/
theorem Sh.below {R : View m} {col : Fin n → Fin m} {a b : Fin n} (H : SemiWorld w col a b)
    (hR : R.n = n) (hm : 2 ≤ m) (ha : i ≠ a) (hb : i ≠ b) (h : Sh w i u) (hA : R.Arc (w i))
    (h0 : (w i).1 ≠ 0) {r : ℕ} (hr : r ≤ n) : u.2 < (R.grid 1 r).2 := by
  have hm0 : 0 < m := by omega
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.succ_le_of_lt a.pos)
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hal := alpha_pos (D := R) hm0
  have hI := I_alpha (D := R) hm0
  have hIe : (R.I : ℝ) = 2 * n * m := by unfold View.I; rw [hR]; push_cast; ring
  have hpi := Real.pi_lt_d2
  have h1 : (n : ℝ) * R.alpha ≤ 0.4 := by
    have : 4 * (n * R.alpha) ≤ (R.I : ℝ) * R.alpha := by
      rw [hIe]; have := mul_pos (lt_of_lt_of_le one_pos hn) hal; nlinarith
    linarith
  have h2 : R.alpha ≤ 0.4 := by nlinarith
  -- the old place is near the axis
  have h3 : |(w i).1| < 0.4 := by
    have h4 := hA.2
    rw [show ((R.I : ℝ) - 1) * R.alpha = Real.pi / 2 - R.alpha by linarith,
      Real.sin_pi_div_two_sub] at h4
    have h5 := H.onC i
    unfold OnC at h5
    have h6 := Real.sin_sq_add_cos_sq R.alpha
    have h7 : 0 ≤ Real.cos R.alpha := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three],
      by linarith [Real.pi_gt_three]⟩
    have h8 : (w i).1 ^ 2 < Real.sin R.alpha ^ 2 := by nlinarith
    have h9 : 0 ≤ Real.sin R.alpha :=
      Real.sin_nonneg_of_nonneg_of_le_pi hal.le (by linarith [Real.pi_gt_three])
    exact (abs_lt_of_sq_lt_sq h8 h9 |> abs_lt.2 ∘ abs_lt.1).trans_le ((Real.sin_le hal.le).trans h2)
  -- the new one is not far from it
  obtain ⟨δ, h4, h5, h6⟩ := h.far
  have h7 : |u.1| < 0.6 := by
    have hx := abs_lt.1 h3
    rcases side_pm h0 with hs | hs <;> rw [hs] at h5
    · have h8 : 0 < (w i).1 := by
        by_contra h9
        unfold side at hs
        rw [ite_eq_right h9] at hs
        split_ifs at hs <;> norm_num at hs
      have h9 := h6 b hb.symm (by rw [H.right]; simp only [endR]; linarith)
      rw [H.right, abs_of_pos (by simp only [endR]; linarith)] at h9
      simp only [endR] at h9
      rw [abs_lt]; constructor <;> linarith
    · have h8 : (w i).1 < 0 := by
        unfold side at hs
        split_ifs at hs with h9 h9
        · norm_num at hs
        · exact h9
        · norm_num at hs
      have h9 := h6 a ha.symm (by rw [H.left]; simp only [endL]; linarith)
      rw [H.left, abs_of_neg (by simp only [endL]; linarith)] at h9
      simp only [endL] at h9
      rw [abs_lt]; constructor <;> linarith
  set θ := (r : ℝ) * R.alpha with hθ
  have hr' : (r : ℝ) ≤ n := by exact_mod_cast hr
  have h8 : θ ≤ 0.4 := (mul_le_mul_of_nonneg_right hr' hal.le).trans h1
  have h9 : 0 ≤ θ := by positivity
  have h10 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h11 : 0.92 ≤ Real.cos θ := by nlinarith
  have h12 := h.onC
  unfold OnC at h12
  have h13 := Real.sin_sq_add_cos_sq θ
  have h14 : u.1 ^ 2 < 0.6 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u.1]
  have h15 : Real.sin θ ^ 2 < (-u.2) ^ 2 := by nlinarith
  have h16 := abs_lt_of_sq_lt_sq h15 (by linarith [h.low])
  show u.2 < -(1 * Real.sin θ)
  linarith [le_abs_self (Real.sin θ)]

theorem arc_below {R : View m} (hR : R.n = n) (hn : 0 < n) (hm : 0 < m) (hA : R.Arc u) {r : ℕ}
    (hr : r ≤ n) : u.2 < (R.grid 1 r).2 := by
  have h1 : r + 1 ≤ R.I := by
    have : n < R.I := by
      unfold View.I; rw [hR]
      calc n < 2 * n * 1 := by omega
        _ ≤ 2 * n * m := Nat.mul_le_mul_left _ hm
    omega
  have h2 := alpha_pos (D := R) hm
  have h3 : (r : ℝ) + 1 ≤ R.I := by exact_mod_cast h1
  have h4 := I_alpha (D := R) hm
  have h5 : Real.sin (r * R.alpha) ≤ Real.sin (((R.I : ℝ) - 1) * R.alpha) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two
      (by have : 0 ≤ (r : ℝ) * R.alpha := by positivity
          linarith [Real.pi_pos]) (by nlinarith) (by nlinarith)
  show u.2 < -(1 * Real.sin _)
  linarith [hA.2]

end Places

/-! ## Stage 3 with shifts -/

section Stage3

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b : Fin n}
  {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- No leader shows a code. -/
def Sil (R : View m) (w : Fin n → ℝ × ℝ) (a b : Fin n) : Prop :=
  ∀ j, j ≠ a → j ≠ b → R.Arc (w j) → R.code (w j) = 0

/-- What a round of stage 3 does to robot `i`: it stays, blocked if active, or goes to the grid point of
its rank, or, blocked and on the signalling arc with a code, shifts. -/
def PackDoes (σ : Set (Fin n)) (p q : Config n) (a b i : Fin n) (m : ℕ) : Prop :=
      (unitOf q a b i = unitOf p a b i ∧ (i ∈ σ → ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
        (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
          StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i)) ∨
      (i ∈ σ ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
        ¬ StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i ∧
        unitOf q a b i =
          (numV n m).grid e (Rk (body a b) (halfOf p a b) (heightOf p a b) e i)) ∨
      (i ∈ σ ∧ (∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
          StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i) ∧
        (numV n m).Arc (unitOf p a b i) ∧ (numV n m).code (unitOf p a b i) ≠ 0 ∧
        Sh (unitOf p a b) i (unitOf q a b i))

/-- **One round of the second revision on the semicircle, when the grid test fails and nobody is on a heir
place**: a robot stays, blocked if active, or goes to the grid point of its rank, or, blocked and on the
signalling arc with a code, shifts. -/
theorem pack_round (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : NoH (numV n m) (unitOf p a b) a b)
    (hG : ¬ Grid col p) (hq : q = revStep2 n m col σ s p) :
    Ring q a b ∧ ∀ i, i ≠ a → i ≠ b → PackDoes σ p q a b i m := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  have H := h.world hp htw
  rw [grid_iff h hp htw hR] at hG
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedTwo col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have hend : ∀ e : ℝ, (e = 1 ∨ e = -1) → q (endI a b e) = p (endI a b e) := fun e he => by
    by_cases hi : endI a b e ∈ σ
    · rw [hin _ hi]
      exact (end_dest h hp htw h2 hR (hs _) he).2 fun ⟨j, h3, h4, h5⟩ => hN j h3 h4 e he h5
    · exact hout _ hi
  have hqa : q a = p a := by have := hend (-1) (Or.inr rfl); rwa [endI_neg] at this
  have hqb : q b = p b := by have := hend 1 (Or.inl rfl); rwa [endI_one] at this
  have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
    unfold unitOf; rw [hqa, hqb]
  have hstay : ∀ j, q j = p j → unitOf q a b j = unitOf p a b j := fun j e => by rw [hu, e]; rfl
  have hact : ∀ i, i ≠ a → i ≠ b → act2 (rv (unitOf p a b) col (s i) i) =
      if (rv (unitOf p a b) col (s i) i).pack = .stay ∧ (numV n m).Arc (unitOf p a b i) ∧
        (numV n m).code (unitOf p a b i) ≠ 0 then .project
      else (rv (unitOf p a b) col (s i) i).pack := fun i ha hb => by
    have h3 : (rv (unitOf p a b) col (s i) i).Arc (rv (unitOf p a b) col (s i) i).me ↔
        (numV n m).Arc (unitOf p a b i) := rv_arc H (hs i) hR i
    have h4 : (rv (unitOf p a b) col (s i) i).code (rv (unitOf p a b) col (s i) i).me =
        (numV n m).code (unitOf p a b i) := by
      rw [code_num (rv_same H (hs i) hR i)]; exact code_refl (hs i) _
    unfold act2
    rw [ite_eq_right (not_le.2 (rv_k H h2 (s i) i)),
      ite_eq_right (fun h' => (heirIn_iff H (hs i) hR ha hb).1 h' hN),
      ite_eq_left (mt (gridOK_iff H (hs i) hR ha hb).1 hG)]
    simp only [h3, h4]
  have key : ∀ i, i ≠ a → i ≠ b → PackDoes σ p q a b i m := fun i ha hb => by
    have hd := mid_dest (col := col) h hp (hs i) ha hb
    by_cases hA : i ∈ σ
    · rw [← hin i hA, ← hu] at hd
      rw [hact i ha hb] at hd
      obtain ⟨e, he, h3, h4 | h4⟩ := pack_rv H (hs i) hR ha hb
      · by_cases h5 : (numV n m).Arc (unitOf p a b i) ∧ (numV n m).code (unitOf p a b i) ≠ 0
        · rw [ite_eq_left ⟨h4.2, h5⟩] at hd
          exact Or.inr (Or.inr ⟨hA, ⟨e, he, h3, h4.1⟩, h5.1, h5.2,
            hd.2.2 rfl (code_spec (Nat.pos_of_ne_zero h5.2)).1⟩)
        · rw [ite_eq_right (fun h' => h5 h'.2)] at hd
          exact Or.inl ⟨hstay i (hd.1 h4.2), fun _ => ⟨e, he, h3, h4.1⟩⟩
      · rw [ite_eq_right (fun h' => by rw [h4.2] at h'; cases h'.1)] at hd
        refine Or.inr (Or.inl ⟨hA, e, he, h3, h4.1, ?_⟩)
        rw [hd.2.1 _ h4.2, InnerPoint.refl_refl (hs i)]; rfl
    · exact Or.inl ⟨hstay i (hout i hA), fun h => absurd h hA⟩
  refine ⟨ring_next h hqa hqb fun j h3 h4 => ?_, key⟩
  rw [← hu]
  rcases key j h3 h4 with h5 | ⟨-, e, he, -, -, h5⟩ | h5
  · rw [h5.1]; exact ⟨h.onC j, H.below j h3 h4⟩
  · rw [h5]
    refine ⟨grid_onC he _, ?_⟩
    have h6 := (rk_le (S := halfOf p a b) (y := heightOf p a b) (mem_body.2 ⟨h3, h4⟩) e).trans_lt
      (I_gt hn hm)
    have := grid_lt (D := numV n m) hm e e (Nat.succ_pos _) h6.le
    rwa [grid_top] at this
  · exact ⟨h5.2.2.2.2.onC, h5.2.2.2.2.low⟩

/-- The leaders that show a code. -/
def stale (R : View m) (w : Fin n → ℝ × ℝ) (a b : Fin n) : ℕ :=
  ((body a b).filter fun i => R.Arc (w i) ∧ R.code (w i) ≠ 0).card

/-- **What a round of stage 3 keeps and what it improves.** -/
theorem pack_next (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hN : NoH (numV n m) (unitOf p a b) a b)
    (hG : ¬ Grid col p) (hq : q = revStep2 n m col σ s p) :
    Ring q a b ∧ NoH (numV n m) (unitOf q a b) a b ∧
      (Sil (numV n m) (unitOf p a b) a b → Sil (numV n m) (unitOf q a b) a b) ∧
      late (body a b) (gh n m) (halfOf q a b) (heightOf q a b) ≤
        late (body a b) (gh n m) (halfOf p a b) (heightOf p a b) ∧
      stale (numV n m) (unitOf q a b) a b ≤ stale (numV n m) (unitOf p a b) a b ∧
      (PStep (body a b) (gh n m) σ (halfOf p a b) (heightOf p a b) (halfOf q a b) (heightOf q a b) ∨
        stale (numV n m) (unitOf q a b) a b < stale (numV n m) (unitOf p a b) a b) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hm2 : 2 ≤ m := by
    obtain ⟨x, y, hxy⟩ := h2
    have h3 : (col x : ℕ) ≠ col y := fun h => hxy (Fin.ext h)
    have := (col x).isLt; have := (col y).isLt; omega
  have hR := numV_n hn hm
  have H := h.world hp htw
  obtain ⟨hr, key⟩ := pack_round htw h2 hs hp h hN hG hq
  set R := numV n m with hRd
  have hrk : ∀ i, i ≠ a → i ≠ b → ∀ e, 1 ≤ Rk (body a b) (halfOf p a b) (heightOf p a b) e i ∧
      Rk (body a b) (halfOf p a b) (heightOf p a b) e i < R.I := fun i h3 h4 e =>
    ⟨Nat.succ_pos _, (rk_le (mem_body.2 ⟨h3, h4⟩) e).trans_lt (I_gt hn hm)⟩
  -- after the round nobody shows a new code
  have hcode : ∀ i, i ≠ a → i ≠ b → R.Arc (unitOf q a b i) → R.code (unitOf q a b i) ≠ 0 →
      unitOf q a b i = unitOf p a b i := by
    intro i h3 h4 h5 h6
    rcases key i h3 h4 with h7 | ⟨-, e, he, -, -, h7⟩ | h7
    · exact h7.1
    · rw [h7] at h5
      obtain ⟨h8, h9⟩ := hrk i h3 h4 e
      exact absurd h5 (code_of_idx (by rw [idx_grid e h8 h9]; exact h8)).1
    · exact absurd h7.2.2.2.2.code h6
  have hsub : ((body a b).filter fun i => R.Arc (unitOf q a b i) ∧ R.code (unitOf q a b i) ≠ 0) ⊆
      (body a b).filter fun i => R.Arc (unitOf p a b i) ∧ R.code (unitOf p a b i) ≠ 0 := by
    intro i hi
    obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hi
    have h6 := hcode i (mem_body.1 h3).1 (mem_body.1 h3).2 h4 h5
    rw [h6] at h4 h5
    exact Finset.mem_filter.2 ⟨h3, h4, h5⟩
  -- the round without its shifts
  let X : Fin n → Prop := fun i => R.Arc (unitOf p a b i) ∧ Sh (unitOf p a b) i (unitOf q a b i) ∧
    R.code (unitOf p a b i) ≠ 0 ∧ ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (halfOf p a b i = e ∨ halfOf p a b i = 0) ∧
      StageGrid.Blk (body a b) (halfOf p a b) (heightOf p a b) (gh n m) e i
  let S1 : Fin n → ℝ := fun i => if X i then halfOf p a b i else halfOf q a b i
  let y1 : Fin n → ℝ := fun i => if X i then heightOf p a b i else heightOf q a b i
  have hst : PStep (body a b) (gh n m) σ (halfOf p a b) (heightOf p a b) S1 y1 := by
    intro i hi
    obtain ⟨h3, h4⟩ := mem_body.1 hi
    by_cases hX : X i
    · refine Or.inl ⟨ite_eq_left hX, ite_eq_left hX, fun _ => hX.2.2.2⟩
    · have e1 : S1 i = halfOf q a b i := ite_eq_right hX
      have e2 : y1 i = heightOf q a b i := ite_eq_right hX
      rw [e1, e2]
      rcases key i h3 h4 with h5 | ⟨hA, e, he, h5, h6, h7⟩ | h5
      · exact Or.inl ⟨congrArg side h5.1, congrArg Prod.snd h5.1, h5.2⟩
      · exact Or.inr ⟨hA, e, he, h5, h6, (congrArg side h7).trans (side_grid he (hrk i h3 h4 e).2),
          by show (unitOf q a b i).2 = _; rw [h7]; rfl⟩
      · exact absurd ⟨h5.2.2.1, h5.2.2.2.2, h5.2.2.2.1, h5.2.1⟩ hX
  have hgm : ∀ r r', r < r' → r' ≤ n → gh n m r' < gh n m r := fun r r' h3 h4 =>
    grid_lt hm 1 1 h3 (h4.trans (I_gt hn hm).le)
  have hlow : ∀ i ∈ body a b, X i → ∀ r ≤ n, heightOf p a b i < gh n m r ∧ heightOf q a b i < gh n m r :=
    fun i hi hX r hr => ⟨arc_below hR hn hm hX.1 hr, hX.2.1.below H hR hm2 (mem_body.1 hi).1
      (mem_body.1 hi).2 hX.1 (code_spec (Nat.pos_of_ne_zero hX.2.2.1)).1 hr⟩
  have hlate : ∀ i ∈ body a b, AtT (body a b) (halfOf p a b) (heightOf p a b) (gh n m) i →
      AtT (body a b) (halfOf q a b) (heightOf q a b) (gh n m) i := by
    intro i hi h3
    have h4 := atT_keep hgm (semi_of H) hst hi h3
    have hX : ¬ X i := fun hX => by
      have h5 := (hlow i hi hX _ (rk_le (S := halfOf p a b) (y := heightOf p a b) hi (halfOf p a b i))).1
      rw [← h3.2] at h5; exact lt_irrefl _ h5
    have e1 : S1 i = halfOf q a b i := ite_eq_right hX
    have e2 : y1 i = heightOf q a b i := ite_eq_right hX
    unfold AtT at h4 ⊢
    rw [e1, e2] at h4
    refine ⟨h4.1, h4.2.trans ?_⟩
    have h6 : ∃ r ≤ n, heightOf q a b i = gh n m r := ⟨_, rk_le hi _, h4.2⟩
    obtain ⟨r, hr, h6⟩ := h6
    congr 1
    unfold Rk
    congr 2
    refine Finset.filter_congr fun k hk => ?_
    by_cases hk' : X k
    · have h7 := hlow k hk hk' r hr
      have e3 : y1 k = heightOf p a b k := ite_eq_left hk'
      rw [e2, e3, h6]
      exact ⟨fun h => absurd h.2 (lt_asymm h7.1), fun h => absurd h.2 (lt_asymm h7.2)⟩
    · have e3 : y1 k = heightOf q a b k := ite_eq_right hk'
      have e4 : S1 k = halfOf q a b k := ite_eq_right hk'
      rw [e2, e3, e4]
  refine ⟨hr, fun j h3 h4 e he h5 => ?_, fun h3 j h4 h5 h6 => ?_, Finset.card_le_card fun i hi => ?_,
    Finset.card_le_card hsub, ?_⟩
  · rcases key j h3 h4 with h7 | ⟨-, e', he', -, -, h7⟩ | h7
    · exact hN j h3 h4 e he (h7.1.symm.trans h5)
    · have := grid_below_heir (D := R) hm e' e (hrk j h3 h4 e').1 (hrk j h3 h4 e').2.le
      rw [← h7, h5] at this; exact lt_irrefl _ this
    · exact h7.2.2.2.2.ne_heir he h5
  · by_contra h7
    have h8 := hcode j h4 h5 h6 h7
    rw [h8] at h6 h7
    exact h7 (h3 j h4 h5 h6)
  · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨h3, fun h5 => h4 (hlate i h3 h5)⟩
  · by_cases hX : ∃ i ∈ body a b, X i
    · obtain ⟨i, hi, hX⟩ := hX
      refine Or.inr (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
        ⟨i, Finset.mem_filter.2 ⟨hi, hX.1, hX.2.2.1⟩, fun h => ?_⟩))
      exact (Finset.mem_filter.1 h).2.2 hX.2.1.code
    · left
      intro i hi
      have hX' : ¬ X i := fun h => hX ⟨i, hi, h⟩
      have := hst i hi
      rwa [show S1 i = halfOf q a b i from ite_eq_right hX',
        show y1 i = heightOf q a b i from ite_eq_right hX'] at this

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T : ℕ}

/-- **From the semicircle to the grid points, nobody on a heir place**: two epochs per robot. -/
theorem to_grid_run (hr : Run revStep2 col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (hN : NoH (numV n m) (unitOf (c t) a b) a b) (hT : EpochsBetween τ (2 * n) t T) :
    ∃ u, t ≤ u ∧ u ≤ T ∧ Ring (c u) a b ∧ NoH (numV n m) (unitOf (c u) a b) a b ∧
      (Sil (numV n m) (unitOf (c t) a b) a b → Sil (numV n m) (unitOf (c u) a b) a b) ∧
      Grid col (c u) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hI := I_gt hn hm
  let I : ℕ → Prop := fun r => Ring (c r) a b ∧ NoH (numV n m) (unitOf (c r) a b) a b ∧
    (Sil (numV n m) (unitOf (c t) a b) a b → Sil (numV n m) (unitOf (c r) a b) a b)
  let L : ℕ → ℕ := fun r => late (body a b) (gh n m) (halfOf (c r) a b) (heightOf (c r) a b)
  let Z : ℕ → ℕ := fun r => stale (numV n m) (unitOf (c r) a b) a b
  have hstep : ∀ r, I r → ¬ Grid col (c r) → I (r + 1) ∧ L (r + 1) ≤ L r ∧ Z (r + 1) ≤ Z r ∧
      (PStep (body a b) (gh n m) (τ r) (halfOf (c r) a b) (heightOf (c r) a b)
        (halfOf (c (r + 1)) a b) (heightOf (c (r + 1)) a b) ∨ Z (r + 1) < Z r) := by
    rintro r ⟨h3, h4, h5⟩ hG
    obtain ⟨s, hs, e⟩ := hr.step r
    obtain ⟨h6, h7, h8, h9, h10, h11⟩ := pack_next hr.twice h2 hs (hr.inj r) h3 h4 hG e
    exact ⟨⟨h6, h7, fun h => h8 (h5 h)⟩, h9, h10, h11⟩
  have hmain := reach (I := I) (B := fun r => Grid col (c r)) (Φ := fun r => L r + Z r) (σ := τ)
    (fun r h3 h4 => (hstep r h3 h4).1) (fun s u hu hall => ?_) (2 * n) t T ⟨h, hN, fun h => h⟩ ?_ hT
  · obtain ⟨u, h3, h4, h5⟩ := hmain
    obtain ⟨u, ⟨h3, h4, h5⟩, hmin⟩ : ∃ u, (t ≤ u ∧ u ≤ T ∧ Grid col (c u)) ∧
        ∀ r, t ≤ r → r < u → ¬ Grid col (c r) := by
      have hex : ∃ u, t ≤ u ∧ u ≤ T ∧ Grid col (c u) := ⟨u, h3, h4, h5⟩
      refine ⟨Nat.find hex, Nat.find_spec hex, fun r h6 h7 h8 => Nat.find_min hex h7
        ⟨h6, h7.le.trans (Nat.find_spec hex).2.1, h8⟩⟩
    have hall : ∀ d, t + d ≤ u → I (t + d) := by
      intro d
      induction d with
      | zero => intro _; exact ⟨h, hN, fun h => h⟩
      | succ d ih => intro h6; exact (hstep _ (ih (by omega)) (hmin _ (by omega) (by omega))).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
    obtain ⟨h6, h7, h8⟩ := hall d le_rfl
    exact ⟨_, h3, h4, h6, h7, h8, h5⟩
  · -- one epoch
    have hmono : ∀ d, s + d ≤ u → L (s + d) ≤ L s ∧ Z (s + d) ≤ Z s := by
      intro d
      induction d with
      | zero => intro _; exact ⟨le_rfl, le_rfl⟩
      | succ d ih =>
        intro h3
        have h4 := hall (s + d) (by omega) (by omega)
        have h5 := hstep _ h4.1 h4.2
        have h6 := ih (by omega)
        exact ⟨h5.2.1.trans h6.1, h5.2.2.1.trans h6.2⟩
    have hmono' : ∀ x y, s ≤ x → x ≤ y → y ≤ u → Z y ≤ Z x := by
      intro x y h3 h4
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h4
      clear h4
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro h5
        have h6 := hall (x + d) (by omega) (by omega)
        exact (hstep _ h6.1 h6.2).2.2.1.trans (ih (by omega))
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hu.1
    have hend := hmono d (by omega)
    rw [← hd] at hend
    by_cases hall' : ∀ r, s ≤ r → r < u → PStep (body a b) (gh n m) (τ r) (halfOf (c r) a b)
        (heightOf (c r) a b) (halfOf (c (r + 1)) a b) (heightOf (c (r + 1)) a b)
    · have h3 : L u < L s := by
        refine late_epoch (S := fun r => halfOf (c r) a b) (y := fun r => heightOf (c r) a b)
          (fun r r' h h' => grid_lt hm 1 1 h (h'.trans hI.le)) (fun r h => ?_) hu
          (fun r h1 h3 => semi_of ((hall r h1 h3).1.1.world (hr.inj r) hr.twice)) hall' ?_
        · have := grid_lt (D := numV n m) hm 1 1 (h.trans_lt hI) le_rfl
          rwa [grid_bottom hm] at this
        · by_contra h
          have h1 := hall s le_rfl hu.1
          refine h1.2 (grid_of_atT h1.1.1 (hr.inj s) hr.twice fun i hi => ?_)
          by_contra h3
          exact h ⟨i, hi, h3⟩
      show L u + Z u < L s + Z s
      omega
    · push Not at hall'
      obtain ⟨r, h3, h4, h5⟩ := hall'
      have h6 := hall r h3 h4.le
      have h7 := (hstep r h6.1 h6.2).2.2.2.resolve_left h5
      have h8 := hmono' s r le_rfl h3 h4.le
      have h9 := hmono' (r + 1) u (by omega) h4 le_rfl
      show L u + Z u < L s + Z s
      omega
  · have h1 : body a b ⊂ Finset.univ := (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).2
      ⟨a, Finset.mem_univ _, fun h => (mem_body.1 h).1 rfl⟩
    have h3 := Finset.card_lt_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h3
    have h4 : L t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    have h5 : Z t ≤ (body a b).card := Finset.card_le_card (Finset.filter_subset _ _)
    show L t + Z t < 2 * n
    omega

end Stage3

/-! ## An end goes inside -/

section Leave

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b i j : Fin n}
  {σ : Set (Fin n)} {s : Fin n → ℝ} {e : ℝ}

/-- **What an end that goes inside leaves behind**: all robots are on the closed lower half of one circle,
but on no semicircle over the extreme robots. -/
def Opened (p : Config n) : Prop :=
  (∃ c : P, ∃ r : ℝ, ∀ i, (p i 0 - c 0) ^ 2 + (p i 1 - c 1) ^ 2 = r ^ 2 ∧ p i 1 ≤ c 1) ∧ ¬ Circle p

theorem third (htw : Twice col) (h2 : TwoColours col) (x y : Fin n) : ∃ z, z ≠ x ∧ z ≠ y := by
  obtain ⟨x', h1, h3⟩ := htw x
  by_cases h : x' = y
  · obtain ⟨i, j, hij⟩ := h2
    by_cases hi : col i = col x
    · refine ⟨j, fun e => hij (by rw [e, hi]), fun e => hij (by rw [e, hi, ← h, h3])⟩
    · exact ⟨i, fun e => hi (by rw [e]), fun e => hi (by rw [e, ← h, h3])⟩
  · exact ⟨x', h1, h⟩

theorem ends_unique {a' b' : Fin n} (H : Ends p a b) (H' : Ends p a' b') : a' = a ∧ b' = b := by
  have key : ∀ {a b a' b' : Fin n}, Ends p a b → Ends p a' b' → a' ≠ a → p a 0 < p a' 0 := by
    intro a b a' b' H _ h
    by_cases h2 : a' = b
    · rw [h2]; exact H.1
    · exact (H.2 _ h h2).1
  have key' : ∀ {a b a' b' : Fin n}, Ends p a b → Ends p a' b' → b' ≠ b → p b' 0 < p b 0 := by
    intro a b a' b' H _ h
    by_cases h2 : b' = a
    · rw [h2]; exact H.1
    · exact (H.2 _ h2 h).2
  constructor
  · by_contra h; exact lt_asymm (key H H' h) (key H' H (Ne.symm h))
  · by_contra h; exact lt_asymm (key' H H' h) (key' H' H (Ne.symm h))

theorem diam_ends (H : Diam p a b) : Ends p a b := ⟨H.left, fun _ ha hb => H.between ha hb⟩

/-- Robots on one circle, all but at most one of them below its middle, are on no semicircle. -/
theorem not_circle {c : P} {r : ℝ} {E : Fin n} (h3 : ∀ x y : Fin n, ∃ z, z ≠ x ∧ z ≠ y)
    (hc : ∀ i, (q i 0 - c 0) ^ 2 + (q i 1 - c 1) ^ 2 = r ^ 2) (hE : ∀ i, i ≠ E → q i 1 < c 1) :
    ¬ Circle q := by
  rintro ⟨x, y, H, hC⟩
  obtain ⟨z, hzx, hzy⟩ := h3 x y
  have h1 := onCirc_of_onC H (hC z)
  have h2 := (H.below z hzx hzy).1
  have hl := H.level
  have h4 := H.left
  unfold OnCirc midX at h1
  rw [H.radius_eq] at h1
  have hx := hc x
  have hy := hc y
  have hz := hc z
  rw [← hl] at hy
  have h5 : c 0 = (q x 0 + q y 0) / 2 := by
    have : (q y 0 - q x 0) * (q x 0 + q y 0 - 2 * c 0) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  rw [h5] at hx hz
  have h6 : (q z 1 - q x 1) * (q x 1 - c 1) = 0 := by linarith
  have h7 : q x 1 = c 1 := by
    rcases mul_eq_zero.1 h6 with h | h <;> linarith
  by_cases h8 : x = E
  · have := hE y (fun h => H.ne (h8.trans h.symm)); linarith
  · have := hE x h8; linarith

theorem heir_num (hn : 0 < n) (hm : 0 < m) (s : ℝ) : heirPt (numV n m) s =
    polar s (Real.pi / (2 * ((2 * n * m : ℕ) : ℝ)) / 2) 1 := by
  unfold heirPt View.alpha View.I; rw [numV_n hn hm]

/-- On the semicircle, `NoHeir` is `NoH` for the ends of the diameter. -/
theorem noHeir_iff (hm : 0 < m) (h : Ring p a b) :
    NoHeir m p ↔ NoH (numV n m) (unitOf p a b) a b := by
  have hn : 0 < n := a.pos
  constructor
  · intro h1 j ha hb e he h2
    rw [heir_num hn hm] at h2
    exact h1 a b (diam_ends h.diam) h.diam.level a b (Or.inl ⟨rfl, h.diam.ne.symm⟩) h.diam.level n
      hn le_rfl (Or.inl rfl) j ha hb e he h2
  · intro h1 a' b' hE _ e e' he hl k _ _ hk i hi hi' s hs
    obtain ⟨rfl, rfl⟩ := ends_unique (diam_ends h.diam) hE
    obtain rfl := hk.resolve_right (not_not.2 h.circle)
    rw [← heir_num hn hm]
    have h2 : e = a' ∧ e' = b' := by
      rcases he with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · refine ⟨rfl, ?_⟩
        by_contra h3
        exact (h.diam.below e' h2 h3).1.ne hl.symm
      · refine ⟨?_, rfl⟩
        by_contra h3
        exact (h.diam.below e h3 h2).1.ne (hl.trans h.diam.level.symm)
    obtain ⟨rfl, rfl⟩ := h2
    exact h1 i hi hi' s hs

/-- The state after an end went inside, with one colour at the ends if `j` was the only heir and has the
colour of the other end. -/
def Left (R : View m) (p q : Config n) (col : Fin n → Fin m) (a b j : Fin n) (e : ℝ) : Prop :=
  Opened q ∧ ((∀ k, k ≠ j → k ≠ a → k ≠ b → (unitOf p a b k).2 < (heirPt R e).2) →
    col j = col (endI a b (-e)) → SameExt2 col q ∧ OneCircle q)

/-- **With a robot on a heir place, only the ends move**, and the end of this side goes inside. -/
theorem leave_round (htw : Twice col) (h2 : TwoColours col) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (he : e = 1 ∨ e = -1) (hja : j ≠ a) (hjb : j ≠ b)
    (hj : unitOf p a b j = heirPt (numV n m) e) (hq : q = revStep2 n m col σ s p) :
    Left (numV n m) p q col a b j e ∨ (endI a b e ∉ σ ∧ q = p) := by
  have hn : 0 < n := a.pos
  have hm : 0 < m := (col a).pos
  have hR := numV_n hn hm
  set R := numV n m with hRd
  have H := h.world hp htw
  have hr := h.diam.radius_pos
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedTwo col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have hmid : ∀ i, i ≠ a → i ≠ b → q i = p i := fun i ha hb => by
    by_cases hi : i ∈ σ
    · rw [hin i hi]
      refine (mid_dest h hp (hs i) ha hb).1 ?_
      unfold act2
      rw [ite_eq_right (not_le.2 (rv_k H h2 (s i) i)),
        ite_eq_left ((heirIn_iff H (hs i) hR ha hb).2 fun hN => hN j hja hjb e he hj)]
    · exact hout i hi
  set W : Fin n → ℝ × ℝ := fun k => Program.unit (p a) (p b) (q k) with hW
  have hWs : ∀ k, q k = p k → W k = unitOf p a b k := fun k hk => by
    show Program.unit (p a) (p b) (q k) = _; rw [hk]; rfl
  have hends : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → q (endI a b e') = p (endI a b e') ∨
      ((∃ k, k ≠ a ∧ k ≠ b ∧ unitOf p a b k = heirPt R e') ∧
        ∃ f : ℕ, 1 ≤ f ∧ f ≤ n ∧ W (endI a b e') = R.grid e' f) := fun e' he' => by
    by_cases hi : endI a b e' ∈ σ
    · have h3 := end_dest h hp htw h2 hR (hs (endI a b e')) he'
      rw [← hin _ hi] at h3
      by_cases h4 : ∃ k, k ≠ a ∧ k ≠ b ∧ unitOf p a b k = heirPt R e'
      · exact Or.inr ⟨h4, h3.1 h4⟩
      · exact Or.inl (h3.2 h4)
    · exact Or.inl (hout _ hi)
  have hneg : -e = 1 ∨ -e = -1 := by rcases he with rfl | rfl <;> norm_num
  have hcase : ∀ k, k ≠ endI a b e → k ≠ endI a b (-e) → k ≠ a ∧ k ≠ b := fun k h3 h4 => by
    rcases he with rfl | rfl
    · rw [endI_one] at h3; rw [endI_neg] at h4; exact ⟨h4, h3⟩
    · rw [endI_neg] at h3; rw [neg_neg, endI_one] at h4; exact ⟨h3, h4⟩
  have hgrid : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → ∀ f : ℕ, 1 ≤ f → f ≤ n →
      OnC (R.grid e' f) ∧ (R.grid e' f).2 < 0 := fun e' he' f h3 h4 => by
    refine ⟨grid_onC he' f, ?_⟩
    have := grid_lt (D := R) hm e' e' (Nat.lt_of_lt_of_le Nat.zero_lt_one h3)
      (h4.trans (I_gt hn hm).le)
    rwa [grid_top] at this
  -- every place is on the old semicircle
  have hall : ∀ k, OnC (W k) ∧ (W k).2 ≤ 0 := fun k => by
    have hst : q k = p k → OnC (W k) ∧ (W k).2 ≤ 0 := fun h3 => by
      rw [hWs k h3]
      refine ⟨h.onC k, ?_⟩
      by_cases h4 : k = a
      · rw [h4, H.left]; simp [endL]
      by_cases h5 : k = b
      · rw [h5, H.right]; simp [endR]
      · exact (H.below k h4 h5).le
    by_cases h3 : k = endI a b e
    · rw [h3] at hst ⊢
      rcases hends e he with h4 | ⟨-, f, h4, h5, h6⟩
      · exact hst h4
      · rw [h6]; exact ⟨(hgrid e he f h4 h5).1, (hgrid e he f h4 h5).2.le⟩
    by_cases h3' : k = endI a b (-e)
    · rw [h3'] at hst ⊢
      rcases hends (-e) hneg with h4 | ⟨-, f, h4, h5, h6⟩
      · exact hst h4
      · rw [h6]; exact ⟨(hgrid _ hneg f h4 h5).1, (hgrid _ hneg f h4 h5).2.le⟩
    · exact hst (hmid k (hcase k h3 h3').1 (hcase k h3 h3').2)
  have hcirc : ∀ i, (q i 0 - (!₂[midX (p a) (p b), p a 1] : P) 0) ^ 2 +
      (q i 1 - (!₂[midX (p a) (p b), p a 1] : P) 1) ^ 2 = radius (p a) (p b) ^ 2 := fun i => by
    have h3 := (hall i).1
    unfold OnC at h3
    simp only [hW, Program.unit] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)] at h3
    exact h3
  have hlow : ∀ i, (W i).2 < 0 → q i 1 < (!₂[midX (p a) (p b), p a 1] : P) 1 := fun i h3 => by
    simp only [hW, Program.unit] at h3
    have := (div_neg_iff.1 h3).resolve_left fun h => lt_asymm h.2 hr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [this.1]
  have hlow' : ∀ i, q i 1 ≤ (!₂[midX (p a) (p b), p a 1] : P) 1 := fun i => by
    rcases (hall i).2.lt_or_eq with h3 | h3
    · exact (hlow i h3).le
    · simp only [hW, Program.unit] at h3
      have := (div_eq_zero_iff.1 h3).resolve_right hr.ne'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hop : ∀ e' : ℝ, (e' = 1 ∨ e' = -1) → (∀ k, k ≠ endI a b e' → k ≠ endI a b (-e') →
      k ≠ a ∧ k ≠ b) → (∃ f : ℕ, 1 ≤ f ∧ f ≤ n ∧ W (endI a b e') = R.grid e' f) → Opened q := by
    rintro e' he' hc' ⟨f, h3, h4, h5⟩
    refine ⟨⟨_, _, fun i => ⟨hcirc i, hlow' i⟩⟩, not_circle (E := endI a b (-e')) (third htw h2) hcirc
      fun i hi => hlow i ?_⟩
    by_cases h6 : i = endI a b e'
    · rw [h6, h5]; exact (hgrid e' he' f h3 h4).2
    · obtain ⟨h7, h8⟩ := hc' i h6 hi
      rw [hWs i (hmid i h7 h8)]; exact H.below i h7 h8
  have hother : (∀ k, k ≠ j → k ≠ a → k ≠ b → (unitOf p a b k).2 < (heirPt R e).2) →
      q (endI a b (-e)) = p (endI a b (-e)) := fun h3 => by
    refine (hends (-e) hneg).resolve_right ?_
    rintro ⟨⟨k, h4, h5, h6⟩, -⟩
    by_cases h7 : k = j
    · rw [h7, hj] at h6
      have h8 := congrArg Prod.fst h6
      have h9 : 0 < Real.cos (R.alpha / 2) := by
        have h10 := alpha_pos (D := R) hm
        have h11 : (2 : ℝ) ≤ R.I := by exact_mod_cast I_two (D := R) hm
        refine Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ?_⟩
        have := I_alpha (D := R) hm; nlinarith
      simp only [heirPt, polar] at h8
      rcases he with rfl | rfl <;> linarith
    · have := h3 k h7 h4 h5
      rw [h6, heir_snd, heir_snd] at this; exact lt_irrefl _ this
  rcases hends e he with h3 | ⟨-, h3⟩
  · -- the end of this side stays, so it is not active
    have h4 : endI a b e ∉ σ := fun hi => by
      obtain ⟨f, h5, h6, h7⟩ := (end_dest h hp htw h2 hR (hs (endI a b e)) he).1 ⟨j, hja, hjb, hj⟩
      rw [← hin _ hi, h3] at h7
      have h8 := (hgrid e he f h5 h6).2
      rw [← h7] at h8
      have h9 : (unitOf p a b (endI a b e)).2 = 0 := by
        rcases he with rfl | rfl
        · rw [endI_one, H.right]; rfl
        · rw [endI_neg, H.left]; rfl
      exact absurd h9 h8.ne
    rcases hends (-e) hneg with h5 | ⟨⟨k, h6, h7, h8⟩, h5⟩
    · refine Or.inr ⟨h4, funext fun k => ?_⟩
      by_cases h6 : k = endI a b e
      · rw [h6]; exact h3
      by_cases h7 : k = endI a b (-e)
      · rw [h7]; exact h5
      · exact hmid k (hcase k h6 h7).1 (hcase k h6 h7).2
    · refine Or.inl ⟨hop (-e) hneg (fun k h9 h10 => hcase k (by rwa [neg_neg] at h10) h9) h5,
        fun h9 _ => ?_⟩
      exfalso
      obtain ⟨f, h10, h11, h12⟩ := h5
      have h13 := (hgrid _ hneg f h10 h11).2
      rw [← h12, hWs _ (hother h9)] at h13
      have h14 : (unitOf p a b (endI a b (-e))).2 = 0 := by
        rcases he with rfl | rfl
        · rw [endI_neg, H.left]; rfl
        · rw [neg_neg, endI_one, H.right]; rfl
      exact absurd h14 h13.ne
  · -- it goes inside
    refine Or.inl ⟨hop e he hcase h3, fun h4 hcol => ?_⟩
    obtain ⟨f, h5, h6, h7⟩ := h3
    have h8 := hother h4
    have hjW : W j = heirPt R e := by rw [hWs j (hmid j hja hjb), hj]
    have hheir := heir_neg (D := R) hm e
    -- all others are strictly between the columns of the old end and of the heir
    have hx : ∀ k, k ≠ j → k ≠ endI a b (-e) → -1 < e * (W k).1 ∧ e * (W k).1 < e * (W j).1 := by
      intro k h9 h10
      have h11 : (W k).2 < (heirPt R e).2 := by
        by_cases h12 : k = endI a b e
        · rw [h12, h7]; exact grid_below_heir hm e e h5 (h6.trans (I_gt hn hm).le)
        · obtain ⟨h13, h14⟩ := hcase k h12 h10
          rw [hWs k (hmid k h13 h14)]; exact h4 k h9 h13 h14
      have h12 := (hall k).1
      have h13 : OnC (heirPt R e) := heir_onC he
      have h14 : 0 ≤ e * (heirPt R e).1 := by
        have h15 : 0 ≤ Real.cos (R.alpha / 2) := by
          have h10 := alpha_pos (D := R) hm
          have h11 : (2 : ℝ) ≤ R.I := by exact_mod_cast I_two (D := R) hm
          have := I_alpha (D := R) hm
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith⟩
        show 0 ≤ e * (e * 1 * Real.cos (R.alpha / 2))
        rcases he with rfl | rfl <;> linarith
      have hee : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
      unfold OnC at h12 h13
      rw [hjW]
      have h15 : (e * (W k).1) ^ 2 < (e * (heirPt R e).1) ^ 2 := by
        rw [mul_pow, mul_pow, hee]; nlinarith
      have h16 : (e * (W k).1) ^ 2 < 1 ^ 2 := by rw [mul_pow, hee]; nlinarith
      exact ⟨(abs_lt.1 (abs_lt_of_sq_lt_sq h16 one_pos.le)).1,
        (abs_lt.1 (abs_lt_of_sq_lt_sq h15 h14)).2⟩
    have hx' : -1 < e * (W j).1 := by
      have h15 : 0 ≤ Real.cos (R.alpha / 2) := by
        have h10 := alpha_pos (D := R) hm
        have h11 : (2 : ℝ) ≤ R.I := by exact_mod_cast I_two (D := R) hm
        have := I_alpha (D := R) hm
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by nlinarith⟩
      rw [hjW]
      show -1 < e * (e * 1 * Real.cos (R.alpha / 2))
      rcases he with rfl | rfl <;> linarith
    have hlt : ∀ k l, (W k).1 < (W l).1 → q k 0 < q l 0 := fun k l h9 => by
      simp only [hW, Program.unit] at h9
      have := (div_lt_div_iff_of_pos_right hr).1 h9
      linarith
    have hlv : q j 1 ≠ q (endI a b (-e)) 1 := fun h9 => by
      have h10 : (W j).2 = (W (endI a b (-e))).2 := by simp only [hW, Program.unit, h9]
      rw [hjW, hWs _ h8] at h10
      have h14 : (unitOf p a b (endI a b (-e))).2 = 0 := by
        rcases he with rfl | rfl
        · rw [endI_neg, H.left]; rfl
        · rw [neg_neg, endI_one, H.right]; rfl
      rw [h14] at h10; exact hheir.ne h10
    have hE : ∃ x y, Ends q x y ∧ col x = col y ∧ q x 1 ≠ q y 1 := by
      have h9 := hWs _ h8
      rcases he with rfl | rfl
      · rw [endI_neg] at hx h9 hlv hcol
        rw [H.left] at h9
        have h10 : (W a).1 = -1 := by rw [h9]; rfl
        refine ⟨a, j, ⟨hlt _ _ (by rw [h10]; linarith), fun k h11 h12 => ?_⟩, hcol.symm, hlv.symm⟩
        obtain ⟨h13, h14⟩ := hx k h12 h11
        exact ⟨hlt _ _ (by rw [h10]; linarith), hlt _ _ (by linarith)⟩
      · rw [neg_neg, endI_one] at hx h9 hlv hcol
        rw [H.right] at h9
        have h10 : (W b).1 = 1 := by rw [h9]; rfl
        refine ⟨j, b, ⟨hlt _ _ (by rw [h10]; linarith), fun k h11 h12 => ?_⟩, hcol, hlv⟩
        obtain ⟨h13, h14⟩ := hx k h11 h12
        exact ⟨hlt _ _ (by linarith), hlt _ _ (by rw [h10]; linarith)⟩
    obtain ⟨x, y, hE, hc, hl⟩ := hE
    refine ⟨⟨⟨x, y, hE.1, hc, hE.2⟩, fun a' b' hE' hl' => ?_⟩, ⟨_, _, hcirc⟩⟩
    obtain ⟨rfl, rfl⟩ := ends_unique hE hE'
    exact absurd hl' hl

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t u : ℕ}

/-- **One epoch after a robot is on a heir place, an end is inside.** -/
theorem leave_run (hr : Run revStep2 col τ c) (h2 : TwoColours col) (h : Ring (c t) a b)
    (he : e = 1 ∨ e = -1) (hja : j ≠ a) (hjb : j ≠ b)
    (hj : unitOf (c t) a b j = heirPt (numV n m) e) (hu : RoundEpoch τ t u) :
    ∃ r, t ≤ r ∧ r ≤ u ∧ Left (numV n m) (c t) (c r) col a b j e := by
  refine crit (X := fun r => c r = c t) (endI a b e) (fun r h3 => ?_) rfl hu
  obtain ⟨s, hs, h4⟩ := hr.step r
  rw [h3] at h4
  exact leave_round hr.twice h2 hs (hr.inj t) h he hja hjb hj h4

end Leave

/-! ## Ends of two colours -/

section TwoCol

variable {n m : ℕ} {w : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {a b i : Fin n} {s : ℝ} {R : View m}

theorem task2_eq {D : View m} (h : ¬ D.SameEnds) : task2 D = D.task := by
  funext s i
  unfold task2
  split
  · next h1 => unfold View.task; rw [h1]
  · rw [ite_eq_right (fun h' => h h'.1)]

theorem cmd2_eq {D : View m} (h : ¬ D.SameEnds) (two : Prop) : cmd2 D two = D.cmd two := by
  unfold cmd2 Keep2 CanCmd2 View.cmd View.Keep View.CanCmd
  rw [task2_eq h]

/-- **With ends of two colours and the grid test passed, `act2` is the action of the revised program**, but a
jump becomes a move to the heir place. -/
theorem act2_two (H : SemiWorld w col a b) (hs : s = 1 ∨ s = -1) (hR : R.n = n)
    (hab : col a ≠ col b) (hia : i ≠ a) (hib : i ≠ b) (hG : GW R w a b) :
    ((rv w col s i).act = .stay → act2 (rv w col s i) = .stay) ∧
      (∀ u, (rv w col s i).act = .go u → act2 (rv w col s i) = .go u) ∧
      (∀ d, (rv w col s i).act = .jump d → act2 (rv w col s i) = .go (heirPt (rv w col s i) d)) ∧
      (rv w col s i).act ≠ .project ∧ (R.Arc (w i) → ∀ d, (rv w col s i).act ≠ .jump d) := by
  have hm : 0 < m := (col a).pos
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  have hSE := rv_sameEnds (s := s) (i := i) H hs hab hia hib
  have hL := rv_not_legit (s := s) (i := i) H hs hab hia hib
  have hGO := (gridOK_iff H hs hR hia hib).2 hG
  have hin : (rv w col s i).inner = ∅ := rv_inner H hs
  have hin' : ¬ (rv w col s i).inner.Nonempty := by rw [hin]; exact Finset.not_nonempty_empty
  have hA : (rv w col s i).Arc (rv w col s i).me ↔ R.Arc (w i) := rv_arc H hs hR i
  have e2 : act2 (rv w col s i) = if R.Arc (w i) then lead2 (rv w col s i)
      else if (rv w col s i).arcs.Nonempty then follow2 (rv w col s i) else unled2 (rv w col s i) := by
    unfold act2
    rw [ite_eq_right (not_le.2 (rv_k H h2 s i)),
      ite_eq_right (fun h' => (heirIn_iff H hs hR hia hib).1 h' (noH_of_gw hm hG)),
      ite_eq_right (not_not.2 hGO)]
    simp only [hA]
  rw [rv_act H hs hR h2 hGO, e2]
  have hOK : ¬ (rv w col s i).OthersOK := fun h => hSE h.2.1
  have hlead : lead2 (rv w col s i) = (rv w col s i).lead ∧ ∃ u, (rv w col s i).lead = .go u := by
    unfold lead2
    rw [ite_eq_right (fun h => hSE h.1)]
    by_cases h : (rv w col s i).arcs.Nonempty
    · rw [ite_eq_left (Or.inl ⟨h, hSE⟩)]
      refine ⟨rfl, ?_⟩
      unfold View.lead
      rw [ite_eq_left ⟨h, hSE⟩]
      split_ifs <;> exact ⟨_, rfl⟩
    · rw [ite_eq_right (by
        rintro (h' | h' | h')
        · exact h h'.1
        · exact hOK h'.1
        · exact hin' h'), cmd2_eq hSE]
      unfold View.lead
      rw [ite_eq_right (fun h' => h h'.1), ite_eq_right (fun h' => hOK h'.1), ite_eq_right hin']
      exact ⟨rfl, _, rfl⟩
  have hunled : unled2 (rv w col s i) = (rv w col s i).unled ∧
      ((rv w col s i).unled = .stay ∨ ∃ u, (rv w col s i).unled = .go u) := by
    have h3 : ∀ o, ¬ Skip2 (rv w col s i) o := fun o h => hSE h.2.2.1
    have h4 : ∀ o, ¬ (rv w col s i).Skip o := fun o h => hSE h.2.2.1
    have h5 : Tie2 (rv w col s i) = (rv w col s i).Tie := by
      unfold Tie2 View.Tie; simp only [h3, h4]
    constructor
    · unfold unled2 View.unled
      rw [ite_eq_right hL, ite_eq_right hL, ite_eq_right hin', ite_eq_right hin', cmd2_eq hSE, h5]
      simp only [h3, h4]
    · unfold View.unled
      rw [ite_eq_right hL, ite_eq_right hin']
      split_ifs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨_, rfl⟩
  have hfollow : (rv w col s i).follow ≠ .project := by
    unfold View.follow
    split_ifs <;> intro h <;> cases h
  by_cases h3 : R.Arc (w i)
  · rw [ite_eq_left h3, ite_eq_left h3, hlead.1]
    obtain ⟨u, hu⟩ := hlead.2
    rw [hu]
    refine ⟨fun h => (by cases h), fun _ h => h, fun _ h => (by cases h), fun h => (by cases h),
      fun _ _ h => (by cases h)⟩
  · rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h4 : (rv w col s i).arcs.Nonempty
    · rw [ite_eq_left h4, ite_eq_left h4]
      unfold follow2
      refine ⟨fun h => by rw [h], fun u h => by rw [h], fun d h => by rw [h], hfollow,
        fun h => absurd h h3⟩
    · rw [ite_eq_right h4, ite_eq_right h4, hunled.1]
      rcases hunled.2 with h | ⟨u, h⟩ <;> rw [h]
      · exact ⟨fun h => h, fun _ h => (by cases h), fun _ h => (by cases h), fun h => (by cases h),
          fun h => absurd h h3⟩
      · exact ⟨fun h => (by cases h), fun _ h => h, fun _ h => (by cases h), fun h => (by cases h),
          fun h => absurd h h3⟩

end TwoCol

section Round2

variable {n m : ℕ} {p q : Config n} {col : Fin n → Fin m} {a b l l' i : Fin n} {R : View m}
  {σ : Set (Fin n)} {s : Fin n → ℝ}

/-- What one round of the second revision does, with ends of two colours and the grid test passed. -/
theorem round_two (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hR : R.n = n) (hG : GW R (unitOf p a b) a b)
    (hq : q = revStep2 n m col σ s p) :
    q a = p a ∧ q b = p b ∧ (∀ i, i ∉ σ → q i = p i) ∧ ∀ i, i ≠ a → i ≠ b → i ∈ σ →
      ((rv (unitOf p a b) col (s i) i).act = .stay → q i = p i) ∧
      (∀ z, (rv (unitOf p a b) col (s i) i).act = .go (refl (s i) z) →
        Program.unit (p a) (p b) (q i) = z) ∧
      ∀ d, (rv (unitOf p a b) col (s i) i).act = .jump (s i * d) →
        Program.unit (p a) (p b) (q i) = heirPt R d := by
  have hm : 0 < m := (col a).pos
  have H := h.world hp htw
  have hN := noH_of_gw hm hG
  have hin : ∀ i, i ∈ σ → q i = Revised.destOf revisedTwo col (s i) p i := fun i hi => by
    rw [hq]; exact ite_eq_left hi
  have hout : ∀ i, i ∉ σ → q i = p i := fun i hi => by rw [hq]; exact ite_eq_right hi
  have hend : ∀ e : ℝ, (e = 1 ∨ e = -1) → q (endI a b e) = p (endI a b e) := fun e he => by
    by_cases hi : endI a b e ∈ σ
    · rw [hin _ hi]
      exact (end_dest h hp htw ⟨a, b, hab⟩ hR (hs _) he).2 fun ⟨j, h3, h4, h5⟩ => hN j h3 h4 e he h5
    · exact hout _ hi
  refine ⟨by have := hend (-1) (Or.inr rfl); rwa [endI_neg] at this,
    by have := hend 1 (Or.inl rfl); rwa [endI_one] at this, hout, fun i ha hb hi => ?_⟩
  obtain ⟨h1, h2, -⟩ := mid_dest (col := col) h hp (hs i) ha hb
  obtain ⟨h3, h4, h5, -, -⟩ := act2_two H (hs i) hR hab ha hb hG
  rw [hin i hi]
  refine ⟨fun e => h1 (h3 e), fun z e => ?_, fun d e => ?_⟩
  · rw [h2 _ (h4 _ e), InnerPoint.refl_refl (hs i)]
  · rw [h2 _ (h5 _ e), refl_heirPt, ss_mul (hs i), heirPt_num (rv_same H (hs i) hR i)]

/-- **If no active robot jumps, the round is one of the first revision.** -/
theorem step_same (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hR : R.n = n) (hG : GW R (unitOf p a b) a b)
    (hJ : ∀ i, i ≠ a → i ≠ b → i ∈ σ → ∀ d, (rv (unitOf p a b) col (s i) i).act ≠ .jump d) :
    revStep2 n m col σ s p = revStep n m col σ s p := by
  have H := h.world hp htw
  obtain ⟨h1, h2, h3, h4⟩ := round_two htw hab hs hp h hR hG rfl
  obtain ⟨h1', h2', h3', h4'⟩ := round_rv h hp hs (col := col) (σ := σ) rfl
  funext i
  by_cases ha : i = a
  · rw [ha, h1, h1']
  by_cases hb : i = b
  · rw [hb, h2, h2']
  by_cases hi : i ∈ σ
  · have h5 := h4 i ha hb hi
    have h6 := h4' i ha hb hi
    have h7 := (act2_two H (hs i) hR hab ha hb hG).2.2.2.1
    have h8 := hJ i ha hb hi
    cases h9 : (rv (unitOf p a b) col (s i) i).act with
    | stay => rw [h5.1 h9, h6.1 h9]
    | project => exact absurd h9 h7
    | jump d => exact absurd h9 (h8 d)
    | go u =>
      rw [← InnerPoint.refl_refl (hs i) u] at h9
      exact InnerPoint.unit_inj h.diam ((h5.2.1 _ h9).trans (h6.2.1 _ h9).symm)
  · rw [h3 i hi, h3' i hi]

/-- Two leaders, `l` on the side of the greater colour (`PTwo` without `Hon`). -/
structure PTwo0 (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l l' : Fin n) : Prop where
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

/-- With two leaders, one round of the first revision (as in `g9Facts_revStep`, without `Hon`). -/
theorem two_first (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b)
    (hT : PTwo0 (numV n m) (unitOf p a b) col a b l l') (hq : q = revStep n m col σ s p) :
    Ring q a b ∧
      (l ∈ σ → GW (numV n m) (unitOf q a b) a b ∧ Only (numV n m) (unitOf q a b) a b l') ∧
      (l ∉ σ → PTwo0 (numV n m) (unitOf q a b) col a b l l') := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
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
    fun j h3 h4 h5 => ?_⟩⟩, fun hA => ⟨hgw, hT.la, hT.lb, hT.la', hT.lb', hT.ne, ?_,
      hl'.2.2.2.1, ?_, ?_⟩⟩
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

/-- One leader; under `X` it does not mislead. -/
structure One (X : Prop) (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b l : Fin n) :
    Prop where
  gw : GW R w a b
  only : Only R w a b l
  hon : X → Hon R w col a b l

/-- With two leaders, one round of the second revision. -/
theorem two_round {X : Prop} (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b)
    (hT : PTwo0 (numV n m) (unitOf p a b) col a b l l')
    (hX : X → Hon (numV n m) (unitOf p a b) col a b l') (hq : q = revStep2 n m col σ s p) :
    Ring q a b ∧ (l ∈ σ → One X (numV n m) (unitOf q a b) col a b l') ∧
      (l ∉ σ → PTwo0 (numV n m) (unitOf q a b) col a b l l' ∧
        (X → Hon (numV n m) (unitOf q a b) col a b l')) := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  rw [step_same htw hab hs hp h hR hT.gw fun i ha hb _ d => by
    by_cases hA : (numV n m).Arc (unitOf p a b i)
    · exact (act2_two H (hs i) hR hab ha hb hT.gw).2.2.2.2 hA d
    · rw [others_two H (hs i) hR hab h2 hT.gw ha hb hA hT.ne hT.la hT.lb hT.arc hT.la' hT.lb' hT.arc']
      exact fun h => by cases h] at hq
  obtain ⟨h3, h4, h5⟩ := two_first htw hab hs hp h hT hq
  have h6 := fun x => g9Facts_revStep.two n m col σ s p a b l l' htw hab hs hp h
    ⟨hT.gw, hT.la, hT.lb, hT.la', hT.lb', hT.ne, hT.arc, hT.arc', hT.big, hT.small, hX x⟩
  rw [← hq] at h6
  exact ⟨h3, fun hA => ⟨(h4 hA).1, (h4 hA).2, fun x => ((h6 x).2.1 hA).hon⟩,
    fun hA => ⟨h5 hA, fun x => ((h6 x).2.2 hA).hon⟩⟩

/-- **Robot `i` is on the heir place of the side `e`**, all others are leaders or on grid points; under `X`
the heir has the colour of the other end. -/
structure PHeir (X : Prop) (R : View m) (w : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (a b i : Fin n)
    (e : ℝ) : Prop where
  ia : i ≠ a
  ib : i ≠ b
  pm : e = 1 ∨ e = -1
  place : w i = heirPt R e
  oth : ∀ k, k ≠ i → k ≠ a → k ≠ b → R.Arc (w k) ∨ 0 < R.idx (w k)
  cl : X → col i = col (endI a b (-e))

/-- **A robot that is told to jump goes to a heir place.** -/
theorem jump_round {X : Prop} (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b) (hG : GW (numV n m) (unitOf p a b) a b)
    (hO : Only (numV n m) (unitOf p a b) a b l) (hq : q = revStep2 n m col σ s p) (ha : i ≠ a)
    (hb : i ≠ b) (hi : i ∈ σ) (hA : ¬ (numV n m).Arc (unitOf p a b i)) {t : ℕ}
    (ht : (numV n m).I < t) (htM : t < (numV n m).M)
    (hsd : side (unitOf p a b l) = side (unitOf p a b i))
    (hc : (numV n m).code (unitOf p a b l) = (numV n m).mv ((numV n m).idx (unitOf p a b i)) t)
    (hX : X → t = tgt (numV n m) (unitOf p a b) col a b i ∧ EndCol col a b i) :
    Ring q a b ∧ ∃ e, PHeir X (numV n m) (unitOf q a b) col a b i e := by
  have hm : 0 < m := (col a).pos
  have hR := numV_n a.pos hm
  set R := numV n m with hRd
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  obtain ⟨hqa, hqb, hout, hact⟩ := round_two htw hab hs hp h hR hG hq
  have hu : ∀ j, unitOf q a b j = Program.unit (p a) (p b) (q j) := fun j => by
    unfold unitOf; rw [hqa, hqb]
  have hstay : ∀ j, q j = p j → unitOf q a b j = unitOf p a b j := fun j e => by rw [hu, e]; rfl
  have h0 := idx_pos_of hG ha hb hA
  have hsi := side_of_idx (H.onC i) h0
  -- the heir
  have hheir : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ unitOf q a b i = heirPt R e ∧
      (X → col i = col (endI a b (-e))) := by
    have h3 := follow_jump H (hs i) hR hab ha hb hA hO ht htM hsd hc
    rw [← follow_one H (hs i) hR h2 hG ha hb hA hO] at h3
    have h5 := (hact i ha hb hi).2.2
    by_cases h6 : t = R.I + 1
    · rw [ite_eq_left h6] at h3
      refine ⟨_, hsi, (hu i).trans (h5 _ h3), fun x => ?_⟩
      have h7 := (hX x).1
      unfold tgt at h7
      by_contra h8
      rw [ite_eq_right h8] at h7; omega
    · rw [ite_eq_right h6] at h3
      refine ⟨_, ?_, (hu i).trans (h5 _ h3), fun x => ?_⟩
      · rcases hsi with h | h <;> rw [h] <;> norm_num
      · obtain ⟨h7, h8⟩ := hX x
        rw [neg_neg]
        refine ((endCol_iff hsi).1 h8).resolve_left fun h9 => h6 ?_
        rw [h7]; unfold tgt; rw [ite_eq_left h9]
  obtain ⟨e, he, hh, hcl⟩ := hheir
  -- the others
  have hoth : ∀ k, k ≠ i → k ≠ a → k ≠ b →
      (R.Arc (unitOf q a b k) ∨ 0 < R.idx (unitOf q a b k)) ∧ OnC (unitOf q a b k) ∧
        (unitOf q a b k).2 < 0 := by
    intro k hki hka hkb
    have hst : q k = p k → (R.Arc (unitOf q a b k) ∨ 0 < R.idx (unitOf q a b k)) ∧
        OnC (unitOf q a b k) ∧ (unitOf q a b k).2 < 0 := fun h3 => by
      rw [hstay k h3]; exact ⟨hG.2 k hka hkb, H.onC k, H.below k hka hkb⟩
    by_cases hk : k ∈ σ
    swap; · exact hst (hout k hk)
    by_cases hkl : k = l
    · subst hkl
      obtain ⟨two, h3, h4⟩ := lead_one H (hs k) hR hab h2 hG hO
      by_cases h5 : (rv (unitOf p a b) col (s k) k).Keep two
      · have h6 : (rv (unitOf p a b) col (s k) k).cmd two = refl (s k) (unitOf p a b k) := by
          unfold View.cmd; rw [ite_eq_left h5]; rfl
        rw [h6] at h4
        exact hst (InnerPoint.unit_inj h.diam ((hact k hka hkb hk).2.1 _ h4))
      · obtain ⟨j, h6, h7, h8, h9, h10⟩ := cmd_rv H (hs k) hR hab hka hkb h3 h5
          fun j h6 h7 h8 => by
            have : ¬ R.Arc (unitOf p a b j) := fun h9 => h6 (hO.only j h7 h8 h9)
            exact ⟨this, idx_pos_of hG h7 h8 this⟩
        rw [h10] at h4
        have h11 := (hu k).trans ((hact k hka hkb hk).2.1 _ h4)
        have h12 : ¬ R.Arc (unitOf p a b j) := fun h9 => h6 (hO.only j h7 h8 h9)
        have h13 := idx_pos_of hG h7 h8 h12
        have h14 := arc_codePt (D := R) hm (side_of_idx (H.onC j) h13)
          (mv_lt (idx_spec h13).1 (tgt_mem R (unitOf p a b) col a b j).2)
        rw [← h11] at h14
        exact ⟨Or.inl h14, h14.1, (below_heir hm 1 (Or.inl h14)).trans (heir_neg hm 1)⟩
    · have h6 : ¬ R.Arc (unitOf p a b k) := fun h' => hkl (hO.only k hka hkb h')
      refine hst ((hact k hka hkb hk).1 ?_)
      rw [follow_one H (hs k) hR h2 hG hka hkb h6 hO]
      refine follow_stay H (hs k) hab hka hkb fun t' ht' => hki ?_
      obtain ⟨-, h7, h8, h9⟩ := (told2_rv H (hs k) hR hab hka hkb h6 hO t').1 ht'
      have h10 := (mv_inj h7 htM (h9.symm.trans hc)).1
      have h11 := idx_spec (idx_pos_of hG hka hkb h6)
      have h12 := idx_spec h0
      refine H.inj (place_eq (H.onC k) (H.onC i) (h8.symm.trans hsd) ?_)
      rw [h11.2, h12.2, h10]
  refine ⟨ring_next h hqa hqb fun j h3 h4 => ?_, e, ha, hb, he, hh,
    fun k h3 h4 h5 => (hoth k h3 h4 h5).1, hcl⟩
  rw [← hu]
  by_cases h5 : j = i
  · rw [h5, hh]; exact ⟨heir_onC he, heir_neg hm e⟩
  · exact (hoth j h5 h3 h4).2

/-- **One round with a right command**: the commanded robot goes to a heir place, or nothing changes. -/
theorem val_round2 {X : Prop} (htw : Twice col) (hab : col a ≠ col b)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p) (h : Ring p a b)
    (hV : PVal (numV n m) (unitOf p a b) col a b l i) (hq : q = revStep2 n m col σ s p) :
    (i ∈ σ → Ring q a b ∧ ∃ e, PHeir X (numV n m) (unitOf q a b) col a b i e) ∧ (i ∉ σ → q = p) := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  have ht := tgt_mem (numV n m) (unitOf p a b) col a b i
  refine ⟨fun hi => jump_round htw hab hs hp h hV.gw hV.only hq hV.ia hV.ib hi hV.iA ht.1 ht.2 hV.sd
    hV.code fun _ => ⟨rfl, hV.cl⟩, fun hi => ?_⟩
  rw [hq, step_same htw hab hs hp h hR hV.gw fun k ha hb hk d => ?_]
  · exact (val_round htw hab hs hp h hR hV rfl).2 hi
  · by_cases hA : (numV n m).Arc (unitOf p a b k)
    · exact (act2_two H (hs k) hR hab ha hb hV.gw).2.2.2.2 hA d
    · rw [follow_one H (hs k) hR h2 hV.gw ha hb hA hV.only,
        follow_stay H (hs k) hab ha hb fun t' ht' => ?_]
      · exact fun h => (by cases h)
      · obtain ⟨-, h7, h8, h9⟩ := (told2_rv H (hs k) hR hab ha hb hA hV.only t').1 ht'
        have h10 := (mv_inj h7 ht.2 (h9.symm.trans hV.code)).1
        have h11 := idx_spec (idx_pos_of hV.gw ha hb hA)
        have h12 := idx_spec (idx_pos_of hV.gw hV.ia hV.ib hV.iA)
        have h13 : k = i := H.inj (place_eq (H.onC k) (H.onC i) (h8.symm.trans hV.sd) (by
          rw [h11.2, h12.2, h10]))
        exact hi (h13 ▸ hk)

/-- **One round with one leader**: a robot goes to a heir place, or the leader shows a right command once it
was active, or nothing changes. -/
theorem one_round {X : Prop} (htw : Twice col) (hab : col a ≠ col b)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : Function.Injective p) (h : Ring p a b)
    (hO : One X (numV n m) (unitOf p a b) col a b l) (hq : q = revStep2 n m col σ s p) :
    Ring q a b ∧ ((∃ i e, PHeir X (numV n m) (unitOf q a b) col a b i e) ∨
      ((l ∈ σ → ∃ i, PVal (numV n m) (unitOf q a b) col a b l i) ∧ (l ∉ σ → q = p))) := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  have hno : ∀ j, j ≠ l → j ≠ a → j ≠ b → ¬ (numV n m).Arc (unitOf p a b j) :=
    fun j h5 h3 h4 h6 => h5 (hO.only.only j h3 h4 h6)
  by_cases hJ : ∃ i, i ≠ a ∧ i ≠ b ∧ i ∈ σ ∧ i ≠ l ∧ ∃ t, (rv (unitOf p a b) col (s i) i).Told2 t
  · obtain ⟨i, ha, hb, hi, hil, t, ht⟩ := hJ
    obtain ⟨h3, h4, h5, h6⟩ := (told2_rv H (hs i) hR hab ha hb (hno i hil ha hb) hO.only t).1 ht
    obtain ⟨h7, e, h8⟩ := jump_round (X := X) htw hab hs hp h hO.gw hO.only hq ha hb hi
      (hno i hil ha hb) h3 h4 h5 h6
      fun x => hO.hon x i ha hb (hno i hil ha hb) h5 t h3 h4 h6
    exact ⟨h7, Or.inl ⟨i, e, h8⟩⟩
  · push Not at hJ
    have hstay : ∀ k, k ≠ a → k ≠ b → k ∈ σ → k ≠ l →
        (rv (unitOf p a b) col (s k) k).act = .stay := fun k ha hb hk hkl => by
      rw [follow_one H (hs k) hR h2 hO.gw ha hb (hno k hkl ha hb) hO.only]
      exact follow_stay H (hs k) hab ha hb (hJ k ha hb hk hkl)
    rw [step_same htw hab hs hp h hR hO.gw fun k ha hb hk d => by
      by_cases hkl : k = l
      · subst hkl; exact (act2_two H (hs k) hR hab ha hb hO.gw).2.2.2.2 hO.only.arc d
      · rw [hstay k ha hb hk hkl]; exact fun h => by cases h] at hq
    obtain ⟨hqa, hqb, hout, hact⟩ := round_rv h hp hs hq
    have hoth : ∀ j, j ≠ l → q j = p j := by
      intro j h5
      by_cases h3 : j = a
      · rw [h3]; exact hqa
      by_cases h4 : j = b
      · rw [h4]; exact hqb
      by_cases hA : j ∈ σ
      · exact (hact j h3 h4 hA).1 (hstay j h3 h4 hA h5)
      · exact hout j hA
    have hall : q l = p l → q = p := fun h3 => funext fun j => by
      by_cases h4 : j = l
      · rw [h4]; exact h3
      · exact hoth j h4
    by_cases hA : l ∈ σ
    · obtain ⟨two, h3, h4⟩ := lead_one H (hs l) hR hab h2 hO.gw hO.only
      by_cases hK : (rv (unitOf p a b) col (s l) l).Keep two
      · have h6 : (rv (unitOf p a b) col (s l) l).cmd two = refl (s l) (unitOf p a b l) := by
          unfold View.cmd; rw [ite_eq_left hK]; rfl
        rw [h6] at h4
        rw [hall (InnerPoint.unit_inj h.diam ((hact l hO.only.la hO.only.lb hA).2.1 _ h4))]
        obtain ⟨j, -, h6, h7, h8, h9, -, h11, h12⟩ :=
          of_keep H (hs l) hR hab hO.only.la hO.only.lb hK
        exact ⟨h, Or.inr ⟨fun _ => ⟨j, hO.gw, hO.only, h6, h7, h8, h9.symm, h11, h12⟩, fun _ => rfl⟩⟩
      · obtain ⟨h5, h6⟩ := new_command htw hab hs hp h hR hO.only.la hO.only.lb hq hA
          (fun j h5 h6 h7 => ⟨hno j h5 h6 h7, idx_pos_of hO.gw h6 h7 (hno j h5 h6 h7)⟩) h3 hK h4 hoth
        exact ⟨h5, Or.inr ⟨fun _ => h6, fun h => absurd hA h⟩⟩
    · rw [hall (hout l hA)]
      exact ⟨h, Or.inr ⟨fun h => absurd h hA, fun _ => rfl⟩⟩

/-- **One round without a leader.** -/
theorem none_round (htw : Twice col) (hab : col a ≠ col b) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hp : Function.Injective p) (h : Ring p a b)
    (hN : PNone (numV n m) (unitOf p a b) col a b l) (hq : q = revStep2 n m col σ s p) :
    Ring q a b ∧ (l ∈ σ → ∃ i, PVal (numV n m) (unitOf q a b) col a b l i) ∧
      (l ∉ σ → PNone (numV n m) (unitOf q a b) col a b l) := by
  have hR := numV_n a.pos (col a).pos
  have H := h.world hp htw
  have h2 : ∃ i j, col i ≠ col j := ⟨a, b, hab⟩
  rw [step_same htw hab hs hp h hR hN.gw fun k ha hb hk d => by
    obtain ⟨h3, h4⟩ := unled_rv H (hs k) hR hab h2 hN.gw hN.no ha hb hN.elect
    by_cases hkl : k = l
    · obtain ⟨two, -, h5⟩ := h3 hkl
      rw [h5]; exact fun h => (by cases h)
    · rw [h4 hkl]; exact fun h => by cases h] at hq
  rw [hq]
  exact g9Facts_revStep.none n m col σ s p a b l htw hab hs hp h hN

variable {τ : RoundSchedule (Fin n)} {c : ℕ → Config n} {t T : ℕ}

/-- **From the grid points with ends of two colours, an end is inside after four epochs.**  If no leader
misleads at the start (`X`), the extreme robots then have one colour. -/
theorem grid_run {X : Prop} (hr : Run revStep2 col τ c) (h : Ring (c t) a b) (hab : col a ≠ col b)
    (hgw : GW (numV n m) (unitOf (c t) a b) a b) (hX : X → Honest col (c t))
    (hT : EpochsBetween τ 4 t T) : ∃ r, t ≤ r ∧ r ≤ T ∧ Opened (c r) ∧
      (X → SameExt2 col (c r) ∧ OneCircle (c r)) := by
  have hm : 0 < m := (col a).pos
  have H := h.world (hr.inj t) hr.twice
  have hD := h.diam
  obtain ⟨u1, hu1, u2, hu2, u3, hu3, u4, hu4, hT'⟩ := hT
  have hT' : u4 ≤ T := hT'
  set w := fun r => unitOf (c r) a b with hw
  let V : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l i, PVal (numV n m) (w r) col a b l i
  let O : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ l, One X (numV n m) (w r) col a b l
  let Y : ℕ → Prop := fun r => Ring (c r) a b ∧ ∃ i e, PHeir X (numV n m) (w r) col a b i e
  have s3 : ∀ s u, RoundEpoch τ s u → V s → ∃ r, s ≤ r ∧ r ≤ u ∧ Y r := by
    rintro s u hu ⟨h1, l, i, h2⟩
    refine crit (X := fun r => Ring (c r) a b ∧ PVal (numV n m) (w r) col a b l i) i
      (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    have h4 := val_round2 (X := X) hr.twice hab hs' (hr.inj r) h3.1 h3.2 e
    by_cases hA : i ∈ τ r
    · obtain ⟨h5, h6⟩ := h4.1 hA
      exact Or.inl ⟨h5, i, h6⟩
    · refine Or.inr ⟨hA, ?_⟩
      have h5 := h4.2 hA
      simp only [hw, h5]; exact h3
  have s2 : ∀ s u, RoundEpoch τ s u → O s → ∃ r, s ≤ r ∧ r ≤ u ∧ (Y r ∨ V r) := by
    rintro s u hu ⟨h1, l, h2⟩
    refine crit (Y := fun r => Y r ∨ V r)
      (X := fun r => Ring (c r) a b ∧ One X (numV n m) (w r) col a b l) l (fun r h3 => ?_) ⟨h1, h2⟩ hu
    obtain ⟨s', hs', e⟩ := hr.step r
    obtain ⟨h4, h5 | ⟨h5, h6⟩⟩ := one_round hr.twice hab hs' (hr.inj r) h3.1 h3.2 e
    · exact Or.inl (Or.inl ⟨h4, h5⟩)
    · by_cases hA : l ∈ τ r
      · exact Or.inl (Or.inr ⟨h4, l, h5 hA⟩)
      · refine Or.inr ⟨hA, ?_⟩
        have h7 := h6 hA
        simp only [hw, h7]; exact h3
  have s1 : ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
    by_cases h1 : ∃ l, l ≠ a ∧ l ≠ b ∧ (numV n m).Arc (w t l)
    · obtain ⟨l, hla, hlb, hlA⟩ := h1
      by_cases h2 : ∃ l', l' ≠ a ∧ l' ≠ b ∧ (numV n m).Arc (w t l') ∧ l ≠ l'
      · obtain ⟨l', hla', hlb', hlA', hne⟩ := h2
        have two : ∀ x y, PTwo0 (numV n m) (w t) col a b x y →
            (X → Hon (numV n m) (w t) col a b y) → ∃ r, t ≤ r ∧ r ≤ u1 ∧ (O r ∨ V r) := by
          intro x y h3 h3'
          refine crit (Y := fun r => O r ∨ V r)
            (X := fun r => Ring (c r) a b ∧ PTwo0 (numV n m) (w r) col a b x y ∧
              (X → Hon (numV n m) (w r) col a b y)) x (fun r h4 => ?_) ⟨h, h3, h3'⟩ hu1
          obtain ⟨s', hs', e⟩ := hr.step r
          have h5 := two_round hr.twice hab hs' (hr.inj r) h4.1 h4.2.1 h4.2.2 e
          by_cases hA : x ∈ τ r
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
        · refine two l' l ⟨hgw, hla', hlb', hla, hlb, hne.symm, hlA', hlA, ?_, h3⟩
            fun x => hX x a b hD hab l hla hlb hlA
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]; exact lt_asymm h3
        · refine two l l' ⟨hgw, hla, hlb, hla', hlb', hne, hlA, hlA', h3, ?_⟩
            fun x => hX x a b hD hab l' hla' hlb' hlA'
          rw [hs2]; unfold SmallS at h3 ⊢; rw [neg_neg]
          exact lt_of_le_of_ne (not_lt.1 h3) hne'.symm
      · refine ⟨t, le_rfl, hu1.1, Or.inl ⟨h, l, hgw, ⟨hla, hlb, hlA, fun j h3 h4 h5 => ?_⟩,
          fun x => hX x a b hD hab l hla hlb hlA⟩⟩
        by_contra h6
        exact h2 ⟨j, h3, h4, h5, Ne.symm h6⟩
    · have hno : ∀ j, j ≠ a → j ≠ b → ¬ (numV n m).Arc (w t j) := fun j h2 h3 h4 => h1 ⟨j, h2, h3, h4⟩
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
        (X := fun r => Ring (c r) a b ∧ PNone (numV n m) (w r) col a b l) l (fun r h4 => ?_)
        ⟨h, hgw, hno, hel⟩ hu1
      obtain ⟨s', hs', e⟩ := hr.step r
      have h5 := none_round hr.twice hab hs' (hr.inj r) h4.1 h4.2 e
      by_cases hA : l ∈ τ r
      · exact Or.inl (Or.inr ⟨h5.1, l, h5.2.1 hA⟩)
      · exact Or.inr ⟨hA, h5.1, h5.2.2 hA⟩
  have ext : ∀ {s s' u : ℕ}, s ≤ s' → RoundEpoch τ s' u → RoundEpoch τ s u := fun h1 h2 =>
    ⟨h1.trans h2.1, fun i => by
      obtain ⟨r, h3, h4, h5⟩ := h2.2 i
      exact ⟨r, h1.trans h3, h4, h5⟩⟩
  have hu12 := hu2.1
  have hu23 := hu3.1
  have hu34 := hu4.1
  -- a robot is on a heir place after three epochs
  have hY : ∃ r, t ≤ r ∧ r ≤ u3 ∧ Y r := by
    obtain ⟨r1, h1, h2, h3⟩ := s1
    have he2 := ext h2 hu2
    rcases h3 with h3 | h3
    · obtain ⟨r2, h4, h5, h6 | h6⟩ := s2 r1 u2 he2 h3
      · exact ⟨r2, h1.trans h4, by omega, h6⟩
      · obtain ⟨r3, h7, h8, h9⟩ := s3 r2 u3 (ext h5 hu3) h6
        exact ⟨r3, by omega, by omega, h9⟩
    · obtain ⟨r2, h4, h5, h6⟩ := s3 r1 u2 he2 h3
      exact ⟨r2, h1.trans h4, by omega, h6⟩
  obtain ⟨r, h1, h2, h3, i, e, h4⟩ := hY
  obtain ⟨r', h5, h6, h7, h8⟩ := leave_run hr ⟨a, b, hab⟩ h3 h4.pm h4.ia h4.ib h4.place (ext h2 hu4)
  exact ⟨r', by omega, by omega, h7, fun x => h8
    (fun k h9 h10 h11 => below_heir hm e (h4.oth k h9 h10 h11)) (h4.cl x)⟩

end Round2

/-! ## The two stages -/

section Stages2

/-- No robot of a semicircle that is on the signalling arc shows a code. -/
def Silent {n : ℕ} (m : ℕ) (p : Config n) : Prop :=
  ∀ a b, Diam p a b → Sil (numV n m) (unitOf p a b) a b

/-- **What the return through the stages 1 and 2 has to achieve** after an end went inside: a semicircle with
nobody on a heir place and without codes. -/
def Rebuild (St : StepRule) (c : ℕ) : Prop := LeadsTo St c
  (fun _ _ col p => TwoColours col ∧ Opened p)
  (fun _ m _ p => Circle p ∧ NoHeir m p ∧ Silent m p)

theorem gw_sameExt2 {n m : ℕ} {p : Config n} {col : Fin n → Fin m} {a b : Fin n} (h : Ring p a b)
    (hG : GW (numV n m) (unitOf p a b) a b) (hc : col a = col b) : SameExt2 col p ∧ OneCircle p := by
  refine ⟨⟨(sameExt_iff h.diam).2 hc, (noHeir_iff (col a).pos h).2 (noH_of_gw (col a).pos hG)⟩,
    !₂[midX (p a) (p b), p a 1], radius (p a) (p b), fun i => ?_⟩
  have := onCirc_of_onC h.diam (h.onC i)
  simpa [OnCirc] using this

/-- **Lemma 4 for the second revision, nobody on a heir place**: two epochs per robot, and no code appears. -/
theorem to_grid_noHeir : LeadsTo revStep2 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir m p)
    (fun _ m col p => Grid col p ∧ NoHeir m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run hr h2 h ((noHeir_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, (noHeir_iff hm h5).2 h6⟩

/-- The same without codes at the start. -/
theorem to_grid_silent : LeadsTo revStep2 2
    (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir m p ∧ Silent m p)
    (fun _ m col p => TwoColours col ∧ Grid col p ∧ Silent m p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN, hS⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨u, h3, h4, h5, -, h6, h7⟩ := to_grid_run hr h2 h ((noHeir_iff hm h).1 hN) hT
  refine ⟨u, h3, h4, h2, h7, fun a' b' h8 => ?_⟩
  obtain ⟨rfl, rfl⟩ := diam_unique h5.diam h8
  exact h6 (hS _ _ hD)

/-- **Lemma 4 with the flag** (`f = true`), as `Lemma4'` states it. -/
theorem lemma4_flag : LeadsTo revStep2 2
    (fun _ _ col p => TwoColours col ∧ Circle p ∧ Flag2 true col p)
    (fun _ _ col p => Grid col p ∧ Flag2 true col p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hF⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  obtain ⟨h8, hN⟩ := hF rfl
  obtain ⟨u, h3, h4, h5, h6, -, h7⟩ := to_grid_run hr h2 h ((noHeir_iff hm h).1 hN) hT
  exact ⟨u, h3, h4, h7, fun _ => ⟨(sameExt_iff h5.diam).2 ((sameExt_iff hD).1 h8),
    (noHeir_iff hm h5).2 h6⟩⟩

/-- **A robot on a heir place**: after one epoch an end is inside. -/
theorem heir_opened : LeadsTo revStep2 1
    (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir m p)
    (fun _ _ col p => TwoColours col ∧ Opened p) := by
  rintro n m col σ p hr t T ⟨h2, ⟨a, b, hD, hC⟩, hN⟩ hT
  have hm : 0 < m := (col a).pos
  have h : Ring (p t) a b := ⟨hD, hC⟩
  rw [noHeir_iff hm h] at hN
  unfold NoH at hN
  push Not at hN
  obtain ⟨j, hja, hjb, e, he, hj⟩ := hN
  obtain ⟨u, hu, hu'⟩ := hT.mono (show 1 ≤ 1 * n by have := a.pos; omega)
  have hu' : u ≤ T := hu'
  obtain ⟨r, h3, h4, h5, -⟩ := leave_run hr h2 h he hja hjb hj hu
  exact ⟨r, h3, h4.trans hu', h2, h5⟩

/-- **From the grid points**: extreme robots of one colour on one circle, or an end is inside. -/
theorem grid_opened : LeadsTo revStep2 4 (fun _ _ col p => TwoColours col ∧ Grid col p)
    (fun _ _ col p => (SameExt2 col p ∧ OneCircle p) ∨ (TwoColours col ∧ Opened p)) := by
  rintro n m col σ p hr t T ⟨h2, hG⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have h : Ring (p t) a b := ⟨hD, hC⟩
  have hgw := (grid_iff h (hr.inj t) hr.twice (numV_n a.pos (col a).pos)).1 hG
  by_cases hab : col a = col b
  · exact ⟨t, le_rfl, hT.le, Or.inl (gw_sameExt2 h hgw hab)⟩
  obtain ⟨r, h3, h4, h5, -⟩ := grid_run (X := False) hr h hab hgw (fun h => h.elim)
    (hT.mono (show 4 ≤ 4 * n by have := a.pos; omega))
  exact ⟨r, h3, h4, Or.inr ⟨h2, h5⟩⟩

/-- **The return of G9 for the second revision, from the grid points without a misleading leader**. -/
theorem returnG9_honest : LeadsTo revStep2 4
    (fun _ _ col p => TwoColours col ∧ Grid col p ∧ Honest col p)
    (fun _ _ col p => SameExt2 col p ∧ OneCircle p) := by
  rintro n m col σ p hr t T ⟨-, hG, hH⟩ hT
  obtain ⟨a, b, hD, hC, -⟩ := id hG
  have h : Ring (p t) a b := ⟨hD, hC⟩
  have hgw := (grid_iff h (hr.inj t) hr.twice (numV_n a.pos (col a).pos)).1 hG
  by_cases hab : col a = col b
  · exact ⟨t, le_rfl, hT.le, gw_sameExt2 h hgw hab⟩
  obtain ⟨r, h3, h4, -, h5⟩ := grid_run (X := True) hr h hab hgw (fun _ => hH)
    (hT.mono (show 4 ≤ 4 * n by have := a.pos; omega))
  exact ⟨r, h3, h4, h5 trivial⟩

/-- Without codes no leader misleads. -/
theorem Silent.honest {n m : ℕ} {p : Config n} {col : Fin n → Fin m} (h : Silent m p) :
    Honest col p := by
  intro a b hD _ l hla hlb hlA i _ _ _ _ t _ _ h1
  rw [h a b hD l hla hlb hlA] at h1
  unfold View.mv at h1; omega

/-- **`Lemma4'` from `Rebuild`.** -/
theorem lemma4'_of_rebuild {c : ℕ} (h : Rebuild revStep2 c) : Lemma4' revStep2 (c + 3) := by
  intro f
  cases f with
  | true => exact lemma4_flag.mono (by omega)
  | false =>
    have e0 : LeadsTo revStep2 2 (fun _ m col p => TwoColours col ∧ Circle p ∧ NoHeir m p)
        (fun _ _ col p => Grid col p ∧ Flag2 false col p) :=
      to_grid_noHeir.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => ⟨h.1, fun h => (by cases h)⟩
    have e1 : LeadsTo revStep2 (1 + c) (fun _ m col p => TwoColours col ∧ Circle p ∧ ¬ NoHeir m p)
        (fun _ m col p => (Grid col p ∧ Flag2 false col p) ∨
          (TwoColours col ∧ Circle p ∧ NoHeir m p)) := by
      refine (heir_opened.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h).trans_or ?_
      intro n m col σ p hr t T h2 hT
      obtain ⟨u, h3, h4, h5⟩ := h n m col σ p hr t T h2 hT
      exact ⟨u, h3, h4, Or.inr ⟨h2.1, h5.1, h5.2.1⟩⟩
    have e2 := (e1.trans_or (e0.imp (fun _ _ _ _ h => h) fun _ _ _ _ h => Or.inr h)).imp
      (fun _ _ _ _ h => h) fun _ _ _ _ h => h.elim id id
    refine ((e2.mono (show 1 + c + 2 ≤ c + 3 by omega)).or (e0.mono (by omega))).imp
      (fun n m col p h => ?_) fun _ _ _ _ h => h
    by_cases h1 : NoHeir m p
    · exact Or.inr ⟨h.1, h.2.1, h1⟩
    · exact Or.inl ⟨h.1, h.2.1, h1⟩

/-- **`ReturnG9'` from `Rebuild`.** -/
theorem returnG9'_of_rebuild {c : ℕ} (h : Rebuild revStep2 c) : ReturnG9' revStep2 (c + 10) := by
  have e1 : LeadsTo revStep2 c (fun _ _ col p => TwoColours col ∧ Opened p)
      (fun _ m col p => (SameExt2 col p ∧ OneCircle p) ∨
        (TwoColours col ∧ Circle p ∧ NoHeir m p ∧ Silent m p)) := by
    intro n m col σ p hr t T h2 hT
    obtain ⟨u, h3, h4, h5⟩ := h n m col σ p hr t T h2 hT
    exact ⟨u, h3, h4, Or.inr ⟨h2.1, h5⟩⟩
  have e2 : LeadsTo revStep2 4 (fun _ m col p => TwoColours col ∧ Grid col p ∧ Silent m p)
      (fun _ _ col p => (SameExt2 col p ∧ OneCircle p) ∨ (SameExt2 col p ∧ OneCircle p)) :=
    returnG9_honest.imp (fun _ _ _ _ h => ⟨h.1, h.2.1, h.2.2.honest⟩) fun _ _ _ _ h => Or.inl h
  exact ((((grid_opened.trans_or e1).trans_or (to_grid_silent.imp (fun _ _ _ _ h => h)
    fun _ _ _ _ h => Or.inr h)).trans_or e2).mono (by omega)).imp (fun _ _ _ _ h => h)
      fun _ _ _ _ h => h.elim id id

end Stages2

end

end MobilityMatters.Survey.Separation.Opaque.TwoGrid
